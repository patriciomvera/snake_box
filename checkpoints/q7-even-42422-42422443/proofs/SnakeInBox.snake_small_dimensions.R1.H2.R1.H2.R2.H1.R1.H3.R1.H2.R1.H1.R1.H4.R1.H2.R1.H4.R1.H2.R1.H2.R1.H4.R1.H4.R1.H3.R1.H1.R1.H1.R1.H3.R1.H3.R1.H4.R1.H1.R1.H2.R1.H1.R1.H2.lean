import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s39953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 96767761055776) (lf 57349)) (node (lf 88255274414894044026257412) (lf 86871887822876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 9298113868637915480104) (lf 139101174472861) (lf 139101174472861)) (node (lf 8255299691) (lf 11812134960) (lf 8255299691) (lf 8255299691))) (node (node (lf 900812294652502148) (lf 3244363) (lf 122058944790596) (lf 900812294652502148)) (node (lf 128655344124076) (lf 131953475846196) (lf 128655344124076) (lf 128655344124076)) (node (lf 1728707) (lf 8855392020763685584954) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 8781289765007005958152) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 62125695688745) (lf 9371702677753190219800) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933445) (lf 9372081032898448162936) (lf 5704933445) (lf 5704933445)) (node (lf 2023655) (lf 9445426597056309575692) (lf 2023655) (lf 2023655))) (node (node (lf 52228882882575) (lf 109964250480692) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543157) (lf 9371810766343270563868) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 1112492471583473678) (lf 140202833862815) (lf 140202833862815)) (node (lf 2105473) (lf 7231916388498450808846) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3227941) (lf 140748226822176) (lf 1335443)) (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 9297969755648862617644) (lf 4228341791) (lf 4228341791)) (node (lf 62129722662957) (lf 1112518863486812228) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961448981879698046982) (lf 3277151) (lf 140753461313646) (lf 9961448981879698046982)) (node (lf 11879686285) (lf 14362935382) (lf 11879686285) (lf 11879686285)) (node (lf 1468229559387799558) (lf 9298239982621621616704) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 17248952497) (lf 87970057289736) (lf 17248952497) (lf 17248952497))) (node (node (lf 17044376608787) (lf 15436636262) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607919) (lf 8486511163792654336024) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272597) (lf 1112485874110955528) (lf 6510272597) (lf 6510272597)) (node (lf 17114833147) (lf 8781388846397831544844) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 1116999922857476160) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416524441) (lf 9298185919634883772444) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329633) (lf 1153019920428040206) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889394241) (lf 130851414065166) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 8707745998485074772004) (lf 11074117765)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (node (lf 35738356162593) (lf 9371900847131911159852) (lf 35738356162593) (lf 35738356162593)) (node (lf 1080994218402152620) (lf 16577822828) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161207443) (lf 3342701) (lf 14161207443) (lf 14161207443)) (node (lf 130303739076749) (lf 123159664394326) (lf 130303739076749) (lf 130303739076749)) (node (lf 909391) (lf 1135039060915486832) (lf 909391) (lf 909391)) (node (lf 2056371) (lf 7231970428395444469768) (lf 2056371) (lf 2056371))) (node (node (lf 981886983818403986) (lf 963877533110681628) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1532083) (lf 9297915703657241051164) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 1112467182681440268) (lf 6376087579) (lf 6376087579)) (node (lf 8389500989) (lf 9445615748240659480588) (lf 8389500989) (lf 8389500989))) (node (node (lf 10625756967207516209176) (lf 1080981571400237142) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1548349) (lf 8486466131094915432478) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 792721503333777440) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 7231916395095520575514) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 107763951239216) (lf 11208351879)) (node (lf 828759099802173604) (lf 117659287601196) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 106115557171377) (lf 9298023799943902789678) (lf 106115557171377) (lf 106115557171377)) (node (lf 110621361578709332299202606) (lf 6493884492663606050824) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954848893111255172) (lf 3424633) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015240155279) (lf 139654083887216) (lf 105015240155279) (lf 105015240155279)) (node (lf 15034073288) (lf 9150593984532266614870) (lf 15034073288) (lf 15034073288)) (node (lf 16712114389) (lf 8781713103371979554824) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361549) (lf 1116999921246863400) (lf 10537361549) (lf 10537361549)) (node (lf 1515699) (lf 8855220867485170778140) (lf 1515699) (lf 1515699)) (node (lf 1567320846086340636) (lf 12013633548) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70927023726687) (lf 8707556835206096961550) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 1117024662070427760) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899516968988) (lf 7822257249148155150376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099004218327990436) (lf 1153019921635999776) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227907) (lf 8781650062872800903194) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3260687) (lf 8707709967489032486944) (lf 90119)) (node (lf 125905424130211) (lf 102265050841116) (lf 125905424130211) (lf 125905424130211)) (node (lf 7084401006900703232156) (lf 9150548923247225389096) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846266603) (lf 1112519961656279088) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3162451) (lf 129755526299716) (lf 1155085)) (node (lf 33538393350181) (lf 136351925076026) (lf 33538393350181) (lf 33538393350181)) (node (lf 178126521409540) (lf 9298194943326812946490) (lf 178126521409540) (lf 178126521409540)) (node (lf 70926084186161) (lf 6493947543058389352456) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1677910025) (lf 13087522846) (lf 1677910025) (lf 1677910025)) (node (lf 62126769446957) (lf 8264925054926368129048) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916741) (lf 806221308240166920) (lf 14295916741) (lf 14295916741)) (node (lf 141303956283577) (lf 7231844329804901122060) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 105014166282395) (lf 1116999922052169780) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543145) (lf 8412670146501176623132) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194702) (lf 1112496869630050318) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841345) (lf 7231970431693979353102) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1089541) (lf 3457321) (lf 6936768495413189017636) (lf 1089541)) (node (lf 6912548903) (lf 105563719991326) (lf 6912548903) (lf 6912548903)) (node (lf 8523341855) (lf 9297996777246626889772) (lf 8523341855) (lf 8523341855)) (node (lf 13429734148749317144620) (lf 1153057307447263300) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 81605370723245044522893318) (lf 3457381) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906218149) (lf 16107765872) (lf 15906218149) (lf 15906218149)) (node (lf 876623) (lf 9372081002112122585152) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 6936714436824497684488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 17047249022) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132504104607913) (lf 8264852999531353325596) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510272537) (lf 999897532694511624) (lf 6510272537) (lf 6510272537)) (node (lf 17114816747) (lf 8191147079233580695564) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 117661167542358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1531963) (lf 9371981903129110954012) (lf 1531963) (lf 1531963)) (node (lf 8657838113) (lf 882803943590625306) (lf 8657838113) (lf 8657838113)) (node (lf 70926084087873) (lf 6051252716781923729434) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 8707863092075386617892) (lf 13221798021)) (node (lf 31338833158153) (lf 117659019165736) (lf 31338833158153) (lf 31338833158153)) (node (lf 35737953509409) (lf 8855446056262632734764) (lf 35737953509409) (lf 35737953509409)) (node (lf 1957999) (lf 17180917811) (lf 1957999) (lf 1957999))) (node (node (lf 14295441555) (lf 3309935) (lf 14295441555) (lf 14295441555)) (node (lf 26941189316623) (lf 138552827412566) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 8412724220483030745172) (lf 7449731087) (lf 7449731087)) (node (lf 9224480056518695862450) (lf 8191237149027105013768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 1080971123422527516) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025198314593337380) (lf 7084324429206577840156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 1112477078286237708) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 9445732841830971326476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910169) (lf 1117015865977405536) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 9298239963929923944478) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134604257418382426180) (lf 882803943993278496) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304224555201) (lf 8781442897289941483546) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188963496369373188) (lf 3195205) (lf 8707863098672456384560) (lf 1188963496369373188)) (node (lf 828759099802157192) (lf 131952938975276) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 141300197728417) (lf 9298276001523035996206) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507192058031) (lf 76974940848136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519273092) (lf 3219847) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16040452263) (lf 6346382606463792283672) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 9372081014206750490710) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 7231763265011608305676) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894365) (lf 878307491996762156) (lf 12684894365) (lf 12684894365)) (node (lf 2023609) (lf 900822190524940316) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 1112518859728715788) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985967) (lf 6936696425724523053070) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235063971) (lf 1144050657881211000) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 7896071247040891846696) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449927779) (lf 882803944261713956) (lf 7449927779) (lf 7449927779)) (node (lf 3383707) (lf 8781713113267584204826) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9518673074317735018500) (lf 3195163) (lf 8707745996286051516448) (lf 9518673074317735018500)) (node (lf 125905692598437) (lf 117658213859356) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298010295745849426076) (lf 9150666016837537234984) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1958123) (lf 12617932860) (lf 1958123) (lf 1958123))) (node (node (lf 9887652997285959254020) (lf 3195229) (lf 9445804930211334963268) (lf 9887652997285959254020)) (node (lf 59927477755949) (lf 117660629778496) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111478853765) (lf 1117002671636545600) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175194349) (lf 84671522357256) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893321) (lf 13087703092) (lf 10268893321) (lf 10268893321)) (node (lf 11216124826914795126824) (lf 1080973871933161496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 712787) (lf 806232303356608520) (lf 712787) (lf 712787)) (node (lf 136905708437688) (lf 8781370831999322030092) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122606352326799) (lf 1080971125435793466) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639513) (lf 9298122869240100470812) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918370892693662) (lf 9530433550) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023743073) (lf 107761669537806) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 8707655926492527198244) (lf 2483134469)) (node (lf 11342766215) (lf 123155906297886) (lf 11342766215) (lf 11342766215)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 132507057873125) (lf 1062971569863491678) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 113261375774854) (lf 3424615) (lf 113261375774854) (lf 113261375774854)) (node (lf 103915728511141) (lf 117661971955796) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794255) (lf 1035945575461994582) (lf 1794255) (lf 1794255)) (node (lf 2007251) (lf 8707601867903835865096) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 963877532842246168) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080969475564880044) (lf 6346436651858344083484) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120868889) (lf 1062947927477813256) (lf 8120868889) (lf 8120868889)) (node (lf 16846119099) (lf 7231970430594467725324) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749209) (lf 136352865214584) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819341499) (lf 9298275991627431346204) (lf 12819341499) (lf 12819341499)) (node (lf 17248821409) (lf 12013748250) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002305) (lf 8707583863400931000346) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543626759) (lf 3440955) (lf 140748495257636) (lf 1543626759)) (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 9371972904725949218860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826572574767) (lf 1071986465699643500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537345157) (lf 3359091) (lf 10537345157) (lf 10537345157)) (node (lf 61027123585039) (lf 136354475212896) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040845519) (lf 9298194957620464107604) (lf 16040845519) (lf 16040845519)) (node (lf 8121131093) (lf 9445615746041636225032) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093878299) (lf 878296496611885096) (lf 4093878299) (lf 4093878299)) (node (lf 12416622757) (lf 8264916049926136627228) (lf 12416622757) (lf 12416622757)) (node (lf 8389353501) (lf 1112485874379390988) (lf 8389353501) (lf 8389353501)) (node (lf 139104664527037) (lf 8781713105571002810380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863938201) (lf 1080989267981631588) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221977645) (lf 8264916056523206393896) (lf 35738221977645) (lf 35738221977645)) (node (lf 125909316706469) (lf 10737836064) (lf 125909316706469) (lf 125909316706469)) (node (lf 141303419248833) (lf 8781496940485470027802) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 140749300564016) (lf 110511187370119)) (node (lf 12550774947) (lf 98967723868206) (lf 12550774947) (lf 12550774947)) (node (lf 141300197630113) (lf 9298023803242437673012) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203773452463) (lf 5682236760618164142088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 131403384938639) (lf 9297861658262689251352) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 9372026976508780085344) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040562678857908) (lf 6051225687487578062860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 1564839) (lf 8855274910680699322396) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 1153019920293822476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358756543) (lf 8707583856803861233678) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 24741763391523) (lf 13423018008) (lf 24741763391523) (lf 24741763391523)) (node (lf 103916399599773) (lf 1117002670025932840) (lf 103916399599773) (lf 103916399599773)) (node (lf 135255434215590) (lf 16577232932) (lf 135255434215590) (lf 135255434215590)) (node (lf 3260681) (lf 7231862355198526914592) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 8707863089876363362336) (lf 1597573)) (node (lf 6641602578041397330052) (lf 136349911810076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 6862999537914772619308) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478821) (lf 1112511166905303108) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11543879812) (lf 3342685) (lf 8781713150650979549278) (lf 11543879812)) (node (lf 59926403915789) (lf 136352327729216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276495052932) (lf 9298167925027583557696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194289) (lf 6051252706886319079432) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393353) (lf 14228676692) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783085) (lf 8265096191712208519192) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830145746) (lf 738665113665699848) (lf 135254830145746) (lf 135254830145746)) (node (lf 8389615723) (lf 7231862344203410636812) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606218076303) (lf 1008913531800387648) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622837) (lf 9150593952646429409308) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 1062927585371848718) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590881) (lf 122055320911886) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122437) (lf 3375413) (lf 8707709969688055742500) (lf 1122437)) (node (lf 11745419399) (lf 139648580960286) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091621) (lf 1153057309192093790) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237139) (lf 3195245) (lf 1237139) (lf 1237139)) (node (lf 130304812916909) (lf 131955623329876) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 1117015866312949856) (lf 1925339) (lf 1925339)) (node (lf 2023635) (lf 8191147077034557440008) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 878294296783290396) (lf 120409073901723) (lf 120409073901723)) (node (lf 483379) (lf 7822176177757792567324) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1112519958971924488) (lf 1794139) (lf 1794139)) (node (lf 8658067565) (lf 8191237151226128269324) (lf 8658067565) (lf 8658067565))) (node (node (lf 10625612834976808796184) (lf 1008922877850550356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 138001394393243) (lf 9297942726354516951070) (lf 138001394393243) (lf 138001394393243)) (node (lf 7181492323) (lf 1071955127940530202) (lf 7181492323) (lf 7181492323)) (node (lf 141304358904033) (lf 8191093043734633545754) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9597689991) (lf 3309885) (lf 7231970450385677025328) (lf 9597689991)) (node (lf 97318121808009) (lf 102266124582956) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744829) (lf 7084360467899201519662) (lf 141300197744829) (lf 141300197744829)) (node (lf 69826438291503) (lf 5239505895649074839560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295441541) (lf 3539315) (lf 14295441541) (lf 14295441541)) (node (lf 11879702671) (lf 136354743648356) (lf 11879702671) (lf 11879702671)) (node (lf 16174932169) (lf 9298276022413756923988) (lf 16174932169) (lf 16174932169)) (node (lf 8389566517) (lf 9445732839631948070920) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878285) (lf 1008913530189774888) (lf 4093878285) (lf 4093878285)) (node (lf 16443154597) (lf 9297933718055750565916) (lf 16443154597) (lf 16443154597)) (node (lf 8389304349) (lf 1112496869495832588) (lf 8389304349) (lf 8389304349)) (node (lf 1153060609606910140) (lf 6493947546356924235790) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1008894837821505688) (lf 1080990367493259366) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723570810925) (lf 8264925063722461151272) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 1062947929088426016) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482770506746634698944) (lf 8781532969282489057306) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 900803497552822404) (lf 3260743) (lf 122058407919676) (lf 900803497552822404)) (node (lf 15772115119) (lf 123156980039726) (lf 15772115119) (lf 15772115119)) (node (lf 9445602264933595480224) (lf 9298023806540972556346) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8855513644349823500462) (lf 7231763262812585050120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 26941189365801) (lf 7895963151853741735960) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 9298276032309361573990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 8191048000041778364428) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 1116999921649516590) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023591) (lf 7822284264148849655836) (lf 2023591) (lf 2023591)) (node (lf 123710025195679) (lf 792711603165724686) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106302) (lf 7231862345302922264590) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894308389) (lf 125354526933016) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 8265096200508301541416) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449976939) (lf 1112496871911751728) (lf 7449976939) (lf 7449976939)) (node (lf 3195149) (lf 8781388857392947822624) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 8707655924293503942688) (lf 90117)) (node (lf 88255274414894044227608580) (lf 92369446043676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103915996946589) (lf 9371900844932887904296) (lf 103915996946589) (lf 103915996946589)) (node (lf 13355992209000642732130) (lf 16577331248) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 106507) (lf 3260747) (lf 8707863109667572662340) (lf 106507)) (node (lf 128655344107682) (lf 138550545711156) (lf 128655344107682) (lf 128655344107682)) (node (lf 1859779) (lf 9150539925943575281722) (lf 1859779) (lf 1859779)) (node (lf 70926084202605) (lf 9445372551661757775880) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7895918115861830975622) (lf 3309953) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446959) (lf 7822194189957278826520) (lf 62126769446959) (lf 62126769446959)) (node (lf 696389) (lf 135798813253640) (lf 696389) (lf 696389)) (node (lf 2023639) (lf 6051252709085342334988) (lf 2023639) (lf 2023639))) (node (node (lf 52231030431759) (lf 1008913530995081268) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825639465) (lf 1026930676673052700) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 882783596854009870) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841401) (lf 8191147080333092323342) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597587) (lf 3309861) (lf 8781713116566119088160) (lf 1597587)) (node (lf 8412526040113757855876) (lf 95668115193886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 9371756731943835041836) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930605) (lf 1071964475467087940) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593097067773902854) (lf 3318163) (lf 9445804952201567518828) (lf 9961593097067773902854)) (node (lf 15906250925) (lf 15034024032) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 9372026958916594040896) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011731837104) (lf 8707583853505326350344) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 32437673631771) (lf 16107724912) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766697) (lf 9150593950447406153752) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885333) (lf 846775145363636232) (lf 8120885333) (lf 8120885333)) (node (lf 16980599019) (lf 9445471633052583362572) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 1135014321366990912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622825) (lf 9371972895929856196636) (lf 16711622825) (lf 16711622825)) (node (lf 1056865) (lf 806232304564568090) (lf 1056865) (lf 1056865)) (node (lf 70926621089889) (lf 140747018862606) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 8781532974780047196196) (lf 13221601413)) (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738221944865) (lf 9150548925446248644652) (lf 35738221944865) (lf 35738221944865)) (node (lf 1135039063399415980) (lf 15972810803) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (node (lf 130304812884109) (lf 126458199326806) (lf 130304812884109) (lf 130304812884109)) (node (lf 647183) (lf 1144050658216755320) (lf 647183) (lf 647183)) (node (lf 1859795) (lf 8191201120230085984264) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952621714) (lf 1008913529384468508) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466531) (lf 9371702679952213475356) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 806229005090111500) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 122055186694156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357631641) (lf 1117010368419266646) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026805) (lf 8855401012569777553438) (lf 35738222026805) (lf 35738222026805)) (node (lf 8634112179769926238370) (lf 1112485875721568288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751809) (lf 8191147086930162090010) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 747680011046158471) (lf 3522881) (lf 8707746005082144538672) (lf 747680011046158471)) (node (lf 792726454291169416) (lf 123156845821996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115557171361) (lf 963880283097710638) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203907735787) (lf 6936606350433440595976) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087519273106) (lf 3449251) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 131404458762415) (lf 138555109113976) (lf 131404458762415) (lf 131404458762415)) (node (lf 16107815112) (lf 9371954913417183887446) (lf 16107815112) (lf 16107815112)) (node (lf 16712114357) (lf 9445795890026731372552) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861595) (lf 1135014319756378152) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 9150368772665060474908) (lf 1564857) (lf 1564857)) (node (lf 1567320846488993820) (lf 9396215820) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 115457138711704186634747966) (lf 8781343811501069385742) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2617548835) (lf 1135039060579942512) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 7896044225443127574568) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003074083391570215076) (lf 1153057305031344160) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3252619) (lf 129752707727386) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 8781496943784004911136) (lf 155655)) (node (lf 99517413499043) (lf 105563585773596) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 9298122875837170237480) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941739) (lf 882808893070671932) (lf 1941739) (lf 1941739))) (node (node (lf 1206980094170578948) (lf 3211609) (lf 130855037943876) (lf 1206980094170578948)) (node (lf 26941055082509) (lf 138550948364346) (lf 26941055082509) (lf 26941055082509)) (node (lf 178127595151364) (lf 9298239979323086733370) (lf 178127595151364) (lf 178127595151364)) (node (lf 1657395039200723052) (lf 6936669400828223897608) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2214797321) (lf 13087604776) (lf 2214797321) (lf 2214797321)) (node (lf 62126769446953) (lf 8265006119719660945432) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416773) (lf 1112466082901360648) (lf 16443416773) (lf 16443416773)) (node (lf 140754200477940) (lf 8191075021639542636556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 122606352326811) (lf 1135014320561684532) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120705081) (lf 9150539909450900865052) (lf 8120705081) (lf 8120705081)) (node (lf 8265145767599913156766) (lf 999897533097164814) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808625) (lf 103363622961166) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 872488965) (lf 3359023) (lf 7231916400593078714404) (lf 872488965)) (node (lf 6912598055) (lf 13423067166) (lf 6912598055) (lf 6912598055)) (node (lf 12953575611) (lf 8265006130714777223212) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314407980) (lf 14899634270) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96217938911367) (lf 3539301) (lf 96217938911367) (lf 96217938911367)) (node (lf 12684992653) (lf 16644636792) (lf 12684992653) (lf 12684992653)) (node (lf 876635) (lf 1080980472224153684) (lf 876635) (lf 876635)) (node (lf 2023669) (lf 7231862342004387381256) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 878287699444989976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446912544936) (lf 8412426952121298173980) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885273) (lf 1112511162878771208) (lf 8120885273) (lf 8120885273)) (node (lf 17114816731) (lf 96766418878476) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 125357748936804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11585104751533025091634) (lf 9150666010240467468316) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248821471) (lf 1112496870435356698) (lf 17248821471) (lf 17248821471)) (node (lf 116061638510497148122693696) (lf 6936696432321592819738) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1105927) (lf 3522871) (lf 8781650068370359042084) (lf 1105927)) (node (lf 10920724719606218145828) (lf 123156577386536) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 70922862534705) (lf 9298167914032467279916) (lf 70922862534705) (lf 70922862534705)) (node (lf 69826572574827) (lf 17181335680) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147990675) (lf 3441009) (lf 12147990675) (lf 12147990675)) (node (lf 34637904994319) (lf 139652339056726) (lf 34637904994319) (lf 34637904994319)) (node (lf 1827023) (lf 9150593983432754987092) (lf 1827023) (lf 1827023)) (node (lf 2007157) (lf 107761266884616) (lf 2007157) (lf 2007157))) (node (node (lf 2214830107) (lf 1116999920441557020) (lf 2214830107) (lf 2214830107)) (node (lf 11363716799950966136882) (lf 900814493943431196) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846119067) (lf 806234502648332300) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719085) (lf 129751768203276) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863954585) (lf 1135030264486920288) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860085) (lf 9372080983420424912926) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604257418382426148) (lf 1112496870838009888) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141303956250849) (lf 7231970438291049119770) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972292462395396) (lf 3227973) (lf 8781650074967428808752) (lf 1188972292462395396)) (node (lf 11745468579) (lf 136350985551916) (lf 11745468579) (lf 11745468579)) (node (lf 106115288670369) (lf 7084387492795500675124) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735759) (lf 8707493781512778776584) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 12819226767) (lf 6420169582758764707864) (lf 12819226767) (lf 12819226767)) (node (lf 12470404365078758055954) (lf 9298185957018279116896) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16443547861) (lf 78074720927756) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638221) (lf 1026927928967725100) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564851) (lf 7822257242551085383708) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 1071955127001006092) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985951) (lf 7231844330904412749838) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 103916399665325) (lf 8265006128515753967656) (lf 103916399665325) (lf 103916399665325)) (node (lf 13208400242012121219110) (lf 11006271524) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178761) (lf 9445804907121590779930) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 8781532972581023940640) (lf 1106053)) (node (lf 125906229469349) (lf 123155772080156) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 9298239969427482083368) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925347) (lf 12617441340) (lf 1925347) (lf 1925347))) (node (node (lf 95118293049477) (lf 3244381) (lf 129757271130206) (lf 95118293049477)) (node (lf 59926672416781) (lf 123158187999296) (lf 59926672416781) (lf 59926672416781)) (node (lf 954873085387358340) (lf 1135017070146060352) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132507192107185) (lf 8707556831907562078216) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333678124) (lf 1117002668952191000) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 778327) (lf 1112477078017802248) (lf 778327) (lf 778327)) (node (lf 140754200477880) (lf 9445453618654073847820) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 122608365609119) (lf 109964250579008) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 16577052686) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023743041) (lf 8707745986390446866446) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 8781442902787499622436) (lf 4630618117)) (node (lf 15503532199) (lf 131951999451166) (lf 15503532199) (lf 15503532199)) (node (lf 12819325103) (lf 9371810775139363586092) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091627) (lf 1112518865231642718) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113261375897743) (lf 3457383) (lf 113261375897743) (lf 113261375897743)) (node (lf 97318390243469) (lf 123159530176596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 1080981571735781462) (lf 1925327) (lf 1925327)) (node (lf 2007219) (lf 8781388844198808289288) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 1008913529116033048) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080969475564880040) (lf 6420223628153316507676) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967193) (lf 1071931485487259656) (lf 8120967193) (lf 8120967193)) (node (lf 9372081034554964132026) (lf 103363488743436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793625) (lf 138551888470140) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 9372062967922403770396) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668512) (lf 16577151002) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358969585) (lf 6493992588950267789338) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 122887) (lf 3522875) (lf 8781713118765142343716) (lf 122887)) (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241696) (lf 9150666019036560490540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826438324327) (lf 1071986461673111660) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12147990681) (lf 3391859) (lf 12147990681) (lf 12147990681)) (node (lf 11142328850567662002214) (lf 138553498501216) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 9150666041026793046100) (lf 14966972559) (lf 14966972559)) (node (lf 8121131061) (lf 122054918258696) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 878300894658461736) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685058213) (lf 8486276978811053899804) (lf 12685058213) (lf 12685058213)) (node (lf 8389402709) (lf 846775145632071692) (lf 8389402709) (lf 8389402709)) (node (lf 1153060609606975724) (lf 9445795892225754628108) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454621) (lf 1117018065000661092) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 9150359772062875484200) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079493) (lf 12013797408) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482770506747171700960) (lf 8191237158922709663770) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 110511187370117) (lf 3162439) (lf 8781713125362212110384) (lf 110511187370117)) (node (lf 15772115117) (lf 102266258800686) (lf 15772115117) (lf 15772115117)) (node (lf 7121298999747529801888) (lf 8265105214304626065460) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203773255855) (lf 6051171642093026263048) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671562903) (lf 3473789) (lf 10671562903) (lf 10671562903)) (node (lf 131404458745999) (lf 6641584554839210524696) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 9298276029010826690656) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 6493947545257412608012) (lf 2023543) (lf 2023543))) (node (node (lf 18144022454287) (lf 1144021519279570988) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 1152998479011700748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 9445453619753585475598) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528088969251) (lf 116558433779736) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021037) (lf 1135017068535447592) (lf 139100906021037) (lf 139100906021037)) (node (lf 135255904018598) (lf 1062947929356861476) (lf 135255904018598) (lf 135255904018598)) (node (lf 3293449) (lf 8191093047033168429088) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 8781650066171335786528) (lf 1204359)) (node (lf 8412526040113757855906) (lf 138548935098396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 59930565189677) (lf 13154803780) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 11544002701) (lf 3162463) (lf 9445804944504986124382) (lf 11544002701)) (node (lf 59927477723149) (lf 138551351017536) (lf 59927477723149) (lf 59927477723149)) (node (lf 179227241136206) (lf 9371954901322555981888) (lf 179227241136206) (lf 179227241136206)) (node (lf 17248952557) (lf 6493974564656153624584) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715631349897) (lf 14362894422) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849709) (lf 9150539907251877609496) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 1112479277041090568) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 8191093036038052151308) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592731) (lf 1026927930309902400) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953526441) (lf 9298167905236374257692) (lf 12953526441) (lf 12953526441)) (node (lf 6510338081) (lf 1112518859862933518) (lf 6510338081) (lf 6510338081)) (node (lf 70926889590849) (lf 8707863079980758712334) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 8781496945983028166692) (lf 11074084997)) (node (lf 15503581351) (lf 94569274638376) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 8486457131592242069548) (lf 17114325167) (lf 17114325167)) (node (lf 132507057823917) (lf 15838576691) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269907) (lf 3244397) (lf 1269907) (lf 1269907)) (node (lf 130304007577741) (lf 136353669906516) (lf 130304007577741) (lf 130304007577741)) (node (lf 128657491869890) (lf 1135030264822464608) (lf 128657491869890) (lf 128657491869890)) (node (lf 2023603) (lf 96766150443016) (lf 2023603) (lf 2023603))) (node (node (lf 837756402579759250) (lf 878296495806578716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417827) (lf 7895963154052764991516) (lf 417827) (lf 417827)) (node (lf 778331) (lf 1153019920025387016) (lf 778331) (lf 778331)) (node (lf 70926889492541) (lf 107761535320076) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625756950164884652056) (lf 1080980471888609364) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325083) (lf 8412670147600688250910) (lf 12819325083) (lf 12819325083)) (node (lf 15504023779) (lf 1112519960179884058) (lf 15504023779) (lf 15504023779)) (node (lf 141304358904001) (lf 90170288537626) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 103365904662576) (lf 10134560903)) (node (lf 101716168319113) (lf 105564659515436) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691323553) (lf 7084387489496965791790) (lf 106115691323553) (lf 106115691323553)) (node (lf 110621361578709332567834702) (lf 5682227753418909384712) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295670937) (lf 3252619) (lf 14295670937) (lf 14295670937)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (node (lf 16175079631) (lf 9372062998708729348180) (lf 16175079631) (lf 16175079631)) (node (lf 7852564565) (lf 129751499767816) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805813403) (lf 1026927928699289640) (lf 10805813403) (lf 10805813403)) (node (lf 9002857885867424759972) (lf 9371720694350722990108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1567320846489043028) (lf 999897532962947084) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1139548161054703804) (lf 6936669404126758780942) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1008911880453079196) (lf 1117019164512288870) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723570810909) (lf 9297942731852075089960) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260036) (lf 1112518861070893088) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770504547611443392) (lf 9445615755937240875034) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 900812293645844612) (lf 3342663) (lf 129754989428796) (lf 900812293645844612)) (node (lf 15772115107) (lf 131953073193006) (lf 15772115107) (lf 15772115107)) (node (lf 9445602264933327044768) (lf 954873084648259642) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9372026984762365821102) (lf 8190993954647226564616) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622125) (lf 8264898033328603856920) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 84671790792716) (lf 974935) (lf 974935))) (node (node (lf 17044242358287) (lf 1135014320159031342) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023575) (lf 8265006121918684200988) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 792711607729127438) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099733975230) (lf 90169483231246) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 131951596797976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 8486457129393218813992) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315742819) (lf 1112511165563125808) (lf 7315742819) (lf 7315742819)) (node (lf 3244301) (lf 9445471644047699640352) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 7231970441589584003104) (lf 155653)) (node (lf 95119098552483) (lf 94568469331996) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 8265105207707556298792) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040960235) (lf 1062947930162167856) (lf 16040960235) (lf 16040960235))) (node (node (lf 122891) (lf 3293515) (lf 8781650085962545086532) (lf 122891)) (node (lf 128655344124066) (lf 105565599039546) (lf 128655344124066) (lf 128655344124066)) (node (lf 1613893) (lf 9298113878533520130106) (lf 1613893) (lf 1613893)) (node (lf 62129856946225) (lf 5903651732698609958920) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 7895981166252251250712) (lf 35737416605737) (lf 35737416605737)) (node (lf 958549) (lf 135800021213210) (lf 958549) (lf 958549)) (node (lf 2039929) (lf 6493974566855176880140) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615255) (lf 1026927929504596020) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639449) (lf 1080973872201596956) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 882803942785318926) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841393) (lf 96766553096206) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1597603) (lf 3375401) (lf 9445795903220870905888) (lf 1597603)) (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 7084387488397454164012) (lf 4228243487) (lf 4228243487)) (node (lf 68726792429613) (lf 1112519962998456388) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593105863866925062) (lf 3342687) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12684992677) (lf 15302459492) (lf 12684992677) (lf 12684992677)) (node (lf 13490487432) (lf 9298276011418640646208) (lf 13490487432) (lf 13490487432)) (node (lf 1007733) (lf 9445453616455050592264) (lf 1007733) (lf 1007733))) (node (node (lf 50029859676187) (lf 16644595832) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030833321) (lf 9298239960631389061144) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167513) (lf 1112492471180820488) (lf 5839167513) (lf 5839167513)) (node (lf 16980599003) (lf 6936768482219049484300) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 1144021520621748288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 9150620974244193681436) (lf 16711622809) (lf 16711622809)) (node (lf 794657) (lf 1112485875318915098) (lf 794657) (lf 794657)) (node (lf 70926621089857) (lf 8781713106670514438158) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1351813) (lf 3408183) (lf 9445615761434799013924) (lf 1351813)) (node (lf 26940786663433) (lf 13423149096) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862567473) (lf 9298122878036193493036) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135037413930598572) (lf 15973376110) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10537345171) (lf 3211631) (lf 10537345171) (lf 10537345171)) (node (lf 8707709976289488437388) (lf 131955757547606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 103363220307976) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 1026927927893983260) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 6420241642551826022428) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 1112473779751305228) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 8707863078881247084556) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677910173) (lf 1026943873429831776) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026797) (lf 9371909846634584522782) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 846775146974248992) (lf 1876069) (lf 1876069)) (node (lf 141304224686305) (lf 96767358402586) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8781532981377116962864) (lf 1122313)) (node (lf 828755251310133384) (lf 125355869110316) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115557105825) (lf 9150539919346505515054) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192090799) (lf 7231754255613330292744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087250788484) (lf 3473785) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 131403519221903) (lf 139654620758136) (lf 131403519221903) (lf 131403519221903)) (node (lf 16107962574) (lf 8855473100950141190230) (lf 16107962574) (lf 16107962574)) (node (lf 16980549861) (lf 9445804897225986129928) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186381) (lf 1144021519011135528) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515687) (lf 9297942725255005323292) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 16577036300) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 6051252710184853962766) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11208532131) (lf 1144046259834699888) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 9297996775047603634216) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820014244) (lf 806241101328810020) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326211) (lf 130852219371546) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 8191237162221244547104) (lf 286727)) (node (lf 125906229436579) (lf 13423050780) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 9150593959243499175976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040943843) (lf 1112496872717058108) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988890263601156) (lf 3277145) (lf 140750642741316) (lf 1206988890263601156)) (node (lf 59926672416805) (lf 13423345728) (lf 59926672416805) (lf 59926672416805)) (node (lf 1459221260487139332) (lf 9298276008120105762874) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13577380161132323242032) (lf 7231817306008113594376) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 3825410057) (lf 13087637548) (lf 3825410057) (lf 3825410057)) (node (lf 11215908654132681343016) (lf 963880281621315608) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134154714497220) (lf 806222407751811080) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153058410315284664) (lf 87970325725196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 1144021519816441908) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825541145) (lf 9298113862040845713436) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194654) (lf 9529876494) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 8781496933888400261134) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483101701) (lf 3440943) (lf 8191147092427720228900) (lf 2483101701)) (node (lf 11342766243) (lf 116558836432926) (lf 11342766243) (lf 11342766243)) (node (lf 12953575599) (lf 8412580083304722071596) (lf 12953575599) (lf 12953575599)) (node (lf 13429788191944845590572) (lf 16577708126) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95668115988614) (lf 3359079) (lf 95668115988614) (lf 95668115988614)) (node (lf 15906349229) (lf 16913072252) (lf 15906349229) (lf 15906349229)) (node (lf 1486246157188972554) (lf 1144030867007455316) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2056437) (lf 8191093033839028895752) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957988797898440714) (lf 109964250251288) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855301943827497320616) (lf 9297870667660967264284) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967253) (lf 12013600776) (lf 8120967253) (lf 8120967253)) (node (lf 17114816699) (lf 8707655913298387664908) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 126457260564582) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321377) (lf 999897533902471194) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002361) (lf 7231844337501482516506) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 129753378816036) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 125355600674856) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 70922862469153) (lf 8486529189186280128556) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826572574823) (lf 17180917879) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295474323) (lf 3457393) (lf 14295474323) (lf 14295474323)) (node (lf 61026184060943) (lf 125359358771296) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958095) (lf 9298185950421209350228) (lf 1958095) (lf 1958095)) (node (lf 8389599349) (lf 8707745983091911983112) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916265447589) (lf 7822194192156302082076) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331868826) (lf 1112479277309526028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719037) (lf 130851279847436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454623) (lf 1144037463741677664) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860077) (lf 7822194198753371848744) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681093) (lf 999897534305124384) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303956250817) (lf 103364428267546) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1188972293469052934) (lf 3260741) (lf 129754184122416) (lf 1188972293469052934)) (node (lf 12550791341) (lf 138550008840236) (lf 12550791341) (lf 12550791341)) (node (lf 141300197695665) (lf 9297996781644673400884) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203907735727) (lf 8781280757807751200776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (node (lf 16040583343) (lf 8264843990133075312664) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 9150666047623862812768) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 9445372553860781031436) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861581) (lf 1035935128222482476) (lf 12684861581) (lf 12684861581)) (node (lf 1466535) (lf 8264979100320919928860) (lf 1466535) (lf 1466535)) (node (lf 69825364418639) (lf 1112519959240359948) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887647) (lf 8191075022739054264334) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1859747) (lf 92369177608216) (lf 1859747) (lf 1859747)) (node (lf 103916399665309) (lf 9298023796645367906344) (lf 103916399665309) (lf 103916399665309)) (node (lf 135255904018658) (lf 12013830180) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 9445615759235775758368) (lf 1204357)) (node (lf 125906229502117) (lf 125354795368476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 9372080988917983051816) (lf 1564735) (lf 1564735)) (node (lf 2056427) (lf 16577429564) (lf 2056427) (lf 2056427))) (node (node (lf 94568470126724) (lf 3277149) (lf 130856782774366) (lf 94568470126724)) (node (lf 33538124849165) (lf 125357211287616) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026930679425286276) (lf 8855446067257749012544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248952559) (lf 8781343808202534502408) (lf 17248952559) (lf 17248952559))) (node (node (lf 10805780617) (lf 13087801408) (lf 10805780617) (lf 10805780617)) (node (lf 11216124835161333661736) (lf 1144024266716463128) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 712727) (lf 738665109102297096) (lf 712727) (lf 712727)) (node (lf 2056315) (lf 6493992581253686394892) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 954870336271843392) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622761) (lf 8412724189696705167388) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 1062927584633184270) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 8781532962685419290638) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 7231970443788607258660) (lf 4630814725)) (node (lf 11745419427) (lf 136350046027806) (lf 11745419427) (lf 11745419427)) (node (lf 12819325087) (lf 1144024268058640428) (lf 12819325087) (lf 12819325087)) (node (lf 132507057873069) (lf 1071978769118249054) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927837191354310790) (lf 3457387) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130304007577765) (lf 125358553464916) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 1117010368754810966) (lf 1794243) (lf 1794243)) (node (lf 2056439) (lf 9445471630853560107016) (lf 2056439) (lf 2056439))) (node (node (lf 120409073885339) (lf 1080971123154092056) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564863656) (lf 6862945485923151052828) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1549304248956272724) (lf 1071955126732570632) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2072701) (lf 8707709956493916209164) (lf 2072701) (lf 2072701))) (node (node (lf 35736342732825) (lf 139651400097918) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107355) (lf 9372080982320913285148) (lf 12685107355) (lf 12685107355)) (node (lf 1859683) (lf 1062947928685772826) (lf 1859683) (lf 1859683)) (node (lf 141304358969569) (lf 6936714446720102334490) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 188423) (lf 3178813) (lf 9445795905419894161444) (lf 188423)) (node (lf 97318121824393) (lf 139649252048936) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421873) (lf 9298239971626505338924) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030076833839) (lf 1112519965682810988) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295474329) (lf 3424627) (lf 14295474329) (lf 14295474329)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 9298239993616737894484) (lf 16040714383) (lf 16040714383)) (node (lf 8389566565) (lf 8707863076682223829000) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830093) (lf 878307491728326696) (lf 2214830093) (lf 2214830093)) (node (lf 134702859460773) (lf 8855211860285916020764) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256157) (lf 1112492471449255948) (lf 6510256157) (lf 6510256157)) (node (lf 9445872513900345131196) (lf 9445804899425009385484) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123708011454617) (lf 1135032463510175844) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311917) (lf 9371720700947792756776) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081079461) (lf 10738393120) (lf 134706081079461) (lf 134706081079461)) (node (lf 9482770506747171700928) (lf 107762474844186) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 107764756545596) (lf 110512261243017)) (node (lf 12550791331) (lf 105564793733166) (lf 12550791331) (lf 12550791331)) (node (lf 9445602264933595545776) (lf 9298167918430513791028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9372026984762366017742) (lf 6493893499862860808200) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893319) (lf 3539325) (lf 10268893319) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 6862945483724127797272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 9372063005305799114848) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 6936669403027247153164) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 878307492130979886) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023615) (lf 9297996768450533867548) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 1153057303689166860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 6493992582353198022670) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528357404707) (lf 117657945423896) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100906021021) (lf 1144024267790204968) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108016365720846502) (lf 1112518861339328548) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326217) (lf 90170691190816) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 129753110380576) (lf 1335431)) (node (lf 8412490009117514285188) (lf 139648446742556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 8264952087519248678956) (lf 8523358271) (lf 8523358271)) (node (lf 68726792478765) (lf 16577495108) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 94568470126724) (lf 3211615) (lf 130857722298476) (lf 94568470126724)) (node (lf 11879686309) (lf 139650862661696) (lf 11879686309) (lf 11879686309)) (node (lf 179226167328774) (lf 9298185939426093072448) (lf 179226167328774) (lf 179226167328774)) (node (lf 141303419347121) (lf 6936696422425988169736) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828750302635278472) (lf 15033983072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783081) (lf 8265105198911463276568) (lf 106114751783081) (lf 106114751783081)) (node (lf 135254360342678) (lf 792708304630841352) (lf 135254360342678) (lf 135254360342678)) (node (lf 8523833435) (lf 90169349013516) (lf 8523833435) (lf 8523833435))) (node (node (lf 122606218043535) (lf 1035935129564659776) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526425) (lf 9371954881531346681884) (lf 12953526425) (lf 12953526425)) (node (lf 8657838175) (lf 1071955127135223822) (lf 8657838175) (lf 8657838175)) (node (lf 70926889525345) (lf 8781650056275731136526) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 8191237164420267802660) (lf 13221568645)) (node (lf 15503515783) (lf 95668786282536) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 9150539918246993887276) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091565) (lf 15839158380) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1728659) (lf 3260781) (lf 1728659) (lf 1728659)) (node (lf 103915460010125) (lf 138552693194836) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1144037464077221984) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 8707655911099364409352) (lf 2056419) (lf 2056419))) (node (node (lf 981871590655615122) (lf 878300893853155356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 8412471988117571960860) (lf 417811) (lf 417811)) (node (lf 1007707) (lf 1153057303420731400) (lf 1007707) (lf 1007707)) (node (lf 8658067517) (lf 8707745985290935238668) (lf 8658067517) (lf 8658067517))) (node (node (lf 10625756967207516225564) (lf 1008923970718318603) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845856923) (lf 8855392005370522796062) (lf 16845856923) (lf 16845856923)) (node (lf 15772459235) (lf 1112479278651703328) (lf 15772459235) (lf 15772459235)) (node (lf 141304358772929) (lf 8707601877799440515098) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8707709976285125509168) (lf 11208302727)) (node (lf 101716705222793) (lf 13423181868) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197744817) (lf 9297996778346138517550) (lf 141300197744817) (lf 141300197744817)) (node (lf 110620845065368920025317422) (lf 5903588682303826657288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295670941) (lf 3375481) (lf 14295670941) (lf 14295670941)) (node (lf 97318524477583) (lf 136355548954736) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079625) (lf 9372081013107238862932) (lf 16175079625) (lf 16175079625)) (node (lf 16980582645) (lf 130851011411976) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521223397517) (lf 1035935127954047016) (lf 88521223397517) (lf 88521223397517)) (node (lf 516135) (lf 6862972507520915324956) (lf 516135) (lf 516135)) (node (lf 1567305452923551772) (lf 1112511163147206668) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1153060609204256956) (lf 7231817309306648477710) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1008911880453079192) (lf 1135033563021803622) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 95507501207548606221221916) (lf 6862999535715749363752) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1099008066820260004) (lf 1071955128343183392) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482761497348356702400) (lf 122056126218266) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7379454317793297612932) (lf 3162443) (lf 130854501072956) (lf 7379454317793297612932)) (node (lf 102266259734690) (lf 102266661453876) (lf 102266259734690) (lf 102266259734690)) (node (lf 9445602263833815416992) (lf 1135017069743407162) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9372026984762097385646) (lf 78074452492296) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688749) (lf 8855193843688383250456) (lf 62125695688749) (lf 62125695688749)) (node (lf 696403) (lf 9372063014101892137072) (lf 696403) (lf 696403)) (node (lf 2040055) (lf 8707556834106585333772) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915351) (lf 1144021519413788718) (lf 52228882915351) (lf 52228882915351)) (node (lf 9076653869361316282518) (lf 8855301932278463594524) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 1112485874513608718) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881518900173848766) (lf 8707601871202370748430) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274414894044227608610) (lf 136349643374616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557073053) (lf 8855392010868080934952) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255283307) (lf 11811577904) (lf 8255283307) (lf 8255283307)) (node (lf 3260685) (lf 7231916398394055458848) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 103364830920736) (lf 286725)) (node (lf 99517145063587) (lf 95667980976156) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905906333) (lf 8855401018067335692328) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906726115) (lf 1112518862144634928) (lf 15906726115) (lf 15906726115))) (node (node (lf 221195) (lf 3342667) (lf 9445732872617296904260) (lf 221195)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (node (lf 178127595274309) (lf 9298185936127558189114) (lf 178127595274309) (lf 178127595274309)) (node (lf 70926084202545) (lf 6051225685288554807304) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18143619768329) (lf 13087506460) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695672361) (lf 9150359763266782461976) (lf 62125695672361) (lf 62125695672361)) (node (lf 7852433477) (lf 135805524607027) (lf 7852433477) (lf 7852433477)) (node (lf 13872528070710259515448) (lf 6936696424625011425292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357615247) (lf 1080971125033140276) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639541) (lf 1135017067730141212) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 882783600276701198) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841377) (lf 8707655914397899292686) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 873787397950718084) (lf 3424553) (lf 9445804910420125663264) (lf 873787397950718084)) (node (lf 3154452519) (lf 102265185058846) (lf 3154452519) (lf 3154452519)) (node (lf 8523341871) (lf 7822257251347178405932) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314408036) (lf 1153029268759904324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105864873598986) (lf 3391845) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11611185293) (lf 15436677222) (lf 11611185293) (lf 11611185293)) (node (lf 745551) (lf 9372062987713613070400) (lf 745551) (lf 745551)) (node (lf 1007715) (lf 6493992579054663139336) (lf 1007715) (lf 1007715))) (node (node (lf 50029859659795) (lf 16913031292) (lf 50029859659795) (lf 50029859659795)) (node (lf 132504104607917) (lf 7895918118056491204636) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967255) (lf 882803942382665736) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 7231916387398939181068) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104910) (lf 116561655914580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9150449853405299277976) (lf 9298194926834138529820) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838113) (lf 1112492472388780058) (lf 8657838113) (lf 8657838113)) (node (lf 70926620958785) (lf 9445804900524521013262) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1613957) (lf 3424567) (lf 122056797306916) (lf 1613957)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862567457) (lf 8412724198492798189612) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135039063399366828) (lf 16577839214) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12147957907) (lf 3285391) (lf 12147957907) (lf 12147957907)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 9150548947436481200212) (lf 6375989263) (lf 6375989263)) (node (lf 1728691) (lf 8781496930589865377800) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 1035935127148740636) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482805) (lf 6862963500321660567580) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 806232303625043980) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768189) (lf 8781650055176219508748) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123705863954589) (lf 1080987068958376032) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311931) (lf 9298194927933650157598) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162274341) (lf 1112492472791433248) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224686273) (lf 8707655920994969059354) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 122057602613296) (lf 9740061028098481635332)) (node (lf 828759099802173576) (lf 126455380754476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197728433) (lf 8855401021365870575662) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203907735783) (lf 8190984947447971807240) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519223940) (lf 3187075) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11745419407) (lf 139654889193596) (lf 11745419407) (lf 11745419407)) (node (lf 16107962568) (lf 9372026971011221946454) (lf 16107962568) (lf 16107962568)) (node (lf 16980549845) (lf 6936615359831718608908) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805813389) (lf 878297596391964716) (lf 10805813389) (lf 10805813389)) (node (lf 1515671) (lf 7084387479601361141788) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 1062947927746248716) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457101795695841518534718) (lf 6493974567954688507918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 106115557187741) (lf 900825489865179176) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 846775147242684452) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 140747824168986) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 107762877497376) (lf 155659)) (node (lf 99517413531813) (lf 116558702215196) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 9298167911833444024360) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846282987) (lf 12616958003) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988891270258698) (lf 3178845) (lf 9445795923012080205892) (lf 1206988891270258698)) (node (lf 33538393350157) (lf 116561118134336) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377215173) (lf 9372080998813587701818) (lf 125908377215173) (lf 125908377215173)) (node (lf 141303419363565) (lf 8191047997842755108872) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10805780631) (lf 13087653934) (lf 10805780631) (lf 10805780631)) (node (lf 91882494649641645491191848) (lf 1008916277895102488) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1761367) (lf 1112467182413004808) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 8707583855704349605900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282383) (lf 109964250529850) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639529) (lf 8265105201110486532124) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161129118) (lf 12013649934) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 8191237152325639897102) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 96768029491236) (lf 4630585349)) (node (lf 11745435815) (lf 117658348077086) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 8855301941074556616748) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314358828) (lf 1062971565098647603) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 113260302033030) (lf 3408231) (lf 113260302033030) (lf 113260302033030)) (node (lf 15906218125) (lf 17047289982) (lf 15906218125) (lf 15906218125)) (node (lf 1695939) (lf 1008923977697722454) (lf 1695939) (lf 1695939)) (node (lf 2007267) (lf 90169080578056) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 954870333587488792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1080961229026328744) (lf 9371657643955939688476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510256153) (lf 16577003528) (lf 6510256153) (lf 6510256153)) (node (lf 16846250171) (lf 8781442889593360089100) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749213) (lf 131954818703472) (lf 35736342749213) (lf 35736342749213)) (node (lf 11585104751532957909018) (lf 9372026939125384740892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490593) (lf 1112511164086730778) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002337) (lf 87971265249306) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 73735) (lf 3391803) (lf 130852890460196) (lf 73735)) (node (lf 10920724719606218145800) (lf 131952670539816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96716463925156082222497824) (lf 9150611975841031946284) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 62129856897071) (lf 17181892736) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295670931) (lf 3482023) (lf 14295670931) (lf 14295670931)) (node (lf 61026049777679) (lf 131956428636256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695887) (lf 9150621005030519259220) (lf 1695887) (lf 1695887)) (node (lf 8121131109) (lf 8781532959386884407304) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378253) (lf 1080971123556745246) (lf 1946378253) (lf 1946378253)) (node (lf 12685090997) (lf 7895981168451274506268) (lf 12685090997) (lf 12685090997)) (node (lf 6107602973) (lf 806241099718197260) (lf 6107602973) (lf 6107602973)) (node (lf 141304224653501) (lf 140746884644876) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677893785) (lf 1035953271707844708) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860061) (lf 7895981175048344272936) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681061) (lf 1112511164489383968) (lf 130307497681061) (lf 130307497681061)) (node (lf 141303956119745) (lf 8707709964190497603610) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052932) (lf 3293509) (lf 130853695766576) (lf 1188972293469052932)) (node (lf 15772016813) (lf 139649520484396) (lf 15772016813) (lf 15772016813)) (node (lf 141300197695649) (lf 8265006135112823734324) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203773485231) (lf 9445363544462503018504) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 16040452239) (lf 8855139800492854706200) (lf 16040452239) (lf 16040452239)) (node (lf 14698586323) (lf 9298240000213807661152) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 5903651734897633214476) (lf 16443416757) (lf 16443416757))) (node (node (lf 846764701413228684) (lf 1080971124496269356) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1466519) (lf 8412553052910864777244) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1152998479011143692) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 87970459942926) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 9371810772940340330536) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108016365720846502) (lf 11006828580) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227913) (lf 6936714450018637217824) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 122056528871456) (lf 1335429)) (node (lf 125906229436549) (lf 131951865233436) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592315) (lf 8412499018511429255212) (lf 4362592315) (lf 4362592315)) (node (lf 1941613) (lf 999906881429028932) (lf 1941613) (lf 1941613))) (node (node (lf 10470137988) (lf 3293533) (lf 140752387571806) (lf 10470137988)) (node (lf 59927477723173) (lf 131954281152576) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670170696942895236) (lf 9150593972437638709312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141303419363505) (lf 9445426594857286320136) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416458905) (lf 1638595) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526761) (lf 7896161310237346398232) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976631447) (lf 806234502379896840) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523849851) (lf 6936714439023520940044) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 963877535526600768) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622745) (lf 8855446047466539712540) (lf 12416622745) (lf 12416622745)) (node (lf 794719) (lf 1062947927880466446) (lf 794719) (lf 794719)) (node (lf 70926889590897) (lf 9445615749340171108366) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 103365099356196) (lf 9463472261)) (node (lf 15503515811) (lf 138549069316126) (lf 15503515811) (lf 15503515811)) (node (lf 17114325179) (lf 7896161321232462676012) (lf 17114325179) (lf 17114325179)) (node (lf 139104127639781) (lf 1112519964743286878) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 126458065109076) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925315) (lf 1144031966519083094) (lf 1925315) (lf 1925315)) (node (lf 2023651) (lf 7231916385199915925512) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 1116999920173121560) (lf 120407194820755) (lf 120407194820755)) (node (lf 434227) (lf 7084306414808068325404) (lf 434227) (lf 434227)) (node (lf 1549291054145634328) (lf 1071931486091722760) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70926889607277) (lf 8781496932788888633356) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 53330676293657) (lf 963886881576763476) (lf 53330676293657) (lf 53330676293657)) (node (lf 16845873339) (lf 7822194193255813709854) (lf 16845873339) (lf 16845873339)) (node (lf 6913040483) (lf 1112518860668239898) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 7231862351899992031258) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 319495) (lf 3277117) (lf 9445804912619148918820) (lf 319495)) (node (lf 101716705222821) (lf 95669054717996) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421857) (lf 9372026947921477763116) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438324271) (lf 1153051258992459884) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147957893) (lf 3473779) (lf 12147957893) (lf 12147957893)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (node (lf 15101190345) (lf 9372026969911710318676) (lf 15101190345) (lf 15101190345)) (node (lf 8389566549) (lf 8781650052977196253192) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093911069) (lf 109964250382376) (lf 4093911069) (lf 4093911069)) (node (lf 16443220149) (lf 9150359765465805717532) (lf 16443220149) (lf 16443220149)) (node (lf 8389402653) (lf 882803942651101196) (lf 8389402653) (lf 8389402653)) (node (lf 1153060609606975676) (lf 6051225688587089690638) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 864779649745649816) (lf 1144039662764933220) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723839311901) (lf 7822203205952626606120) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307497435301) (lf 16577200160) (lf 130307497435301) (lf 130307497435301)) (node (lf 9482770506747171569856) (lf 8707745992987516633114) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 756688309476966532) (lf 3227975) (lf 8781532987974186729532) (lf 756688309476966532)) (node (lf 15772016803) (lf 116559910174766) (lf 15772016803) (lf 15772016803)) (node (lf 9445602264933595545760) (lf 9298185932829023305780) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9372026984762366017710) (lf 6936615357632695353352) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 1450033) (lf 7822176175558769311768) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9372081019704308629600) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 7231817308207136849932) (lf 1040503) (lf 1040503))) (node (node (lf 18144022421519) (lf 1080971124630487086) (lf 18144022421519) (lf 18144022421519)) (node (lf 1368215) (lf 9371783744745506291740) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 806232303759261710) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 6936714440123032567822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 123155503644696) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 7896161319033439420456) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925227) (lf 882803945067020336) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 8707601881097975398432) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3326241) (lf 130852622024736) (lf 1597575)) (node (lf 8412526037914533249156) (lf 92369580261406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 9150395803058917769260) (lf 4228341807) (lf 4228341807)) (node (lf 68727060930661) (lf 1062957276212330564) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3244383) (lf 140753327095916) (lf 1171471)) (node (lf 12685025453) (lf 14228717652) (lf 12685025453) (lf 12685025453)) (node (lf 179227241070598) (lf 9150666030031676768320) (lf 179227241070598) (lf 179227241070598)) (node (lf 16175177905) (lf 7231844327605877866504) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 9150548914451132366872) (lf 132503030849705) (lf 132503030849705)) (node (lf 135254830145686) (lf 792708309194244104) (lf 135254830145686) (lf 135254830145686)) (node (lf 8523833403) (lf 8707601870102859120652) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 1080971125838446656) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711688377) (lf 9150611967044938924060) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 1112519959374577678) (lf 6510338081) (lf 6510338081)) (node (lf 70926889525313) (lf 129751902421006) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1155205) (lf 3473717) (lf 107763145932836) (lf 1155205)) (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 9298113870836938735660) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 15838666860) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403111059) (lf 3309933) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884133) (lf 139652204838996) (lf 130304812884133) (lf 130304812884133)) (node (lf 778319) (lf 1117024662405972080) (lf 778319) (lf 778319)) (node (lf 2056403) (lf 8781442887394336833544) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952629915) (lf 954870333855924252) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482931) (lf 8855193845887406506012) (lf 1482931) (lf 1482931)) (node (lf 745499) (lf 806222408020246540) (lf 745499) (lf 745499)) (node (lf 8389566525) (lf 8781532961585907662860) (lf 8389566525) (lf 8389566525))) (node (node (lf 10625756967207516225560) (lf 1008923977362178134) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9224227824150620029082) (lf 9298113863140357341214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 792721498770374688) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751857) (lf 8781388854094412939290) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 8191237171017337569328) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 116559775957036) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744801) (lf 8265006131814288850990) (lf 141300197744801) (lf 141300197744801)) (node (lf 110621361578709332567638062) (lf 6051162634893771505672) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 810733705035399300) (lf 3408249) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 131403519221927) (lf 138554572243056) (lf 131403519221927) (lf 131403519221927)) (node (lf 131956429406408) (lf 8486511197877514797142) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712114405) (lf 140746616209416) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914654638235) (lf 1080971124227833896) (lf 103914654638235) (lf 103914654638235)) (node (lf 93696104730989123072213014) (lf 7084333436405832597532) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489042972) (lf 9395658764) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 2089087) (lf 84671925010446) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453062808) (lf 1144040762276560998) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 95509714830349899919622172) (lf 9297969753449839362088) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1062975421309026468) (lf 1112519960582537248) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162371) (lf 8707863086577828479002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900812294652502150) (lf 3195211) (lf 140750105870396) (lf 900812294652502150)) (node (lf 128654538801314) (lf 105565196386356) (lf 128654538801314) (lf 128654538801314)) (node (lf 1614019) (lf 8412670162993851039802) (lf 1614019) (lf 1614019)) (node (lf 9372022478413690945710) (lf 8707502788712033533960) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 3473791) (lf 14429708439) (lf 14429708439)) (node (lf 35737416622121) (lf 9297915701458217795608) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933445) (lf 9372081028500401651824) (lf 5704933445) (lf 5704933445)) (node (lf 2089207) (lf 8781343810401557757964) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 878307492533633076) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 140202833862863) (lf 846775145766289422) (lf 140202833862863) (lf 140202833862863)) (node (lf 9408965512754617893054) (lf 8781388847497343172622) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 9150539916047970631720) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449960547) (lf 12013928496) (lf 7449960547) (lf 7449960547)) (node (lf 3293453) (lf 8191147090228696973344) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p39953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4792037c8db0fde01b6037800100d9490e281918aa4830dcc2394833862a1fbc46d8832a47b11fc91e512581e6449291fc7fd23fe070291ec047093148ee0f3821ea47321a440d52378906184c25d52358c2a184c3644aef95de44945be480f901e239c40c523385de47e240fc85b103d46263819188a463183c30686c8a45f110c0de522d8a8a183c25d522b8b46156a914c547027d489e0f68284a44b00ec08d825b0101488e36e875aa4030104900522189061b2290fc611054e1d7290ec1e704f9486e0f38218a433057404b4bdf97ca0f0c5ef5217873a11ca90ac5990abd484e2d891a8a423045403c520f803a479a906c0150281482e1539120a41313ec2b051f18082079c8f8520789f60392902c5ab09c9480e02c90b490af231c42b480190b62002900c2a7013947fe463881ca3fb20c418951d38c220a148e98280a3f723a444851f98c2219ea8fbc2ef016547d6881855ea3e7184425d51f1854e08628f7c2ef23db18443ae51eb82ae157a8f4c059015d477e01591dea3cf184414251e58176478e2a3813ca3c300ac04651df8952471a8eec7030dfe16228edc1e7004d47661b686c50bdd475e17280b0a3ab00ac0354813918e204a8e9c1e70589474634b867aa39f079c14251cd807a01f23a3c7470e9a1b228e5c3b70e65472602482a503ce08728e3d1bb01194716158832aa3871d0414d81590c5642dc04751c18c5646fe45f889688df117c237837ca37b0d141a18026a37742dc31551b9848e07ea8dbc2ef016120d64518834a36b06340c7837ca36708a485251b1a16e18a245fc8a3117d16461d0811c8b1b1644258858c8cd712cc25c858a8cc719ac33184baa35f03ec28d51578dfe10dc8ab477b8dfe1dea8d6c3a304cd46ae38b86f70f0a19443b151a98d2a13928d3c0691007200c47387eaa34b053c7824887910e12b28d1c43108e94686026808d0ff601ac8b7c8db0fdd446e37e911a8e271bf438948f7a2de23da8cfc8e911711c3e1d2870ea33b10c43dd847a875b0ce409183aca3370ce41d6519990ba465e47c88f68e1b1bf41d1870ca32b15040bf8128a3270dcc23d519183a611e28c7d185011921a64748868a31b42ec3fb518b8066461c045518989da14728c3c489230b200442d8870a3070ddc0d048f590ee236c403486390c6219447a483d91c620f2426c8f910993a160a78e84a30308cc2f8517f834e0d2a8bec6fd0e1945ee37e870ea2f31b9431c8752a2ef1bf41d1870ea2eb1afc3ab50c9887619e241dc6e5107521061cd8431065211d2125c24b06be432441247e78fce21021a5c337069545ce37f87210eed45c62328758a2df23e446e5165a2ca093a414c8cf105145b631e8758a2d72184470c8e311c145a68179037051e3c728b3c6e50ead459641488cf11c920ee31c8754834f20ec46f41a383460dcc0d35163837645863fc915f91d2206a8aec6e90ead22ce46788b2a2b71bf436f915906ca1c32468c6fd0dc60e6438647e98fd2234435451598b7617c241dc8ef1075455e396877a90871fa4421835e904f238c41348ad91f222b28aac23b0cd217ca466c8cf1199454e360837c889f2174227515186821bfc39686c886b70cfc1ad514f883e453638d83ab86720eaa8a5c7210ef14526305875d83ce09fa3acc75d0d5a1d628a3c6fd0dbe2c6a8a2c6e50eb6450e35e85dca2831bf48a04bff8dce1d6a2f2c6fd17fd177e38082370b8217ba23ec5df0d5e179223cc47d06c611e28a0c3a30dc21c42678cc9b19e21e9467a513f874204741bb8264a27b0d8c1b88264a277327c67d878919f944e60c59137817604f289ac043012d44ce37585daa2631ef4218877aa25f0e84133512d823a44ae0b39126a2530354893c03f012d44961ce81c902391176236845d06f9448e16091218082026288fc8bb10d7236c435511d86e211d288dc39f0e25222e43488e9111544660218494a22b1bf488a51178086026288ac3a30e25444e1cd83a103b92c8e35686bf0a192c7e159809884d308cc2f9426384c60d941344b1b87461c4258ccb1916362c7c2908b22981b0e943894bff874a1c4258ecb1d181230342908bfe963b2c74602852317f12c76293852d17ed2c6658b8b1d0a462c6258bc5270a5a2c5a888c5ad0b21443e36f870aa21b0c44885c7f911d220c2884c2db0cf1441e04687e38ff61f8c435848aa20b1ff4881c8c7112944062e38035091543fe27786c8a1fb182c25d50fb8c0a12ea87cc1ed0d9143de1578640a1eb1a7c27250f390de208e4518822a1e3150c36450ef8766062409d50ed8d22181432050eb859a0292874c4cf09c5439e2a384baa1cb1d04316408d81060232871c01721b1438601a8247009e01aa387c6dd0e1d437e00b90dd855e0262052c0850149436e26790d6a1b30a8404c50d785b202c286ac07b00f2434e1d08260a1a30e7423d50cf91de234a439c8e710e543363428628a1970d7c41c90c991f2210a863c0530149431634890c3899a138a858c43d0e4242c2860c7f7217f239c40150bd82260df285dc8e7101d42e640888e9100942de45f88a30ffd208646d8820a16b133c05850b389661382858c6ff0b021ebc3bd40d1818a034401350af8e0208cc1be50ad886e1cb41df46718dfe19c42fac23b0be942ae11985eea15316dc2e550a781ee146a852c5b70bd5) (ReplayFast.packedGroup 6 0x21d494c808aa69f1b9c3ab534d90e61faa9a5c02f269321ac98142b380820acc04a53478eda16229a2c731077d4d0e1be934181f203f4013533fa17e028a409c8131012028a99ec7390d1218ba99dc01b00f14ce615092b4a66f4bcc43350e789a2439a99ac49326671bac2ee53318b2e1572997c4fb09314cb639c86890c554cae016824700d54ca607086ed042a0e5c1ad53278a261fac439849ca64b223c2ae5323871a01da990c2a101294c7e1509116a63b00fc04a531b809a43aa98cc47103b94c5e45a88aea62b056c89b53138d7e1472988c2d706f94c3e019850309194c36229884f10bd4c2e33f858d0bce143c250530985b202ca983c53b110d4c1601993038a061222980c53f02554bfe28486c892031d9c1d5885390a6240297ec4ab0abd46ce0ad91b2a5f717442ec86c8a5f31db43ec4113822623e297bc5e709414b5e02292d6a5eb14ec43e52f38a7e211a977c03b25dd4bc6120806aa5df096403b52c188b64b02976c02b01154bae0198488a5d30b6419952e7809a028a972d2c100ed4b7614991e0a4f3043c08b837ca4ef0b9426a80b2a48701340345233809a0292909c4b304fd477e287849ca36702ec070519580a6462e289849ca2230b3486350a582fe234c58bc00b0145240e2fc82cd0cbd23e612a825d06f923be029849c91db01343fb90bf0149092e015824a91d31ad493b48e78106490a471c29323bd236e041918a91b30a7496e48d7899a484a46ac4d124f1234e0439194919f1be48d948c789964442461c533162d220e37c90a48bd71be42f543af86720eba383c6f50e0d1d9637b87648ecf1bdc3b347638dee1d8a097c087025d04b6043812c8257021c0954129810e04a2053c085014d0d2619b83488143021405040a9810a02a2051c0850145022e041808a811f020c047409181060242432c4d52465214e432885290b7238c441484591c62112008c85b0021205e42d8816901b216c406487d91d221f2301c8cf0c0522a646788a8916b23bc46948a791de23b2451c8ef114d213e477884e905723e4415489b9146240a42cc8a310b12236463888c8fc3236c3f0487791b621da275c8e709d5211e47388468fbf239c3ef488991ce230a442c8e711351aa646c86a891072354354488191ae1aa2301c8b50c0513ae44484ea895b220c256487f910212b243ec87f0959212644284ac908f21f4256435f90920d7a422c84706bd1f96422835e80231f9400847e18fc200423efc7df0021431e2618085218d4b8e01e84948e1f1bf438751d98f9a446a8d5c427235546063809180a35f13d48d7514b8dfe452a8aac70122a94566380915890831eec42051318dfe44c2606c6fd1819443e37e910e96371bf458d42698e0209a23bbc6ff0eed1dfe37f877e8ef31bfc3bc44f9890213e2388c6fd0e211c2e37e870a8efb1bfc3be45f18e0217c22fac7010be917b638085eca1571c0485545ef8e0217ba2f9c7010be5170e24185c2892f11fc24b449588fe1252853c703214d146638185188a371c0c28d451f8e06147a178c4d505e11aee35d91d8a5c3133c8f452df8f7e45da8a4c2a92291446623f9118a5bb0b640c380b309661d72450c8c711414b6e010827102814b6614e875ca5af0df408b835101bd4b5643487eca5a70a7410e5285811a1fe63fc88e925094b4616b83bb244d4b3e14e8218a59b16fc01352cb8a2612b424e887f11d221d2964c2dd06f9232645188c8a58f0a7416c81e704fa1d742598615077e02ca962c7610cbd475e26a91d6a587051408a81dea58311ac1c6510780660a642e39106a57f1c9c141438d80b60e32171c45b05c60cca1c6c05d06f9092e8ea8069071a092a95ec48b223e18a295dc037012d4ae629280688feb01a4040c85b0fe901fe03f801301014ade3728754a56b184416d827ea5671d042af52b1809e4752957c10b0b4a0702867c04f24c5088e1af86a9219e211210dc223002e086a178c06105e202c2956c39501bd4aae277854ca55306541be52a78066441a952c75915354a8e8df862ca5430e4c072524b82de2812425c35f10ca212a911c7d924461f6a408c8e910212076925881ca44f184c913529f80c20b9c05a529d894e169494e515f838222468af8890a53b157c448810b11d2206c0e0449388fe124a7d5cfab1e0e052c77a4fab82aa053c7d5529b8fda4a6647487f8a52f08441315295889a1ce454d5293a48e2a4a948c47f00921252856c3412159225644a88c710d94a3e2978560a51b05640a88ef8a5171cac3bd52898e8218aa943c2eb06f94a163f68068a5071c0c02f851ea4d710bc93581a8a50311e450543bf868210d41df527f885e11cc1b381a4a4fb055c0ac81511ddd49ee3a08a9aa4f316ac8d452778d7a183c2f8867ea4eb2a74549878d153149ce2d3855ea4e30d041df526f85de49b6308827ea4d70d9c239451d8e061472934d20b1f7d499e2218312a4cb1fe447487ed24c7042c03452618c2a1b2292fc2a724bb079c14148b191c622c241bc85b106d496e0ed81d9073a11d292cc3510431495e27686c8a4ab18448e748d391a61aa2929c03f02c202ec0735251816a006c0a1524f803a08728fec7d116a922e645c88e923f9493691b86c8a497231c3f8449988fe1262924c5a50ab9491e54b84dd15194916085806ca3cb042c0dd47ef8332)) (q (ReplayFast.packedGroup 6 0x14c24f550da9ca4782a85c4b902720a12a84c0fd01e601e2a83c0332921434e03c807b045e434aa82d1030ac5540e26784e0aa03221443354ff874209928ddd1bb012153f62328330a9f7151c0c5858aa9f3144c04193310b2e14ec4478873110a211c25086530ae153de3a08560a9eb0abca79c60b050553c644a8560a9df14fc04192f3110e1fdc40b809102560a1c1d4827ca9db140ca75c489112a1572a74d037056e40baa73c187015d5396015804d2466028c8ea8069084a03ac17c82270495538e08c94e1869e037aa6fc0210505187630e8846a9bb140c2ad54db809e1272a6cc14f29af00cc04554d581760ed40a054d391a20862a68c77d0eee0d8c356917ca2631c842bd9130a99f15ec89886bf214d1c9601391bd046a0df2391c7230e4a12eaa66c013003a0882a65c2f32993063c05954c78fb61f6436e8b1aa98b184496c54c38e3e466aa60c42b24e152fe0e983f908ed52f638b8762a9771ce480854b9a03a1ce481054b78dd21c9c9388363086645241ad54b58f12107422954b38cc61de2a58c131077d52be3028642a95b1c843bd52158a764852a55c031258f0a6404648d991b24b1aa54c43d0efd529e1438090a94b17dc39a8642a94713e49df54a1908e22dc3154b1f80822c7aa4fc4b30cd6162421e8778a93b20a441f5437a86e44daa4dc4b90c81526616390c6a92f017c22e52ff8a164bfaa4ac54702c244daa49c02b29230554045534789a24d1a99fd33f0fd5523e0a7853f0ab95236256948ba206156a89cc15b2271181e32386410e46181aa44c7e10ff5521e2698191015d5216998853b2855520e2388334a90305cc051547f82e249daa3ec4d30b1551ee0158629216e0232a3cc53f10f951de9e586c8a8eb42fc4175473a17e5142a38c547035151be0179302a8db20144348488a8d722ec460916f104220dc0ff8315001a06d403354698c0a19eaa33c80d110d494e0219252a8871bb4a2153af8c224ebaa32c0b906f9438601790e0a8c700b499350f3a1e607faa30c02f28bf140c924945d912a1222a2dc241065d06760ce80aea88f007413f50e1a88e4382a2cc5bb0d9150962a29424a8af15142a1942ca8ab22fc4245453806a171c246545180a6130c051544f90ee21faa26d1032491512e2819449a492223c44990bb10d604a40028488a88f1fb42e38869091551162cf8179098e014c2898573114a4ca640693eca4a702ec92993290139510e10a835aa7eb042c9fa5441859a029a875c4c921d550fe39c85a70ac550f61c38706a877221444744378e5a10dc3bc543982e24b9aa1bc435028150d6269819923d150ce453874285770aec04c5431911a21e2a17c54b0a9250b62e685d30d9150ae88184aca8534dac9f69427901a2262a12c6150975508e290849ca84305cc97353f5809a4fd2a0fc53f2493140c924541d8b8e4332a0dc5130ae5506607f851ea19b17e4866541780b2435a445c489111614daa0ac4c5108d4b2605792c90161504e3f18090a8230554473539f83ce4e7a943c2e7250d503e29281baa59310e496444f589ea14729b5c59b26d5503605d8140a81750248675327a19e013c25f9326a8131fb494c92ec8a2f145c27c420d841a009aa03c363034950160ba85410251500e02f806106f95006024854b0a924bec24c52a9832e4aa29ffd3bf0975203e29f81730252203c0dd5265809a49929fec53f02e6204c09453fb82320e329fcc01d043d4fde94d90cea7eb05e42cf93f3a7da4fc60dd93efa3fe20229f6c4c702f2028a9f5c053098605cc0a390c18146430404552d383ce4b4a9f4c60521cd4f9e1cb811ca7cb042c92153e38fc6022a9f0c61121cd4f7e13f8283045e10cc17a53dd8b32156a9edc2c1008202729ecc2af01394f5e401806aa7ab0a2c04653d383da170a9e0d3c1218d4f4601c8078a79f0e6c13053cd85aa09fa9e5c0df0dde03829e4c19109a647a29e3c059236f13548db53c5872a0d6a9e1c31d03ad4f06402929901194efe30486078c0e1b229dec0df01c21bbc1ad52ef822a4bba9afc86926bd4eee95a93b983da17829dbc49f058e179c33c53b58e6a156a9d9c87711254ec64008886a75f0bbc14253ad88fe12ea9d5c54b077a05029d4c4c724654e9e1518640a74b011c24a53a3a636200c033538b898e4e2a9add35b01494e862eb929091eb4e3495841fb893e23d486340e983f60d1c071c0e9002a038a9cfc2a904394e76145824723c24e6e94d91d4a733182c151827e8c6f18dc25d53978a921b229cad29b0119228e45788a30b954e4e0c39314a723011c997538f851643849c6d29b23c14e2e0bf80a2a713144c5505387a182431a16fc2b505bd4e1615d9116a70701340355381848e4ac29bfc7350c7d4df63fb8090a6f701242eb8498a6f3061c05953778fba1f6c9bac7210efd4dce21b872d0efd22062e588a9110122ce459835ea6e346d405780b300be0b841be536f815e017c1be536d8c0a1a4c320531b89924c6a972c2d922910b8e29f812c85bf00ec3498259065e0b8c19a82df217a4b929b5c53b0ab942f608d90bca66314ec998536990e24d9e400808aa6cb1fdc045536389124d864398866a6bf1714245535d81aa124a9adc2c722914d662199270a6af15cc9aac8a110f143e609a85490a9643e414153538ba619143738498a6a3) (q (ReplayFast.packedGroup 6 0x44e2b34c04f2315599e02787f710e6462ab32c53b0ac1598e305827eacc31a7c271534582724d12879d0f3091557260bc84c70b3614ecae4565f8176050ab2ec02b27c9596e26380a2acb3132c27256578a26014c2fc84c9010a14ec2cb8887095a21f440688a110ea15c42508659014959562b884a10c9a18a2b29c4ed0a31594625184e2a82b14eca0a564f8d32128c861564d851602429f9c17927e5592e4749270abcb132caf2561780b24b84b0b9202ac7f0724ab0467d88461c7c1d588530ec519de33e84b30ced069eb1f81a72879592605d813aa31712fc8c546738cde19cc25d54c585b6531293ec6d50e36187c3a14faba4fa3eaa441c22b0c9e220ab23c38f0e0d5916426914cac87213441c56418d9a1c1a431c6d90695114e1c586cd078e1c6c22988630e8558fe3698348ac7b0e4cb1dc6e906b558e63e1839f22f558de07981a0ac6b096410e5633a32e52f2b18c43b0ef94b1e3c487658e2e1d928c2c033258e4614a29562f887652b2ad5c53f2b564634047562d8e3e1d92a04c02b009a5024035562b8dc60e64388562987321b8c1ad53b789864edab13c8570ff9589634e96238e9e190ab10c86b10fd587e240955eac3b2474013561b820246223d6c7ad22f558661cf87b72345585e21c807900f6542408c822f06f9442e189910b0121585625c94d4ac271b842f241938ee2064c2c75611981a445403f55c9ab9215cab07c80d1149583688a8c0d00ed582e1fe8478ac13029ca3a83128f57111439e87aaa83714eca0d560782aa023ab02c03b069a096c10c560386220e241895601851e056404753d580624f529ebd3d7263557fe0a3808aabfb0d4c10d55fb86fa4a1c1d8827cabf342b42c655f7876a04eaa6ac16329a957d60b09126abe7058404e55f1a6360b34af355efab8e479aaa6c4c72a99579ea3a831080830104af355ed82da449a15ec041057a0262af5c4b70cfd57a622192aeabcf0af404e55e58b5a1382af1c6110cfd57861dd827cabbf12dc01352138a262b020bbc2a124250146028817701454cfe99f8068abbb045403f55db856e484aaecc0bb262a1524aebd3cb0a1a0382648c7951921493e009924eabab0a84ae155d380764b4aae8c5ed0be61af4913923706e2151c93855cf806e4362ae6c4dd15a1572e2dd85ecab93229440680a2ab8f455c33f55c5806e0262ae1c03f01315706886808eab7f05a40ef55bd8312075aaddc173037a206c40c8811217e029c05084a72b73002c09455b782ae48baadac353043156ce152875cab63058c3f755af82d211a420955ad84a6079410c55ab829e04a2ad4d105011d569e12c8334ab4b0afc305958cab4717542e786c8ab431d042fc91baab3f0ffc3ac559d876a0a02477c4c311dd566e154925c8c0317e43008880a76f014c85f8873276e0292909c2d90132004c00b921301615666161809aa6534654029932910f5565e027851326ae1272acac53f029604a2ac9c1570b3614ec9595591806e563e1558098a62f4c5c44148ef90e642fc02988ef0146143ca8b558d83ce0ed4141449f809e127aac5c2930119502e01581552815512e0a584a72895562624488950ab5561e05781dd00be0184237558581fe146aac1c1552b03157c9b3d367113155fe2d5869b09bd5446a888090aafb053c4734893912655ee4358486aaf3022c8c6812aaaef118412b8334aaeb0554ab2d511011d4176ab2905caae742943fb55718332050aab7c043093155b6010801701c955ae0f38220aad348ec1625565888e5592ab3c5a9038155962229002a0bb4024226905c844716dc1115563828e535aab0c39d08ed557e07b851caabb0dcc1b1811c94232864507852314214fe600993f8aab7132c2705285809a4a12aacca190a5a284aaabc04501ca5556010821eaaa74fe403b5551807a1262aa7c4c311dd01be03787faaa9b05fc973554b854e0262aa4c2950121551e26780aeaa8b1b9c3a955438b0210f43be40d99ef63e442e38f9e819303640648026aa83146c58c553383ca12d401d805d004d3cd697d8c3180921262612c04d267e01aa610d5331e69306e81c8f2c983330646188c21078630a260ccc19184a0f2c60d4c19878e0f4c60c528580564a12a9fc0f3035554f623481daaa7742b433f40f181ea03c40135539871a009aa9bc02f00d154d6019808ca34f01348d380a485db0ba4176837caa670a4c81c50a5a17642fc26390a4aa631a3ca57552f8b8a4f8e01993e2aa5b03ec013551faa3e3c92814c29b053240a281cd03920ba0a548185039851e0a2c81c4f359e2e3cd465ac2891e3d29865318a610a4e29aa589cf1d0b8e3d2a587c439086a479a586cb0d196a2c3c2938b12996b14ac2948cb8961b32bc5868533196954ae02980a09e2f0a4c14682911e2d54a6149918ea87b1b4ca1e48cb91c2232aa93c84d11d5463e019918f0911549625c84b12a471c0437f8674aa4312e404e80170505547e14b8f14a173011406f4ce18172037a665c36f00c646f2663d0bf218d234e85c88d296332c644618cc5998a14a42928cca998b331c2978ce0918714c4461852b1989519602280e301c20cfca32551d8a263ca2a8dc4cd0d2a137a8e8c76d23a1546614986850c55545e0b8858aa89b51343fe5515962e04a29a4d3490ff5544e0a7853f02515446882855caa1f) (ReplayFast.packedGroup 6 0x1d1e3a3840caf8b0a44be1c0870a7e5282be0c7030dfe1632bdfc2910e8218babdec013236d5eeea1d8574af730a1cb78553b85de079ca9d91eeaf6f1d040a8855eaf6b0a1c31557b3a15a474abd8c15f2bed5ebe3d8914aaf5b104c136840caf5708bc13057a9885a11d2bd3c48b223e18b2bd2c0b9004d5e8e4399668af4317e4a0a573b8e825cea8afc59b2b26055c8af540590225012bcfc3a902595e7601090b8af3717e42608846af3317e4260887caf2f052cbcac53f28c15e4e3e88478af230a44a50c74129415e3e1209746af1b2a5c57084310ef954ee152953b23cd5416a82886caf1705d42a08574af134f4c364578781760692bc2c86928dd5e0e43880812489170e0f485c2aecf042cbb3578189f6555abbfc17102555df61d483deaef717e4315577981ce0084110540d82c25032451c5b7114617aabbbc4b30161233e2e29740915f22d445788ceaeeb079c152834d04415856b0a958cabc70bbcaf157618bf21a14bb057738a765a5aba7c1192e9d5dc600290bb2b295dbe49a89e10a562702bb6c86f117e18ba879c5c721e55dae21783fd08e55da62e38ff4aecf140c445576587a6069abb1c5c72e8502fe05f8026aec300d42e3828d25795d7e19f8343043d5d760029594aeb70cfc1a186b30d8a176c10f575986e20692babc0b92171094e12d825306f95d560b18140aea7144c2b94bd9860a0bec5ec575181e60df2ba7c3512171499e1489266ae8f079cba3574d886a1032ba5c02701724a1aba4c1110172040aba3c2a52b695d160ba973eae8717e495e54498a0614fc0a59448a4b300ec12d9258ae830a94ab5573f829248ba944c29125115cf69a28284ae7314fcb9c573b838222442b154a18bf21a14a50573982961572b9bc44d0b4206f2b9ac1e7076a0a9413e5521917e18b22b9c1750a8215ca418c83106294706ac987412381483615583b502ca5484906809c9063467c4185733909e1f92b98c76119455cbe05d816321715c160439704acbf151cb2f572d8b8e0a34314572b961e0692b94c1612c915c9e0ab859b2b262244917572582a606f2b91c5a7088e06f2b90c059007646f2b8fc0590949085e17080b3085e0cc2106c21704195c7619f834304414bc602592f1249d5c6eb2f816eae334414048419d80be0672b8bc53f029e157ab8ac35302d25c4e2328412ae1b12e43215371808a4dc410d94cd0442094412b970d06864dba9b8c33f06a24dc41bb92c980c24b22b88c2e101655c3e0c3813ea01705648055187a30e0242b86c2e1031e02b2b85c53f0a763a3a9d3c60b274d5c260aa936aae0f1304a6d57058a82211ab81c21b299a0c7c05857018a8205d409556ff868a0d040a056fd81f203cc85c4fa9829e3ea2b7dc60b0c7d589e048962707b95be60f396f0adef1ff48819686adc3061c05d80af21de004c00e80612dc249e423181d6adeb02ec0b1804506a6039ab79c54b272d5bc6141935904fd5bbe11094b70c89537e30594deaddb182c32256eb89721912ab5c04506a655aab74c04504415b9e88185030ac55b96269819101655b8e2598644adc30df49b7805f017212bc01356df8dda0d6ab6ec6ad0d7a17829b7d1b526dd5b6e38180ff06f95b663a794acadaf0cbc198839b04c95b5632085e10dca190ab69c7df0fd54ee630582832b364ee29ddd4c527754b1626292c4ada3133ca0b50f3806a43caaecc15b2bb1568614d95a0a7fb052c9fe50f9897243e2407c14b101d4bce04392f2ab57053cad544538f36114aacbc4bf2b2d4ca62619328a4a7494cab756cf805e498a481c6851205470e04191c2a37300b48dc41a7870e069a0c9c5af032559063cb9640a32b130c8ca5029852640a2461c1051185538e01c94e2a97f0e4ca5f569b855a5a6ab1fc42f2c7d56b601d95aca58f1074963550f8986543ab16c4232c5955fe265957eab1b0a94ac654b787de52daa61c4232985532e26a94caac7b0fecb1e559b8c16566ab66c04309254f4e30993d2ad9703dc8c451af8e0646bab64c6df0e195b1e34f8642ad8b2b9454e879b15cd5b0e2328334ad8303cc0d456bf899643d2b5ec4cb0b5a43d2b5dc7fd29ad5ae62268312ad6f10b417a56b5872611eab59c6850cb95ac640094d6ad5f14ec2b956ad82aa5136a269506a9bf0ed4a6f813a830b02ec877846502b653541da829f0972592414184090502061400e8017069e1c92b55c6ed0bb55aa616d8330ab7b00e4908811502b6044c96095bcad4f0b6cace56a5807204548d95489867a0cec019948929ad43268648674ac6b00ecb1a55f7817657daadac0452b695a8e34d8642ad43010c04e569f89464b8a8dcc33b066e46e2a9bc04f2a6d5076146941ca1df057c8774113ad3e01e4089807aad3f017402d90bd11f201fab4ec29f07620b5c13e569b8c160ec4140569985320242b4bc59f0a2612fc2b9521180724842b4ac5ad09c95a4e0b882c701515a461d2917cad1f0abcae2568d827a12c4057568ba5721272b44c4c7058e48cab43c50326615a160638026ad074d2c3fd53ed809a4fb2b40c53b0abd48862409220acff4c0cb3ec8710102433ab3dc1610fdd27e629989f8acf31b843855677a3f6467c2ae84ab0c5159d69db87eaace7098c527567188fe47caa2dc2c728b559be34c90c2acdb14ec25f8846acd716043bd51398a8e)))) (q (q (ReplayFast.packedGroup 6 0x488a629d8350c35231630d854f00662314b8284cf016642d403092ef031e5b942fc8c53066609941d193710b624dda9b8c0330bf260c424584c10aa14bbe238846b258b392c72791b4a57b0d041a1828498af4ddca638b1b0d5a1dfa629c6810d4260c495e48c585320a1c2a7861b2e0a42d403088c5050e4bbc61ac4710d420cc2462c8c50d4241422a7c61b099e505c242854f185f1294b3748c586620cbc23582648a9f4de42a7861b099e39147239705216a02cc03091b504ae60d22a7d83f26f2186c0198683118a5b942a787810c364de4c1f88c52dca133c059818f0efa42d4030801300665d0c2e28485249e5c7412b936f1c5a1d842528c34918b00ccba185c50d06186c267878105c260e43be88c50a9f0ac4ad0854e918b1a0c61788c5015d30be3c0924f299a0c7c18e88d1185e315c3c78c52918b0b1c041818726e21a0c2fc8e2d1b664b142a09799118960e617082dd099e521c0c885ad00265f04c1c8257062e5c749b7454fa0f213142a7583f850e4de430d878125df185c97788d8ae0b0b6430d53798c36133c0199705307e1a0cc11848b10e22004048814f05b24de47f2583fae0a00ccc1f9823091621bc45f87390c5d60fe260854eae0b0a6c14c82870c36133c8278eaf206e17e416c84652dca02cc1959047030e09047dd92b12e0a1faac1ec25706655dee39d977aaf475e8ca37583b85b20cba2a7c7390066020c2fc86832ef646ec45b88bb108e21ac2a78488af4f171cbd35839899e521c0c885ad2dca0674009801d00c2493c170975f043e0df418c839703b960de16c92d8b06b23648e2c465238960ce46c846505b20caac18c5c720a1189e14f8626b047171c82751b1a3c217e48d858139b7236ec1be57158e725deab89c29f256946c62e391b0ad53007400b8078895b12b4b1ad1030ac1574e35f8752a5df5c540b4846506a610243939830a5870964ae951a18496022a709cd2f1a5a0df254ac2510c4f0b54195461b8c364b0c3138e13298a4a9cb5481ef05ee00cc2e28a9521423924726981b1dbe0964c1192ee952b171439c804503ce0a74019821d2c6a090454a91a11db92a5601985f92ef61a0c46091bb1002478454a56a9afb20ac4ab54e139c26189c30d92c31f463e2cb5494c51f415aa639d80330bf25dec3419813116e22ec7af887310d644e42448f9909f65a94b348e7c9c27186c1e0933e8c4f186c961829b2d525c4c313907e9c1f077c26e807e8c4f0a6c01981e7298a41f42fc84c90d06383c2e2848b10de22fc39c86269c1f383c7098287008a07bc0419635043a3b14120982d2812309443e8171024a14e498a8fccae274b0c30d8465050e05a41a984092e261c9c30b9831ae821b943a957578bf21a0c31356a98536186c99fcd8f1b263e2c0f3974702d20d4cb4e825704a22b5e93c975706f92a96026933e8c374b0c30d98308cef1bfc33b4a9582b23b1230dd7fd05320a6c81b80330c36122c438808102d2119414c82870c2e121423e8a952d522a943408335222a2b643d29050954b185c242847d154a137456b56a9952a077c5668105022a490c6068eb50f4e2b6230dc46505320a1c30d8df1030a3eecc1984c9209e1a64b5458338106536429f93b0830b535425a8184b063185c24280d9254e0a647bd579d86a65e72c17c021002e039ac16c7ed100a5392c15c4b109c560a614f832a9d8714ec761579daf3a56d29a4d3490121609e2d69658b04b21cc24f576d8b8e5db48805823853a493abbdc6832ef55d0e3419742b043478494d9242b037092c8f058138e7605348dd580188ca6002961d81308e21a842d898152586606c1438335066201d416381df028a607e01993870115606ec0a85b10d4211c4019981b00ea0ccc16393c0b03b1bf437f87dab03711c401981df263205140b880912fff51cc3fb52c3b0261a8423892c3050e0a64ad38f7aa587604c2d884710c2e00cc24297ff01b2122c438880125860242bffd8130d425ffac0cc6b70bb557f615895fcafff11c4bff58178316057c1da92288497132402687f70ff642fc8b780a3014a092c03458158d42602ac09c48530231a84252980ab01f0ac4b8a4551810621bc4338871117e211c400862d0aa20242c06d6f30285602e2d884e6b013201cc03c8772329600e0199802b00b42f499158038a0605648c3580185620cd2ad0c1592b415ffe14e95a6afd721a4bf557fd8a06463a125c0eb084a0b3c12557a3af46219abfdc2390e495fe625784e4afef05549395737828e05d4b9b52738e7249ca32dc6f70df2196ab97c3532e5d5a2e027968aa4c30a149139260af031714bc040e9801a03a2bfac24700de4f5295cd707009e4ae2bf9c59f2ea5503e290940eafe3051c0dd57ef82aa5a062cd9680afdb02e407357eb89161714ab557e988d21f62bc3c0b92f0d5f9e39c91baafcb120c0f48026ad731a24b5c57e3847617cabf0c64b0ae123de47b8762a21b4434ac54601a3de3a9a2ffc5ff0c015f7e30a827eafbb061cbe65447850e46dc1778611288d5f6e1c9837cafb31714953568dad1a4862bebd4f122015f5628194f128dd5f4e44a9686ae0b1314b8257cfa8de14fcbe757d1817a1432be7d79b10cd5f36ac683b502be12e409f57cba37e18bab46c013002a061c0ae968caf9302bc00d80df0726075abe3c35101c5) (q (ReplayFast.packedGroup 6 0x139abd2c15502b23da2afec3a92cbd54be01981592e325222a63c16908ca077aa44c73d24294e9e289935f8b3a1d84671401180225ff2192c325063e09fa99fd3291da9468643998488023468400881591f614b0634f93a6a343004414a83c118a600cc24282f71c7638fc7cf904d298a54e484e8edb02b2468295ac73d0ac53ec634f952e9c1f314c83d4c25898e2a92008d411002106ae1da86430ea24ee2008cc53090a00440d5900700720a1c08a907b1c2a384434f92c104b2097430593a70c865b7437285e12dbe07b4b788ad7817607d60ad80de835700440d5824100663b140fa8f8a835700440d58011200d06ae1438c530066020c7628f8b20f61a7cb5e832f20f20b1c263853b246660f4402848b10fa17142fb86408023314c242801103560964612816915ad30960d5825d04b200e41438dd31bae407434f860b274e190cb6e86e50bc24ee491081ed07620e34bd288f895af0a1c242811508ca077c2d68ad70d3e182c9d386430dca17849dc86c307de14340714ad798a600cc72090930a0612240c2886d1fc6440c0a7968683570a1c56b816903552b5e1438dd31bae407434f833508aa11841c692b527f506ae08a84651c1e5b0a008c011028a05a47508f6f28124f8c12085c503ee57f47fa4011850e004434f8c251f624cfc12094091d4234bc696846503560cc41a9825704a210242198ad6a67f0a1cb618ea1291250249f181f71fe93ec634f828700663ec4120933f1d424d7c9c1533f8d3e119419882c700664e9c2e2848b198e219a0d5c69f08ca0cc4117913d04ca0d9c1b483a103553ec634f8287090a5b0c30593a70c861b949dc814f076a3eba612c69f050e3dbc23296c3066208bc99f84651b26363c89e826524f20d9c0d5c1d703be06142d681aa80230a1c62984851db63e7c008940927c609040fb94c720990046629901d0066004412081f5a7065e143f6401198a639041438033090a020ca6396c3209a1a6484e84c9030a00447f141f1829e3ec2090c1ed01e651da008c04d03ea122c4338871217e02040519383024207c400841f583ee07d4612552faa5e4e9a9afc7ed26be4e9ac25c1732b296126292954eb08b151ca6a584382224c8a960c07725820cd2c20c08124c560f64338871217e02049c1945b24655b4e35c850c984b0134612806b02425b4a922c7610ae1314e629984330824914c2281533079611e0bc9450b07b00ccc1e9348b08b441c81b5841b07a49142a7984118a6610e9228617090a54e614e9538b083401c0199769307f122c438880102b20242a9cc2590076608c96181e70432496437685db0d6e120c35e85bd2de209fc05d82d72a7160f62a78c53248a0a6414d9007206e4b0c2e2815527c54fee01c807b27f601fac16d823065e0cd4216845d2ac15f66218867aa48b60b462992452fb24b0ac1cc163226d60b6a08982cb06b16ac273582da48a153cbb492a6b0470cfc1a18218b03f134c0cc80aeae6b05c4a2852b5807255e403b8119022201c41be81eb05aa4ad413f823f0c2617b2abcc2d708aa0caa884c611221149162a78c53053250447fa82592e8d314eabc92450c2e1214b9a84cf05b20a740f3875d016642d413e86130026018402f8435303e314cb558218b03f095c7095735ae6a5ff2c0dd0c70c9e543ab9ad579248a153c019829b30363a8473e8ec52e6a4fac748581bb0360b1c9228e7d02aa607ac0dd2450a9e3a82abcd24500665facabc57ed853e4dc2bf5c2991d5d55e6abc80910ff621ac8808eaeafb71334bbbc611276d5c162d588eeaaf349142a7910702aa3a62978c4a509c54916922957900664bc404687fb22de4a9c2e297050096436ab82d1d50482314a922d2f12af25c14019808d0ff645bc95385c5008a491412092d2ae0b00cc883854f05ee37546e88f6f3036531480f557980664bc404687fb22de441c2a790cf1fe955ae19f97daa9df0b6c8f352f1a5e253baa44c0332bfa0d4cada85c50042122c85c8871020a505e0409242a5e3505c143803329120b6485a815501164f8c3fd85c522de4bc2a44d4c505360a1c17b957927c61714ab5940929120904ba3907caad755ac7c5557982aa505aa77d41705360a1c8839579099e00cc16c90b5016600740b892b504fe17dc81b904f26e213047dd814729dd55e6a0b829b050e441c17b8033206e3decb82904f099a0b6c30892b526e20a040128fbb075247cc0a381730a7255e2b82c155291317e402691070066020ca44808b27c61884bbb541785360a1c2a786172e0a5fac6e99417200d5faeb82829b050e441c2a780331baa37448038f6f298a407c26497eb30595dde3ff88c90496132432d5705a20e153c7fa541785b24b643099416a3f30b6c8fc54c7808a0d4cafe95b5004207a489980e6a82f079c24280452e820d4cba385c52266176c128825727c61aacafd81452fd94de6b83937790e61fda9b8d4d509725672977d1610115314e14e82d925b2493cbbb461b8ebe49d43c7879515a1153e30d854f2e0a480a462c1870285153e2428c2f0a9e186c0198485118a133cb8296e5216a02cc030818f18a6122cc118e451c8e4284977936f0d4260f2629c86710e660447729669213523162a7861b0c2e5c14b7284cf216a02cc030818f25de23146298257258a30d42d886a1056260749b786c12952) (ReplayFast.packedGroup 6 0x13443b6868f2a62190433a874b28b1546e26888e31fea05148f9801f08fe12d4a43903f1ef6546c2d688eeaa371fdca6b929da2563c72471c8e3207e0bdc46a9051089a4a74a088f1ca53b41440d69913209a1ce4893816d253944b6a37802f009a610443848e391c612f423f84a31d5e042c8968f7b154a53a2896c8d520a2113447184a305ee13448968f1d23ee6474826512d9d5e042c0d684bd222e44d4896960b255e27bc40c80d5181a21cc5478a990a46536aa74d3e11f75512e2e2923ca86b1d3ca9848e3835a0bdc46a90c520a24134226873923ee3c74471929d8eb211e454d48e3a41a56441558fbb1d5e445c29f814b11c547de14996070ffe1ff445f9103265a12acbfb51e98b56546a25ec4bd09863dea896c14b2cf63eea471d461207d12f625f9047033a12f4260904f23d2646c47193c71d5d238e260904f0d2a41447fa85a7209a1ce434c902f089a1a0403288e31e3a47dc26e810b151a27c41ce912ca3ef2a4c56984792b3e100404d44bd8982413c25f9047097a06448fb51e9897e411c25e91e92d2a3fd28f4c4c1209e12fc823991b209a647c78e90c311aa414439c91e91d5e129488b9135028a4a74226844729d147a625f9047097a37c46f691e930f250d40b8903f28963eeac8fc4bf208e646c82684a71be237b40aa991f0b564144bfb88e7113240fc400987929263abac8fc4bd09c9646e25e991b1fea12fc2609913208e413c78e991d8d2218146f88ded09ca16540aa88e7207e11fc9d690e728ae3eec31f87352a25646e25e84bf0982411c82785ad32331a442725917a8ae4eb2a89c14f2e2e223c44c90bb1002535cc78903f000a00aca898eaf1be237b4c3c84a31ef605cc0bf8ff52bca411ac8ac02b264d644e15795c2b22300ac048590f82ca01022e0c2370b8217c2c86c17328a1642e04787ff0ffa22fc8819909a5fa18b2ba5c1e72e9514060a7808329b2236c28093e2b20f5b440085357898e144c9ab954eb20b1f348be57658f9e45f2a4ec79b2ec909361a4949d049922be37c85b7115d5d3eba7828f051640d2ba7d059052a40aa8edc0bb2e9e5b4cc818b2300760e348ed80db02220df412981e5043e009c3759220a3b702ecb69990316464f2c91091daada71aacb6959038d8e1acc2865901829e369ac7fc5d72d3d329ec7f8ca7192e1e4c67a4ca78f221ea465358ff8f4a1e8c3c58c9ab1fb01141a98220b1f703cc07a80aeb1f31e0c54d58f78c362b528e3c739238d63d60588439015d63ce38f83aa8aff15fc2bb84bab1e3053c0454aa5809a05cc9fe8005154963be26784e4acb70134b2d4a3d949e290c1818a3cb1db0d0c1a0829d04f963ae408812883eb00e40fa58e986820d140c3815b027507d619f8345022a07d2c73c6b30d8e0cfc1a2850d01cd63862a38341068a6382c72c16b2b31638e0a793e288130d0419f846505621022c70c18b02854af630592bcb1bf0d0c1a093aeb1bb20f447e430da8ea0c32c6dc13302dd636614394f2b18b012415f98c4b1af0ab4a79c343068253cac6ac4431229634e08589ecb16b0d841b7833f068a62d2c68c44312d1633e15398cd86da0dac1a1834104fa0a0c30882f4b1970d0419f98c994fe2a141e58a9aadff51d493354f586860d04a7a54ef86860d04a77547186d60dbc1a08345027651c4b7f58c7856a61cac62c343067e175c11058c386860d0415194f2b1830b1c8f34da382fe368ac39c25930e562fe0238026b17b42dc31658bb8e6a157ac5cc2e509aa18143498678b16f05d42a09596b1030164c404b6796fe0f2c5b358b5823a037ac59c0e1072e039abaac0bb07725d52c44c15731112c8614d977a96132c243278b20b16344142b145018fee1b6c28085ff108d62be0008090b15b0ea4b8d58abae8e3b022efc2692b96177c10e58a99e66629e16c97ecb14b02ec0b758a3817a039ac50c39d02391fd63fa8870b0e361c43fd547d8a8e0664a3e589f85b20a7c1da827cb13b182c9d6589b8752050ac4cc4c10a2659a43b0989790f222842b85895a96e039ac49c1992cbd624605d9754b11f14fc0a59272b11b14eca27d44f2cd1622e0cc9308a72b00b49ca57578e725d5ac44c7410ac54c969799324b10f14ecacb5395a19e0a649ca5833853a60cac42d823056a5d6ac41c1612269620623f803d237961fe89a803900f20354b66554980625522c3ec0012315205e40b88a4b0f74bcc4475879807a128cb0b4bd1983a2f440fc8c4681ef03dc28f587785360a6481a585588ca60a22b9c51302ea15cc2a08149113a227c408887730aa04a20cec4d3033961d635b85e09a8735146a1837ca7330b649cc56d5890612dcb6a58738076608ac38c86b091961be0aa8fa8b0530b64c1451758d6245d26eccdd91bb60df2c36c0f3034955b62f086ed0dd655b2c35c29f04fd454e35a9152ad7f16acb5f586982d20d4c204577986a65de2742c1551d095de60229778b0cf1bac28686c30bc13f3e0ac814f1f9d6196a388140b0c7100c0725861aa1e617e2f39108b0bb1a84c13585b89922a92c2cc25704a20df2af0c2d72bc12c5e0b98b172b2940260ac815520115de624584890b8a13ecbbc57d3afa64c12c2bc1ab0c816156005918ab0a71c9411c837cb0a34ddc8ca41ab8c1606aac27c14f21494afe95f96f0b09b0a8c321583d894a))) (q (ReplayFast.packedGroup 6 0x443cb3c923cb23f0ea4acd591d899e46dc30882ef003a007c25d80b3268a479aa20c4c92881646e01993eaaacf11340859566a78b128c2704207840e4f12b53c29f2d4d62f639c874120fd4cee00a933aa4bb0a9492e5871867e0e548da5841861628ea0ebc11502d2075ac12d08920c21a2484657f782b25522bd5c03101195d561479802adc314fc2cb969782fe4d5aaf3c171028a0762899d1330dd61b0c28654e587fa51de1f38282a69300cc9a450398cda10ec3bc424d87060932814d02920714da621c953ea53b007400b807a998f331c45b51699e3a422289dc4330505411e2988b10a06f40dc823913aa09b40fcb625047a06e411a81fd04d227640dc81f504d8f161e4c3c28ca4a08f1e7c68050378f4a1e3c81b503f8f161e0c65050378f3633fa817c7830f1a32627fac36f0d8e146a7ddc31d07365ea27bdc03330e2024278ec299052640aa757c03326d212326f8d0891e4e0a3478c4defabce02926f5c31f2f55140601c95d8897b37ac7fa84bd1e3a1404afa8fba8a0314048238175097a3c7401f99132bda413481b972721b240ba6f5d29d097b37ac25e903f1bdb1fec43593049bd712f481f9697002240bc01980891be237b4a8394d929ae0234ac58ff51f7605141439169209a02eca74860b26e20ed4a6a90ef0506152400b823503da49e4a3b44bdad2e3dec2809047097a37ac6f797552dc23abc8ca887510f64a64040880d29ca0232b70c03d0946124c28096e1208d5d562809047005200ac75784a309265b86284851927115a5e28090472d2e3abcb348875253200ac0458145099e37c46f6815902aa053c81b8ff52dc23eeab8dc0af0166004c11c92792f924dbab4bd2e102e237c46f69879207e140482384bd2a03144c2cb93052a025abaa14d70902aa50a444c80012d2b2004a48560985565a82a74c54b2ea94d568c593552d2d4f662e2956ea76b13ec9da53b1807a4b8c24986eb277541460b89494a09f5c6c9144b21828a27fe01f93d882cf00fc0b393d88c3342fc875450193fe3c749d8903f0c32413c25e8deb1bde2c8429c85470a023eea590cb211f7627fc78e93b1207e186482784bd1bd637bc29f85009643132c9d8903f13fe3c7430c904f227253547fa903702a6535c3fb90bf164212ec00f981f00223dec888902e964327fc78e93b1207e44e47fa815329ae1ffc45f84cb0c32413c2fb860b209a2c8482885ab09ca1a048e153b188fe011c9d88eaf29d23eec2a384cb2d3e128c25d84930a165162a8dc6c90a1213e2a74d3b11d5e53a4a89c4a32bc953a6a74800500024ec475784bd1be237b47fa93fd30f23deaa74d3b11d5e132c2519512a763132c4ff8f1d0056011c23f95132a3612642e293b1097617dc305904d29d23eec89c94d51fea40dca49829b0e8262f2a74c4bb0bee27fc78e84bd010614fca7453b193fe3c7401580830c32413c25e8df11bda14e42a394571f764134c7885f92761546e23f9425005612f46f88ded0a16142424786c927a648dc2f385471f7663c4c1287f6aa2711fca12804713fe3c740418619209e12f46f88ded09261254285850928b250b425d904d0a72151c2fc8fbb29d3211c3fb98f0a94318ec271424b8fee42fc12554598c164eee30985dc84974c6c12549ffabda18648279037225600fc89381611fea02647dd93bb1ef605cc4ff53bba24e05847dd853f010e00fc04c8287206e186482784bd02ee0abc81794a120994dfe2698199312609b405952898bf21a1494449ff850e12f415082af205e413416684430d0a5822471c68524cd186630c868f1e3a0554c8f8ff48d1f051489346198c3240bc3478f1d11aa1a6482896590b5a3fd4471904d26fe1ce481b8759088e2b7c54d911b15c61e2c57387750af65584564852b13fd4dfe15b816d0135238e01f82ba8d1f238c7dd868f3081238e3088619205e439c00f847f23ae004481f468f8c3240bc3028693309a186481782a30e6a238c30c902f0d2618142688df11bda4db44868a0514d21b9425d90e70e461a3c7dd875720a2544c20087a914b5238e30c902f0d2637c46f6828726da52bc372860509a2645c9dd461989a237c46f688e31fea5a5478e991b323e5164a748fbb0a7e186430293ad28ae4dfc04782870c8a1a3c39a97f720a14dfe30287fd22061584348937e8c3353a47dd853f2a36238c7fa96951e3a647ca2c8a0f01060bdc25e904d0526023c50295650fee1ff41628595108e440c2b087350c321ce450a90510dd61db423481df0bca1f5aa74d91b08fe4f82a2cc8e31fea5a5478e991f28b2219cc8e94e8b23f053ca74d1391f755166c8d847f29d213ecc8d96951e3a1344c8e87f7011e63c41498029209a126430294592759647629f991b08fe5a5478e808311c63fd426884bd1be237b442385f709764e442e29457209a0a4c04787ff117e4cf446b9050b2375a5478e808311c63fd425e903f006644e47dd853f029e53643fb87fb0ffa211c43591030a0617dc24685610b8a1cd430c904d0d2218faa8dd51b1e3a5a56471912b1fe9546e4718ff505ee0224a8d816922d1546ea8d85471f765a54c20c8d5209a414439c97f78b46544a97cc5af25f15a560a2808f0ff621aca8d85471f7612e4268869128b218fc39a95130b2a6462a2ccdf11bda1714a2b930f207d1a3e2a185450972) (q (ReplayFast.packedGroup 6 0x2ca44de8b2719c655ac9008d5c99c741e406d81d50392073c5c994c10e4e480467199bb336d338e4a18b9b2d0a1d0411c91491e8926f642a81d503920d6408a80d7039e0e5c21581e70a362ca4773956b22a6530489b9219096a3574b4285971a161c04031991d0a2612fc6b68ce319be26f4329988c9dcf215406d81d50392073c1cb842b03ce0cfc1bc8b9329821cbc393920124da5f7c94382d524b65a8c773526da4020aa413699b31dcf49b40a88ee720f149b677e99b91de93b9e0a896e11dcd2e4e1bc8359067e44dc25a87310a9249b4b4286c9042a08f49e9485583aa0724ce08b8f02b221525c7d139171e4c4ca604b8fa27257e242ac0db0392073c08a99c1171e2e4c1bc83a9087e0d1c19f99b507ba589c42a8005006600ac85d8ec905c63a3ca009136b36b036c0e481cf33822e4c0f3828724da44dca6097df0472241cb42526d896a12e4b4282390eb92e4e215956b0e061bf40ac8a10971f67040ea81c906b2073c0f385650a362ca40ac8b26965f144c48d4b2988560cfc37f9157215a1cb43dd926d2ad648841368273336a5a1228dc1cf0392146a593cb2716522e3c2b78b9c965315ac2b48b92964f2ca45938567165d67060ea81c9039e670483c85970a36484ace0c4cb2272530485687310b1d551e030954685bb140c76040ad80c20b7405659bf8a42246acded9b7142666ee2a98a0eb3731d04cdbca1b157a155456959b5803608f409e84b10a8e19e49b959b380c202b2cd8d9b1051e0a6c83459b19e520a447a259af96a22d642a98b4c8a37146c35f84f3226e5302936c42b07260cfc37f93732ad607ac176926c841b0834b6f422d872e0cfc1be8231045a5a1606b9684b32708c4cc9514d909e4532c9ed6872766462abb6c4c50bf26232956c7392ed9477e8ef94fa8a030454280526580fe4cec956993c8cdf00ac932466b8972164c335866f087616ac3bc5695ad2a2262cd6d79b111d66ae2d586a2b35314a42ae528f8a7e4a3cb8b59a78b461ce4b8b59a58e724852cd1d32920f1545e04290bf108e028c29c9516984b05e461259a18d3641ea9a3c4c32a9e650c28784b9268d667e30582a92b36079c32086430baa173c95f872724421b242a484bab173004479947e3805e1f8c8f050b18c0a0bc417298b922b202cc33d90b10c7d07ee02984c303f56676385910f0dba18faccdc4cf21e96666a498155247d665e0bc9440ac77083cb1d599589ba2832cc9c22d004d66463948776b31f140c2d194eab31b0d4cad659678b8e659acc5c69109bd60fe019983eb31308bc17a52d98092079c96c829d2fbe184c97d8f350d921bbc11050fb89aa43ea3b8c7710872163a941d283015d50ce200875884071b4ca1e943311bd07f63058280800f080c00381fcaea71cc4b785405a32a4d848804573897e15ca0bac59f0a8205d425f975326aa22740059404b30f11fc25251438d5a450a2bec57d28311b0e36186bd0a9964268fd919f321158d6b1a88bcaed35da480e48938a06224c2b151f5a2025e9c43684ab23e95e9e01a97a6979712fcc464bb997922ee43288bcab30b1b0c357850c9197232c38351afa35e009c080851eb307233447f598183f212f2cbfc6a10e2565f62d59658ab3305b4acc597b86e20d8c12f58bb8b2a62ea9ffc47f28ae4ffacafd12b204120760a5880f02e600140dd881d27c958260b69608aa4f132c2d68191033a02cc272952732be14729a8c02b26a2543acbcc60509a24eb2cbbc04708fe132c251969f09261baca2b850927fd65d633d8675047617c2cb9c80131e150b6023942d092965c60d18a2ab2df4fb440388772cd165b625190c4b2d757b4c8e5969909a61e2c5bc59f316d659e14c8f7ab2cb182cb7c44f189e213bc0a053258a7e052c992596382c24802cb0d15723cd657e35f85432072163aa93c58b0b1a151481c519b8e361d0ca93919aac770e54b1d5831a13e60c4846595d867e0e541be537588764dd2635c3d9079a31aacadc3bd24c145fe369917f287945ae228916b287931b61e283d507a231b2cacc36506ee0472792d07b1e2e40a479259578d364812caacec53233091c25e59058b8e12f281fc75f207d40be3c7902eaed71334c8c56d588fe5b52abcc29f2af12a5614e8a94aaef0714bb554df855a537a662c2b12aed114e20b84529187230c662525382c2494a481c4c9120559c62669670b1e70e7cc825437817650dac3cc42331e55d26c409878ad4f016cba456418c225a9a27ac38f2c8103ee07d84f4a617134498554f9898a53e2ca9c72909756546402929927a9653e2d29564b29b05ccbb8c5a50a0614fc92494eb2ee2223aca5c0bb286e476aca4c4bf2a0149969329492b28f42fcc86594582e204f2ca1c0530eda13440fdc67b0cea0b1c2f381fab28316742a09898b27f131c0428846b27b01fc99d93bd041e037ac9dc2f129964dbac9cc5ab20f164de26492f30fee5244000800527f9474626891d08337066c1dd965eb26b44e47e55933817a4beaa4bd1d705e2525ac98d2bf0c8951562fc9455219964be36185dca35313348d4592d8cea4324945592ba6365e144025929854e5712a86c87510f64a64040880d27aa5432c93c287231d6496226907eb2472c8c9a755198bf254629c3c2cd270d62c628181552a0e1694c5851c785321a0c2fc91c6b243) (ReplayFast.packedGroup 6 0x1b5c5d84b9186b602b406d8b9108f207540e78cc9941e2344aac47658a5a28621d7c7990f0e2eca0bec2270dee0e3cb2388dd109a465c42183af02fa1d925c8c0d325760cfc593837508de4f9a5b6cbb11722148c5c64abd96da35045cd468f83aa5e4a1adcb27085e08fc0a2964906b607543478faa86b70514593842f047e0d6cb248abd1f552e3e5c785550aae33325c7ccc90ab233aa0f4c1e90d911cce1ac80c701ae0cfcb4297e5096a12dcb0f87328adf15bc7e5814b20092af60a2835b072e4aec08e456f82ae05447d6451b828a146ccdb435b847e3b9c5968b27085e117c46880db0ade16341ad8557157a4c4c8ae4abd957a14b4571435b8b1a23445438ad115aa0d6c2c7854522ba2b4c1e78b8e86b70e5c259955f0d62473c1ad456f828a59242b790a7a25635522b7c569214e1ac435f87570ade2acc2ac8ad28adf15bc2b58ae50a5a2afa2b7ca2d0a5a28d22b4c56f0ad228e42b38a2e9aab4a3483c45698ad215ac5654b27815a08fc06d839708e655ac0e481cf0d560d6c06b9649164d2cb6056823f01b60e5c21684730392073c06b842d2ad61aacb24835b164f552c6aa8b2c927f072412ac42f0349079621682392ad505360e491d0815b095405684dd072e07941ad86ab018e035c12a823f067e24fc0568321064e0e5c0f2835b0d62036cb6f923d01a6449c0a6823f2c7e449408a9561050207f421884b30972163c8538b2721264fce8408c531e8544961cb81e501b65b7c91e84a504a935061e68b5097271e345da494397322e6c3c18b9c815b0e5c0f2835b0d56031c06b8255047e0cfc056893f88e2117408e807105aa07acaef8284815b0e5c0f280db2dbe48f4b1e962901a6449c0a6893f12862504056845b2aba2ca684699071e9d02b60a680d303ca58a4b1e893f12862504056809f2c7e0e5c1ad86b101b65b7c91e91272ac2075428e8b270b1a3d24008908692870e5c0f2835b0d5a10c43bc877b2ac213445c94941a8021e5c3c18bae815b24fc1cb81e506b61aac06d96df247a58f4b1480d3224e0534056956b08b63504aae40adac7e0dc4056956103aa25044a18b970f322eb24a1c79727e525067cb80111dd924fe0f2962901a6053450c41e5829a034c4a088d1127e079450c493f81a6053406d8a0e8633031c06b8319085a08b20f2c52d03ca05340698a1283cb2504468839701b605340698359127e09540ea8ce3224a01d4b4284dd01ae036c10581e5165260b24a0c39701b605340698359127e0954238811d00e25fea49fc93f2c3e2504291852112965d944a157fb83ce5a126d3c6a109c93506b688eeb320e3e420a6c14d028a08fcb2481c91a8105366d381453202369c12a8fab08b6035c0638115330e62e41168e151b6605346b2422d872e55ac11697fb065d62e66d3823f072e0c84c5c99b5a43a5b7ac5cc3211f56072412a80db09b248f405994a331720044cdc590181ae02526aacd5502b264026aac37906ea350c0a88d54a4db052c7ad4da7828a449c11f926d039266d46d399bb9e6666e60a88efa9b4f49b411f845b039266d408a8287020a05640a78da71d1655ac01580ad30423d6acdac1452c9149b60a28d41224e3eaa6a0c145047e0e5c19f80c7224e350442a926d2ad54c863e688d084ab0e5c12a823f26420c9c190921d06b5486694e827c84ab4c8406b832701a6025411f92191e660954b248fcd029e283290cd3210d561ba406b832701a60254063823f072e0cfc90c8d412ad666d4936d6490282072493691d0b36b4c84374823f01a6035c1938321012a48647d581d521660a02cd9cb4d16d60f345c6588d96263cea990d32109cd6196b13811ca643034c06b932103aa034c063823f072e0474b6891d12c923eac506562791f24fea2b7cad5158215bc51855f9853a4872a51cfd520ea053479d5401975a2ec43c58bb4a7e72ec43d18b9a901f4fac002880ea4db12c49645219970e2da41e68b4aa3eb190cb8694a2a3a310bc6c0512580e2338a399c4f90e661b22773c6ff086255aa6e3c42d0e0208ecab54d81856606826a0c42f08b659247d54ce383aa04725c9c1d509c92e3e3c1907e8567619409d42558d4258fa11fc42b05660e5c1ad86ab2ad61ab40f594c101a6035cb1e96df047e11cc23a81c9243244dc25a84b92d0a08e413f82c50d3618fa11fc42b072e0acc1ad86ab2ad61ab40f582d529821abc19f8b8f2272558408e8255071a5a1411f84b723a217b25c7d56b03d60b540698b8f03aa072489b84b1097209fc19384e4971f034c1cb833f023a0e34b689685035212d489b475d82ae0a5c3a091f48a3715642ab8ab285670e5c215851b08e6079c14e82b322a60b54bef42b38856146c3ae839701b611cc06982b310aa2cb637e8b298e0628423aec3970856079c1ac80d30eba0cfc9109685071a44923aec75d072e10ac28d847303ce0a7416a97df172653023aec3970856146c239956103ce0414ab591532982034c89b829d01ae12c425a84b90a8e1d74b4282b306420b6418e804b25a6171442a84e50b2a1f24b868b29171e35246aa8d411ad205e43a08b2c971f338c9f98ddb171e371a671cd9b1b022e3e14d874116b12ca642a90791aba38cc4dec29b0e82642a42ac8551a92055c6aa485582aa05646e3451b8856079c0ea81c9039e0d6442a8b8f0a36))))) (q (q (q (ReplayFast.packedGroup 6 0xf041fd83e307f20fdc04a80db0f021f443de88ff11e223ac47988e1109a2334415893b142a1c6c27a841f16c6371c3464a15815a1e0406d809507f20fec5d8855717191a3618384f50c462e945d9864d0d1924ee5ab84f516b120ae475884d072e02b41e083fb07c60fe41fb809501b61e043e887bd11fe20ac1cb80ad07f2155450648ff968e2dc45ba8b7716d62dcc3118717199a1d0c47888e109ea2cd42aa8b68905761e45a1441f883e0eaa213c307071e155c46e88e5105620a42138c5d1b8e3224114824f00ca338a213c3070ca2089c21382d28dc702b41fd83c108461c7c1d694c32c5a1d8c08f8565127e2ee45e48dc70c9a2f1a2abc6d12c8d125e38f884d232e0eb4a61962d092e2efa2aac07519c5125e08f8565127d08b6b0f8122812b02b406380d70dfa0fdc1f1809511a107deacc96a10bc50796218877a829b10b40f28724824711fc24191f50bc503de39590f081a7036c039409588b207da039c0f70aaa02b41a9807301ae125c1fb83f9012a623405683fb07f2034c0ea80d707ee0254039849706a6031c2aa83e3072e0474116814d2c92155c7848eef0a062e245dd812318fd155e55a85031dee3ba40a58173165507c60aa81f08aab0e5c28d81d5023a01cc05683fb07f20fdc2aa851b03aa03dc1f1839701ae031c1a9822d029a5924506815530de0a640f8455594da28142ac8a5e845b5b4402c807b21a6098405884af332505f606b817c80e702b41fb83e3072e01cc37e86e322fa116406b817d2ad507de2ab956a82fb031c2ab4073815a0fdc1cb822d00e6338c55e4073845a07dc05683f707f20f8c1fd807500e602542aa81d52d3e1374063817d08aa5b4419782b3141e23fc49d831882fb0e5c23d8415085e10c4216817c845b07dc28d80f7015a0fdc1fc83e3072e075467185b300ea01ccae2969f09ba031c1a98a1508aa5b4459382b3141e23fc4a2822c942b11ec0cd8a14964f5b4425e988d00220a64844451b815a0fe41fd851a81a72e3c0694557964e07ac11c827c8aab66bc2ab85551895155e2ac8557187107de056839708d2047403a807103ed2cb6c4894e9272d2c9e0f595df050515562aa8c3e957b298c535852d14bd07de05683f707f20e5c23480d7012a0d4c063811d08b203dc1f184bd157a12c425a955103ee1c947208d65220e38720fbc4bd01620acc0fb4abd815a0fdc1a984bd07f2035c04a83e3312207da52cc4b5004d05f652b8a6d14b229ac5108a6f14761b343c1817c91ff375c70e8d651b66646c6c9464783aa4f9a2b4d7c10ad1117e01b809c81ef0cfc1cb80ad07f60f8c1fc83f701ee3b9c47f845f2dd6191cacc835331221a7c1308a15897a07de0fb8a0f942a3bec0aa8fae88bf5bac0ea81c908ae42f4234813f08be15a247fc0f71dce02b41fd83f72dd60fe41f193e703aa072422b8469027e117cab585698dfa1c0c2b48daf1c72283c47f40f7815a0fec1fb80f70c8e0f8c19081fc95130de49644a158296053c786451b8a3666f207bc0db01ed283e5078a150246284c3cc8a1a942b2a2c3cc8a86941f28c43cc8a3691ff28645448123146907de5018a1503ee281207bc0ad07f60fdc323839706e20fe411f932101ee1a6c23d40f786e21a3cb718647039211a432284b90c1252cc2c780f70a3628423e9c5a30b2e3d22347c4b70c89117eb7196eb0b1d08fe0ea87d108f5034e5d08b890aa62e52056c397015a034c11f845f0d1e0dc423981c9039e11d43d881d50fa623fc2c6851d09e6132c2c748ffac92429a3e9c56501ee15a23b2c923121e0c0448547338a5a2492347c45f072e02b4069837108e6075406d851a875b10841d6445fac5602b4069839706e211cc0e781d501b6117c509435b8ca2193c5d4420b895e57aa069c39704161ba406987c322f9034e056820b0e661a3c069835b01b6284c2968a0e8e67075436dc7c908f11a3e1ad80d317320d6c06980db08bf1d94507420b8db608fc7738b2d164e2e4455e868f018e02b422f820b022a0b1423c869b0fa5117e06980db06b62c9c1cb811d08be3322105c3590416036c1ba833f0e660a1493084b909f11cce217955f01ee13cc2c784b3239d1b6e1cb8abd01a60d6c59383751dce08fc06d833f0dc658a4105917d08de0474399807114191a3e55e80d306b62c9c2178b2d1dce02b411f81d50d1e11e43c087cf140e0e5c06d841528861b6c47f8b6f16562e8c5c48b9f199a05f459e820f32f601d45c148ff91fe285a0bec71b067205f247fc39701b61054a2186db11fe28725a6c065023923fe30f8651235623fc466868a8db72dd45da8b65171a2e845d68bb10e3e1b6c328876311fa2384b238b41023a01d45c34abd9722034c1ad8b2d1dce02b411f8d410b8a2d345ae8ceb157a075434784790c8e1e045aa8b59175a18847924b5596aa1894792d21d18352d565ad8b550ca246ac30f99830d192af606d99b3157a154c2968fad176133ae11f8b2d06b62e4406980ad1dce35045a68b5d01b666cc67582fd1e4a1a3c55e855314353c965d683cd16e133ae1ad80d314092d3606d8fad1e4a2d645a68b5b168e2d5c3c1907f32d223ac2a9927d19d53c960fe921d1e49449650d8a1d0f0628626a0c0d306b62cb411f8d409f5b4874b144d41872e66d450a4ceba3fa2d425aecb5d16ca0f345a24ccd8da2) (q (ReplayFast.packedGroup 6 0x1a646ff84230d2a1a4434c98df0d02109c18c824108aa0d841b6826104820d0c1a091e708420a9416395c102b205546e2445586860d046b88d3f1a8e113418a882f23ce42fca4c43198d02637c34c86910d2a108c2138e3d06860cfc22a803b0432087c2e2845906860d048f382a5058e0c646f0907f2dfe431a18cc3191b8a431ca3a96b888b30d0c1a08da123ce0a9416383191afd115634086910d2a108c71e86b30d8a1774b4f8699084e0d0c1a08d6108b21ffc41a8e4b1ba66304b5c44279c7a1b1435984550482109c2ee969f1ac211643fd886b097a440470d4459ab165eac0198de888ab1b04359836b06c20cfc1a28039022a037c0a281690ea611d422a8d7102fa354a22ac34306826304ae0442780765d6c25195dc88471a5434898df084638f46c783ad06860d046b092dd0ffe1fdc45f90bf084e12a4c609232884f4cb472544238d3237fa210d8df3199107e64e8c770786321a1fdd919075b0db41b5836106de384a18cc73b088a22e431741f795060f0c545417d888a632a0a6cad115a61e0c56a412380ba01ea06bc47f0906178204ac0db012a146a069c631277502b637f8568812b034c1cb81d502fa02541098555015a16cc26584e2815b0ca423d837104c102561cb81d502fa025411280ad07ee0f8c32384dd2431025606986ed015a0fdc1fd839706a6025467180d7023f128c23e40d78c86128c2de85e0812b02b41a9809502fa075406986ed07ee0fe41f183fb072e048c06b847b085a047a091c6b703ee0c642ee40d7815a031c19f839703aa0fec1fb80d30dda036c1a98455075a035c091814d023d0eb63819864871f1e0c52a411f812a075406980ad07ee0fe41f183fb0dda0d4c08f8319244e177218cd70d3122283a08fd6a12b3211f204ac11f015a0fe404a8a18823f02b41fc839703aa05f41c78225085a11ec06d811f12722ce42918b3b0e060c6208fc0ad07f60fe404a81d501b60eb41cb817d071e089408f83e3078210845ba8bad084625045da9647083e2372211d4cf16d9108605683fb07f202540ea80db072e05f4216847b044a0fdc1f183c108420b547734421875a2504b2388ff11be229c4158baf084645321c7c0ad07f2281c04a80ad07f20f8c1fd838e875b33343668b8c871f0f045018a1b143228248a7885111c213d4cca8a16845b1e145d9411f815a0fdc1fc811f14090896216832108f5047e05683f707f629b42ac817d03aa036c04a80ad07ee0f8c1e08397179a30f4613838f0e3608946208783045a0eb4a618bb7023e052c0a7842f03423c4caed847a845b213c47d962d0aca16ca112c0db015a0f8c1fb8c270672025461e86f502fa0f0477394cf045a089461b8bb708420eb40779732845b10c42c0877b29d224fa0bec1d501b6025405683f707c61e0423387d10f7a1a34466817d0ab208b4213870108b22f346208c3d184e30ec27a84230c9a58cc46e44598ab20fdc1f183fb0782188c22f8e070aae5c34c488da4884f08b4346817d0ab223343de80ad08b2119c3c081d501b602541fb83e3078255ac112864700ca109c311845f0aae125c5f08c830ca313d41c79164892f19443668cdb092e530c667884f1b8e23ec8d58c648ca31c6c3a1919b11e2108c4708cdb09ea300a2abc14b029e3c14acc900288bf0c1c17e8c0317c22f5c6e3867d0c9a2fea213cbcd188230f461384f5071e1c5c366842311ba239446f91971052229c3b1824f0d0a1d0a116c1d5072e04741cb80ad08b20cfc857868d02fa156406d8ab7015a0fe41fb80d3018e035c1cb85550426116419f868d02fa23343de87d10f02075406d86ed07c60fec1e084272ad608b4cc9442788be15642138abf18f6125e211864d2986214ca5e44278296053c6a4417d919a1ef405684590f02036c1f183fb07820e5c19f817d190a33742138c01215e3344326867c884f02b41e083fb03aa036c3c0868d02fa0f8c64287bd19ba125c412809519b20fdc61f88cd08b20e5c183838f023a01941278225045255ac3808cd082fb23343de80ad0f0202541fb83e307f60e5c0be8c29191a323c2ab842717c9155e05683fb07c605f41cb855518f905f63de80ad08b202541fd85571a0205f4ab587030a4633a20bec0ad07ee0f8c0be4557919a1a343de87d1015a11643c083c10dc6237433e8095015a0fec328864d109a155c6348dc719f1213605683fb072e2b6c19f8dc7215e2f6a371c84d232e1b8a466c68d0f7a1f443c080db012a02b41f183fb078223ac46688dd109a465c479855919fe1b8c64548f399ae320438f94c32c5a0eb408f8565127e2ef2475ccfb0ab2334a466c68d0fa202b406d83fb072e2334475855917fa155465548eb8fa2304c2aa8cc0919b02b41fd80db0fa223343c09646919b1b443668cd48d1b02b41e083f90f021f441cb83fb07c60fdc04a80db0f7a23fc3468bab175e2eb4cb488dd0d9a591c59f855517091a361cb80ad07820fec1f183f907ee025406d87810fa21ef447f868d16ae2d645ad86cd0e36108c46688dd232e1d8c8d5864d168a371c5a948cd96ae591c598855516951a363468397015a0f041fd83e307f20fdc04a80db0f021f443de88ff10562ed420f88dd142a2d042aa8b86883f1c7c211884d232e107c3b18b650c9a371c5d3482b8e36188c3a18ccd0d9a2e2a346c397015a) (ReplayFast.packedGroup 6 0x17e426488868c8f191c2118e1a8d1b4edc3fb46479bfe641caea8d608c33140ccb345efabaa37fa233c7411125109e3d7863e884737fc049841f084e5b4401e964f2d3e128c2718493099613ec23384231b3a38d4a148ddc88475b4404984a309c6132c20f969f007a124c27d847f237a012c2338345068260ac1b7836b0352050c2738595084617bc0aa8619111e42fca7c8d8b321a36b22f7c5131b99108e1a283410126128cc1584e309960dbcb68836b2c9e5a7c23381a902861b043bf86c70a3a0db436285ef0846191c6bb8da31b99191e049964f0946138c265841f007a124c27d847f237a012c0aa864688cf1b14359811508cd191e71594f91c89119e03f825931861772213c4271bfe12f41d68466884f109c6ff461982aa0d041a297090aba14e429f81431b5915a614c9564884f119c20f809306da0dac1b0836f099e139470984271ba64e54c618e3c884f16542d885ad1c9638ac21398992b2e51fc722451b86820d142a3957086871ce41a144598a764d52213c5390a7e14ec6d68341068a2312211cbc3178a19345e0441fa63e35821d6c2d931d90d0e81f903719510c66af6905a85430734057409381260a1ca7983ad0542024c14386c50d660db41b083431c0a0a646f2831904ce00ecb8e98cd3102176a1a1c3ad0542024c143836d06c20d0c1a082930516146c6f943ad8542024c143836d06c20d0c1a083ad083e108c21384591a96146ec668283063212dcb90826688b3024c14882a1050e0db41b095c504ce0c64af68de6884f0a8428d8d4e88470a84049828706da0d846f98d6706325714133441fb1b2024a1d6c093050e53cc1508093075a38146b382892bda41ea1d6c2a101260a5c146905b2bda353a150c0930d3e57541508d61053238f2150c69f01260a1c1a1834105420eb46f942a18d421a7c36086b30ea61a7c049828706860d0415083ad8c8e0c6636286b306860cfc10c821b0092176a150d5d501260a1c1a18341067e0a84205832104f90a8615082990536379a150cd4b052e354a0bec2990a9e37a2049c09302fa1a7c71e417d81260eb414e836106da0dbc1b58093083e5b441d682a11c26358401586a11c9605f418c86e32e86386a18cc617075a0a8425e86b30d8a17746b0841f01260c6c3508e4b06c20db41b7836b2da2384c85a80130d820c643bc817d093212548c484dd272a374cb7293a71c550a861508092875b0eb488b8422875b185c04986c50d660d0c1a083ad0bba176c024868c875b0d8435980930d4245f420f84cf2da20db419f970304ca109c1d68e4a884f313c5e99981183d0eb6049841f2da20db41b084cf067e5c0c132836b0d820c643508779075a3144611998117a90eb6049841f2da20db41b084cf067e5c0c132817d0bf21a043b087830f1a0eb41a0833f097a3584715802d17a246ecc4985ad141d107e0be809306321b1436086b306d60d8422c869f0d421aec3bc917d083e61ccae285dd2d3e186472586e3189a314462786590f1e305c1908c2c883f116404986b30d3e0d0c1a0831b083e0a84142829d1ace034c008969f1c3d107e04986b30d421a7c360841f053e1d5220fc093083e0a7c708441f88b2024c34f86b30d8a15a42ee969f064e1a841a0833f1c9612f439d8427083d1b8e21384bc8aab23b48f044598aaa1164024809306860d042b4868db046191e18f827c8ad30a74049445981261a7c22c85690c3342240088d668ad3024c22c8e1b0aaf314c6b0455581261a7c22c817d0d02119c1b6836b06c20dbc71e8e1b1c2635848d884bc88cf011c23f836d19951166211931f0125108e70d80930d3e108c0be8681006a5d8c71e442381262c7c25e417d86323912049c0930d3637fca7998d70c7a05f2049ce3d0126119c6e980931ac20c647228dff08b2108c9709881279205c470d8e2b09825402211c36d06d60d841b78e1325ba108c3fb44679ac20c6422c96070fee3914211c5f901060d04bcd966d0a7e38acc498db087f7166cb574093abda570c89384591bfe0d8490584cf0d820dac363836f0126007c2ab80b304de12ec1fd847308ea5a342d887bb0a9a14742c643fb8ad20db422c8dff0aaa0d8412f83fb3196119c52143fb8ad20db422c8dff0aaa0d8412f8e1107f6108a2b4c6c10d661d6a2abc4591bfe482c1b6855506c2097cabb83fb14860fec1a0833f148228fc1e18e108127024c1b6855506c2097c8de83fb1215155636286b331020164ae28037237a0a9c2f1891f097a109c71e451ba416379222cc4591bfd12a68f090b72199116618c868106da0dac1b0836f08b239146c78e13059a132498d804d1bde20141fd929923c2633c6b0445988b20db41b5831905ea39146c792bd059a12f436286b30bba38f4b4f8e1b198e507222cc45906da0dac18c82f506c200ec25498230c76146c7228d8f2eb6384416684a30aae1554aee84728aaf0d0419f8a71078629ca2aac6c10d660d0419f8c5918b60f2c3ad8c608a37116401d82a5304511663408319048237fc72284591b1d12a601d975e892f014c30c44679bce091c691445faf361fda22cc05308ab130c1668dee870f0e1c8bf442386820cfc5ef8341067e0f1c1e98bdc86330c64a7a94ef0845109e2e38e1a88471a5418c8dff2bda1acc360875502fb0bdc1b0836b08ea392c0be8e108633))) (q (ReplayFast.packedGroup 6 0x6400f8077222a120428c8905124a14ac48d4cc3895e00cc65881450032120400f811500ee445466180af290e5b440c68c6901221fec43592eb09f65502661c033004a006400f8023002231a404887fb10d64bac399c7332c3933062918531126132c623f80190902008c08a95d6995b134c9164ca980b6147264ec36723252dd6a18853696cf2d9c1e183d316e92ebe16d8bae993700941414c8d82be3232647c023027a0fc40a14c8d830e537a645c15f031648a2538c605099a29c2644d3ef245d15ce2cf8572990f0ad4b634c8581c65f4406f4c838d36320a061c3450186568a641c5b131dd320629d85992b1131fe2f68c7d899a31ee11d91590ce931de2a295a298d341fc147907098cb3e140088f9098c361045344c5d86e217c48644c5b9e02052c7894c5989064b32628c1b71545313eb15914101c93136b34941710f53106b66911909f61714be5856088ab1a141498455059a0004886474987421d2261fc17d0a36108c6e44c3b887e1a041858a3c9873079c1529604985b1b7c2ed4c2992f61e6c4bc40bf80b602fa613d57b10fd308e1f394b0983f1bac60bc4ef0a19106e217842d016503ae075841b1085300e216831d08f51bd61a486f5215130063cf830b08a12c566618b1519792fee202963a97cb00e49324be187360c8c23a4bdf839e485a5eec39b064611ca58ac52d0a66149c6568b152d9632da5edc39307ee11ca5e6c6df31e50e165e6838497af654ca594bd5a80602d21c2c38510c52f4e01091e6979b591441c4bc987260fdc23a4bc7821e025211dc675047619ea5e2c5d70c812f0ea12924c978317042f88483004d2efe2d392b4977b1a6c3204bbb810e5f3a5dcc80327052ede01e8492976b12c42704bb38a7e054414b97cb0abd2ebe30891e730d642b4b254ba9894a13825d3c5032b112dce3a78353057e56ba3a4c22f109d07a63a4875126f6175c28481e916e52e9639a8353054a56ba5d1cadb2b452e866768cef0f3632525cfd5cb19612e762f99155047a42d25ccccf519ee1e6c64d46938d2652ba5c8d86301c12e3e3a782ad2a612e362a495a2971710ac21691e697130064011839d01c92e1e1c9839b043d2e1625b8025085610b414242c3896e0b0c5c1cb6d0c852dde5b682bf0d1d2dce15f98fc96e31b9c2864b6f8e8a1d2c9104b6d8e921d449104b6b8a761ce49ee4b6983d60b9cb314b65848e00b45034b6386e20d8c13345858b0a56125aec42f03512d6e8fd887d294a157a5abc53b327d0c6e18d80b096ab61641994b538526433445b88c1217e200487580012b152d2e29d9580968f0a3482d493f851a091c49f4b45a57e190a4ffc16113fd2d0e26584ba94e708bc5398266967b0b8c1438f0f167a41ec14491211fed2d06c758804967b0b8caf68f0e85c70a4c171901c96775d1c05c825295b718541db925c85c70b8c1458adb097a175c8074b318996150c25d4adb8c160b8c1478adb166256348034b318b8a4f8c595c14f1f5d2b6e14584bc85c70a1c305864516560a2c143828f15b61d3c7fd87510e921cd46de94f30c162ce47d78fa90a7e2cec14183a9166214fc002802900660b8c7f890bb0932223c9044b3b9b7a005c0f686c90b4656040198ff10a12126259cc3b5050607b45964b358a7e2cc62d1958096570a1c145828f2e822b6a593cb2717661e545cc4b278f1e1e9c5ce4adb8c163fbc32281e72dd2182c320959b0e4e1a6c8ae4abfaa1206a255ec23505e92adeacd83b703ce4524ba095b506a61714ad1822f27c602f4897814521712ad6305959b03ce175c02496ee951763d40d24a83acd24ecc9984a7386c60bd2538c6910cf5285629d933107ae156a504c74128de140ca824a07809a4f5a501c53b267a1ce42cc948b117924fe34295f092775ddc3fb49398532478247fd0e3267123ee9cc82d9003a42d2479c4cd0d3e42c4ccd48f1809e59d403548ed8066053c29f94ea91d71d04ac048e58bae5d0210bc0b100be0cbc10b985891bf280c50b830b14152336022974a918b0cdc20d90cb109922e6218928a90a310e49a1484f88725d42426c6d907a60d22417c6e12d2120ae01e999323990406080952c904b03c404a46f5915220fa371c4fb27b117be07080e506a605ba204c4ab0b2e53721a1c59d313105f628d84231bfe05f4aea8d5682fb108c323851b1a4e00ac37a80831bfe387c04986c10d6605f4705875b0536056404887f70ffa440c1a18e1731c236a429f99a71c4e11c497c979b1c450d0e211851b02fa382c0ac86471a4e00ac37a8e1f053602443fe91030e8237fc04986c106d6159429d94890abe389c2ca8471244653bc3bf417d8846146c37a80831c3e191c693817d0996133470b976d1c4505f66ff84650846146c3238d2700561bd470f83431c2e16b4a638169020a10240ed817d032260846c243439bfe11940498565068613922abc7352b010d0e211851b0dea387c04986c10d660dac1b085b122fa389c3bd87530685146e28d85571bfe17bc371451b8066155c3238dff06da0dac1b0836f0dea34c400888251bb264548678e310fda146c94c882983e2535a412c011099e00ccc748db50a06053c29f998f29d6395c2ca8da68f77014cc9e46f5b18637fa371d8c31acd1b1e1b6836b06c20dbc0a58d428aaf37fcaea85571bfd1b1626792f08d77) (q (ReplayFast.packedGroup 6 0x33644aa896312b6234422285b70daa254c1a5c5c911561f9c1a548418fea0e6c48547f5933a277423f90611c36387418d87f516da41d4222897b0c7a18e44ca895112d225b41058fbb1082422c4b3865912e5265623f8e1b1c3a2db483a89dd20c2009400c8289097a0884acd872722b925ee18d89dd08fe418470d8e1d16da41d4222917b12f6267c4d0868718061e8c84587211332348c3bd934f0af625f64ca8523132d25ee4ee84b7004a5ea469884748feb0c6c25b87f516ee190c5c18b8513ba0ab423a47f592161a443fa4979803e12bc05847f593ba11fc8308e1b1c3a0c6c2408cc112f2352c6a084450fea41d24bcc9dd08fe422c6609061063637ac1319203222a3e44166897b12fa1e0c4bc4d4b9a963eec8a44d4b88fe386c70e84810fe9350618d89a513461e0c38989a0998327746a5847f211641846a084b7004a33026a5d0391bd61cb4acd4d4188fe007c2578d41059a02c47c84d4186361c4c4ba4d3188560a124cec483230217c41b28d4112c6267418d895f16ee25863cb8960933b26746a0847f1c36387418d8d3122b633da4cec4830be20dc41b285e713ba11fc830831b20ea11d44ce4d418bce277423f90611c36387418d8b6d1a8241d44cec4451339350624187010be22db469fc36522392676241899d23022552698c4830bda120c8c0866712c2258c3c189649a4f15ec28c4d23896e120c2578c5c9a03075406f4cff87462dda67cc6ff0e424882426c3811099082e7dd8841041533de25b8b6d055a191267ad74f1e623c9c1448f18985326c44d98783136925d6614897499b333644b14ceb890611fc012801929a633a636f85e093bb1a7c4ee847f1c35277615196d519d22774257999e99d311fc70e4b77896e45ec8be86df0c7d277623f8e1d16ed276e4ed89dc96ef1a7c5bb4cd992aa1e6c4b049db93b61e6c4ce4ccd932626c43cd89b296ef0ae417b847f00325b545bb8c3f310a191c6938241009e0aec6ab939b29252e0e5c189e313c21e6c4cf4ab7956e248a661ccc31392272c3cb89c6929b25344a487971295330e66189e30f46279a661c79d0f322782601cc030f261e944f44c8f991e1e4c3cf89ea991f27943c489e2980726943c589a097072e0c4d1879713412e0e3d2879f13cd2ca618d8ab7924a1e5c493457dae32157a209c14f1f950c6e23f908d19863d3c5c1809308262ca42be907118060c6c8108edf1c9e427c647938f156e12f25c1c57d18060c6c20984b72042392c727909f1706323a2becc03063612dc241801f095e427c008869f0c8642d4c7a88f31246452c2fa857c9807300c6668c5319b133760bc90c099b70904ada4c039652330c209847f19b63d047898e6f005e300c2e2967d0915300e6618cdb20e22ca4737847f1e8243847918d751ae20c6c01280190442300c148907f06aa3372601c31b004a330c2098f1331fa300a66ecadb2441336e838829306362432647cc69180741c418d8413180641fa594cb29191d300e23c98d09653330c23f8c03165241c2601c31b0826245c48684dd12460c2417e8307122a243c485839b1805323e62d8cc9120b120449285330a4e2414aaf891a98b7009400c801f0046587218dccdb1986104c7898cd90a06246418d8e6f111700bcb3f431b99b6330c2098f130b4a3364281831b096a11fc00c84810046143467493cb020a241c62d8c8f286e05c48ed8f23006a122444588670a2642fc7a4945119ba3bb2674c14502c63c04bb8994d02e24b847764cdb8636336c67484fb096a0064011989102c60fac0734ce9b24e336266dcfe719b2336c0a388e699bb0664647c4b5191d336e209902099b311fc8464cd78a7e5e6a2becccb21410c6e2be8cc308fe2ca4cc3831a99ab1fdc669d0bf10e6606a18dc31b0d0212bc2714cd180ee661a667c02b234d33366618f4e998310c43bc872d050915f683f8cc3082641c423c8ccf0636104c23c907120fe0a1cc6a841308fe4054a9a87fb22de1fdc85f8681095e138cbfc891506160c0c958918f1216431c75291151ee64b8403a89250afa330218dcccd20e20c6c23f908d198600447a74ccfb1aa3c4a666d07f08260bdc23c89150886408218dc31b1245332e490864d12510c6e00f84af0635331e1fa82829987330c2098cc70032025c04c960b1229331e6618ccb198e41fa665c0192b1d331e838844332bd330e00c90d89753006404c83fd012d2e8e48a892707a624425bbc4b705722e0a3facba316ed104e5d485ad0fea104c28189188feb120428c847f165e421a209d12b0fea13ec23f80190902008c591850d0dce1bbc66793cb198e33346658ba903aa104a5d4ccc308fe12bc5d44413b24e104a665d07f02b2332a666ccc3096a11fc2578023027a072c5d44cc7896a11fc0118ccd029e3f6c09e91390396331a667c14502d2056c6658ccd998611fc768802b096a12bc54190870b5a549c7cb88ef26c9332e25b80250066122443888012f7202423faccc308fe006424080231e8239bc027802f199614349e5946f020a1fd2665c14508fe3d046618e6f005e013c27d84810a1a03540ad86e128de64f478088671e9214fc439952729d63bb4aa785290a4e24da661d12b1985332600c801f2c19330e7a7847f19864232663c47f0902146484385130b2e26fa661ccb102d232c466181d10b5a) (ReplayFast.packedGroup 6 0x19c436b89c113b2445437d84e90b6e257c4688987066e07e44268839107e1fa445487370b9506c618d879f0dbe5a440d88c8f137624d44b4894c81d7172418d80eb089e1b8488a834b191e13744da434b86361e7c25b84af12d20d2caa1883b0e2a20bc333915b036219e2333c649135e255c4d389ab1352263c33386d709d20ce445789ac889f0c6c3d0844e81d7172418d87a101d6113e1f7911501df03bc4e281b192ba1b4a077c5c512b2009400c88d1043e66044c140eb92da172418d879f090612046478977129e25a420c89c10df603bc46289d12d921b7c4af969122a20e2411382ff126a26440d88339078e03ac22748c586361e7c88a895f11a20e24113898703f223124aec63b12e51b8623f84810dc120ee21e966a905f3324cc3407d915626944d18787133101ce03e807312ba051400c802301ce20bc06f43ef87de278c3d489ca87df1e7c3d089c680fb2344039c3ef00fa0c6c0398b830fce1374666407d80e601f418d847f07de25844d143ef907601f41f789750eb125e637f87210126488241dc95d028a006401180e70dce20ea1f7c6e90e4e0fbc3aa4975896e0094202828292e7120c23f8c2c92db137448b496b970626843cc899912cf13744c9495d92ce25722e4c5c9063525a62408d2692cf01f418d847f12c31ce4844495d896e249c483807d0eb2101c0128cc68bc71bb42f146e18dc214324a9c48308fe1b7c2f1494d8a4a2702443c9e113ca1e0c4f14841896e12bc39dc42d2fb10fa630f896a8647207c44342a1864e09fa039c01900460c8c39d82a100e60fdc68084af09c232c4cc3407380e601f4191873b08ca1a8c231847f22362ea418d84b7004a006400f890d076e09fc92e82e90cda0f8c1f48963243613740ea807904cd1cee19184b7004a53940398323096e009439d832130d51cee03e847f00e6446c1918ba9063612dc420890d076e49741f183e90e7521061fb83ff0e7700640118925124e1e0c49480df073a4672039c32300e60fa425b873b193501ce25b873b004a0c8ca3b8072869716048ab40738636446c4a68cc306462ea423f8019004601cc1f1834a80e71cec191841108fe01f4191835308fa0d5c00c84af0046138c41d80e100e60444cc3483b88fe1204286473ba2360c8c5d4831b08fe006401183f707fa0ffc661894d0697037c0ea834b1e750ede8b48df086470c8c1db8327096e0094190827e876f01f4191873b2f520edc00c801f073a01dc1c984af12c2661c270473b80fa0c8c1db8019003e12dc25786a3090634fc2f8867f086211d41ce807708fe422418d802520ea4184765873b1216249cc8c872110762e1a1dbc4832302082c19486a2864712dc0128841076e3eec191827e876f0c6c03e847f12465fe442090890d06422c4a982db076d254e23f8019003e075403b8c2e908301f423f982512450ede25b8483095e348c33c83b708ed1a3e4e8862513c50d56241847f004a006423e85db06aa08621a5c47f02aa403a150c4b7004a539203ec07d08fe386c70e8841069609044ee831b0d220a8423c8b6d12ba2ada1dbc3650be10a8600c801f2ed643140ea8cd080fb254c23f908b00fa0a847c882cd121d0a864bc807d9082254c1a5824113ba11fc00c801f00fa259cacd97a932320e7403b8eca80fb01f423f8e1b1c3a21044ee84b7004a007c257826d05422db495f94e708f10a86136807d1082277418d84b7003e12bc321868f179a0edc23c82a129ce42b44b143b7896e09b432188410d1e2f3423f8e1b1c3a254c1a58241063600641f183b7243640e4c8c89631d961374b0b407d908210b423f8e1b1c3a254c1a5824113ba0c6c25b8019003e0bd41b28d3f16da0ab44b38cf70c860f8c1db8bcd243640e4c8c89631d9608fc26e807c92cf12dc01282ad0505258e4b18967139a1e0c4e549678f1a1e644f5496393ce27a43c389c88543007c25782a092c30064011919101bd210642089148cd3120c33485f492a711fc4ee90609083277423f884120c122ae45589eb0f2a272a455c7a10f122732420c31b089a0d2c17f8953087e11fc8078841115625d45c1843b0cda1df42d687e78fce279c3d389ca92bb12dc241847f0c8618fc15f8ce89157303446896790032008c072484186360d2c185830512a600640118841115625564689679181a03924a9c9dd063611fc70e8e1b20c22db4222907490831e3c420897292a32dc44dd48ab93d21e244f348418f361e3c4f5863d13c91fd63fa9059089a40123fac445088e3ff236ac4750af70fa41ff828286970c6c3fa834b0daa210421f839f073615ec4b0896290830c6c5c18cff12be25543cf89628dab0d2c3fa899d13ba11fc8308e1b1c3a0c6c25b8019095e008c5b69075088a15ec343908b0cea1c848ae934f171225541d080e48af7257c1cd899e8697277423f90611c36387418d884106962db431e863920ea26542228968869721041a5868f0af61b4eb648cea8af70c6c23f87f5124e1a3c241848119b20e542e489a112fe25a43c1879907b226944cc90750816455c8a8857b0dd625f22e4c79b12490d2e42087f506fe26744ee847f20c2185c18d863b0b920e8c1ca89db0daa279c4d189d513161b4c22285b706951f9e3cd87a113911b5618d873d08fe0ab483a45c98fea0dfc4ce89dd08fe418430b831b12ba)))) (q (q (ReplayFast.packedGroup 6 0xd2428c90308693035c2b5433781ae009400c821f096e18fc19b83c105761edc1cf961900fa1f3c1a49569012e55dc1f4856b921624440fc891e87d312dc31f83e90a331bd449343e9896a12bc2c7801f004a00640119049125258742b589088693035c0128019043e12dc31f82bb01320fa428c4337924e12dc34584af09c6213431f97f90b2a1bf406b82bb090611fc24080eb0f6a1f3c3db85c920b60d2436c86c90d96661c03287bb0bda0cdc396895b0c3e41b2396c7430e5a25fa3a1c71701d61e041c4841d1802217442f9197114e52f43a1864d0c3e273a3ddc4b70032007c257802304762f0433a46d9896e12d48e5434981d61e044af898713ca267c1c186d90e2e1074228886110be20f445383490e8607e430b895313a11ede485892306162452396c72d0db20e0c07589cf138a08a43da87cf049e0cdc4cd8827083a2184600472d83f2187c818468b81ae009400c821f0dbe007c25784e3330e17d62f28076882f105c98683aa8bc7248c311890c8bb7120c23f85e28a33243427ad07b205232d460d437f8dfa1bfc3ea411f9996248a06bc5db08fe12bc27184a5110612042ed97f9124e03ac2d5851901ae08bc25784e30f020aec23f807509ea09841b1837f07460e543ea88af0bea047cb6e86170efe1924bb7892511961a2a2fac5db2ff2249c07585ab096e18fc2fa86f5923e187c49145f589021464597909289eb096c2ed84af09c601d444184812ff2249c07585ab0a32035c11787b70b6212dc23f8025003e008c90584f5110e1f5437f843b0bea0a0c1a0872d24e2094c08194b123b651922fac0eb0faa1bfc11784f503de12d423f8019004609b4107821105521bd40a18141028a0394c8192a90bea267c4f0949d130d17d62fa861f0f751bd64578fab02de24ac4a3893d129225145b3894b07221bd2443c0190046313a37ac61f0de913d62408519004a006415288870faa13d4b158220910f12dc92e83b106825634152801f00461bfc9b9837d23de068c08148838bb65fe449380eb0b56035c11784af0f6e16c415d84b7003e0e6c21687bd08e619d4b5b80af04c24974ac68adb18460f8cb7e81a48f6f120c2f8441991ee50f206bc5db095e12dc20c867b110e249c494890f124624843c291ab11fa22c44708883123e13d4492943d1222084c37680d68833249c07584190f7a1edc3284887890642aa20cc92701d6176c48a888708321ed4bfc4419921e248c1818419096e120c2578925118a24b68c08678918b0e2c36680eb0f024dcc48983c708a221844708706910f176c07585ab2ff1176e493848101d6176c26e85ab0a32221a454c3d310c5221e07587cb110e24b449280eb0fa21e044c989a90a46269c06d898107a60e1a443c9b10a5626a2338c36706ee099a2edc0eb0bb6221c33888c4910f22a48a089331262221c49749339266221c29489b8926726fc29789b6915324cc45489bf0a66270a499c933126e149c49848c5896a1204257851901ff147407f858e8bb712bc2ed84e0915f1b6436689889157019425248a98a5614a44e448878a4a148449947b38866566a347c6ed0bc119c63d98651804a006400f80230c410eae38d8417078e0eaa310c9052c3917d64ea899b13a652744c2407d81d601f44f545db80ea661a27ac4b7090611fc42686df0422190c2ed43e989ea25c41f4896e89eb1a3c311862113a90c5e2d897f8857713d42fa847f095e4bc4b6884f504b2120c8c089270bea248c25b847f00320aec18b890d0132190c311908900223d2a15dc921124612dc23f8019095e243c33c864f211600447a682bb08fa427430f891e8beb12dc012832489eb0bdc485892701d6221c492835d0d42248a1aec47f095e1a0427a88dd232e0d74328806525e10d76075878109060d7411382290ce2243c49089290bea1924a5e488781d658ac488890b08fe009400c801f095e1a8427184a500ee179436f891f043e6602338c483044e08a4487867112411eee23f90891f3e1eec849484d890611fc674483f8972527a41dc48116611b1e0aa86c6905f0ae4b12423f873a08fa07bc6ff01ed1fa62678da68fcf0e74671473787aa31aa386c4bf2fe51b861548ab4879b0f348a746d7899e539a369c4cd331519a63e494328ccf128c5db458589e61612210d4ef0841172e21897ae8b93146c6fb40eb8e6a03aa125c02b049513a6261994283570ab40d5444f822e5f22215c14b32990fbe2df956c8697055cb9141f583ea56f216fd8c705bd0ce649380eb863603ac19c80250032007c01189250f32587219cc91709ba0ce418d879712450ce60758b2913c10cde4f2896513be275c4c6861f070607e437a40eba2360cdc075882f13250cde18d80eb12d508ae0758914844708ac48741b198b6074c48340ef88560e4c1f1847481db0e4c21583e308ed01f603e831b0ebe03b4443896309ba30a2076c78b0f0a279a03ed11b0ebe03ac18d89a300fa1e144b3899e81d70c6c0758789124d03ae18d843f01d63334075831b0fce10fc26e8b8281d703ac41789b281d70c6c3d085c901d603b445583ef20721ab438680ee81db03ac2e486e103620cdc26e8669136a25a481c86ad0e2a1cb4b48870d12ae269c4d5892d1352263c4d6838904521b5c07686fb09d20ce420b8222866f06c418d879f0906323c4dd89d112d2) (q (ReplayFast.packedGroup 6 0x10dc9f09156847b0e5410996de846f006411b823d004d090e00c843b30a5080600c928b32a61dea0c0c53b259505ee29c9670823f05548d28fae80a3014414f8ebb023e41bc156829f20da17e41558f2b054a12f40188e03050e02343ff87f7117e42fc439910720c25a7cba485c51f0a606c314411f85560a7c79582a5097a014475d82ad20da4f1c7c2811f0fee52aa08fd0bf0c920aac14f8f2b054a12f401880511d760a1c04690c728a21ffc1638227084a208c169882d104e093c1c483830c220ab414f8287023e0a1412683e514fd047e0f082010b8a5a7c08f405185560a9414f828732323cac25e8e011bfa090c12482c30c920c5c7c291e10fee42fc863945109861094169882d108a06040bd805120ce3f14c0b9000862f0aac14f82a532323cac156906d058612f418d83168653161c945431b850e0aac14f82a532323cac015808d0fee21cc17796e52cd20aea18bd39520010b0e14f82a532320ab41558f2b050e646483784c1009e41b42fc84bd0056020c9ca9001011a1fdc439979b2cd214e483384cb0b5a545c2c581911f090aeec8c9066849b0a141f5827e84570e044544229852240d2111c297168d087e0aa8cdc8407110c91f40eb82da3e2a06bc36724810256342907c80fb0da41ba847480e705a4b144025a126419c7cc8f4300470a4c16680332781007ea29911f2e59006648b801909ba009200cc01f0636006403e89151246008c3d289250dba33e41b087ac8047007c18d8019122a248c3c98928803f009403e84b70906120425787810f8a1ebc075801f0bce19d4114838b00e60cfc3748203124624a4665841d004611447238b6f0d921c543938763122623f41e288e1121a035c04a402390ba465c43088e101d61074114838b003e01f401287c50f021c1c35286d10ec61934011420380e603ac03e80250f8a006410f4073804a01f43d789290452007c2f380eb004a01f43d787c50f021074111820300e61c7c491891119961062111c2290f0208ac488822311fa2384a1e422381d61074114838b003e179c012807d0f5e1f143c089231996244c3b1943d22d61a9c46e83d1115a24342f5826d044508ae075841d04521e04488838b078645aa114c02500fa1f04492421f8f6e2fec101401f804a01f43d787c5003e248204ac095123d009601297f880e7244c491826d0606243a012c025063601f43df8650804b00640398915004a2472039c07d0dba01ca105c40722d901ce039891c84072434184892283f30a4459e40eb8032245206bc6cf0e0d01ce00c891500fa1ea43ca892312f224a2012c7a71249006603e847f09022dc400c402388fe12044a840198032246200fc4830f7617b200cc0d700fa120c01280190902007c01180eb063607e437f87210862080cb0e820b124601cc3d186c90dba2492105c07d0e421bfc241848101261b2436e89048407080c4b68922840701f40fc9131123610c407587210dfe035c241848100e61b2436e8523124901ce039807d06c2146c17b830708ea0ffc48641f981d60c6c03e89290406248c3c581f8840703ac101896d1239080e18d807d0f1a07e6b1c892481d701f40128019003e008c3e487c30e65035e03e80250032007c011890b01ae172c49480eb124607e43e487c30c4107e603e831b0f1645dc49240eb80fa172c49487c725be0c6c49289170f1a137448e40d7921601f425b8483004a035c8c087c70af6082a06bc90b0f76210406b839b00fa12dc01287b10da9035e25b8483095e0ca418e892c80fb249c19c80d70032007c075807700ca01f4b0f821f04061f2c3e6856b2c561794365824d337e25644e28983133208a40fc822a849b035c00c801f01d601dc1019613123108ae1e9824c8407080c492421f80fa0ce449084830d2a17b2101c20301ae03ac01280230032007cb0e80772c3e149c48d420381ae006400f80eb00f6137403e41b19db61d04762411fa0c2171c83640ebb30e245a04ac2150bb501f603e822b01d60254b1587d4812b01f411597f90362035c3da811e80fb12dc075807d07ee190c1f18023096a0fe40a08ba903620aec04a89270bc6241c8018f2d028e3f1a04ac469067101f607583930576025418b91a300f902560758393057611cc1b9809507d106c606b890b124e03ac06b87b707260aec25b89230eca0c1c216890d17b60fdca21863f0dea09b483d8913079e241c0d880dd0aa624620d3c1d521a1047e485892712460d7449240eb81ae03ac0128019043e0d2425e40eb924e03ac08f81a701ae1edc00c801f0a3201dc1ce83170576080c239842d0ec9080e1fe8354834f006404b80d7023e1e043db8337096e120c23f84af2ff21ef463d8c7f124e248c492891112520f6c66581a70e2e422c7a691070405047e2e280d7057611fc00c811f06aa0a1c161809706fe4a9c830437f85763caa161c0d7023e0d5415d847f0b9217140a283fd04560dfc30f82c31e560a1c15d847f0be9187e08f80d706aa051414385c5057611fc23e82bd1e5617d6830803328250d5625b864306a9047e15d905b07d2047c1edc92712220f6c483411f8576416c5d18bdf06e22104837915917be10c408f43e981ae006400f84af00ee0fa219bc0d7066e14642b5c6df0032007c2fa4519895e0fa6cc384e2866f0cdc06b80250032087c25b863f0576) (ReplayFast.packedGroup 6 0x2a643c58a9c9263011449841f7b19207dc1e383d314f927560f382a9044126aecdd8159029e3f3239bcf2b20c226ac7c2467b887a10e433d43d98b92459a1eacca719e233b43c78c948793274c60c873718e20f2463c43d193aa0f5463a83d119310f561ec83d518dd275660e8c4b07a630aa4e9c43f18da30624e8c0bb008a652c07349cf8a0612ba401c80301492736c8c9000939700fcaf949c9887a52b2223d46f25aa4caa1a5c73d0696111c0b8989b07bd04be097800b0151271e97f923c938b44e474849c392de18fa4e0cacf0f2e2b424dfc5390aad26ee026821e93732a2c05749b78a7e517a1fdc7fd220647fc3fb888502aa05e426383fb2e1126d640d8819102242fca8a499393260df24d9c039125d26c6b058a16935f0d9423949ada81e5aba1fdd40f07f526ae7e29067029e55cca6c48f7858e23da4d4c38d125d269e022835302d2043c67049a582b255248829330934705640a78f5a93431aacc3a499fadba257c3bd8c7a90b7141427e885a933b4c8c33bc67704c1266e2e4915c933314fc0a79510932f1c8c1778865236e42b4907499580760454b52815b2bb206248ed49938072610a465c2af1196057404d43f98986014c1fc448389064294002937c8e4718148db82ad0e4522e625888b90cf526460a7928e931f42fc9ad498d830e0cf24c5c0bb02b64ef24c4c5c925fd261e6f693d4930b11342d381bc930763c4a488fae87f305cc1fc498182e225fe25f85130b2e5aba4bec597142925ee887923a92f34a6c995497782aa653a1f0c34707c125d6b6e86c30a9a1ac42f04973817a02ec2a649718ebe07ea4aec2c112b90e062e483810ead25bea1784ba92db655482d496b8b2e144c60249698b4a042c5854967808a0394c5288a892cb17243ab4963803604ea4b0c36106da099cc11495f86e24564864495d8bae43b24adc605057e2f124acd09922723fa24abc0bb05ee108c02482b106a624f4bf285d12999254e14d829320b525460a78e90929f11940f382d92d3a60cc54a986b04ae12cc9b7474983b61d240ef494d83b6077c3a4833092971a945ea494984b247124a3c35302d242e24a2d1391fa924f6a7492ff2de907a69bd850b0a124efc2eb81e8926f05640a7993520f124d62e2974120f524ce0a294d69263079c497c0bb004d24b60f386ce82070d4c02281e70c220a9492e8c392b6656b41d882ed0d4e0e3459d80f10202040a495c1e715b65d04c998026924b184449249298e7a41ea493c52b1555249626a953a877314fcbdb413f82be0ee409f4015802a5552453c609114d248e11b8bc092434f4c97f491f8c16247a391c01d0e45247e156959c923b0a1c047491b9d665b447bf49199f6e44e481e49179682514248ad27723ae532c17884d5030e00745d74913a9aa41ea488c2b929f9243e14c829520f5105e1e38416921b4d34b83490ba2723eca484c63f276a48f2483c1592911050e2a581428e03014c85f8873014a1c04a28490580ba0bd2114c7750cf5088e111822882870ef40a148f7875207f2470c6112ce923760f383c48907014c24148d3a4023a9a466c2af0c16437cc9848cb855e182c86f8b44918b0a34144907a916314e425d47c78f8e3f1a457d4c51d0122b693c88a9af8e5192453c5450975221e23c883d15190be617c8c5e91071a9c08096a690c31844ac6485f8dc6622242ec4fb2add214612c97472a7121362a3989c908b055caf44841a6523c6a3e6c7cd1f6520f63929071088e416a416c3650d4920ae3c48ae0904f4ca47a14825852e1d040ab9908902714e4a6a4143a8a2431c0b882c717a6050a3efc0fb02851f36a4a902c8f973edc90690348f8f02ec8f190688f8713442f1856b21fd1f063a080432d9a125427d85c5254662223dfc53b28ce611a3ddd20d1d511edeb04905a8f631d048f546fb8df21bec24d47ad89f662223b2c4d12a4a47723b1c58f2db616223a1c60b055a0ed49a98b2c8e67055c5df472d8c1643da392c44332491c8e177827e8e2b055c9364707810e51e2380c171058e4c2a05fc5c90a99006600c80be8deb00646564637803218da36cc01917851b5600c8bd68da300645a146cf80324d02365c01910551a9e00c88508d4b0064c29468b80322092080c019020119de00c999281e30064078467380325a12106c0190419198e00c90fa8ca300648d7462180324fa22bfc0190afd187e00c88cc8beb006433940c9803203222f1c01923e5176e00c93e08b9700648de45c980321c8a2bdc0190e4915ae00c94248aa700648734519803243f2274c0190cc512ee00c84ba81a3006406840278032009a25bc3b105d60a020f4c2bf03d2191225ac0b300be10f40d244afa9e2121a241c8d3271512062a0969688ff17dc31444518c2213a2212c3d30abd107621c918305e91066ba9828287f3204c98043e9850610e455e43dba3ae0074b89991c879f0aacc8e43c58c162d121aec01906ba4f8485643c38e0219da1c5c15920090e26015802f1e110e0e0ac92b287031ac42a6437f8a7e3eba1aec4d123f10d5600c80bb317d0cf60ad964886770cec19e87de869308cc8ac4339a66a4b8a19bc17f098e053c860431b85c654d218bc6eb24ad0b4e3a08bb2827b006405d803f027a50dc0d492db26810b0e3c4878f15c5093e02984c327fa00149f5424d8032))) (q (ReplayFast.packedGroup 6 0x5a7cb298b9e9b1744f462b4d7f82e257f234ec69d290525362389483303a25326bbc03526051f1e7e381610f8d354e04f80109a9f416c39e9070890f140c24345378a0614da4e8c16313a1352e78b951e91fb014c7ca485b90b623f26a0c8532c592a1e56a867d150d34c60b997f097d70b1c0b88bea8ae73ecc2b9902c985f5aa4b4e42f385620bca5dcc6eb0db12756023935c938b053c4e248b5857a401a440c6112bdd1cfe39f88b48e3b151c25d46f985ee6464b3946f7970e11d2330c187067a4e4c0ad83bb09625c6a227c0af0026113a074c247265603a4036465f83ce30bcba3465d8552566c8a4939f13aa2da4219995c8bff0bf41838bb9246516de33085ff10fa197c32e871d0b6e2202330c6f70df21982691c8851a450caebef95f929820caa693ce0f1cc5348e29d97e12829340605381bd058e10fc1984cffa98a39b267ec14f02a2398a67cd05b12a6054c8014cf7808a45244ea83510c3d33ce473814f1f9133c617094c884871bfc1214ced805e5d9a4a7c94f11b132fe14d8ea8973305cc9f89420962332fc5cc8b1099d74b4cb55921a96eb59a42898b7499d3061c9844ce386ee5d62670c3b90f6d3376372923c99b3055c0a88fae99a341348384ccda9aa416a644c171191129ce02491490bae0aa40f38a730439204694c88112eba5242665d4c51cbd332639a8c9b8c166132397c72f1935331e0858f0e9973174c65c4cc38176011c9d592ff316533060f6827e978b5bcc98a431f8546182c02485d722922f1418f92d2997b1c1c43a4cbba4f2561a65cd3bf12dd32d679a84bc99630a6c6374cadac823fba655c5c917fe4514ab74b7d85362df2653d82f31f93296120979c994705c4aec4c9b8e6212ea4e8c35313a1325e3429289059a230441b926699231d04647c5c728a65f5c43784ab2a4132261de980c98f3055c2cd8c7898ff151c8274c7982f23224ccb4a1982d2286263bc53b175d31d685e81dc98e303340134c6fa38612ac5be42538076094c03b45518aa2514a636c5030b46158cb588898825f15040bf812e98d70a3c149907a9433045450c4c5f85264e1c0464c5b88de1f5a625d3cb182e038261dd1110a0651b2617c60b055a4f7a616cc0d11a24454887955294330d4c50c4c2b8eb253a43a94c298a86147224bc49710cd308e28184ac96831d0429f8707108e21d44478b40983b062c0afc15f03b5306e08a95be983314fc5d7470189861c02601c0312c9930060b88500882705642094bfb80fe5aa49ef4b0b96164e7a5f5c80d2a552f7ebff808e97b7483482d4bd9b15e462a5ebd18b27660e0a5eac2ef2f6621920a4c59f098e15040a48bd3936a5cfa00fc5f9003d2afea1b8abe978712fca274bc186de0db403185ca977f265477e4bb7806a2ece28193632329205e0a5978b102e5c0235dc6bb332d2ec61d49728975f1aec8884ba9876a10325d1c15b03b126ee01589ba974350649414b998a5632ca5c9d9191cd12e2691a93de925701244954b8584de12ea5bec15916f92e0e0ac956496fb56a41c14b778d6264ba5b7c5c917fd2db60bc97268693042c9424123a2b20d240914b678a76165c3a0855a96c314ec4bb40e9820a03a25afd66725b92d1eb0796ae968b05ccb9f4b4385265ff25a0c3b92846158259fd4410d77203435d4b3b822a251a59bcff902aa3c82599d73722c2558a598c0332b052cbecc887770e5612ea594c51319cd2a5e393916694ff0ab4305985694f71cf453f41fda6e658c40fe4a3dafee441448343d587aa1e5a1c0c38109750f568b9878e8603329c1ea83010f4e1e5467e430187aa329c651878d193d0bfe51e82ff18760c0217fca9705fe29ea58ac60b0552190a585d14915a31ecccc442f382d20454bce422989aa0bcc114479195a21e4456e878d15c12b4656a8ad10f162b3a572c4d532752b8e258992c87f3052c1fc48b9897222e2111c2f70445237615488dc95bf646476e411f8112047a544c6bf15112af60aa900a942f0d0450b4ab7a21e1ea24ebc4b913ad232ec7288ca83d363140f443178e060c5a20cc4b9083125061b689408183150c06045ef808a17ba55ad7e32ba12a2635a995a870b0f2c1c246cb80ba1b2a35dc0850d7525061bb8a888e0b1c144a04a8bb1da4b62335d769201d145e259866a86030c0453a40c18182145a53fc1592b011abe35786bd0ead29f61b4837904cd29666559047197d0be65ec82f917d513e652c84f89433005485c4a178e6213dc36449df8726086a3cdcb150f3640bc64847a593be2ab23cdccbd19761e0c65c47978f361e5c3cf87a515c51e5e54c8797153528562a18c768f53234488a821a8f3b1e743d4445388a629424f5d2750c3663dc3d38ae493d3443c16149e7943628643cb8a168f472b74570878315bd1e463d1879115c927064e08ad293af1cc4b7c482b952e20ac56f478f93ae1e3c3d2879315c91e3e56e878f15c11e6e56f8add0f362a5a229c45314a51ea63d187a9194927964f28b7d167e0bfc5b049e593ca0c0c1808b3693cb2ccc1858b5e93c72e844f18cf30f4a32624f1c79f0f3a1e5c64b44539482114c52142c3ad8a0b0cc7c8a98871f294c1c78a5093c310f410049438066461a1d7c943075e2e4c5d849df95561e0c55749dd973240bc6798789192d276e30d96c493b35bcc0b749d7952e) (q (ReplayFast.packedGroup 6 0x419a554cf291e2a2edc79343c58c762aa45ad8b9f078a0a2cbfe828b059a13242aa8eca878b0f1475589c511cd2e7e25e8b651cd12d6e4c582cd0b5a12f489c811516b6609c34d8f3b006a140c6bb8f4f1df6219c2d1853f217e53acaf3952a96b73cec281801f1e952aa631d805b1e5644e4830957d1f89281e34d98269217605c744484991ce053c485474396fa416a31dc05b109218ec4c587429383136c25d498b9c0212f23a1c05b109218ec61f87431316419c25e85970992144c4e096691d75270629d887510f24a6445097f70ae2416c3af876120e216c434d874f2fd1262e0299067099202140c085f920d91d0e31d864909465a7c333803d0792173427d88a520e2168c25e9067147a1d8482d853b0992144c2b88e03113a47ec998814f0e863f12452c69b301518ee25e863b1b8a39a231dcf2b059a1924251969f0cce594c79583c9114a16c47a78687131618c431d811517f5262e7a786491e86144c3b08ce72c62319a452c4e70d36443c08a8b0c8793199cb29803d2d3e128c8a1811524224cec03f805d0cee451c9e78363072a2c343bf80df15ae16c40b492710d460b141e4484980b6212425e88a516ca12f4452803103e6092482d98171f89229670095131d75212625e8dc50a7b544c73443c58056281a02dc53d00b60f123c8c5b126310f163c88849002212f4018869f21020f147659811009a423419b8a3d1faa29fc83a43c58b2e14ec34f84c9078a42342898761147a15c483a88a508ca24445f581d6878b045434f85b108e2306c0ef815b25820a8c1f783c490930044844965721011e4625e801100625af489c808521123f5414c853f029e117c048405b8a7a0bdc61f805a8e7f46fcbab44d98a2659b443e88b710ea2274b2a405b808e192402d8b9f09b21f743ef99210d3e192402984bd006221240f982490e7e168c3c8896519a61fdc3f591e1270601a41438241020a5b0c19a8fcd08d6262a4b2caa909ae2cbc3c787a308ca259239fce4f0e7e061483f48498992021476f8d2f1da6168c29d85130ec228f42b88ec5113a0ae443e8b5b0bee2ce44a847df8d3e1f7a3eec5d30a1648f23edc7db26ea1f7226ccb9f008e021432484d91092648425e8c631382124c24a850b22861ddc3a987a49383021463185a3006219243f0824903e61e4426b89c10d0641ec72081851fc52706597878f22e21e8a3c8c79122e62702424c4c90c9216c423888491b160ccc14382c70aaa1f8226ccb9f008e021432486a13242136424984950a16450c3bb87530f4a318a26cc6a1010a192426e84d918c6168c597814d22e227aa3f0c0530992021476d87e11da5318e76f909f2eda425a5cfd1392d7a16b4c1386810d4212f4018873f0b462e7c12481f31fc63f3414c829f14c52e7e0188edb12a217e414c97e68e7f3b7c1248fe68c9f00ac124405b973e379434f84a32a26199cb298115302a59e4586859500fe09749e8805b2d52318c28986672ca6128c327875f0e7d318e7168e0e973f128ca8986672ca60454c0a9679161a1424b4f86491bda4ec48a1837508b61ddcaa281f50a9a12ec26d904d0e7e425a424c5b108e2362ca41464f8cce594c2518649173e32dc657864f2c62318a3f0c5f903011cfe264808500a6144c0c08cb30c9632da29ec2f7187e12f429e873f0fc11f961a18f408fc35af4288473f8a7a5af439f8f431cd25b8429d85971df64d5c1a181711e9e4c542d884b121e91f7e2d884711b160a8c34e473fad7a128c7a18d652dc207d477d453d897a14f439f851122723cec7348f4b17763bea39fc4bd0a2204542648085227216b4a6380530df73d2c77d8f33135617e45a0453d8a7a17a604285e90cab39a47a5976d1e8517a626480852272609c3508f4f1e963bec2d185f90e7214fc424948d117e13eca2597568a7b011c32481152a26128cb4f8667276237b4c0a83392c22450c375965306ea116c3a98777161a07d436184bb09b641347a745119e760cee5db8f4285a353ec3ef858e859f328c77842498992021429f814f31e24d443fb90bf108e195491941f380620214bfb87f700a60cec3fe91030ff645bc43990bf052a056426492332e0e127c03592b900d20b3c16886fb0a22145429485e9049255942b187e50a7a1cfa093c04d099224e43fb90bf01461fec8b78873053217e401880852562606cbcd947b024e07cc3f048f7a17e42ec05488f70255386eb1094529c271d044c880689c1f182c1519663279a4c42702c5a311d916de7f88b651ff913fe27f85070b6d3806ca891109bfb00447654df791a259e407144a18c9e1282503d919140d32fe65f8eb09be7317c8444df18022403a6f6c03d09460ce435b8112935f0a6c048442dad6e10b44d74de7805a013412393a28a33151c28c4de5894659826f0c51b1aad3776b159147243503c6078811c87934adc82683c920fd36f60bc8dbc9bb30bdc323825900760a740f38ceb24360cd419786b707261a2c21693229b9b16a45254dc7897a37165b28f2a9b7b05cc77c47df886e1f7a6d9d3291e5132be65984db195d36c6a028f429327079c14e925906560b5c16a89928657079c14e832a927f3a7c808893f1fe1007e342801e9b5b3a64751801f1d3536a675e8eb71d7250147534da7b01244426d1cf2716ca3c626d0c5410bf22f0a5cfc6670946) (ReplayFast.packedGroup 6 0x9407d8f45035a027c02d818b090a5b845df4025831603ec43f85f9099202143a1809f004921fe0c585f901f61324042854f1e861d0e29d980710fd062e895818a856f05ac15b809a831706b404f80fd0316422222acc5f20bd062e2fc81ad013e016c07e818b01f625943a1899708aa0134015894920be0cdcb0a8fc0932f13240428f391cca3c9c29d946726351d0e79d90810a76165c22a89490e85115622a8eb692cb06b404f805b01f619244b284650562265c0b4980f06a661a4393c7270ea61b9c3728ca6932f0ac423285b10d4230d4c0082d718ad25964b281ad013e03f407d90810a76165c5be907492cb06b404f80fd1e75062e89581ad013e03f484482f3035a027c02d80fd1e76062c83042f3835a027c02d825905e606b404f805b01fa54e2481c4c9010a17e43a08c2281f744ac07d45ffa5121d04b1a44ff859a17e434289030c56580c18994b523324b1a245c033059a1324042931b0aaa17fc402880b10d2232424584ff25d5256e305856b0e3a1d524a7c5f92d65115676685f90d0a11548e18241315525364e2808e929300ac6f945bd820a329207dc0fb035a027c07e85bc81f7027c0d6912b01f503a601680e88df3019437c413d82c204f24a0c031238d2486c618e0e8cc363a43304297852e3242417c03b185904be263812e8fc312fca0d47db981a37da3aac2a932c91b061d6894e8d7b0bdc61045ed89722b8a2f4c691132d125e3608a8883b71acc0ed446f83d64f321f1c69112b50d2e266946884270d944a0418182ae0d2a089c4bf030103ee07d80fd024e044c109821d892e4c12109c2f70996192489c818b2112079c2f6418b8bf22d4c22a8685238617141208a1920e9044e61f812701f603f40c581128327053c4a1418b802213240428649031644e48368fc5260a17e499b418b83ce132c2d6803b140e566c8a482a9304e15ac8388c2d059e10dc568821d043218e4cb283e313b5044e089906081f703f4093821301f63cecc958e6881f703ec6ab98e10bd103ee26585ad007619240f38f3b0bd2062c2a394fb059e0064be080fb0326009c02e846f18e917a60f382f7099619242f48f4b0bdb4524154856b15a256d4cb245e98a06132404285e90a7e3bea2f4c5f92f22309c2e297411e65084e07e82130b7b1294af24213987e03f40938f2b0227192412c96bd099616b401d829d03ce37649618ceb0d421adc35e85bd059e044cb7840fd824e19242f480fd0bda253410986590eaa4c6c4028807253221dc96e966921251d567698c771db51966251969f2422045400d807f167608446358a5c842719240428c3f03b6084c75d906d2eda419a327d61520b5189e4a991e0842701240f3865109465a7c9088115244a006c03f87111676084c1088b0d01be4f7c2d881d30c2a6644351875519a117b6324951314e644e4a8985ed2222201494c862700564b741248fe28c4f3b6c60c8e908bdb3aec3278fc489af2484618435595b227e456640fd8bd203f409342518b921d4a0edc6ab0d621ab42858f34821f59e48878c3081fb0124324831f053a12cc07e832b0bb23774238810f03b6124c26b84dd165e09443c7896508ca074c0ea86830eb2279c8d98fce84a3021463141db8092079c32886490ba217b414e8ddd063e142424781db0efa1f842648250863b2c6407d80e484a32a9c5558aa1155e14ac32c8cce83b70dd416b8a8a821f079c0248651053a03f46ee86271632045c08781db08ca116c5e381cf01ce486c05d8251063a454ca6095f883b7043c0f38a9500c60d5406881db2a7e4da421a95f88c4f123c8598b0d279a043c03180c8865703f42ec81e7053a0c7c02485ad0996609c89c856b0d421d4cc0796f1107e03ec080802700c608c416a832a81fb079c14e804925a630c411082510a12033c06d80dd004e018c1bd80fd27862a2a238c5b108e21a843ed8c348227252461c8465056209640f386270d4e096416a82d7300a42f4089846b03ba1374ad345e9824e19242f4882f129b63fc539482f8bd23d2c4a68085105e19542518b399676006c908494da2723d2c7958c191df520be79584c9010a3d0c29d97911e6517a618f84b30bd113660ad81da8967128c12c95dc85a316c4350894c859f062c2a382d0827f152c09f41f3899202142fc8e1a824f049c02d82cf03e612cc01890171766403a259cff31fe200cc5d941f389b212f401884b3202e3a8402683371f5e1f74750860b1ba6375c5ad81f305462ce480344b38cce13ec80b89a5200e12cc70090008967128c34f8de509ce12cc41785b289b312f45cf84bd09b2021480b901d2eda3a8226cc4c9010a5a7c2e29017203a14ec2cb85f90532014c26c412780b60b3c0938df1201e40045f5c2e32ff92e7e264900f203a0f162818550824f0b3c02d83c5097a049c5adcea116ca400231dd9ab09c1049e09382f7187e00c42658dd70c763a82093d01d1d42049c0f98faf308a401a31dc2491f5e4b04305896e878b132cb4f85c5078a40045a98dd71ba64074a2b989c878b199c27d84a30996379427093b10b2a16ac2648085203a52e42fc88b129190b3e786805b80b618ec1e282ce95535ec483d4551806217e414c85c70aa10b3e55482cf0677262c5cf42cf9552262c79d833b1e36165c29d96e126ae00e408a82ce95532aa483080331766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c018860b0d3e4b0464d80fd0e6a2d2c769462980b6092c26485a50c5212f401894910fee42fc85d8b170ffa440c8ff85a502aa027c371880309961954412c01121111b8e34f86a121123f8c371909f0a06151c399891290071b8c1518c9b1a021cd40bc85630a064202371d0892d0e424a32acc9b137e4b0431b8c9a8c530554b4f866709f61bac25e942928b200c4a4887fd2206158c2ae87350a7212ec26590930d3e326a1e2c3c500b617e412584bd29562504c9b87f71dbe3a445ab8ed30996151cb8243c580b6092c2fc84c9326e169425e94ab05320f144a087ff0fee22fc5ab8629211a420435085ab19a62b3a314c2f70c8e185c01e969f09460ce42e280fb0c523f9c7ee8681306911be9f58fd4883f5b0462542d5921e32fa125c05b004a027c6f8805b0112027c093831f00b60b54124c025203a00940158dd51ba2022404f812703de09241258faf23c2585414d900685ab0094750805b0112027c15a812680b7575402d40c18a92152cad1949a80b7016c16a80c1225a3cea060c41f270a030220fc0c1063e0304264805b05aa1a7c20f860b05464b042378655005a013403296d7058e200c9f246559a9a03f442042d5abaa0b5404f80c100b6013401284c91e1221fc09342d581824e14060809f063e049a060d5d5018109ee3a081570b4a00b49f287ed23f6209437185628183016c01284c904f60b546638f0f1ad2359c2d2912d0e863cf477e895720f6055c9fa80c11e89119e97d929085ab016c233912d05aa3cea233c2d504f6009426480851e1217e402d946f10ce211c29f8faf282a3c2c438808110e60e24a6d8655020a5cbc2338f068cab490c02d4467817651bc43390bf0a5228240a2943923c50b5613d805b00ca009416a8883065b255cb97837b06d2047216ac27b00b61f4c2d2810b083e0194012808511061954060c065013e151c26580bb0092192414e81e72bc22ad449780c106f60de403140c1899648dc10c829d03b6012436c92ff0182018cc2c995905aa486c273846701c20cb458485ab297d220e02d84c90fa6042c2d287431df51f4e0128f0c8f7f4fc4973427b813e016c093912d1e76016c3df809f0992049c08585a50e8601940428efb0caa011c32484cb0a8e12ec25e802d30b605c4b2f843704f6164c08091890a3a2ddc24c47bf80b6132404f8127021616943a18065010a3bec32a809f024e132c2d58547097a00b49f288ef0fd51d0e0a58b9889cf27ec233c9f109ba27da02dc467163e39a42338b1f0e86169402d80250f7e1a7c12c82f70a364b0c27397471936171442a873511251efe233805b090a21423a1c05b08ce2c7c17b851b004a35242738e5c8df7171cbab4673b27241fa288d0bb2b7223da233d5d500b6027c093848508ce10ac25e85111df61466265851888cf027c09385a50a0612f47a581f328a614e429f886d1df6440cc4494d51e650bcec82846680b7016c58f82f705e639946f08d5909cf0964022829d03ce5d1c4c995e124b226a2179c05b163e39a415ac04504b2199c251807f253a036c967425da7f65bcca1b4219899615aa0aec0850f7d016e02d95d51e75016e02d95d51cd103f6265991680b7128c023969f0cce1bac20f95d5004a016c05d80fb2666379434f84b10996326c27396530b661d146b2951a81f71adc2df801925a2589a02dc6670a12128cb4f841f2baa009402d8de50d3e132c64d84e70b661d146b2942c80b71baca2c8047083e450c99986b70b7e03ec14f805b2d3a61ac237825d110623e207dc025099202140b796f117ca032402586fa815361ec1dc409b8e0e2014a40405baaf24fea012c09b015206b404f808900b6009407d8649024902a60d6809f0136022402d802509920ad4054804d0d3e03f4a37886710e242fc040923328b6475207ec025035a027c04d808901fa016c0548065302200ac02680fb21020cdc0ae41aba6ce4cc20aec2f702fa452416b818b2c2a5d1c4d38dab30b102a601281ad013e026c044805b01fa03ec24598111d96140c76980330d3e4b0464d818b0b8a06ac39a848d12a22254b32409b804a03ec04f86490152026c092c0450c160aa4acd914903ce2c2c2198ad10b9e17546ee82f52e8e08641bb837906ca08e4339820d125e02f40678a1711ba2704aa0409b804a06b404f812731ca182c15790df222e026cb31828302ba44ec93896dd119902a601280fb035a132404f874300ca01341798b1f01fa60443e98f3b005e51bc43390bf0a062c7c34f914925820b5416b8b1503160b1c2e28735134e585466280a92b12224c0928d4290ff51bc4c788668e8700941798b1f1cd2122e15a869f04b21a74b61818a85e7009434f81ad013e232c093418b8d3e566c9608a97162904be76a992b20d10096895818b01f606b404f805b03de00941798503025e122c29d85970e8664ac4768e932c2a41ec6358b828e8703ec0c581ad013e016c0f7802505e604bc24585970a061d0c46d88ed02b23f1cb0a907a8e87062c6a9812f8316140c1798025035a027c02d80fb099202146b38e6b1e8a0134017992b28de14ec2cb94eb1e5a219cac48145217e42eca0a85f7053a079c13f828305a20b1c1d48f53015204bc39e81711dfa5f3483d448b813e3b54717848b002241a2179c025031603ec179874300662ecc10e90688e87) (ReplayFast.packedGroup 6 0x2940768c9709424aec0b0816d1f9605cc29f8b3e894300fcac78ec0861b02a405282cd01da1694250851f2b8a4aec251828702da2754c3f907b00fe012c2218241061a43aa28fc0ed0b4a3b6c250c6850942571495d969f0cce128c14381450b8a13ecc3f96770096201487544a1992e582476240a9814a02a479d80a50152128484440a98152076c2ef969f0b8a174433384fb0a12147c2d2805b004a192404f81e704920a94ba38adb319a4f7c97d85f71c8213245a993251a89147e327907b18f239048498e3d0a3d193e64b8b531e65177e05480ed00b600942ef863b808e585415297472e822b6c4b0867114fa174497d859125fe18a605e85ee8bbf3b6c2dbcc971cc6128614993872c0d02a602d804701525a7c8a184a32762199c99985bf094213ec2e285b713163d2a2dbc5a5099217e45a993251df60574c228f428943192404f82c504fe5bc489d8905125d0ace0b99739284e5102124c0bb02c60ed4a388b2d06f60dd415940a981da3b6c02d80ed015217e412484a1326e3a42250c0ed1cd10926a6a821f8a722eba054c2630d7a0b1451d896d192e3b6a052c0a501525a3c10f40a9814a03b402d84c90b4a092475b9063257617e40b0816d1f8202a482d424989420924ae2969f0cce128c108912900fd128602d824925765a7c33384a302c205b489480dd019a416c03f86cb2286451413093cf06c649c40fb42498b4a03b402d84c91d7a17e4c418e8925e6223c67040a5814a016c6ff80ed049235447938e6132ee36ca124c0a500b6192404f8249024b182c154812503ce4f7c26595b512b5092602d84c9049240ac01894910fee182c85f90bb162e3f04250905f0aab132c38e44a18ffa47fc3fb888502aa16940bc89ad2851092602d821f0cce13eca14824908ab37fc1e29977049e36921e2c66709f650a41278fc284930b5c124421f80b603b475d40a58b4a016c6ff80ed099202947968d511e4e39842fc969f0cce13ec28493251de6087c26585471771087e02d84c902ba3ca2052c05b078a016c2d280a5043e418cb0a895320b6581c66a8cb0843f05542d2805b1bfe03b40ed821f1d7a381cb4f86670ba213ec28486c928520864834421f843e5a7c75d42c189962ee210fc5c5137a193a052c5a501da016c10f8455014a0b0222ac4a31d75087e02d821f07890b0683182c11f810f161e2824f1f8d0f162fc99371f890b062fc9936843f169402d82c1014b418c029902b29561fdc43990bf128241c401881550992087c860845502e2132c2a385ab307202942c5905b0a1e128465842c182aa37fc02384950926171437584fb0a1250a483384cb0a8e1b64a6a8e0704f726f482d40ed81da09ec02d8025200103b689680ec84f764ac07641e991ce5ff408f961519f103b6160802503d2016c13d80ed1e12192404f9599078a4f6c0b081250eaa132c45343c5804a07a402d827b0b6d0b0601281e900b609ec7fe931b100a467c0768f0900ca404449f9289057a401213dc27b078a0b045b28554878b0f14160931b100a467c13d81e9004a22d4944901c878b0b0498d8805233e09ec0f4802516ca3fdc94496091fdd0b06012805b03d2400213dc1e901da1f4a0f4c4c903d218a413d931b101247fc1e2863b0582042c55288450bbd18ee1e2827b263620248ff810b1bce18a40f488452b3240d21e2c63b04f64c6c4058835059a18a40f4810b09922a9415e9963078918ee13d810b1bce18a40f484c92082325c55287ca84f709ec314c1e9021603b402d8da31e4e4c6c403880922de47fc036884504825d1c79845dfab32272c7e543c59f96238c7eb427b83d2042c02d84c90b4a1d0c7e0920d20b6055c9fa87bf20a2417a0f4c10b04f607a41e28de70aab448c25e43c584f607a408584c9154a169402d959920b6055c9fa87bf02e2177a0f4c27b021603b41e2931b1bce20248ff8845097a35940f48f32878b09ec076806500b6192404f83c5005a29cc78a43c5821613240768aa500b63bcc13d8c251e520b5e265884c84f70f1413d85552636042c40491ff09922a9442282bd05ad155608584c9154a016c2aa45df9f8a52548334555a402135e0b08fc484f70f1408584d70216016c2648aa50f6e1694085805b0992055c9fa87bf02e21f3413d87c68a3f086436443c5821603b4032805b004a16941e2851f1e961a1464b84e71e66656489797468a3f03b402d8f2a89af379c25e43c581da016c6e342d7b2c63f32124c05b20cd03b602d8025099219bc12480ed1ff90926044809f024e019402d864914e6092215ac44d0669092e265863b09c503b616682e30aa9016e04f805b01da0ad41258dfc81e32b6c0f3804905ee108cba397411256095c2e8801b01e24bfc2f7424b85ae03b415a824b00b64ca4769824f1d2216940aa8d2f00920bdc21180250c92027c14e831f0432177c76d812109ae3b142e289bc866b042c2d2999882430a7c1da94d502c612e4a388283002e048216bc3c5056b092c337805a82430a7c05d94d52fda53a40b183b50972152416b82b32c920a0c1bd812081db01941e2824b004a0ad42d2803b04b20a7490d92c303ce3774428860b0d3e566c6438335296e03b41c9868b00321f24b5f892113ee147cb6988c2878b016c12583c50c52055432a8edb1f623b2a32ac5a502aa0bdc21184bd1a5e)) (q (ReplayFast.packedGroup 6 0x422c323801f2d3e199c2e284fb01da40cc14c85a502aa26f44bb881320b503b6251969f007203ec19c405b80b619bc75d405b80b65314076412f82aa124c26f84fb285250fcc44867281db007c076866f1d9d03b619680a5803e16940aa866f1d8e0a6c4de96070b8a1ff461891030f59016e02d80a50cde3b2a052c699013e108c33780a52c0e048416a40a58cde05542d284cd0fee1ff488180a5247a17144de85db07f602a685f80bb20f24edca28816309726512052c4fb0a1614242ae8539097634bc918405b803e19bc76e4041a956524c7594025a20a581a011d0b30aa9007e052803f21ba02940208023004a02a4281805b257656440a2816124163ebc29f812f003e240c7f7405b8152140c0528041004603b402d80251d461a146d69201057a05140b08e9d06fe240a054c0a50082008c07680250992021405492bb2b2205847d7853f03e64044bc8900483e7008c01280a5257605847d7853f2b8a0a1c02084c9010a5a7c2e29455025f008c012901c81530b3426480851a22344c7518e9f2c123a7494488b7217e22244a785e70152049e66b8fae8153582401f81610176494c9d590eb25fe012c62c93d2814b008c04f812700b619240928025004601040528faf1e1a0b8c0a79387011d029601280230082027c09381e7008a5854497804b1e1a132404282e321d620144059299233e20d4464808f02b2402427f85f925e90106012805b2002008e0119913015201042d280a50a060acc0978efa82bb182c15683b5123e0fa4a6f4141a8564922097c023008202a402d8649013e04946d380230c1615540528f1b006a30ea020c02300b6192404f8125014a140c2d2802300b61324097804101523bcc0a581730a7e5ce444782ad0a21010605285030b4a008c02d804108563bca097c0a500b604bc0a08f15006a611402d80a517663ca20a0c0a52a0e05543fe910310264922097c023014a140c2d2805b0992416c0ab8041025e050428c8f28828305e4b439427014d04be01185a500b60294264860b0aaa3ca40bc853b02ba5a1c32b97ba8083416c0ab95071d5e1ff42e291030ac61ccc39a90710d365bea011c141025e64a409780410b4a029428182b30282008c166805b004a06a47de92bb2b8a00d40a2816d20f6110c63c8fdf0996087c13784bb0a72517a0d4c161257504be0a0802301da01042d280a50a060acc749920d028200fc01180ed00821694052850305663a4c0b0809d00b641ec63c812f0337151c26581f3281905060118041014a169428182b30352050477e81551d5e0c3449a41418352050401180a5090a009404f80bb033641ec1a989d102c65bd4a74972f29c6151c2a4953328e25b4ccc286c902221b9c1be83b32c922d74206419b814a140c2d2803900460104166805b004a192404f83c1088631e41868f451ace35a40cd821f94f229d410ec5ab08f106a602085a5014a140c15980230352087477e41a98046050410f907b014a140c2d28041059a1214012809f02c651c405d803929aa0ed42a38549189659240888b5d03520dd421c8a7914ee489c2d980db0e8d087e02082cd00b60094324809f0782110c16286bd043d066e05d819b05ea0ddc416430d82ae236a10fca5b085a295a0a0c023014a03b4a088e6a8047008c05280410bf203b426485a50a064c9400f8c970282571495d816102da0a9c7da414182820af4cb18e8a82831eec7434023814a01042fc8025099216942818c97264a007c0a0821f00463bec4678b528047008c778421f9f563bd49c394d682830294020830d0a06007c0a084850a3e15bc10f89d08adf61140118f1a8a3f02940208c9716863cca186c53b0d75050605285f9008203b426485a50a064c940a080231cb5050607680410b6e611407685b7014a140c00f961501da397c28f8eac8083016c052830d008203b475e92bb085605847e34041814a140c186804100b60504ae292bb050e05b482d85f90b4a1d04c448897117e5dec31590710d0265f20a0c30d0082132c01f85f900b603b426485a5264a3a240b080bb0a8e02740a081f384e612ea020c56f028a0294076805b25763ae429d850302ae07cc82d80411d4d15be0528503010a132402d85f901da128495d816102da416c90580a500b60a5c2b944a1a90a3ae219dc38d13650c3618680a5090a016c26480a91e5a169428185f9264a3bcc0ae8f290a8e128478a833b02ae3332250c4c90bf24c94779854713a2416c3a09889112e223c45f85f91aa237fc0cd81e713660e3466997b524b10cee14b8ccc82bb13240ae430d81da016c73080a9a8220296054830d13fe029419d9599059a03b401285a50ade5a3c7608e8d088656ea19dc33b09961284ae2969f09465282250c7dd2b3200fc324809f17821284327c4cb114e182c55a883b01fa5e22250c0ed1a5d0ceeb4785a50676144c250433b81da3b4a186c0a900b6192404f8125014a02a41868f3b014a055419d84bc8bbf05e4bb9451f82aa16940bc99972852128440491ff281d12862648179168e665a19dd38718050c3602d8649013e049419d86672d3e1734186898b1e6635946b092ff222253a44048efb11421c3410c8f42861b0cec63c898b1aca3584cbb8f428153029407684c901520c342508ecd257605140b0816d1fae41ec0b9853f0b4a2f4a250c30d0152) (q (ReplayFast.packedGroup 6 0x6417b80ed058a1af49949079088609640a9808f0ffe1ff442c91ff0b4a1d040f98b7d2b6e0f7c29c81713159096678d8f390b4a1d72054c0a904b2087c99f425981da133420c8258829303b483d8019257605842b481490856420a12cc0a901da41ec00c93291e8a5d5484140a981da133420c825901da00641e296710a7216944138b7d01510f16b4f866709f61424b388539078a31ac4bb43c58caa152c99483c484b303b4266825908330a9c0f392010bc6058420c414982e605222efc2f712a60a44731425981da006412c88272c0e50442ef458fac0e0fec83c42598522668a0f9c2f708861d040ab8b4916b21b6c5a840edabda0f0400c85a50b1e19ec0aa80a911aa03b42ed825902e607cc40886bb1dc503b68fb98450cde093c74b40a982aa133400c866f01da0a4c8fb808f0fee0fec76c824f0d2a02a4078467b9e9600642c7882711aa176c33d868b089a283c957881b23f6623c77d468b8216169440e8f008cf7396c73781730ae5195e3378ec88b6f60bc141458f8b4a00642c7866709f6195c0aa85b70cf6093c34546bb90362612345c66709f636d46db9671020614e47de828b2ac919ee149817b82f625da32bc58f0cce13ec2db85a51df65ce4ca3888e8cab16946de86552e7251cc4474655a6523be22dbc5db043d163e00c85b70c1e1954127858e8cab055447384cd23ee195434a824f1fb519560aa861105261a3404746478c2249741a081028c1f00642db98452822183c99490828c1f0554149808f0bbf0fec84045b78b6e3cec2158efa883f058c1da841f2c9116fe0b1803930562afcc1c45b7b08a209a2c7d4111fad15ce0a5988f112226122b7d4491e7515a69948fde883f058c05d861129aa19ec20f451f82162072288d1fb0e82217cc8444ff82e614fc5a284c31369135e1dc8891168913460b98a31028a10fc1fe87d12b76288417e8a328993101c2018a3704562892237ca33143e0c2c51444518d2a1142216c3fb2c0d0fa62d49292878b356c6ae92fa8767110cb9d412185260d22020c01f26523d1a00cc0190082048479583b30856135c95d43b3808244b400c81211e563af489685a508563a240b088d30eba2f6a166c2db0c2261ac2e091088243006402082cd2b9e006400f8f4d008200647a581210b4a3ccc0ab94c505e50486215809f02423bea166d5d5225a007c73685a50856396c6658e6b0eba5904693404180820b341d990612b8a0a1c95d81450b4a007cb4f8667094617140b6850901aa61fc82d807f1952451c58683c5043e41cc8358741321222742ef43c5843216ac5ff960b107a353c649421f89461334861821f27890eee8df943e87670b34020906107760f141d9810b057a416c0ab85a527ea2074cb18fc2878b0ecc833946309790eee02185a5003e0eec75f810b103a3f242aa854702c25034139809c87772354af6883d08f2353c95243b3a6523ae2166c04100323caa020c04100320b321bfc60f0c1a4bfc24c432da7e25142166d5cf1e76007cb278f4c808357542d282cd0032027c732810b00823ce426393f50e86055c77b81211e61010600f8f3f298a399400f8f3f0d323c640168040859b575400c82cd1cd10b563a087390ce50b3616a8019059a042c2d284c30e86176c77d4325a76e223a186d3291ccd0b5600c8826859b4c7c159c01f1e9909762d2801f1e8e39b40bc98868083134447090ce80330064020825d2822418a12ec0190082007c839825d0cce13eca149069049e176c7e3425d803201043378ebc8083027c008824f0032010412e84cd0d32593ca629041006224eca48425d803e4272020c01904b2006402085db01d909663378e9281db4ca43378ed48083007c3378ee08033504412780ed008200647e094c51f6e00c423740ed80820064076824f2c9e369433384fb2d3e1bac21184cd0a12047c91885a5285212ec7e185390a8a559497d82991f6503b612780ec843f1a542d941f3828e042c01592ef1a6103b600c80ec81e319bc74740ed8cde3a42052c57f18f9010600c801f00823f64832801f01da3b3c9f5803110a2410a020c0410cce5a7c211801f0a1202947f2814701e2382497d8219078903c6251825900fe275450640a58082199c27d801f014a3f2408f90330b4a14fc2b440a58cce13ec251969f007a027c9d883390b7e02940b99971099613842718595101e0414192807e814b007c7df8299285225dc7f085390da10106020801f1f9203b475f40418082022400f80a503e6524c69c80f083e7169404487f70ff61ff485d916f220607cc407984b2e72041405b84fb0bdd07ce00f965d1d29010600f80410fee42fcc86801f1fc903ee00f8ed71fc203b608585a5101d01c68b1808e80b7007c3378ed68033016c076801900e203ec26680bb0b4a585482d895316fa581c29c853b0ffe1fdc3fe905f10b242fc8ff818120e216ac3b697350b1d03ee4288071ac9e5a7c2e885c50c8e16940aa89bd20b6380c49e401981da016c32380fb20c21a6426686112a461a64266803901760b6c88482370b82248c2f8801923ce66141dd88f92c4e0e341998071254103ee33384fb0946593ca1493b10aaa419a076c05b003e03b407d885120c903ee323969f0b8a174407d8e09127a16940aa827a81f75a7c2e881db0946096403f89d51c8e0972076c05b003e) (ReplayFast.packedGroup 6 0x5c036801f01f63b1c8969077265241e42a3855502c2503413996a081f706a4038c01700da006417b8071024204bc6358fab02de051c2d2842d0886284c07d821d0151048600c8071002e01b400f812f028e110c09083351dc1048600c806d002e01c409781470886007c55e8c6b011e1ff48ff81810b4a2af404787fd23fe1ffc42c972502e204820c0c01f0b4a0704b92810b02f23b5a0a3c01f0cde3b1a097c06d05650286085859f02f24fb49f781be80e301c400b806d00320acc63580a102a6110c097814703662f7a0a3c153011e1ff48ff801f168a3f92097c08f0ffa47fc00f81b902e63f92050c01f20f901c600b806d00320bdc00f80710142132c2a380390176051c6358abd025e394483d85a52c0e110c3ff87fd10b247fc0c0922f214605c42d5965f0b160ea41de83df07ba1cd41a380e509da32a44d981eb03ce09c40f6905307a20c5c9e78bd0825f007c0a38c6b0072023c3ff87fd117e2164881812f088606ec0b88bde8377597c1d481a18e820f7a097c4cb003e1694a0890772d3e128c09785550b8a1a0423f41479ea23cdc2d287410522055c0d081470ac506860ab8443112e226442c881f07be35fcadb41218e825df463f40a1802e01b400c801f014231ac55e858f024210b484c4121803e169404787fd23fe440c9178179311213ec2818667210901c600b806d0032007c08285a5024201c47a8907b201231ac101960680e3159405d85a5020a06846358abd2c0e47dc03887fd02e247fc8f181c101aa110c33390770ce6140c55941a18b4a3cdc0ab83b3028f13ec28186671e7d048600b806d0032007c09080a181423d42090c5a5002e01b400c801f18d6581c21687fd20f247fc2218abd0381028679b8b6d1e8d005eaf680a100da005c00f80c7003204840a3824f0b4a007c7f48e9523ee042c9fa8feb13ee16ac7f041478b4a007c7a88eff1cda05cc08593f50ae606844fb41218b4a007c00c806d002e031c09081bb049e3fa40a391f711ce05247f58fd9099616ac9e241bb803e3d4477f8173265228c42b981a19e8e16ac7aa4121814201b400b801f018e006417b809f02e2068c20e8121049e051e7f4829317bd048601c83c1003e35b46b58f511dfe15cc29f84c300a60fe4a288f55122e026c1d4867d100a16ac05b85f715aa47ec91382810ed6048497f8b9082433bfca0f8f3e818f052c0aa8efe8143028400b806d0032027c0a3955d2c6e169400f81a1018e3fa477f81211d2906860dd81a0828f028400b806d0032007c088814701aa199c11582430b4a031e0b981450aca041417b8a31047e16ac21f83e707fa19a40d395bb144e288451b841508621c6c1e680c71471090e77f94111fb108fe5188a290b5611347aa880f1fd508ae0508111028e051408285a502e20cb20a3c01700da006400f8147037616940d041bb82e6052c50041a19fd23bfc0aa91f7142616ac7f54147802e0f040368019003e027c0d08415087a10bc21a85a50aca051c2268a870b563d541278fea828f2a1454e871f1201031e42987668143005c1e0806d00320bdc00f809f034605242d280a12aba656451882f50b66288c3c082cb060628e433e8a270456288417d82fd145208fc51940a1803e01b42d2801702920414063814501aa06ec33380a1003e01b42d280170292027c0d18019146228b40a385b28143206485f881b2532029c05084c700023f84c788f46828f007c0a38a2105f6140c51484d11fb1051e1fe83f1080e28a45138a370992590c1d540c78232044400f806d0b4a005c0a4809f0346006417b8a0114621b1c0a385b30492031c1d8826d04ea662451095b5051a2cda063c7810232044401c83c1144e19f451c937504861ef4063840c8493027c0d181490f02051c1e08a230596092459b828d144208ac513867d14720c0e3de87b914520c0c519422ba6e60fac1f983e51472289451b8a2904566374a5e4249854a4874cc683b10296604a00bd20d02c602ec036801905ee027c1a494d5076a12e4b248377244e0a14124801727950dde21c8d8106ee0bd219dc0bb02c6538ca3883b50492592435b81ed244e10e419d4349b08a027c1a4955d02c65b04afb4349b08a183c04f806d00320bdc33385a501b6128c0b185bf0d462a8c3e887c5175107ce0209411003e4ca4842417b894627c20a3cf51028e3fa20a4c17302f23f82076c2d5125101b603680ed00320bdc46a872508f205242d28a92829301b4076801905ee235444384cd09ba18442bf81fa815305bc7d58a0a80db05ec00c80ed01520524036907882f703b40f9817a84b3130c552406d8216646403687f123fe21120f9c4cd083105ee05480ed00320bdc0a4907933620d244134149b2de02a60768019029202a410f932920f23b5422182912ce214e42d281570e821ec42888897100a2164a28990d07be05c45d88e8e815302a4076801905ee1af4162817b078a3b4a0bdc01905ee03b405482c50d7a0524b4f86670dd613ec284932903e605ec7a241f3a0f2171426685a502ae26f432a81f31ab6357491890f90975052605480ed003209640a4932920f23b547648ead052215a63a0815705e7140c647414981da4aec0a48145265241e42d282f3210109660548258878b0bdc04f8179144249ac52d8443085a398a12cc25926523d14a08908284b3)))) (q (q (ReplayFast.packedGroup 6 0x440c803968b02b253da076c029002e1844b3880ed1ba6133434895230cce13bc251969f285a1cac63d40ed8052199cb4f96710a72184427d964f094600f42668017028e087c95d95c52b224f14894856523d215fc0a284e302460a1c03f867f04820b1c340859501da40042b18c41112e409441a905d061d051e01486672d3e1bac3088017028e052400c82e30b8a13342ee84bd203a16ec9ea87ff0fee22fc85f933d218e408416386950cf10526b279000828f00a4333969f0dd659c400b85d1028e3c346eb8dd305c6191c3e196f31f56405c2418fae828f00a4b38969f0cce1bacb278017187e370c3e196f31ffe5b847d740ed81da0b5481240c7848e00b447840298052005c80740c1afb61fda014c4cd00521a442f1853901820abc39694af0b8a1cd459089ce818303040148691099a53149608c9b02424422060c01701824002053c691099a0b6c15191090b82598a014c0a7018e23fc0788029025e013422384bc825f005c75040f1899a0af420c40c7814e005c0788503025e3c1480180c7230a3fb2097c017018103c62668017013e1a6488485e700223974a3784c326c2127a063c01703d23c12053c017014e4aecac881452416407480384bd0a060a5a053c017013e029c01480c197d63c32053c0111e1902764a9983f20b5016e06086368083463c94291a10fed00a600b900080333c3400bc01f002e00a400c80a70082027402d8fe50b4a147cacc87dd003e34d469c864e80b7007c2d2805b021620749948fe0813b00a400c8041013a093c00f866f1d29027600f8eff01e239b2020c0a7008e005c86e80a7002e1f7400c8029003e031cb4f84a331fe199c27d8509013a0104265957f025e05cc0a38455102214fc40d8977130a0a2c82b4147803e35b46b59976825f36e46dd93fe8083007c0209329049e3f8204ec0a7002e00a400c84a3003e027c6f284cb03460272053c0190052029c097801f08563b3c078c10b04b1029e00b968f0052006400f80a71fb2093c79f40a7803e031c473801f08563bfa04ec1491455006600b976b002e006404e84cd0d221814cbc857703f5028609e816e8033005cc8980172ed6005c04e80470fba027c01481a30032181426686912a4602842d984bb17821b0ccba87690f6a4bfc3648a35145a13cc2918a2e813b006400b809b894a431200cc017099a1a443028029003265b4acc84bb22465dac04d997d0aee31f4cba86af0c7d026e266860509761a4436189750b66109ccba4019802e5dac00b801911aa027426686910c0a03c404d863e813b005cbb58017013a0ab4876409d802e006426686910c0a026e2bf8c7a8033005c26686910c0a00a400c809b2d3e199c2848c7b0ed215342f1409b802e00a404d816f0032181434884cd0072639ca9184bb0d8665d43b4876f0a9a25cc27798b301ce029c1c6820d0c7d026e00b809b09460274369413d8d22181487684070c7d026e00b80190052005c26686910c0a1d3cb51863f057e026a097c01f1fb244b474a41218dca16ec2f040fb8b062c62078c6af0afe65d205fc0bf0975029e26686910c0a1b0ccba87af2ed502860b9817901e236f204dc975097501c663d895f295901b626686910c0a321c4cf863e8053005c4ff802880b7007c9948ed6805301b400b82d7005201c412e932900b501c600b806d05ae01b400b8029003e63fcb4f86670b9a174c02080bb0986014c9948e371c6a412c97f815500623224860406d802e14640f98029805227fc00b402980e2005c30284cd097614e431080a102ae01b404d80290c0a133434895230c4219bc694896f276e43b43fb891c8053005c3108605099a12ec29c80a100e2055c036809b0b4a1a44a918e671ab625bc31f8735276e1fac44790cf0ac600a4997409b802e4fd404d830c80db1884333806d09f63584a148e2a8143005c3108605099a12ec29c80712652055c2d280a1289a029c82f8443051e559404787f70ffa21cc8ff98490381029e26686910c0a5dac0fd85b3276e1ebc3fb8c872fee40f2050c0172652055c26686910c0a3ce41929248813705e42d2942907f6026ca4888190002503cae4409b898e1a4485f8885014e15d4163875f069501c600b89ff002e181426684bb0d22548c310809f00e2011c04d8bc112de18fc05090790e9e0062050c5392889026e036947102c63842038c0170c4201c404d90792ed616cca1a828701425ff432b40a19cce44b479c409b80e2005c310809b2ed602765c785b28137131c04d942913760b7204dce63225a3cc2038c017099a1a44310809f00724ca420f907880db181426686912a4625bcb4f40198b665daa00bc01f003201b400b8071013a026c05085a501f63fa428f8ee081f7055c2d2801f0522135c74a912d108a04bc7ec40a1803201b400b8071013a026c00f92bb028a02842d280fb09fe3fa207dc5a50996571414382f709ae03ec25193c53356138a07dc01f1fb215a493440a180e24aec0a2806d0032005c04e809b003e05242d2922f28e6206204dc01f1fa241ec0b985730b4a007c261805307f24ca404d867d20f219cc2fb8ad5099628c42c384ba813b01c401f8161013a066c038803f02c2027407d80190242110c036801f013e169409e8539028e3b840509098828f007c5b687b11dae226440f8844825f144440d412180e2) (q (ReplayFast.packedGroup 6 0x640a1804d005614ec2cb833716fa416c7e2966910c200a443a41439d76005c46b90710b3a1334b4f84a30cce171427184fb0d021ce45b58897111e22fc442862f12a60a643f0817f097a21847e240fb9e86006408080170a76165c0c0805301f63cac6b28d611e9e39a48ca848126ae21d443d8efb02e247ec040880d262a2dac99581430a9213ec65a40fb8b2e14ec2668695098e184428980fb2329060600c81238cce594c251938882030064060c017014f235c34c84cd0c220b6c053910923f217041268284814f1a64266967105b6442436188b923020cca020c04d2cd221d443d9299010220348f091d527520a1ca2d4029a53224e425e401980524224014804100320604053801701821a5409186951d6e3b44149894d0ffe1ff445f9103265a669c2fb85531d19030601480410032060400b80a70b5a11440c480c10201062675b8ed105261a242d18739189231bc6778ec1080e0fcc5cb8c8b12a1048e08087fd2206048c00b41018c4e605c01598f125ba3f0200cc0292112060400b80a711aa01040148189012600641438f1d12a60a4c01d81e718722b6c8f68df905da40e417486a70202231a00cc0290082029c00b85ad03020624308906100321fdc85f870128a219b40b89139022a07640b497b2803315949ea808f126e053c00c8918833714fca1599a68313005cc1380a68303005c04e80a682474234cd3894481f7048c43c40a7805242240538041005203ec84090611d9605268ca937725b903ee01480fa81db03b400b4123914225c42b840a7808200a434c80fb014e60f207dc017210203b6b70853b0b2e3f546009356818f5fdc8828382814f005c34c85950b623b2c8449081211a0134015853b0e720cdc5be95811faa41d40a280bb08ca53a43ed90ef0ef61e3a020cf3b0053005c014804d014e031c07680410292007c0f780fb024621c443d824525d64c3c28384c31146127a020c029014e01040764149af0a1fb489c932b2afa3ef2091c0fb10e200bc026806b28121fb40a2929903024782076c017018e16b404f8029014e00442668123013e004400b9107031203b442440c78052029c0638041029200bc00b97fd18d603ec0b488710301010601782930082562a063c09f002200bc063910703365e8c816419b81da0626438946e81f7200449980fa83030a1cbbc8c6a81f700bc400808123c24e0c92182870b7a31aa076c02f009a200404091e10c4e01ac0f3828719b5029e01480a71e96005c01784511e9e140c89c85a30e723bec29f9588814f00a4053817921c203b4bd18f1a81db00a4281946f10ce21b485f910301da3d0a053c4cd002e029c2d6818103123c54796910110ce21b428180fa8313005c04e80a683030604a628f2c8303005c05385ad00521334a62850328de219c43680fb90e6440caa7850f29f63bcc29f814720e21a549a340a7805213340bc80fb014e1a64a37886710e6130cc2f849e82f35e8c7a240fba98a5e8c79440edaa9a2d9c77d88611e65027634c9826805300a404e8edb01da00a404e8b43002e153c7538da9053203ea0b9c051058904be2048b5681db00a4734809d81da027404f8011025e261c25e414980665ff41458bb3209104be01984cd002e031c2d6812391aa048a04ec0ed320a005c2a78033099a4c3c433886d10e221cc88188012b1602742d688d520e2130c029849d0a1e53eccd38fc4813b005c0199905261e21c4400958b02fa219c439854f232a37ec8168503013a659c0a7811500723f0caec8ad7017606241a7899c81db3d2c00b80ed025e2354c138681097a3d3c14692ac828f1ce4915412f9b6212f2076c4cd1626121c43388731e561a64c3040a79e2a501479440298052029c07694c51d7a140cbfe88db18d621844a840ed814e00a40978b43002e153c019850301da4bac4a9887132e6242a097c033025e562c3fb8873232a3b4a097c0170a9e00cc5d98eb881f7140c076c9c51285029e01480a7099a531400b80ed0b5a23540918611022a0064635882f2a6a463c3fb84fb11de03ec38041238066005c83884c300a6140c98185a310ce23b443991df1f8d03b600b94c50066031c00c8c6b2ff9031e5d99068814f00a400b94c50032254cbfe40299e9639a400b81e7007600644ca94c5005216b446a87591e563bec4d58f331e9e140cc5e853f0b4611142578c990b8a2e2c37b40299e86014c4d5993c803304540228169134e0d4c4a398e701c6321400d96d30dce094c22b974d03ad005e00f8017203e005c266802901da00643028691014e4e144ae84bd1d42031c80040a780321a4430280ed099a005c7508f0d014e4004171868d23c1029e0538019802e407409780170052006404f80ed0c2259c447f90010246130c0268539099a007c0428dd51ba212f4c8c828d26561fb43f987eb10fa20d485f8873276e17ec863849f2a9e1a0434a82cb0592145418a90210bd6112c459412f81da04ba091c8ff2ce218440218bc1054e487c0f3925f24020ba4398813513ae0fb48f882210ce229f42e885d925f6018c50b84ef09e613e200cc017203a005c07680191d4201340918147097a40044bc8938828f00ac30884cd0d3244249db85e70fee4d4449c898302b232b2091c019002e00a40768ea1005659c429c94c52002130c96e87f70ff61ff431d887322de) (ReplayFast.packedGroup 6 0xcc03696bd17663b5a038c06d0032027c0928017091601b60d98019002e007c03880c71ea23b84026802b00da15942618959029e14fcc7887f70ff61ff4439916f2206050a036c019003e031c7a880711dc200ac0268e511caa394c0368e43002e021484c9669189a5b8443a887b020a04340848fe9008e47ec040880d15ae46cc9c1965b27521bbc27d85970a76044c113817103062f142ad871906be16d430140c781ea01c40368019002e007c04f80c701f60704026802b227241bc7238e451fca4b749ce87fb0ffa12f48b7910300c6384c83e40fb8032007c07d906f0292425207dc0190309031e07a8019002e007c06384cb0b5a609c35082cf038200ac7f280fb2141070600c8071030b007c76e40c781ea006400f80c7212a007c00c802b009a005c29d8597066e2df483e8e47030a3f92063c07101ea005c00c801f1a723b5c8ca887523f614ec2cb96e107063a540c28ec680c7269cba3892b0462018a038c06d0032005c00f95130946199cb298071018e005c03680192a26199cb2984fb2d3e1bac251801f013e07040f481eb20d638dc71a81150a1201fcb548659058a2e220f5c0c70382007c00b801900da544cb4f84a30cce13ecb2981e912a61bac1e49225022a1c4403f933b161a08f42ca90b9028a14ecab241e98b8a3d1c79b8f2f022a0a44501807f1eaa451c2d88b0c8383031c00b806d0032544c2518b390791031e03684a3002e544c00c801f018e395484c81f50b2e12047f440c7803e005c00c806d05ee05f425198152a26199cb29969f03821d642598115276258446f69143161a0dd422d87770b2a07d495584bb09b641347aa909b20ae41fc29d80c68383005c03682f702fa128c2598115185e37b2036c06d036744ac00b413d8032007c8ca906a80db01b407a8019002e007c019813d01ea2d0c00b854f0066006400f80850986140c9828bb310ce21b4835910322723f240a7853f128618742b0413d9766239c0a7895881eb006415940719542144c84c406d8032007c845401980325dac0d9806d0032005c04f90c50b621a442d68605099a4eb42f6807101ea04f435799750be20dc4a5640f58c0a1a4426685ad0b624eb403890ed0bda170425185c903824d3c955849112e61014497823701be03d403141c18b6216b426686910c0a01c491e41b380325dac00c80170b6216b434886050c7e13340d9406d8032005c0368691119501b60368019002e5dac34886050b6266720bfc26d22ae29c2036c019002e01b4348982680db0064bb58019099a1a4430280170b6201b40ad816902fe0e0431f417f802e00642d884cd0d2218144cf8019002e01b40ad869102d22372036c019002e16c426686910c0a05fc39d81d500da0704876863f17920ffcc9180e283831a4426686050e76548c0f596dd30ce079411d86750b7607020c4c6e7182d05fe00c86910c0a005c0f4863f21da16c4266817f055a648c4cd80e282ff00643488605002e07a431f806d0b6204540e5818904c605fc8ab94ad08760cf417f809f0e6d05fe00b801900da04540c481cb03d2005c00c869121da29c4136833d0b621e3c131907108de3f9c0bf90968313006400b81e9031107ae2668691008a17546428353042a0f64a5741e98b62076e26686910c0a06ca036d66f00da12920e0c8a90d1e038a036c5b10d221814266952305be01b20dcc5c9055a1d5a036c4cd0d221814036899f21da0ae40dc41bb899a1a44302867521925b620dcc6af32ea3174a5641b398f6257c1004189855243b200cc017225600620a8d9190345051eb3c910f2add048e29f81512fa900a634097be803300a42ed81230032051c0158fe3098611440a7853f31e2427c3fb87fb03121ff20d4d3d3138d0626439916f2206168cb45855c828f048c7a54019803200a400b95131db6048e00b80290bb602740918189005611440a392dd0ffa440c3fd916f0fee21cc3ff88bf05260134942932b097a06a4344933d0b46669c2e28cb12e823f320d4c02b1fce130ca6d968b029e14fc2949564828f051c83841898246005c00c80290bb60274a8984511d763b7c0c0c29312a21ce42d1808f0ffe1ff445f910325fa4cb2091c017003200a42ed809d0b5a06040c481a91e56357c6b18efb0e72168c09184bd0432076c3a98ad2835306247a741a39496294429685270a66291c52496cb13d906262288028830300a400c853d002d051e07d8fc482871274b4599a900d1048e344853f0986013400f828d048e4cac6f787ed0fd60b248fd919f0e0e21cc0a3933d0bf617f424f850509fa4c5a080c6b12ba503ee0a78739166903063a0829b135e46ec3fe84ab22060e0a014c0292126131c07d8029003204040608e3f1c7641b4a869668820300a47a540fb8052424c01480fb0032005c7a581231d7a4654b70853b0b2e21d47499357253205c4b008aa881f70064b278eda805303ec080802920ce050c96e87f70ff6133485f887322de130c30892332a1e4ac49db82c70bce0aec34a95c724a9050e0148ed30032133407d81010052419c00b865900b900a607d802916be006407d80290302050c25e41818526005c02486592ce2079c28985390ca2165c5be8ec510c20a940b48951169d050ec2893d480bb00f425193b106720454908807f00ba098425d839515ae1b0a014c0fb0202))) (q (ReplayFast.packedGroup 6 0x2cca4b805f032e2d5200bc0171345130e00b891a895f005c457449f802e1c52075c01701d5127600b8c64892f005cbd240d9802e0362245c0171b31121e00b8d948907005c6cb4481802e366a23fc0171b1111c600b8e7e88cf005c740445b802e35ea22bc0171f25115600b8f8688a3005c7b8444b802e39d2223c0171af910f600b8d868873005c6c24431802e3e32217c0171eb510b600b8f5c8857005c7b14427802e3d6220fc0171ce1107600b8f568833005c7af4415802e364a204c0171ee90fee00b8e7687f3005c68743f1802e3de21f5c0171eed0f8600b8e7287bf005c7b943dd802e3d9a1ecc0171ed50f4600b8eea879b005c72c43c9802e3d821e2c0171f390ef600b8fa68767005c7c543b1802e3e221d5c0171ed10e3600b8f968707005c7ca4381802e39e21bbc0171f010d7e00b8f8286bb005c7b64359802e3e621a5c0171cf50d2600b8f8e868f005c7cd433d802e3e9219bc0171f410cbe00b8e7c865b005c7d14325802e3e4218fc0171edd0c5e00b8f7e861f005c7be430d802e3d92181c0171d050bf600b8d7885f7005c6c842ed802e3432174c0171b3d0b7e00b8d8285bb005c6c642d7802e363a16ac0171b3900561ac8014859b0b345828c430a6230da166c2cd160614ac61e42cd8a4a148c58342cb84ee009a164ca8f1532148c54842b3854e0abe5588ac70a6227d2153c2a7157614ac4f942a78a4a148c4fe417ba9261ff48ff817a854b14e4a2642a38036004c06f4297803a4eba142c08304ba0242138c2ef0c2212fc289859709aa14ec43988850fc215c40b8875f016a19fc02592f684bb12fc28985970a761fdc3fe88852cda440c3f085710bf617f499899a50abe10a442d94bc84b32cbc673422b852608aa129c0171f09093e00e9398849b144cc4b918a8493137465b424584d6009a121d0bb025508fe39f943e818f185c17b81ad0eb211e441e9295018d03fe35f8545047a03fc2c4423d8a8a1ca425d423b8a7e50acc47421d8d36087211cc6872e61087630582ad2c45030e34d860b2292566c1548b150f662ef43a7874524e20114061821c846f5af4151869f19364b04372847116361a72118d23519821b22115c08f216e5462113d161130903de02380f72859087e807844d211908768a481e70f66009c11c82f4842b0c7c539420d8bf20a6c87242038d5a125a0fdd78d15c210fc8b994d10f2d07ce34f891083d72b6c23341e9964e2e020ecc6851d75075e00b8f9e8383056447541b3a51246fc3d841a1b11246fc94441858a72155cb86418381065884a37417b8b4a47920aec2e3231d0526422923928dd050e1a9804715b65d04ba382a50bb217444b08a7d0d924bfcc51413d810e2d02097d2890e82110c09288bd0482215c1f091f0824b1a149448443106104862eb8109808a33dc02f865c81f7133430882db0d3219e416685c106ba479a07bc50909250176266951300b903b637680e4818f49ec83f40a39dbe47dc75d409faa0e0c6a042c14f32cd01c60aa8b2a80db352c27a405397263caa026c247000d010687681210d25006600c8488803f110c0d04019912a50fa00bc09f003e006403680ed00a601340158017008201c4c8c806b0fda4a64c7893d528123efc0a28159021101c600f8019002e41ba020c0a3002f03b4029806d0032005c00f869f2d7a010484a405380da01c43ee80ed0032005c00f8085018e03ec69a8d391d663afc261805300620a2c04687f70c1642fc4399451093a543c8ca81710a1e179c76b88c7099616b407e88ef27a603da07dc06d00e2005c25186672a2604544529653324205ec07ac9271541031e051808580da01c400c8017003e5af404284a30cce594c55085132129021600b807100da1a7c17b817d010a5af43ee80ed0032007c69c8ed70fbe3acc2cb853b2dc24d5c7728e9502e228f40ad8bc5226e3b1c2e682b929350216036831f00e3006400f8071009a031c07a80fb20ca02149ce9042810b006407d808500d903ee00c801f01ea031c038806d002e1a7cb5e8041210903d60638071009a01b400c801f013e239c0a2814f02b203d409280fb273a3efc084c15d207503ee04f801f003201b406388e702b203d40a28cf302ba416a07ac071018e00aca37887101024e0c1208867217e5ff414388e702b201b400b869f2d7a5b0c83c9689065d031e0368019002e007c06381671e7d031e038804d0032005c00f80c701ea44ac79084471e5d03d605180c780e251bc436910310ce01b400c8017003e1a7cb5e912b1e8e332409740a380da0064042c09f024901c600c8017003e44ac03880a31d9e3acc7368085130e3afa042c019002e44ac00f80851cd9028e038806d0032005c00f809f022a031c07680f52086419447e803109864f543fb90bf014605c42808fd90a7e613c84285ad140e076484881690b4629ec83b40f581da031c00b80710032007c07a913911ce053c7f240f58a0600cc07a92eb10ce21c4439880127aa04f207ac019003e2ecc82540ed802e44ac07a40c7802e01c40368019003e5af406380fb01da421207dc01700da5af434f8019003e00cc28192eb10ce21c485f88010986014c5d9904b2fee41e423289112d26075a063c071002e44ac00c801f1e7e3c845db8f4680e301b400c809f024a006400b912b003e01c47368ecf010b) (q (ReplayFast.packedGroup 6 0xecc4c8835302d211a439a97ad13c9018e03180c18322075a031c191066e018c89c809d25ba1fdc04181912f3614fc20c409d802e06441294063aa26064423884672272544c00b81910896107c29f895107f20bb404184c12f365e443fb83fb1806018c1f040178322005c04e9513065d02760c8851905ee064424e4017832214640f196bd0b5a132c0c8802b30ba0274c138681059e005c15b833d08620ef42d180c0856f075c01595a10765078e0c882b707a2078c008852a83c70644b5e81d70b5a0274c2e8191056e0f442328c1d00ca0cac20c802b0a7e053c19699a70106223c44c81e310025a62295c1910649147e019802b1d95146689583d08323549c2d78191012663ba21dc90d256106460c885af09a60674b7285190ee210ec614858c8a3316bc0c897c12a8e134c65d413da0da41bc7e2905b0bf2130409e45178932129228ad37925b9141e5ff8cdd0eb5141636e87528a030c0c1a5876108cd13fe2cb94ec89fb1cd459844f9a8de314c438907110024b72006c00d0f421e5460a44ed89da001c23344f5899e12e428b823d0b2513cec898ebc89db644c23844ebb2263b6a255c7c10956310226bc4bf29090f8e5b08ed284b3198c267841d02ff05fc1978c832a4e3b4a0c2c60b01fa1a6cb7d874b0c9d05fe19784cf313a320c2678565030a1b5c009817f09ae0964697854903e612646968cb884b3320c12c8c8d1d8907ce25c84cf030e02cc874848f131a09b4320417f8d22198c0ed949b02fe26320c2c565065e07cc1978c83030a135c762825931de165476f853b120e223c4428edd098a1d84289857084b31a7c3408edf0b2e241c44b889b1dba1d843d58eba83e70f8c3314185865e061475d82d903e506160c2832f099e62720c2c32f096206142b28c8309d62e842b28edd1dbe1a1c3b0851304b113ae0c284b109ae15946418b2f0a722e8476e8edf098a1d84289859d0ae24d7c44e84dd25324e8425e89511805135ec898e68830b159426b818507c60f3226bc605099a4eb21f1c6c3004506162b289510d86008c0c28b8f060506161f183e100621a442cc82ad0309008e3488c8305e2008a253d4cb15ca0bc424fc46302d249e424d85b103bd126e23184cf02d249e41a780e305462c8c05895452f59112650a9740885f05c4057804b0225067e0cf9710879b644c1e64429899e0664c49855504f202ca20ec2ef236e02cc00e805f161e542c0d243eb80124c12033c779033e019a1d5cad5155e13745704381828a1fbc0384319975a3284b058c54862f581c88296808473113423d8238862b165c26784cb06b10c3634c8332849b00745c3847504ce493c1fb93f883d31d840f441ffb2823d0a0f1d79b062d06de2e2969f065d058625f824c825f10ec100412589a6229a083d4a90efe019e21d80b2804717c42f6400d97de1e1c5f6400780460cbc30b812f03de058418c830d00ce003400340678b8a446406c400d848e00b4146868528d64332003c31902c204bc1468247024a00b417b802303de098c18686850bf2185c1c096cd223213ec2e290cd116e22ec45e88c1111245bc4109103106e46e400381ff062a00340f184490882019c0db81070ac6157443184a71072196c421438181b211f45264319abaa094a097c16100460c6409783ab07020fac20e83f087d70e04011812f07560c640b08b1f06ee5e5c2134381804604bc1d5831902c20e0458f990f06ee416c0ab85a514110e0609795d5081104be18c8161085204bc1c0996307d60fc21c0c42902c2008c1c0412f8852058401183810852058424d812f07d705241f5412f82c2127c0979795085d04be0978160893710a418c816107e204bc1d84429857a483418c816100460fc41f0841daf2e107218cd5ed0632482c98f84088757112c58f83e086330584011831907030fec1f0812f8522055c0974319876605840ab8291025e64640924161a2560c7a011d5cf2b22058425191190b8a5b3427d92bb028a571414385f90632416c3a0862d117a440c2b085630a7e14ec2ca842700460d7a18cc1610632564425191190b8a5b3427d92bb028a571414390cd117a440c8958381075505b6341832c82c34aec0a2912b02da0584aea84290a06126c1d58faf07ba14fc2ff4429876210b42148376893716942fc8503093613040a0449b884e06842174141810e14fc0a0442989825f1218cc4a322321714b6684fb25760514ae282870c9217e430b95d50632433445e910326d6564421484eb20f110a6251824a8633575425195c5050e16943e0831887031d042b193310b2a556c1ae430d81120e04c8c830c87030cbc25184ec861b126c21483d107020fc418695ed07d50c36186850309ad0c361e8912b06190e061e897612bda0e0489583d887035d841d8828d09821a14035838125760584be1842c89db0c94bb084bc893710a41e884bd09360a3434284eb09f6199c197912b00d60c7a275d12b063e135e2d281a080d700b4027806a893757b41d9406b888620cc0354429a4160f421c8c6e704a1015e350920480ab447c37d400f801e5e82004c513097e140c2cb853b10ce21b44398885111a440c8c5849b0fc215c429a85370ab60024005805500ae10a438b86cd072259b4275884b0b721aa2268c3dd26d60d7a264d6952e110eee1dd9714898f1a5c17284d523ae) (ReplayFast.packedGroup 6 0x5fc765805b002e01040b2970b016a399c72f8e5b19fa5a1c27f888f000a42ecc8f812c816b005cb858c8302fe3b2c4a880b51db23a3c2818e04816b00cc27f40a5899e05fc765801702ca061c36b815b2c9202ecc7480b3089e004c02f84330d4a1bcc6858d0307d634aa02dc0170082059402d8e6706963ab46948d2b02fe029415f90971d960d4c28185a311da3a3c0c386d7027e4e4c5c694cc80b705fc765804100b6346468a816507d6397a02dc17f1d960afc05a81090d221814266809b09d6548c9b690f5079a0bb402d85950501042605a8017030a0bdc32f81bb0c7218cc04984cf191a02fc35c8108837705fc362418582fe05d434f8258816b0afcb768b150d22005c34f865f099e18c413f8093057e56948a48adb16d212dc2a686b926de118c1a681692f5902960208c8316e60f82020c0a51d8a08740b28e69065e133c020815302e901060c2860b0aaa3a440208185002e0e0460187f721761ffc41a864905ee3a840dd83190516133c76f860b089a02d425d41bb9d420a540ba418591f605d40c28c030ffa440c267860b097614e476981bb03f61394c5d86428377010447d8175030a300c3fb828b099e19245978083173a06ec750824f052b0f3c19e424f94ce29bc3299414837705d40c28c030ffa440c0bf96871d95010605281ef049e05d414a8ea1002e05fc765804109d610a2020c3fb08ce0ae4349804103750a5612781750062029414a83fb0606119c15c86930e6a5a542d38155242a5c5c1a586211d210a5612788fb02e9093e17b809b1db906160aa84311d4102d618982c70169029619784cf014a054e12790d6814b02941678031093a3b2c0bf8ea1052a054c0ba80910ffa47fc22184cf078234b46978ed309da182c34d81530b360c5cba2873513863a42052c2cf093a3b2c0bf8ea1052a054c0ba844309d60f040b28d2d1a5e182c0c2855508f202940b78b4889d723cc04d449d859e127427544ed81363b742b284cf165e11e476f833d0ec230ca275cea102a612ae267860b054a12ea24ec1651cd2005c7698c83147a3b7a218c14512a205640c394df1d8910a600b8ed71a6634dc0b283eb1cd90cf604d80a51dbe3a842148ed70b4216cc19e4429813607ec0528edf08523b4c3b08b2f153a582c50e44299d42133c26d834b0b420cf220fd6f7012102960fd863502ca005c7508555014a0ab4054433d9526582c50941fb83f60cf4b2c431986323b7a1e7c2ad0e490cf60b28e69013607ec00b8ea102ea055476f844d063226c492343198d0e3b72140c53b050107ee76f809b1dba05d418c8ea1089a026c34381fb099e2cbc19e85a9248e325219ed11b08f20ffc3d141fb8a0207ea18cc28702fe1b140bf8ecb079a0d2c2ce853b2a5e0a0453f83fa814b06b41568478804b169c0aa80250abd026e0b2809b002e188418c80a10c0a1a44052976a86330cbc391809b002e3a841678155063220f49404319899a655a167c1651cd10a06019895129d90966362832e81370cbc12c809a84ff133c25d41919622594c52c417582ea3a8400b8eb902fe3b2c68e8d1f02ca0fac730417582ca39840ba8ecb0896133c30584bb0a725ab20bac1651cc234846ff844b02423a9c01881911d72182c267815502ea25bc9c881aa82eb0594730815503223ae40ba8e88832306b422584cf0c1612ec29c8dff1a42059473081250aaa150c08f8e890b4a513475b812101fa3a9c01887dd247a1b2427d81ed27a626641438b6924de17ca0b2c19102ca0c64279416584fe05dc0b2912b1d4105960c8841f1d720b3c75f85f9067a09fc88b82870086025c1e78e8902ca0a040ec91c0879f0b3c0c8841f1d723afc26285f904fe4bcc4479593079d107e16781911d7e09fc2148e91010e14fccd680171d42064413f85a508523a441dc83cfabda0a0219ec2cf03220c6475f85f904fe3b2caf6803f050202643a082872f4e482c753431982ee09fa167d96b04fd0a060bb905a84ff064422588ff09d90646c89912b03223a84af695f51d22169429f827f24163ac475481b31d6509fe01f80990322482c1e783e083c7144c4fa419189d657b4762832f051a44ac750991305ee110c0ab8741323a09fc0c887590d460c620c8c32f3226064476582f703de647413f8741099e0a348958ea10b4a078c1318cab181e2b7c0d995f50a7e3a4213fc6851db9078e2d2874108860bdc0f184dd04c632ac6508c1301ae1f9c3e78adf164a33ec29881a083c71d040ab84aa83230a3489585691d4102d629c84b904fe0a0400e83a92efe02d20c0d78328dd030677b85a519d9018e7fe88e71e09005e00b80630a55005e0c8801732260f442d684cb140e5dac16781810a06644c060401780c6005c0c881e308aa0ddc89c84270a061464195c53f029e659c204803312861224a75895310da168c8819071174a15820f1d139032210640c88063064a064489583d103c60a4c15bc14f2691078e0c8806308ae44ac1e8814f0a06115c89580c191b60f4204ec28b1331018e0c8851900c6544c0bf804f013a4e7425e91390dc1018e03181910bb603040c0c14f0831030600b819104a6544c0c880c100560cba060c0c100c6176ca89819103c6060446a830283c70304149808f0ffa440c3fd916f00c6176c0c88419334e0cb434a804f2562384c03482413232))))) (q (q (q (ReplayFast.packedGroup 6 0x416c7619079098a48f42e2945480071d042fc95a10c56000c45b41d98256028c002923d0b8a083445b81d92b4206c60018ed2804b028c002802502ca06c20cfc18b014600140128165033e06c67358d0b1cce398473185f90a7613142ef86852f2247040438ea10cc2396a0cfc18b010605fc019819f036202440ddc15512a205640a9c1531d4106c605180050ffe1fdc45f97a11d724a2483c419f806605fc05180251daa41ec0ac841e831700940c5991d1dc1062ec8e8ec702ca39b40ac80051d7e0a440518ed70a7634cc69b82850b2e00045eb418585de474c26782f10166061c85688e9077d05fe002802518d6254c75e41758a72117a001c0032f4104ae167812b02aa25440ac8ea1065e054e4c68661076a3492095c0251db604ac04180a31da617e427d84c5290904ae095815309f6028c0128ee11dae0a4c5b08ea102ea4cc4447889910e620045ec417588ce34e40b28e6d0cc225420a9c12b09f6028c002802502ca3ae42258d211cc237fc75e8ebf099e17e4262817502a63b2c2a881391d4e05140aa8159008a3a8405d905b030e43bc4d3817e82a7001422584cf1bfe05947308d2102a605140aa81591d4202ec023905b0dae061c877805f02ff113c4a541758146001475c84c5004a3af42fc81651cc225440a9c165000a398404180a3094104e629d84c50bf2020c01993072f4212b4400886701221894246412b82563a84167813909f6028c1f1413f800a3aea095c8d7065e1354167813909f604ac76596d332062b944a1814512a2061c227412b865e04ac69d8d3d0146532c26a820105e2142c284923109760bbc33088e9255504ae051832f09f6009476d812b1da504e60028025050e04e42388ebd23de0a2c7584139850e001414982990c02112a096c43502720692095cb6b04e2223a092ca131526100456940a382ca028c7344109810e623c29f99ac8147005c7508005016a028c149844b12a656c4748853f05323a9c0b2863b2d5a3b2a061c1552691028e06188d5016a005c75080050145030e0028ebb1dba02d400b8ea10186055404787f71d22020c66b40c3865e56c400b8ea1016a00940aa8edd036208aa05ac0251db5001601280051db5026e26790d7003a0b64059827f30d65cf2002c005013602d40618109024a34dc69984c3053200c4142412587b60cba084c09b000a0cbc0b28e6d021224547504109865e133c17280b302e2475c025845881fb00741518131275d030e19784cf042605940a280c31a16342473682e523ae02cc02f80fd1d42055c0a58e631cb64aa4230834f061a164415140fd922a0cba061c32f02aa254475089151a72198205ac09b065e030c05a815502b22544750854f122a3b2c69c89571d8d030e04d816519fd02d6002853b01360cbc267808305b260dca62829d075a17dc69c82170d8259b43508ea1111e49cc772400581360cbc00283db1dad026e0028ed302ca39a4041853b0bf20cbc2679799113a165c21787e080b709249af4005800a0cba02bc4cb00ad001600b82cf1d42016c1c084cb05b2435c059801d02e2066474884e5000a623c2d58ede800b14fc447889921762004095959507520014a53827c80b70b3c02d8c531d95016e16780171d42132c16c80b303320554748817121ae004c012853f00b6165426e85790926125491b84fb26665ce4afc888f0752090a02dc0fb02ca005c75084cb0d4215ac167815521ae004c04980252a06016c76f87390b4e2e6c3a991790dce145a02dc06705b202cc0cc90d7003a004c00d8213033e005c0b7829f30d609f425c883f07ce0fb43b1961b3052039412b913e8083021c11d402580820cbc972832f099e010415494f301fa009410e8d2f333d009607e832f0082452417581750136030c012805b1d4202d41b48d3d1a7208e469540fd808245240ba809b0186009402d8ea10d3602d41b48d3d1a7234ac112844d0ec22a7205ac0b5004a0594733805b1d4239bc2d08175089a026c7368761098a0104acd83a9065e182c13f80c3102e396cad281351cc611e40ab8b80816b010415494f3065e0484765805b0c1609fc01280fd212e042405a85cf0baa5bcc74288e68213016c2d48ea081fb010415494f3065e0484765805b1d4203f42cd80b481fb010415494f3065e0484765959b0752016c750860b04fe173c2ea96f31d223a14a83918d2e0102d602082a90c1602d4197409b8082192404d84eb095d030e020802526e6566a052c60904fd010602084bc804b016c750804102ca132c05283e11cbe182c13f853902a605d40618ea9004a655c75a40c380b63a8402080a5043a030c2d38eb4804b1cf414780248187016c0b28041014a397c1f0860b0aaa3a14748827f0a7220ec0928d171a360ab40618ecb01fa191439a87512e2e1b2444781ed2b0242ec14180052f3d030e02080a500b63a841f0860b02ca397c2aa8e85054a09fa052c4cb02ca02940618d0b1a12182c4ad844904fd030e265895b00b63a840aa80c311ca3b2a061c05b1d4212ac05240b580b63a8413f86450a7213f2052c4cb07f20bb4305895b089212ea02dc041014a0f8402d8649095e026a02dc0a500820f841fc805b060608dc061405b814a119c02d83fb002e0d2c02083e1079a1e043b082a92292566c0fe8433031605d417a828f088a34fc61940a5814a) (q (ReplayFast.packedGroup 6 0x62e00384cf05c2065c059418191f6001a0b6c15902cb00ac2be4161800e133c674415d8bae098a0a9c00705ca0c320a1d01318a6408a081c4dd020657342908aba8207148c2938ab281ef148457c40f193f627bc18589ec81d759ec00340d9800e151c13f819909a651f42c984f50b5610dc92840a7833a147204ec7f9322101fe00384d3311501b6814806c806317a4003401197aa001e0188485000e644c1e88011041a140c00b941102b900c6003991307a2185c20a82d7064a01fc348869f0d3607b4129832d2d3e128c33398ff0b4618c407b84fb097a00c4145899908321554a748359134a0eca03fc00732260f4419282d7082a020c30b807f066e07b4b4f84a30cce63fcae580f709f612f404e84b109960d64b2989a5046e0ecc0a794e908310276003991307a20c94c7f84bd00620b5c20a84a301ee182433384fb2d3e59844b784df04a610642ca809c80ff001cc8983d1099a181403f84a3000a013ca05831f002e22c41ac85972cd2058443a875f23f631ec484407f800e1814266804705ae105424a80f718fa257c3b487730401017614984a8800f001c0eb401f848e0602003c01f07a244ac18f801f07a25754129800700ba007c1e8828d064a15a487080eb25760012003c05d003e0f44003912b2baa094c18f8337051a1694266807f0832052c89a80eb0a22206c4228005036e594434082d280ff007cc4183d080bb007c1e88007066e03c425e401f803e01fc00b80d902a6029c02e40d9803e01fc0eb854f064a01fc08a801f007201940eb80170946199c259964f042e605427d965306724ec4c9086b7161a07d43618103097605b426d819080ff075c18f805d00fe5a7c00f964f0b8a199c27d808302aa0362081c4c3085600c414c899881b30cdc2fc823f09ae0cb402b835880ff0594002405d803e20941928c53003f007c02e807f01b2040cbfe83d88207017400b820c81b30a4c4a9824306ee0f74b0a85030656109a03fc05d003e115c243848b08a2005c1f5834680bb075c00f805d000a00ac18f801700fe0d7c29d85970382416c0b480d90286090a06cc01f00ba00140a9831f00fe00ac00b835f0a76165c0e0905b05fa116c3249597050a05c40a797b1084d01fe00b92dd0fee21ccb34835880bb007c333969f09f6142c2e2805d0e72168c03f83dd05c64cf445e91030206158a03fc66709f65a7c00b82530b8a0a4c501835880bb5a7c2e286670a16128c00f808301b241c41ef8293002e045484b807f2676594c29d84bf0a2651541de84cd00ba09444a38211317a311206cc6670946011c00f80d907ba07f402384a30cce03641ae859706ba14ec17186670a1613ecab28103892e0cec03840d9802e04542d8807f2676594c6278b0c803f007ca088155035a03646ff8455088e0ddc204824329561ff488181bb0cce5a7c27d850912ee040c26840d98376007ca08815503d6115c0c583f103b200c460187ff117e11f406c85a502aa26f4c85822b07621cd41c18695042a0d243b685ab0fb2311c1fe8b94842b0b7c21e8155050907ae00f81ad0cce5a7c27d850b04b207ac124907b12ee0cec11c41eb8b8a142427d85a502aa0a4cb0389770ffe14e445f96710456085416a82e90581007e2d29411049e06ec00f84a30cce5a7c27d85090b8a09640f582932c0e25dc3ff8539117e59c4115833683d7120c24081eb20f509662e2850909f616940aa828f137a2d844bb848309020d1c081c5390581007e0aa81ad0112115c14996070ffe1ff445f885923fe440c08183b12b26007cadb83b906920ea40b88c7f0859040e21c847f2e82040c2e2822b0705093ea088155011211541bb824f000a054c0d8802b099a178c82d85390381093e2238dff0946199cb4f85090b8a07ac13d424988aa0a2c187424385260a64204423b8b46266211cc53f079108de998888f110a13142cb853b0a26135c69185710bee194c67289c119bd08ae14990cc844b0b6ccb091f8842f165418a84e0842b023cab287ff0a7622fc1a383c5219a0d7a106c35905f60b741f5832482bb0f740ae83d883170e348fb845682a7054c0c541fd802e0c7a0bdc15502f5054e19b853b03da17e40a983d1000a020c5e141fb82d21194158835330d2603c168872683db001419b81d7031607b429d821d06860cb20f6c18b000a054c1e881ed064a00ac1d9815902fd07b60a983d10766075c0c58005042a12f4b3397f683b30ddc14583f08377502c002418b82a60f440028359002e0596a05831e82bf1cbc9304153b2260cdc00381d6800b0014197412bb1ea15ec85a40b5817602bc05996490026017c1a084333166252a051c1690b62284a012c18702bd00160b28e69004a054c05a812b2fd60014765851f014602443fe910303165a1c756418b816a001430c8eca827f0bbc8db841d0166007402f94d52e5504ae01297410b8a06ec00293e31d95001605a8083004a028c0028165031604fc0dd812b1dae34dc699825d18063acc0d8c63b02d2050a095c2930256028c0ec84bd1862171486688b7118220040d8809083b317e404180a318061fdcb368ed282a70f040aa815312a1067e37e86df0e220d8491a418b899e04ac05182ef2ce246dc178841d0026007446b849922b222020bfc53b09fd00960c5819f1d96009405a817f010604ac051800503b2) (ReplayFast.packedGroup 6 0x19b42d182f882a75a7c2ed84fb002e054c7a78f0d02ef0104b4f80050b52283c795844d12d203545bd41538bb6005c0028153204200ac9fb898282a700ac2ed801702a601c44c187fd23fe05dcab38fae82ef00ac11d4153808200ac2ed8017023e64443fe91030082176c00b81530b4e50fcaba89990a7265e47e3415384763eba08bc0412d3e176c9d284910a16142400b8263022e06c40b741178082001c00b969f0ce2164453e8b6304c61bd426798b506fe1b242e1823332ba0a8c272800722aa42d2084d26f000d03b67a7909702a64082028d91900a1032602089cc8137010420796b5082101fe0038041310200f402c96172d3e199c1bc807921aa0824064405780823ff41718f088083001c47d818100ae042404d807f000e0bdc0be84cf042607ac00b80410a9e062c08b936e80ff001c17b805702fa133c10981eb0302005c08480410a9e026c0c5936f2da20014015807f01da127cc3b8413094a0244c0a87fd220605da0c5c0070082020c03f96d1000a38647128da11b5503b604d81810082015c2a7810903ea062c1a880ec8317001c00b84cf03ea2cbc0f582f702fa084cb6886c526de1a043818e191c4a022c71440ed808a11ac12b897b074d026e00384cf00ae07ac17b817d002e2e840c5821324f2001c02384cf21ae026c30a8613003612e4076418b800e015c0fa9921008e042400b84cf165e084c0c096d1000a0104015807f06d21aac35a86b904a2153413f85f705b2435c059801b003a062c132819b31de1a040ec83bf04fa0a1c19381e9277a0514c5e91ba83d3005c020808900fe070c0f489dd075e16746aa41e9800e0da496241d9b0aa001a0cdc007039a071c0e598292779062e00382f700ae05f40fd88d881171d8402d8b2880af001c0ff808b099e084c03f96d105b2435c059801d00be015c0b281a503b2095421a969d2bf209940c586a132fe0104044807f0b66408480b816f1f5607a202bc1ff0116060402b819b204103b697f951b01da48f20cdc5f900fe3ebc02080830982066a0ffc08b0212407a045c007099e435c02596d1000a0104015808900fe498c3f69299141e022a0c0c1ff0302005c8494181800e5b440028041005606043fd916f219e40720c0c00703025b440028041005657fc80e41ff8212427400380412da20014c8a901d000e5b4400281810a820d0c0fa909e830301fc7f14177a1024224cd2908c8083001c0bb804103023d2a0a0c14b028107f63829401045a2eaa0cbd7a30a761f9479f4041800e01040fa81972baa042400b807f2da200147a681ff1df507d600385b10fd107ae00384cf19e1078e79897a320f104261ed800681f73c342b78efa8083042402b810901f6078c2fc95d500fe13047868efb00823d3a0f1d5d51e99042608495d51e85062e00384cf00fe062a0ecc007099e01fc25a90b48213001c08482d9000e1594267807f2da242d4059805f04aa06941998331053a44f20cbd5d51e9d0426aea81970d3201fc7868f4d02123bea0cbc6a11e9d0646361827e831742d419980b300be09520b2c367280d05864f1879d02c21e843cc8c9e82c31e7465087a719f5054e01584c881fb00ac0489493071501fe00383db01fa064400e807f02a6055400380fd02a6051489a81573151054e00380fd02a6064400e96d1000a042c03fc00702c21a8426784e50b620bdc211807f032a06040c5821305b2627c10181071bae11741be83330746141c3ea4153800e064400e80fd099e084c2f981610d4213942d882f7084601fc0ca81812da2054c0b2859105b2080c13e80b30662041c098843f08ba1f245778aeb15d22bc41ad86231ca90596c1d800682a7001c0c8801d01fa133c10981610d4213942d882f7084601fc0ca818103160b6414f820302a6041c2838165066610fc22e8e151c82375c8af8e2c82cb004c00d8bdd189e1f520a9c0072da21f9c2c883328287165c29d816481fb5754003815302c21a8426781952da203f40d68591023a11b497440fd81fa0584350807f0302050c2d881b682a7001c07e816100fe0604b68800502a657540a1819728164fcc7a24197800e060403f816101fa054caea81432da2001408584cf1742078a0a1c143032e07ac80c4197800e5b44002804f2cd221d4434819703b23c242fc80830225065e00396d128de00120a9c007030e1e4207ec00702c21a8403f84cf032a062c10996d123ae0b9405983c302e2065c22e84c702a653fccae80fc832f001cb68800505ee146c61f8e170b3e621a0b0c00700fe0584267869923ae00741124161800e065c0c5807f0efa06040b081f506d21aac35a86fd0ea607f42d98e2d0b3a2774c53847683fb001c267818701660c8437e82c283eb001c26781950426065c049818b06fa01fc0b0877d03025b4416c90d70166006c009801d030e627ca8585b30eb225540fe81f5026209f419389da83fb001c26790d7003a0b6485982a10f3507d60038093099e129491b8cc282c3001c0b081771e9d0586003807f2da200140fa8161204107d6c8a909680b71d84289805a83db42547a69915203d07ae7858c53201907668089083322a3cf20a1c1431e21075e8748006832b001c02f8195015d065e00384cf032e4c220e0c5b3036f63bc0034197800e061c03f84cf0b6613920c8d0db000d0296003854b0149))) (q (ReplayFast.packedGroup 6 0x13ec895814507764002089c041008e41bc2fc969f000a013c25e8f2b01064e5480080170226419a086c00700825a7c00284bd005a380c6ff859532263cac91e85090a1613ec30393bf28160a1c13f9001133207cc7e240ed82a60032055c0072fc617cc03090b4804b5a7c00284bd005a011c027802501564e7406ec007099e3d3434286871e963d3ccab8c831e864c9c78640ab80820014c8c8263322655bc89580ab021644a44f640aba03e1a1480e402580820034b4f800504c6646452284dd0df10036020969f000a003437e8a7d004a054402dc0411c05009600380412d3e003453e84cf09ca011c02480250f024e7c35140258082003470180072d3e003426784e5008e00147278e470d363904012920b1ac9009637f8703010605cc96e81750b1100360038047099e1394049969f004a644c34d80ab01ba0484020869b000a098cc8c800d1e9e428452581a3087614a4b3c8c0d0a422bda006c041000a6464131869b00b6005c25e800d1b9a3c3202dc041000a098c00384cf1742646434d84bd001a3d3402d8f42801b043452581a30c7a446c00640dd800e0104267804709ca009434d80ab0d025a7c838906f01ba2e8402d906681bb001c0209071000a005c0ce9001021616a44fb83ab181a628430d40ab800e2cbc07f8066804b0104023969f0156009488b80dd01da41b40208263097a3d2c086c28b147503b6020969f008e02ac012911701ba098c07684bd051a28ea076c04102565a7c02380ab247a036c012911701ba098c25e8f2b20ce144c14c8bce81bb0104002805300a201040418005323241bc25e85f9272a032400b8bcb05750146020991920d900960038041247a13ec02384cf09ca2e749e980ab01265a7c01282c5226a051402880dd0082001454182ba81bb010401280ab058a44ac0038041099e13940498047173a4f4c91e802501560b1489a8051028a036c27d969f04c61a8c3c08005021a1cbc2e4861504fe14e4395854b225203740768137021625ac80c41378082042c7d78087026e13048009791200d04de541901a821b001c26784e50126011c5ce81a881db04dc57f8af507962bca028c007099e03b2012d23d01b602acb4f800500a2009206dc00723120674b2940258082001c1e0923d008e133c2728b9d27a65a7c05582630d461e04049802501b64bfc2e4861504fe1cac08681372c2663ecc5087d6821b001c020969f04c6011c26784e50d461e045258007099e1394b4f800502160434294853318162f8c604841723b22fa209bcb0115f62be457a85671a8261e2095c007247a011c26784e5173a4f4c04980ec81b7001c91e8047099e13945ce93d301261cbc97f40258082001c91e8047099e1394351801708d2009406d82730e5e4aac13f40db800e010402384cf09ca1a8c23495bf0082001c02384cf09ca1a8c234923d173a036c0b4800727a6024c26789890819045e297852917ed01b6020806c819f001c267812a8157001c0558c310092011c26784e5173a024c91d81e727a60d4400380cf026e009c02f92868157001c26780ab022e00740238c3109ca2e7404993d3026f1424285815f25fd02ae02080072d3e19c45b180a132ba045ca66801b008e012461882672eea133c2728b9d012602ac137920b27a6444c13f81370a16276209bc0412d3e02845b1867102ed045e02080072d3e0284133839b0ce22d8ccae8c310092011c26784e5173a024c05790b503ce4f4c110802704de033413f8749026e26e4076c0ff25fd02860038061045e42d2023c00700825a7c02380a101da0bc408b826304ce444c0c380d52302249208bc007323a472408b41739c822d7c7164117800e511c003804701da133c05088d702fa5a7c0038ba12ed600140b98117000d05ce02081a314c264640b9418b9e1a3d0c2d2810b16e904fe020905b02ae3c1207bcaf701ee2bea076c00702fa0284023969f099e46a40038041025e5dac91e850b04a213ecc90800501da276c09f8478825f001c4f0812f0165045eb3c811683030dec1ba81a482fb65ac00340a18c22001c13f80a1099e16c4023841c82ef0104131912f32ba42e2050c0a102a713749d24117af7a126206ac0070c1a0642050c0470b66001c2678047299608044324047800e65ac0038041022e16ac2ed923d2cf21bd400b969f008e1424285849509ba054c0b780d501ba0284aa281770362098a0bbc00731be001c0208017033a0bc42d584cf02ee001c1d3817d246208a41be417d8dfe41347274177883611ec1b492310afe21920a9c007008213742d585db002e133cc5a815302ee06040be841b2d69060602080052002502c7954177800e054c0ce84dd0b5659e42ed801702ee1f9c08e8369246215fc3c7804120e205f650788de82ef001c15191b682a70104003819d05e2133c5b18a7d225e657491882a304fe15e40574117a47a2354003996b0082001cb4f8017022e3274c508479274a12440a9960b07ca0fdc06f8021275d054e003850b022e142437a8007002e05dc3b2842102a505de0208007099e024c20d847b06d2054e1778230822f001c2859679099e054c14390ed04a2045c0bb816113b613a43368775065202ca0bbc041000e0a1c838828b052647bc82a41179e9e001c02084cf0bb6142c0a9828721da094408b9679002e05dc0b089db1e0a) (q (ReplayFast.packedGroup 6 0x113c003424bafba001a124d1b7000d090ec49800684774dbc0034239a552001a11bd71f000d08ceb87800684635a34003422daa06001a115d5fb000d08a6020960a844b0104ab442178082496a10ac7ef000d084e8da8006816302c4003421180821a8a106c0411b7d08260208dc2840701046e0420180823f0a030c061000d017e02f800683ff135400341fb80823cb20fac041200507ce020906883db01047ff41eb80823f120f4c0411aa1076e0208e0683b301046fd41d5808241aa0d4c0411f8d06960208ef283470b9c003419f85de001a0cdc04108e5066602084788323010423d418f808211d20c6c04120c1061e02082c482ef0bac0034175808209820b9c04104cd057e020825e80b30164003415d8082098a0a9c0411e290546020902c828f0104819413780823fb2059c0b3000d02be0578006822f42d400340f78332001a076c187000d036e0c6800681b3063c00340d380823ca2064c0411e5d02ae0208f0480bb0104795405389a6001a024c4cf000d008e02e912b000e017400b800d099e008ca8185b1025e012417880ec80930104003804900ba008ca8185b10d4643a2024c041000e133c02e80170046540c2d8812f001a43a4887803d000a012430b815d0c72014c5f88bf517e61e0c7a740238082017400b803d000a012400680c901563cb409b85cd000e008c33140ab8082001c006803d000a0124064805300ba005c2678ba1091e3d2c2eb815d0ba6320c05584bd03b600b406e40ab808e137405540538082014c2eb8f4a8193001c020800d007a001402480c900a6176430b805d002e133c06c910f025e3d3c06980db09ba09443d140db800e036402e800d221e005c2678ba1091e040cc7740d9808200f400280491e56001c02e85b131de235c006803d000a01240648017099e2e8424785c51e9a3d0c289966910ea467c866830502062f3454840d380821a2479540c9800e010402e8017099e2e84006848f007a0014024811301b202848d6912f2a3a0aba055cbfd180e14942918afd0bca304202ec03d000a0124786920b000e0174cb58041000e034c055800d091e00f400280c904c6133c02e991316ee029c02384dd2286041c006991322862ddc0038041222e0aacc89800d099e494c28385b30a9a12ec0cf826f0faa49fc05940d3800e0104055800d091e00f400280c904c6133c02e991316ee029c02384dd228644d488b85ab028e582caf6996b0eb2019c8269020808f2c7436f85e501ee045c0238bf8814f001c0538ba0815700f400280490156010c78640ab8156482c02e40ab892600f400280491e1a01fe02080072a06003437584cf09c6034c13f84ef322644d4999914300fe02ccc41854d05de092a03fc57902661b0a034c7c504a1017601e800500923c3201ec00700b2128c01e807f00f50126055806900ca003402485d732320362024c007002e133c5d08065001a0364c8c80490bb2036c247805d31de040c2f28151156627cc2948ab082a30544290852513ed0546560852f13e9040e0818ac1156214b4563405d800e003403280d93232012406d848f0bb2005c2678ba10b8a16c426e910f025e094402e82c303aa074c153815113cd0176015909f212e3934724829300ba144c14281519562156456440db800e005c2678ba1001a540c24985950b6213ec1c8910f025e1e9407a8b75212d03660038041002e133c5d0800d01b2036c52280a1228e44bc07a89f081b7001c0208017099e2e84006848f022602848a3912f04ce0e6c58c82a7059213741848ac481b3001c00b84cf1742003406c848f01b6044e5248a470a4214942918a4b13da29442d88c0c81b701040509297228e44bc16640d98082291494b8a5c80d302ac044800d00d2175cc8c80d880d3407403480ab25ba1fec8b79919256101a600380db001a17442ec80ab25ba1fec8b787f710e600ac0448dd71ba6013cb348069202e04142ed86f525fe18a436440db801a1714055805d203d02ae08980ab000e133c00682f122b2036a089c0412002044c09bc007008204dc641906c826f010400b813720ce0104838853b068504de020906e82270104089906e825705a4a9e41138bf2005c0418bcb021f010483340db802e235c09780da81db456406dd5e3000d036602090011e1a4ac4171938c8157010480040478a4a3012012d287000d0036012920b01b203b40129291008e30c406d84fb001a1374055969f000a043c089940b0315043e00380d901da009494880471862036c00684dd00925a7c00284cf0b62043c597812b0f1e42847a781370a26425a09bcac515220c2c21d412b800e01042d884cf039a106c05795470499044e0f68f0d202e144c21d8ac3158a0c2c343864d152240843de8aca81b303b401280471862036c27d800d0b2a005c06c85ab0226283c0958faf1e1a14fc171956482575d04090c04108f21c940544113a4160092076c041004a011c61880db2d3e001402780ed20ce005c06c90011f8a502c0a58f2b32260af409e40ed800e01047018025186213ec00685952d3e0014b348b7510ea042c8fd900122561984795948f1f890096020800d0b2a5a7c002802501da16c42d5900120ce502c0858f2b10ba2dd2086c0070546037cbc380ae81db01040129071008203b40128047001a41bc086906d0226445cab79135050e) (ReplayFast.packedGroup 6 0x297a09ec03f01ce0514006813d1ace236c70f413d84f60034c818093007e2ae4344868502f6039c0a2813d005e236c6b58d7102fe23546ad413d84f60034c818093007e2ae4344868502f6039c0a28d57027a389c01581ab11aa385a01fc03f02f7016401c85ca807f0034073990301260d841b7833f068a00fc02280e5169a07440db403f801a640c1b0836f067e0d1402481a3169a0394009803f015e05c42818d5702f637220d1c0e7225605a400b836106da057413d800d0a06355c70b8de91c16165c51e8247149616c471340e7801a640c1b68361067e0124073912b31ce038c009804500720414057815d03920a44281812384f6024c55c8123148d039e006990306c20dbc19f834501c6039c5a6803880c301840d18116852309ec6ab97f51bd10a260508064823700ec08d822484c73fc4bd18ff284b700bca7642458232089612d8076835326dc0d442198de6341c1f5420580b2046406741b3809214fca24814b02e2518402c80ae834b0e945a641a1872a083c0ae40f986ce03e407986cf00ee081415e414984fe00b4332821082831d849d384dd19cd048e1858a8e8063011c01840fb801a03ea06bc0b104324d62029c00d115500c600b8fab02de050401880d70332014c0d285ab0246042c2d28aec8247005c46a8f10802b0054022806d030e281200ac0e301be32143758015044a01b45024053802e014c02c803904a6098c0cd839b00ed00c60a0803100b2052400681228293092477f412380b2014c0578171002e092478894491e7d00c60a08017001a05247838faf1e123c44091874100623c3a0a4c041001a005c0b78fab034216940a48b7b08863cc20d2c39d16990506006801702de3eac0a0805d034a3c3c7838f090a06182c13f81eb03323c4c39e844516fe06245bc41498292518429f8ef4834b169400b8fab02de017450981a18b5604820a0c0171f5617e40d08063015605040d241a1801a005c0d08f071f5e3c2429f85030bfd06862fc800d03423cc477a8141898205020d0c5a50366068429f85031ded02c60248059016105ce26285992489057e02c8039048a02c2032c06502e50576032815e80f301940ae400580f2001203dc07b000901de03b80048237046c00241118222001208cc1190009096e12d800480eb01d40024115822a001201bc037000900e601c8004807700ec002405980b2001213cc36905a104860d681208207137408140698dce01a2001c29b0005087e10f806283ff07fccba4243b20a3f8a05cc0bb017102d605a8b2e80d7014c035423d8b2e621a033c05300cd03fe02980fe8447088c0314095812a09920f5c05332ad075615782c083772cf40fa41b180a6162203cc05900f101ee02c807a80ef016403b418d82ee5a6a09fc01701ee3eba09ec00d1c4504760068e24807b00f400f97951de1043e0558f0f051a3c0a01ec03d0296007c77841079dee052c78440eb8112236c12e40a787360642027c13f02b20992020c041014e449c0a295f52bda013cc89813c81bb012408386150e5609fa05cc01b01720ac205ac23d00cd029e0be804080d715dc2c085f501650106020806300d65e8c069406b8082005c0558063008e00f4bca81a4808f011c2aa404380921e0434180428083010400b806b03b20b54100814f014e005c0f981d905aa08040a78063090a09ec2818bbb1286075416782ae814f005c0ec82d5040214fc031802f053a663c130408b81da2e8a035d7a300c50106a05808900c601ac03184850082051410a807080d75e8c0f64063801a0632023c0f700a6090c13c80b2808704bc045403d835a047c0a581a4805b182c13f402395262a3c2968a98801b00f40028023001a010c01681eb316e043a016d8830059010e031800d00ba00f4002800d009e44d40a280eb3226010caf6813c808705f4016c06300ba0036006803d000a02d4c8c815d0046018c021807f097a3ccc0169463051201ac06e88d51e85010e1e0803d000a02d4c8c815d004606b4024804304aa628408e8a43074a0e5c2268a51070e28fa021c023007a001405a815d3232634a006d5ed007a02d40ae80053232008c02480431486110c0064043835a0a0413198d2801b00f405a815d000a6464006991302fa010c247804916ee029c83d80950df21374023407f835a0a9c0cc8a428087010c03f849282af59a484b40b5a41600342eb8023007a001403185c51e9602d40d88f32816b169414881570e822114c84881a80c7008c01e81ba80830104031401180820042003c0b5000d0b56330800685a7126c0034107820e001a033c067000d04f6020813c84ff09fc00342d1893e001a167c4a7000d0a5e14b8006830b001c020818485932e8400342c5a6fe001a0d8c04103610b060208d4a857f323400342bd808219da15dc041279d01f6020807c8573263400342b19372001a157c04112a50a9e020883c823f010408f40d78082035a0d3c041034d0a9602087f481df010407742a1808231a214fc04119e90a766418006852b010464e428580822f22140c41b000d09f694f800684f701046ff42738dae001a138d283000d099eaa3800684cb010482d42638082485a130c04120e1097ec38800684bb01041db4259b23a001a12bd47d000d0956c7d800684a763d400342518c3e001a0cec19d000d093ec0f8006849b)))) (q (q (ReplayFast.packedGroup 6 0x35e06b82c282c3012402c81d1015d035e26e8781221e44540208aad0f022344b3c8aaf2aae1e24c8c8be681530aac3c080a881a70aac02487810b6604bc054c0d70451019e0a681e10f02019c05485b30b46035c0b0804101a62a4a0b0c7810b660584070c24d13b5035e8b681b681a700343c082a5054e140c06940a9807e1e040ce82c502de3eac05480b10072093406b823301c2061c3ac82450422009437f81fc81c3012402c80af0f0207fc01685790522276a054c00d0f020104054812101ce0a92033c14d03c209e4c22827b00ce03841388297008211341f44297801a039c78683891f5e52ec0388b3484e30104006868903121134073901083131e0454d878500d62a72070c2ad03c101a600680e72025019e0068781080e1014033870f01c62c8c0c4802d0a09019e3c0827900ce101c13d804913d61e3c31e806901c209c2033c3f30e42019a13dc78100d602c40cf8781049a012402c80af04f607444ed424d8072093213dc04900b202bc01c800d0f02101c202827b052207462bc81d101610a5635586b50ea50a463c083010c7a084213dc6dd0e1e321213cc2790f0216cc006804913d608a436e870f11a245ec20383f306ce038c15182b109e2143213cc0490f0204ba0b0c04900b202c4129816084c758bc4e480b2845308a454e8a9b0f0e2a4a114c22915ce1e8456a42298f121e5456941e5943a282c3c48a1a829b0784024878104520a040cc80a700ba0a141ff839f073a079413c827b0f0216cc00680d500820e3c0a682470b52098a13dc049017242e213cc78103c208a4024819907fe029c1cf81e5224a0854af68a0e84e302bc08b85791709079602480a7073a06641f28281050a08a40f2800d01c62c8c033c23300cd079602480a7073a0e7c14a800d0b66079435f8b232a81093638983a5074601da0b0c0490f0216cc597962f0ef619b4356870b02c1090e024875922ea182c05f41e184860784537424380921e0405ac12f00d7012405a806b0eea06dc36a866d0b0e02ca0ffc049016a01acbb541e18ebe07fc0f08a6909ba29720f0c7850f161e4c0f0410982120074124421981da258c10c4233852e092210cc23301da12c4057420f8056442a100c2e31e1907fe5318a6f0f1a1e543c381e194d6296cb1c8a6c80231a5400841d9801a4222070c01b0026017cc598b4d01c10746137827e834722ac1164193853204da0c8c03b1259059e171810e828301741ea40f381e62d3207ad86d02ea035601c807681a700140cd82e303a1029e1408190810b00fc02482532db602ba02ec281014d014601c811500ed001600b804900a20a74097808500b202bc13981710592034c0b380d501ea01747a18f4f0a260014343814081eb140cca490971c0a3f7206ad09532923d32042c051035a44ac07a4051a25602147a580510326016413980d5056e090c08d803b041d035600b80850346012402c8253006600fc03080d5029e08ec08d817f03e60a2c82441a3843238ca06ac05904e6035412141938a0606b4006804900820744635806101b2068c4558a9e80a3021400698e30326076423e807900a229320ecc085002e012402c80af04e605c4ca48fde83270214c718503035a00fc024806101b2035402081d118d6236c0d1824b028a36dc45640d580920364030803f00b2046c1398db70475034e302869101aa07fa042c0490a06064c0208059015e05c40ec808501a612f40f0945281a7005c89580d2810b07640c9804100b209cc2818017049a08040428150849b01240c9804100b202bc0b8994883b301240c9804100b202bc06d81710162005c01f811b049a0094ca481d8849b064c020811b2416012402c80af01b602c401f81e90049064e28181ad007e01240c9920b049a0164058811b015e036c1388d65004909c60d685030326482c126803b02360a4c107c03300b209cc02482530a06005c01f811500ee028424489430476053c3798daf1a0a00220e3c04900b202bc06d82530076046c058803f001a018401296db0dfa5b4c08a807716320b3410781c701c5064e0c984bc849b066c14981d083c3219c442897e832744ac0c9850328a6219c442828d035a01240e881cb80b2260405741938a06005c01f80490326171c146945310de22fc99e90970b62072c02c80b10072045403b8241014205d415d90f305920da41d1874903c231c458c41cb851a06b48c781ca83a3463c0cd41938a06005c0c98fb9046254a478d41938a06005c8958f1b0526064a0e5d12b0335001601c81150009068e01f800d00925b4c13c823a82270c448ea82c70096045a07ac19b01ce010401680490346463c27d81ab01ea646403c811281eb012406c8061055203d20d5c58504e1068e02480d900c20a1c14584bd01eb068c340829d156e00fc006804911560b241168aab154203d42ca852309ce2a7c12a81cb03a25b4c126837c8347003445581d68337039cbd18f4281b305dc06c80b282f7168c5d340e781ce005c786415d84820414bc0413db08a00c2091d6830635039e00b809397d6010201fc17b007e039c0a2800d3206024c3598361024606dcc89813d002e16c40e88ff522fa0aca09ec36106de2d344f9810b1b92236c6a3412382f60034c818093007e2ae4073827b06da0dac1b0813d036e482c0ae8a4702460c1c0e9819b07fa) (q (ReplayFast.packedGroup 6 0xb0a02ec0a700ba0e7406a411d802a010c02080e7017e045e0a581019dfa0a3477840ef80b20104073815502963bf48708ef080ff1e040358067802a001c021808b00921e04892806703c9007600a8287000e010c0458781003a01b49b883b502ee058c04d40558422070200ec015000e010c04580490f02182c00e80af04a6015200ec287003a0164141804100f264641da807f040101560038015050e182c32280470f0201ac0168049032a010c045800d025a04cc9dc809b0dbe066402a40d3802a001c021808b050e0034024878104ba0a7c305802d031a034c1da82830136007409980ae81a7003400a806301a60a2c79d40d3801a0054021825d053e063401f8061000e0a1c3058645134200b44ba819d06fa1e04035808b1e3201c405282c3224a0e741f383ef050502963c0910e81170a1c0068017000a022c12e829f0c1600b415f89750c89022e006800500c6644caf68223118a4102021c0d3014a0054143803f0092018406c80430dfa022c11d83a30435010e3c0806b000e010c16140d3814a0054143800700921e04069806b0586029c02e89de81a7029400a82870f021ea2052c0070f0201ac02189e881171bf41cc823a8087018400a8287224200fc00680490f020a04022804300ba0e6c00b80050476063c0318d590d6a1ae412582930a9a00b4710404380920a043c08015050e0184084803f001a486c1c980ef014e566c00b80050476386408e87030086388202ac007058500ee140956a800f034c00a828700aa022c00391211e19001e3c0803f002a0a1c030805503ce029406991210092001c02081e900b202c401d80af048a1a9a052c37306ea0d8c0bb822b2cc61d62003c44d002a0a1c02a912101161e04052810103321d64acd802d000e04d4505410180920054143810900aa022c3c095a515b6611428287530dca1ba410d82110281029600a828702121e048a580552242048402a8adb011601243c097472e8201748bc96c90f1d001e0a280492b3600b405295a5268a4d3c42a800681a70054069804101160ad417140d3802a0a1c02a912101161cd4006804900b202bc0b880d300c6015c0aa8985103647ec40897ef020236ac1278e18820300fc06bc04900b202bc01d80b10322091401240d38066012402c80af002a022c39a80d305c6140c2d188ed190204fc0f640d38e6a169c0aa96bb02aa5b9a05fc155044e535a02ac015050e570c02a40b5832606ea02ac015050e042439a80b5017e034c0648153006a140c06b81fb00aa514a06bc02d0a7205ea069c0b50e6a034c0168539097a00d40bd40d3817e02d400a82870212022c39a800d0f0201b40808295021e2dc428180d31e3e3c8406b8b13047d035e0a2814b1de230aca6a83b50dd212e42db40d380c2005401f8049006a007c1468059015e034c0a2814b1dfa00e405d98b30471034e28185a928ba158a05fc0b5017e034c39a8c6c81a700343c0810116e2022c39a801501a662c40b340d3828a1e0408f82150a06168c2d98ab2817f02d4016853900661cd40bd40b581161cd400a800d00921e04031805704ba0a7c226802d015a16a419a8155024a01642d98579015d02b60068f3a81171cd400a8287001a1e0400b8005011602b405a825d02120afc01685391e76018c00a800d051640f48218fb70b46053c2af888f110a144c0b940b58f02005404580ad04961e0400a808b015a00fc006804900c202d400d8013017e1d44016959b182e0fd4c4a40bf95b6036414a875304761b94bba40b58f02005404580ad00c2012406c803f001a02d414a82d3047502d602480af01b61e0400a808b015a2b6c03080d9002e00fc016959b0a9a0fd435c84f725ad02b60028017050e0034024829f0b9245748b394cd04e6090a045c017050e08c498e816b048501f60a78fd480d7012405a4067873e029a00ac06b03c21e040248281050a019c0028063001a44ac054808b0c2e1a24acf80ad002a0f9415c807d0dfa1bfc6ac8dab029e0eba03ec46300920a0401f8061047500568958285031e01f45f0839d05aa528c00a40ada2560124140843f000a018c00b800d028a0ff40e28be1016601440c282c7041e065c79c408b8f0201241408285000a005c006808b038a056c0e780af0036004c0728b23255600b4844408b8f0201241408285015200fc04581c9073a0954057827d042e006c1be83ff07ca04ec056408b800a005c006804901c6022c59192ab036e422431a84ba81530a040e981cd034e0a8c057406b80d6019c00b80490f0204bc1618067002e1e04024812f00d6001403180a9017e4454069882b14a60c2c54d40d38f0202fc00b8049025e20ac3cf8785153902fe35686b10f02005c024812f017e2ab45578789151902fe00b800d046e045c139854d029102a63c0870a80d7019c0f0803f001a01243c0806b0dfa1b748bd81b906c60d94169875880d71e040248067002e0784035820b22da0fcc10c80a9016218f4080826f017d02a6033878103c201ac105916d07e6086400682ab0c7a001484481010d02012400b873500c602fc2fb862b116e2304439880125ba59a479c406b8f02012400b82630f1d019e0f080490f02053403382ab01a601ac054916d0b921d5c36e878e8153034c3c0806b015206740b080410586069406b882b222a0624185879f14a5) (ReplayFast.packedGroup 6 0x6b40329133074217bc05c85ab1156000c62889f080d728fc1858a8080cf0104528830b15b900d6a9a87fb10d645bc015953711ea12240ae87e28013001c001800d054e57b403580731e8235cc6b78f230a0600d40338489308a002484b407380060034a0881ad043d01be0038d75282238a2035c003054e585400182a7000e57b401f800d00ce5044714940b01ad019e003800d1e8206cc780401d8d3606da00cd07b008201e423e9919149a641483a400b8e9a1bc2001c019003a002c0018043800e00340028e29002e425c02482d51fb6053c0218873110a072c02bc007002e055a021c7f7111e4cc427d92ed0092016408a8051015e038c050825e8007001c0068019000a002c714801d007e012421f814502d20b54150907f00061fdcbfb9911208a0164028811b015e02841094003800e0034002907f002e425c04480630086423c0c290910d0a000a021c007001a0014714804920fe036401f806104760d9c00b8243110a018c30b802d0086411402b8067048e07dc039995d08a5019e0038017212e01240e540578e5e49c2021d59b0552275a005c01d003210fc0058043001a00fc002829d0162012402c80af01b6015c0e1808902d201760248017059201440508059015e036c12980b10b620a7401f805d18ae071c6f580dd06d20e8c62d8b6f1631017614e818480af0224031829304ba388408d80248087006400585b1087e00be08a81de801700642d8801d000a003421f804300fa002a008c5972101003e2cb9082801700642d8843f0016077c082801d25da00bc037400b887e0064024800d000a007414e85b100ae05c40218063002e05140b492ed18d61ffc3fb88bf217601740058fd720f64c041e38142801700640068005053a10fc2d88043003a05140b4806325da1ffc45f808900163f2c94481851fb1002e00c8017001a001414e843f0b62010c024801d00ae05c40a2816900c631ac97687ff117e1fdc85d805d0ffa440c3fd916f005656ac005800f0022384c83b40118032007414e8169087e16c402180890021017603190831fa641e49809289075208cc8424057808600ac0318089025607740578c6b29460414025809c808703b426c402f803a0064002806300560a74041800d002e10fc120830511be024434a90890fee422cbd09080803b00648958007003200140068f410b620a740ec801d000e356416a8ef7002e3ce47a085972cd208f443a817123f604ac1dc8f30803b001c0068019000a3d042d880171e7214ec6ac8049087e0164058811500a2072c05782c903be08bc12f85970a2622740a2816918e647ec2128f308033006400e95ed1e19007600e82e3005e003402191e10ff645bc02b93811fe1015e00e82e3005e47843fd916f00325e3c958404f800e003410e9014805f00bc026c00d201d00be017804397d6007201ed0171baa37441f5402f803200bc786401d8032010400e80ab005f00dcac7401d803a07d40318503230a04dc473961500e10076003820d04060984031991303d602ac1f581ec8033001c00c806304c200740f5991303da02ac02797d2803b07d4132801d01560a6c10480410079007613281f50e82010403180372416026404b8137050e051417940198032401c00e8259008600bc0918f0c805f644c0178057009a001c81385ab2035015e00390250b564062026d289269622ea017c5950a7600ba021c00704b200742ca800d200e405480985ab201a14ec021804d20221d0494488bd220657d466c855e809b644c021c007001a007480a85ab201a14ec2ca8019200e3c3402b8b7d02da03f4808873507a61ffc34d88232df62c542e2804d1fe100be017825b07ae2e9a00ec019001a068a00cd00700b200640fc800d003a092401e8ddb1b96377c01986852b4100f604480b1007e0034014818708fa19ac5324029807201641228250803b407402c8049015e05c4058800d1e1a00dc9058099012e006c0af826f028a3ebc05b80b9097614fc0948579102a06dc45f866b0051006e02c8049015e02c401b8099012e09bc09984ba8033401c00a805900920034057817132263c2401885031e1625f4a1d897e802b0b8c0ac8015000e0164024800d015e40540b881eb201a25fc44e889f253221dc5ec401585c6600a009c37106c60192003c015050e570c00a800700860a1c3c080130c1601ac3228019008201e4c8c80a5071d006600e80430026001c00a82870c161914006802d12ea1e04035808b00920164057910f0af201744ed4013803a034c00a82870212001c021808b00ce0514009801b007a02d40198503003206a201ec015000e010c045810f02a603240fd85030b8e08fa00dc04900b202bc0b88015000e010c0458167017e06cc0804013802a010c00e80d3000e022c0208167007a0054069801d00fe06740038043011601040b385a7089a01b401f8049051602fc149999902e237d47de8105015e02cc01288ed0036004c1a7920680ff00540038043011601040b3807f05160a4c8248b331f7901fe02180150082001c045803d02cd019e00e8015050e04240038043011601243c0807f165e026c020816700ce055408b409b802a001c021808b00921e0402e85b301c101fe00a801d01a60a1c084807f002a010c036800701160a1c024878101de02bc129817101360474126805d086e))) (q (ReplayFast.packedGroup 6 0xd4c0108023010a05a4021402b8056002430b800b317a1d64049402b801600ac025819880570104004800f25ba1fdc439800b06a6008401180570109008e0208009001e0a4c01a4021a816003e905800b00ce222c00f400b8016003c010888b01cd008600785ab002e002c46a806f0a1e0082007c0410012003c01192dd2cce022a011c00f001600acb34887510d20122005c0530082482cc8c80790015003e2818041001243840118005001e062a011c04116860022010c2570042010400492dd0fee020c00b940b024e01a2010c0091e1a222c03d80230042021c29f84c1014a17e4191406f80de0024a05813d004202d4b8384c10bf232f2037c0170082002403485151e19019e0cd801e8097001403b4049a8de02b2007d20b09790026004800f3226012408585a5015a51bc436887123fe020403f96cf02e2012c0164049b226066c786829d003d00fe0248066801b00340374011801a0042014c03f005102fe00694a2817b003412e40b98092057a011c00d020d000e0018022816f01240ca4007800e13e205ac00d018102ce02482b0815f001c13040ab801a001cc1840a9801a5b4a053c04904a5009601f8024814b000c95740a1800606f204ec00d1c19026e0038f52812b0034784409380062a6a046c00d08f9022e0069080810b0034003901480ff000c0df407d800e409a03dc00d1ded01de0068007211901d60068e1c80e7000c189406b800e3fea032c00d2069017e0038f22808b00340039044807700348024031800e378a016c049015d00ae0068f38804f001c7aa4021801a3cfa00fc00d000e3d0200cc0071e9d004e0038d74801f001c0068003009200240078017053a001471490970592165c11e851302e22b0454880a9015e099c02f803a801f502c0068093201d00260098041001231ac007800520124d22009c013001e239c00440138082003c002800903e205140158013011a463c3ff87fb09f6208c8b796f501d205547fb401382aa06ea007c007001a012484780132022005c2d89083001e0b24909401380060cd4004c00d2112001400480412416407400f84bc8017000c0eb822d0fa22f9a004c00d1e7a07ec0cd800b0012007c78f400b801a05e479e4009801a482c79e819b027a06cc77e4003800606b402480090026016401c80af001657d48938099241603e4030815f00320ac2005c003035a00240058013008a110c0168049007e018c01c80b100b201940108027017200c4061802900d9019603181db03d20a6cc0140218042004c01c800b00b60354035806501bd01ae009802100b603540588235000606b4004800b008a110c016804900b202bc1298039007e00340b78131032a08e4cae822501ca061c5918bff13a5019e010810d00cb4f2c103405b80720444102402d809201640578039001a07ac05c9913005a636c625811100b60812022c049002601640578039001600240068003035a10fc13280450d36644c0f581d7017200b4c6d8c4b0222081403a885511bd0116009803900b2000c0d68049001602bc1328009008a019403380b9004e02c413b806b02de04cc13f406b8092000c005801300b202bc13281ad001201140328067007202e401381e720f6075450281551e65019e0d6803101ee0554635924a80cb00e40588059007e003402481ad02be061c05d824500c200a40b78fab010a1bf4b698a10808b00e402491270132482c0af80610172006606580cd018a16ac06a817507460c72009c00b000606b400c80650142003403c82890026448402281e706d20e541d0822112ce44cc60f802c80cb006400181ad0016010422180a103420a1c00680790512004c90583690742259c79984fb231e41d200cc007000600240058041088600640068049087e0bfc03b807300ca293c0cf826d012a290483d9913003a07ac01680dd0ce614e40d58a55149219f42b6864b20ea060c79940658006002400580410886006412380652816003401881e280cb0034cbe907924165e8c81a40198082003434d99a10032482c79992dd0ff621aca3790748017002400680032bda0194005804100f2646403386810d3611f4526988d292605543ff87fb106a45bc089988d04ba140c075406780ca002c03c8041000606b421f807700e6019c03e806a80cf001c032800b00f20f0403d838700cd01ee005806500f201dc039843f0006010417f9919009206b41368a4100f603c412a81a480fb0d3c20188df035e06d423780f301e101ae035804080f7002c03b807300060104220843f036a237c2018407147e0e14529407780820c141848a4e80e73184020400b80920164057803901620194004803f001a10fc10e806108fa01cc355874d06ae5eb403b8021019a1a9c384800a80ef00e402c802702be09d4205407380ca0034004821d08fa02c40cf804900b200e400181ad00e60d9c1b48119069e0354642826902c64f4c15885ab007202c402c803f01fe1b2405e82cb107501ce032800d016201840248059015e00e4af6803f000606b40ba871100ee044442780730562535429c8d652d5a3872039c00d00c200fc0248059015e02c401c806502ea01dc42796d300f60214004843f0b56040cc0e4065801200fc0068045043a5d0403280590162091412886ab30310196ba397412c2a0184004821d2bda002400680490006) (q (ReplayFast.packedGroup 5 0xfa005c00d0006055402640018016004c000800d0035002e00580030002003c00694d70ffa440c00c85032d0e3dec80c85c71fe5002e00680010026000c011800b29ae1ff48ff802b02cd002e001800f000200cc00a8503001605fc0f9400b8016003c001819f0532054409c8146802b000c000800f006602443fe91030a065a1c7bd81510b8e07ca008c0b70009003e0238004801b00140048272800b001c0068013001e00142d88011028a02fc234802e802300040098007001a00540078005017a005c0088051022a028c03082bb00b9003e00980010006003c0388015003702f402680198006008c2d28019011d003e007801f000e005400d816519c603d200dc01b0a06463c001401b8026002c00680030002001c00d8015007206742d5806d004a04641a780d507460c7427d92eb10e220044148001011a64141aa401b801e003400a870306d20de437e86ff015205d400d81810b5606c45da8103036d006e0038050802b006c03a80148037000c00280152822375a00ac00b000e00a2009c0890007002c0068009000e004c2d58015006e025c04c920b04d602e403080d1019a035415d81750746000a00ac0090046004c127801701f5004e00a80131e8500560058007001e002401b809904d644ac00d86cf0165004e056802312fe227444f886910ee61f49814001b2260054056800d002a07acc898f430046140c00980010912219c44297728003008c009800108b100560068023002a018c009801d0b2a055400c9506802b00340118013003a165414e801502aa027c00cd16101410056011800d002600742ca81550142206c94c8c03011e0a3c10e800b000e019404e802880270034003829d3226004c0318095009e005401d4013801a004c14e81eb0079004e006829d32263c32006c00b000e01dc002801301120064014800d00610066009801900ee0014a08806a8027002c0038019007200d402f8013005100660038019006e00d200cc00b033e009c305802d036e1a0400c80af0516008405780410ffe20d4039402783de01dc05780ab004e0a2c987887110020102013c077015e026cbb08026808354d403b402d801e01dc002802d0b6500d6005800f033e01dc00299130132084402a826f036e00b62bc827e80571694050402382e2003a010c2c70015007e00480a6801f0024016400b800e02c2004c059000f0024020800b001e007c96e87fb22de001c9c08044800f002400f800b000d007e007800b00820024010805f21c2007a010c0210016010400495ed018d0086005806702fa008489580848043003c005804100120014035976100f9003e007800b0056) (ReplayFast.packedGroup 1 0x1200144988003004600340078001028a002c0aa80073292373a003c00500220024003800d003e003c01c892f0176016c06780d529c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39953 : (runProg 6 (evenMask 217) (s39953,get4 s39953 0) p39953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h46 h52 h72 h74 h85 h99 h102 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s39953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R (R Z7430 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z908,(R (R Z4751 u8 8) u72 72),Z908,Z908⟩,⟨Z1542,Z5388,Z1542,Z1542⟩,⟨(R u37 Z2714 37),(R (R Z6479 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z193 u72 72),Z3665,(R (R Z7759 u52 52) u116 116),(R Z193 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4834 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5676,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2859,Z6746,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z558 91),Z3886,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1208,Z4951,Z1208,Z1208⟩,⟨(R u46 Z2122 46),Z5872,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6931,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z742,(R Z4432 u36 36),Z742,Z742⟩,⟨(R u27 Z1395 27),Z5147,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,Z6128,Z2418,Z2418⟩,⟨Z3264,Z7108,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R (R Z7485 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z934,(R (R Z4769 u8 8) u72 72),Z934,Z934⟩,⟨(R u27 Z1565 27),Z5441,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2766,Z6560,Z2766,Z2766⟩⟩,⟨⟨(R Z321 u8 8),Z3754,(R (R Z7851 u52 52) u116 116),(R Z321 u8 8)⟩,⟨(R u85 Z1124 85),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5748,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u104 Z2905 104),(R (R Z6789 u52 52) u116 116),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z619,(R (R Z4032 u8 8) u72 72),Z619,Z619⟩,⟨Z1236,Z5037,Z1236,Z1236⟩,⟨(R u44 Z2224 44),Z5984,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3132 121),Z6957,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,Z4544,Z771,Z771⟩,⟨(R u91 Z1428 91),Z5181,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2445,Z6166,Z2445,Z2445⟩,⟨Z3280,(R (R Z7168 u52 52) u116 116),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,Z7528,(R u65 Z67 65)⟩,⟨Z989,(R (R Z4787 u8 8) u72 72),Z989,Z989⟩,⟨Z1614,Z5480,Z1614,Z1614⟩,⟨(R Z2802 u102 102),(R (R Z6692 u52 52) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3817,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1140,(R (R Z4876 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z5784 u36 36),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u121 Z2941 121),Z6829,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4160,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5086,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),Z6032,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u46 Z3178 46),Z7000,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z803 u8 8),Z4636,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1500,Z5287,Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z6303,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,Z7333,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7648 u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R Z1037 u116 116),(R (R Z4805 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1643,Z5540,Z1643,Z1643⟩,⟨Z2831,Z6719,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z507 74),Z3860,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1182,(R (R Z4900 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5820,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2975 121),Z6881,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4304,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1378 91),Z5111,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6086 u52 52) u116 116),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3219,Z7065,Z3219,Z3219⟩⟩,⟨⟨Z830,Z4712,Z830,Z830⟩,⟨Z1526,Z5354,Z1526,Z1526⟩,⟨(R Z2591 u116 116),Z6346,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3321,Z7390,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3386,Z7441,(R u1 Z8 1)⟩,⟨Z913,(R (R Z4756 u8 8) u72 72),Z913,Z913⟩,⟨Z1547,Z5394,Z1547,Z1547⟩,⟨(R u101 Z2734 101),Z6488,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,Z3697,(R (R Z7763 u52 52) u116 116),Z247⟩,⟨Z1106,(R (R Z4846 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5700,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2874,Z6767,Z2874,Z2874⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z3984 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1216,Z4972,Z1216,Z1216⟩,⟨(R u74 Z2152 74),Z5954,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z3091,Z6936,Z3091,Z3091⟩⟩,⟨⟨Z753,Z4460,Z753,Z753⟩,⟨(R u27 Z1399 27),Z5159,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2429,Z6132,Z2429,Z2429⟩,⟨Z3268,Z7118,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z35,Z3512,Z7501,Z35⟩,⟨(R u27 Z945 27),(R (R Z4773 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1572 27),Z5452,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2776 u38 38),Z6568,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z326,Z3780,Z326,Z326⟩,⟨(R u85 Z1128 85),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1880 37),Z5752,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),Z6795,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z640,(R (R Z4048 u8 8) u72 72),Z640,Z640⟩,⟨Z1245,Z5066,Z1245,Z1245⟩,⟨(R u44 Z2230 44),Z6010,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3142 121),Z6977,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z775,(R Z4560 u36 36),Z775,Z775⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R u44 Z2454 44),Z6254,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3284,Z7293,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,Z7558,(R u65 Z71 65)⟩,⟨Z1003,(R (R Z4791 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1623,Z5490,Z1623,Z1623⟩,⟨Z2806,(R (R Z6697 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z489 74),Z3824,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1154,(R (R Z4881 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1974 37),Z5796,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2945 121),Z6843,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z674,Z4176,Z674,Z674⟩,⟨Z1329,Z5091,Z1329,Z1329⟩,⟨(R u101 Z2320 101),Z6044,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3193,Z7030,Z3193,Z3193⟩⟩,⟨⟨Z809,Z4664,Z809,Z809⟩,⟨Z1505,Z5308,Z1505,Z1505⟩,⟨(R Z2562 u52 52),Z6310,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3306,Z7341,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3633,Z7679,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1041 u116 116),(R (R Z4809 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1648,Z5584,Z1648,Z1648⟩,⟨Z2839,(R (R Z6727 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z511 74),Z3868,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1187 85),Z4906,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2067 57),Z5837,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2979 121),Z6891,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4328,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1382 91),(R Z5128 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z6092,Z2389,Z2389⟩,⟨Z3239,Z7071,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z866 65),Z4728,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1530,Z5365,Z1530,Z1530⟩,⟨(R u35 Z2606 35),Z6362,(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3341,Z7395,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3443,Z7450,(R (R u1 Z18 1) u33 33)⟩,⟨Z922,(R (R Z4760 u8 8) u72 72),Z922,Z922⟩,⟨Z1551,Z5412,Z1551,Z1551⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6518 u52 52) u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3743,Z7768,(R Z272 u38 38)⟩,⟨Z1110,(R (R Z4851 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1753,(R Z5714 u36 36),Z1753,Z1753⟩,⟨(R u104 Z2888 104),(R (R Z6775 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4000 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1224 u8 8),(R Z5017 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u35 Z2172 35) 44),Z5970,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6944,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z759,Z4500,Z759,Z759⟩,⟨(R u27 Z1404 27),Z5170,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2433,(R (R Z6155 u52 52) u116 116),Z2433,Z2433⟩,⟨Z3272,(R (R Z7133 u52 52) u116 116),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z7509,(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R (R Z4777 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),Z5462,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2780,Z6678,Z2780,Z2780⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3787,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1132,(R (R Z4868 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1895 101),(R Z5763 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2933 121),Z6803,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,Z4092,Z647,Z647⟩,⟨(R Z1251 u72 72),Z5073,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2239 44),Z6018,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3150 121),Z6982,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z783,(R Z4580 u36 36),Z783,Z783⟩,⟨(R u85 Z1475 85),Z5190,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u104 Z2481 104),(R (R Z6278 u52 52) u116 116),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3294,Z7304,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3593,(R (R Z7563 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z1016,(R (R Z4796 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1628,Z5498,Z1628,Z1628⟩,⟨Z2815,Z6702,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z496 74),Z3833,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1168,(R (R Z4886 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 Z1998 101),Z5809,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2949 57),Z6847,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4256,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u74 Z1347 74),Z5095,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u46 Z2339 46),Z6056,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3202,Z7034,Z3202,Z3202⟩⟩,⟨⟨Z816,Z4680,Z816,Z816⟩,⟨Z1511,Z5320,Z1511,Z1511⟩,⟨Z2577,(R (R Z6333 u52 52) u116 116),Z2577,Z2577⟩,⟨Z3310,Z7351,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z176,Z3641,(R (R Z7684 u52 52) u116 116),Z176⟩,⟨(R u85 Z1073 85),(R (R Z4813 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1652,Z5606,Z1652,Z1652⟩,⟨Z2850,Z6732,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z3876,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1193,Z4919,Z1193,Z1193⟩,⟨(R u121 Z2100 121),Z5849,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2998,Z6918,Z2998,Z2998⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R u91 Z1387 91),Z5134,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,Z6098,Z2403,Z2403⟩,⟨Z3247,Z7079,Z3247,Z3247⟩⟩,⟨⟨Z884,(R (R (R Z4741 u8 8) u36 36) u72 72),Z884,Z884⟩,⟨Z1534,(R Z5379 u36 36),Z1534,Z1534⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6388 u52 52) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3355,Z7401,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,Z7480,(R u65 Z23 65)⟩,⟨Z930,(R (R Z4765 u8 8) u72 72),Z930,Z930⟩,⟨(R u27 Z1558 27),Z5431,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2758,Z6552,Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3749,Z7846,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1114,(R (R Z4856 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1763 u102 102),Z5736,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u104 Z2895 104),Z6779,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4016 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1229,Z5022,Z1229,Z1229⟩,⟨(R (R Z2217 u99 99) u108 108),Z5975,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 Z3110 57),Z6949,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z765,Z4528,Z765,Z765⟩,⟨(R u91 Z1424 91),Z5175,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2438 46),Z6159,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3276,(R (R Z7163 u52 52) u116 116),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3563,Z7519,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z979 91),(R (R Z4783 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1596 91),Z5474,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2790,Z6688,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3811,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1136,(R (R Z4872 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1901 101),(R Z5771 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2937 121),Z6824,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,Z4128,Z660,Z660⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5079,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,Z6024,Z2276,Z2276⟩,⟨(R u46 Z3172 46),Z6996,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z798 u8 8),Z4596,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1483,Z5233,Z1483,Z1483⟩,⟨(R u57 Z2499 57),Z6286,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3298,Z7315,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3603,Z7633,(R u65 Z115 65)⟩,⟨Z1027,(R (R Z4801 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1636,Z5510,Z1636,Z1636⟩,⟨Z2824,Z6713,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z500 74),Z3841,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1177 85),(R (R Z4891 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 Z2043 104),Z5814,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u57 Z2953 57),Z6877,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4288,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u74 Z1353 74),Z5100,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 Z2348 46),Z6064,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3208 u110 110),Z7056,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z825 u72 72),Z4696,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1518,Z5333,Z1518,Z1518⟩,⟨Z2587,Z6338,Z2587,Z2587⟩,⟨Z3314,Z7360,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3647,(R (R Z7723 u52 52) u116 116),(R Z189 u72 72)⟩,⟨(R u85 Z1083 85),(R (R Z4819 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1656,Z5661,Z1656,Z1656⟩,⟨Z2855,Z6738,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1202,Z4944,Z1202,Z1202⟩,⟨Z2112,Z5866,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6927,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,Z4412,Z733,Z733⟩,⟨(R u91 Z1391 91),Z5139,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,Z6121,Z2412,Z2412⟩,⟨Z3259,Z7085,Z3259,Z3259⟩⟩,⟨⟨Z898,(R (R Z4745 u8 8) u72 72),Z898,Z898⟩,⟨Z1538,Z5383,Z1538,Z1538⟩,⟨(R u37 Z2703 37),Z6456,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3373,Z7409,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7431,(R u1 Z4 1)⟩,⟨Z909,(R (R Z4752 u8 8) u72 72),Z909,Z909⟩,⟨Z1543,Z5389,Z1543,Z1543⟩,⟨(R Z2722 u21 21),(R (R Z6480 u52 52) u116 116),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3666,Z7760,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4836 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5677,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2861,Z6747,Z2861,Z2861⟩⟩,⟨⟨Z560,Z3891,Z560,Z560⟩,⟨Z1210,Z4957,Z1210,Z1210⟩,⟨(R u46 (R u44 Z2128 44) 46),Z5874,(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6932,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z744,Z4444,Z744,Z744⟩,⟨(R u27 Z1396 27),(R Z5151 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,Z6129,Z2420,Z2420⟩,⟨Z3265,Z7113,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7486,(R u65 Z32 65)⟩,⟨Z935,(R (R Z4770 u8 8) u72 72),Z935,Z935⟩,⟨(R u27 Z1566 27),Z5442,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2768,Z6562,Z2768,Z2768⟩⟩,⟨⟨(R Z322 u8 8),Z3756,Z7852,(R Z322 u8 8)⟩,⟨(R u85 Z1125 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 Z1857 104),Z5749,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2907 u116 116),Z6790,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z621,(R (R Z4036 u8 8) u72 72),Z621,Z621⟩,⟨Z1238,Z5039,Z1238,Z1238⟩,⟨(R u44 Z2226 44),Z5986,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3136 121),Z6958,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,Z4548,Z772,Z772⟩,⟨(R u91 Z1429 91),Z5182,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6234,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3281,(R (R Z7169 u52 52) u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7529,(R u65 Z68 65)⟩,⟨Z992,(R (R Z4788 u8 8) u72 72),Z992,Z992⟩,⟨Z1620,Z5485,Z1620,Z1620⟩,⟨(R Z2803 u102 102),(R (R Z6693 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1141,(R (R Z4878 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 (R u35 Z1971 35) 37),(R Z5787 u36 36),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2942 121),Z6834,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4164,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5087,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),Z6038,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,(R (R Z7027 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z804,Z4640,Z804,Z804⟩,⟨Z1501,Z5288,Z1501,Z1501⟩,⟨Z2537,Z6304,Z2537,Z2537⟩,⟨Z3303,Z7338,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3619,Z7649,(R Z139 u99 99)⟩,⟨(R Z1038 u116 116),(R (R Z4806 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1644,(R Z5543 u36 36),Z1644,Z1644⟩,⟨Z2834,Z6720,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z508 74),Z3861,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1183,(R (R Z4901 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z5822,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u121 Z2976 121),Z6882,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4308,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1379 91),Z5112,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6087 u52 52) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3233,Z7066,Z3233,Z3233⟩⟩,⟨⟨(R u1 Z833 1),Z4716,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1527,Z5355,Z1527,Z1527⟩,⟨Z2592,Z6348,Z2592,Z2592⟩,⟨Z3322,(R (R Z7392 u52 52) u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,Z7442,(R u1 Z9 1)⟩,⟨Z914,(R (R Z4757 u8 8) u72 72),Z914,Z914⟩,⟨Z1548,Z5395,Z1548,Z1548⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6494,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3726,(R (R Z7764 u52 52) u116 116),(R (R Z269 u8 8) u38 38)⟩,⟨Z1107,(R (R Z4847 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5703,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6768,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z3988 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1219,Z5005,Z1219,Z1219⟩,⟨(R u74 Z2163 74),Z5956,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R (R Z3099 u108 108) u116 116),Z6941,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z754,Z4464,Z754,Z754⟩,⟨(R u27 Z1401 27),Z5162,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2430,Z6150,Z2430,Z2430⟩,⟨Z3269,(R (R Z7124 u52 52) u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,Z7502,(R u1 Z36 1)⟩,⟨(R u27 Z954 27),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1580 91),Z5457,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2777 u38 38),(R (R Z6674 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z343,Z3783,Z343,Z343⟩,⟨(R u85 Z1129 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),(R Z5757 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2930 121),Z6796,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z642,Z4052,Z642,Z642⟩,⟨(R Z1248 u72 72),Z5067,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2233 44),Z6012,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3143 121),(R (R Z6978 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,(R Z4568 u36 36),Z776,Z776⟩,⟨(R Z1469 u21 21),Z5187,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u104 Z2469 104),Z6256,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3288,Z7296,Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z7559,Z88⟩,⟨(R Z1011 u52 52),(R (R Z4792 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1624,Z5492,Z1624,Z1624⟩,⟨Z2808,(R (R Z6698 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨(R u74 Z491 74),Z3828,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1156,(R (R Z4882 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5799,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2946,(R (R Z6844 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u46 Z675 46),Z4180,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R Z1330 u10 10),(R Z5092 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2322 101),Z6046,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3195,(R (R Z7031 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z810,Z4668,Z810,Z810⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨(R Z2563 u52 52),Z6312,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3307,Z7343,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3635,Z7680,(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1069 85),(R (R Z4810 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1649,Z5587,Z1649,Z1649⟩,⟨Z2840,Z6728,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1188 85),Z4907,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2086 u33 33),Z5841,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2980 121),(R (R Z6897 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z711,Z4348,Z711,Z711⟩,⟨(R u91 Z1383 91),Z5129,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,Z6094,Z2392,Z2392⟩,⟨Z3240,Z7072,Z3240,Z3240⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4732,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1531,Z5366,Z1531,Z1531⟩,⟨(R Z2616 u52 52),(R (R Z6385 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3351,Z7397,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,Z7451,(R u65 Z19 65)⟩,⟨Z924,(R (R Z4761 u8 8) u72 72),Z924,Z924⟩,⟨Z1552,Z5413,Z1552,Z1552⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6519 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z290,Z3745,(R (R Z7843 u52 52) u116 116),Z290⟩,⟨Z1111,(R (R Z4852 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1760 u102 102),(R Z5715 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2889,Z6776,Z2889,Z2889⟩⟩,⟨⟨Z596,(R (R Z4004 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1225 u8 8),(R Z5018 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5972,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6945,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z760,(R Z4516 u36 36),Z760,Z760⟩,⟨(R u91 Z1421 91),Z5171,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,(R (R Z6156 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3273,Z7134,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,Z7510,(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R (R Z4780 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),Z5463,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2781,Z6680,Z2781,Z2781⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3789,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1133,(R (R Z4869 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1896 101),(R Z5764 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2934 121),Z6804,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z648,Z4096,Z648,Z648⟩,⟨(R Z1252 u72 72),Z5074,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2242 44),Z6021,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3155,(R (R Z6988 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z784,(R Z4584 u36 36),Z784,Z784⟩,⟨Z1476,Z5191,Z1476,Z1476⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z6280 u52 52) u116 116),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3295,Z7308,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3596,Z7564,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1018,(R (R Z4797 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1629,Z5503,Z1629,Z1629⟩,⟨Z2817,Z6703,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z497 74),Z3835,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1170 u21 21),(R (R Z4887 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),Z5811,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2950 57),(R (R Z6874 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z685,Z4264,Z685,Z685⟩,⟨(R u74 Z1350 74),Z5097,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 Z2341 46),Z6058,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R Z3205 u110 110),Z7035,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z819,Z4684,Z819,Z819⟩,⟨Z1513,Z5324,Z1513,Z1513⟩,⟨Z2584,(R (R Z6334 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3311,Z7357,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z182,Z3642,Z7685,Z182⟩,⟨(R u85 Z1077 85),(R (R Z4814 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1653,Z5625,Z1653,Z1653⟩,⟨Z2852,Z6734,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z544 91),Z3877,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1194,Z4939,Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z5850,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2999,Z6920,Z2999,Z2999⟩⟩,⟨⟨Z726,Z4368,Z726,Z726⟩,⟨(R u91 Z1388 91),Z5135,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,Z6099,Z2404,Z2404⟩,⟨Z3251,Z7081,Z3251,Z3251⟩⟩,⟨⟨Z887,(R (R Z4742 u8 8) u72 72),Z887,Z887⟩,⟨Z1535,(R Z5380 u36 36),Z1535,Z1535⟩,⟨(R (R Z2645 u99 99) u116 116),Z6390,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3357,Z7406,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,Z7481,(R u65 Z25 65)⟩,⟨Z931,(R (R Z4766 u8 8) u72 72),Z931,Z931⟩,⟨(R u27 Z1559 27),Z5432,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2760,(R (R Z6554 u52 52) u116 116),Z2760,Z2760⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3750,Z7848,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1115,(R (R Z4857 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5737,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u104 Z2899 104),Z6781,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z608,(R (R Z4020 u8 8) u72 72),Z608,Z608⟩,⟨Z1231,Z5026,Z1231,Z1231⟩,⟨(R Z2219 u108 108),Z5976,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3112 57),Z6954,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z766,Z4532,Z766,Z766⟩,⟨(R u91 Z1425 91),Z5176,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2439 46),Z6160,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3277,Z7164,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7520,(R u65 Z64 65)⟩,⟨(R u91 Z980 91),(R (R Z4784 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),Z5476,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2792,(R (R Z6689 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3813,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1137,(R (R Z4873 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z5772 u36 36),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2938 121),(R (R Z6825 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4132,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5080,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6026,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3173,(R (R Z6997 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R Z799 u8 8),Z4608,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1487 85),Z5279,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2516 121),Z6288,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3299,(R (R Z7316 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R (R Z7639 u52 52) u116 116),(R u65 Z116 65)⟩,⟨Z1029,(R (R Z4802 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1640,Z5521,Z1640,Z1640⟩,⟨Z2827,Z6715,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z501 74),Z3854,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1178 85),(R (R Z4896 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 Z2045 104),Z5815,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u57 Z2954 57),(R (R Z6878 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4292,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1355,Z5101,Z1355,Z1355⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6082,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R Z3209 u110 110),Z7057,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z827 u72 72),Z4700,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1519,Z5338,Z1519,Z1519⟩,⟨(R Z2588 u116 116),Z6340,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3315,Z7361,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3651,(R (R Z7727 u52 52) u116 116),(R Z190 u72 72)⟩,⟨(R u85 Z1086 85),(R (R Z4822 u8 8) u72 72),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1657,(R Z5663 u36 36),Z1657,Z1657⟩,⟨Z2856,Z6743,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1203,Z4945,Z1203,Z1203⟩,⟨Z2117,Z5869,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6928 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z735,Z4416,Z735,Z735⟩,⟨(R u91 Z1392 91),Z5141,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,Z6123,Z2414,Z2414⟩,⟨Z3260,(R (R Z7091 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z904,(R (R Z4747 u8 8) u72 72),Z904,Z904⟩,⟨Z1539,Z5385,Z1539,Z1539⟩,⟨(R u37 Z2706 37),Z6476,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3375,Z7410,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,Z7434,(R u1 Z5 1)⟩,⟨Z910,(R (R Z4753 u8 8) u72 72),Z910,Z910⟩,⟨Z1544,Z5390,Z1544,Z1544⟩,⟨(R u101 Z2729 101),Z6482,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3668,Z7761,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4838 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨Z2863,Z6764,Z2863,Z2863⟩⟩,⟨⟨Z565,(R (R Z3976 u8 8) u72 72),Z565,Z565⟩,⟨Z1212,Z4958,Z1212,Z1212⟩,⟨(R u46 (R u44 Z2129 44) 46),Z5890,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨Z3052,Z6934,Z3052,Z3052⟩⟩,⟨⟨Z751,Z4448,Z751,Z751⟩,⟨(R u27 Z1397 27),(R Z5153 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z6130,Z2421,Z2421⟩,⟨Z3266,(R (R Z7114 u52 52) u116 116),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3508,Z7487,(R u65 Z33 65)⟩,⟨Z936,(R (R Z4771 u8 8) u72 72),Z936,Z936⟩,⟨(R u27 Z1570 27),Z5443,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2771,Z6564,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u8 8),Z3757,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1126 85),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5750,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u57 Z2915 57),Z6792,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z622,(R (R Z4040 u8 8) u72 72),Z622,Z622⟩,⟨Z1240,Z5052,Z1240,Z1240⟩,⟨(R u44 Z2227 44),Z5988,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3137 121),Z6971,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,Z4552,Z773,Z773⟩,⟨(R u91 Z1430 91),Z5184,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6248,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3282,Z7170,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3574,Z7530,(R u74 (R u65 Z69 65) 74)⟩,⟨Z995,(R (R (R Z4789 u8 8) u36 36) u72 72),Z995,Z995⟩,⟨Z1621,Z5486,Z1621,Z1621⟩,⟨(R Z2804 u102 102),(R (R Z6694 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z486 74),Z3820,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1147,(R (R Z4879 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u37 Z1972 37),Z5789,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2943 121),(R (R Z6835 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,Z4168,Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5088,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),Z6040,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,Z7028,Z3186,Z3186⟩⟩,⟨⟨Z806,Z4652,Z806,Z806⟩,⟨Z1502,Z5291,Z1502,Z1502⟩,⟨Z2541,Z6306,Z2541,Z2541⟩,⟨Z3304,(R (R Z7339 u52 52) u116 116),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7650,Z141⟩,⟨(R Z1039 u116 116),(R (R Z4807 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1646,Z5556,Z1646,Z1646⟩,⟨Z2836,Z6721,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z509 74),Z3862,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1184,(R (R Z4902 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z5828,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u121 Z2977 121),Z6883,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨(R u91 Z1380 91),Z5113,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R Z6088 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3234,Z7068,Z3234,Z3234⟩⟩,⟨⟨(R u65 Z859 65),Z4720,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1528,Z5361,Z1528,Z1528⟩,⟨(R Z2593 u116 116),Z6354,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3327,(R (R Z7393 u52 52) u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,Z7448,(R u1 Z10 1)⟩,⟨Z918,(R (R (R Z4758 u8 8) u36 36) u72 72),Z918,Z918⟩,⟨Z1549,Z5400,Z1549,Z1549⟩,⟨(R u101 Z2738 101),Z6496,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3729,(R (R Z7765 u52 52) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨Z1108,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1108,Z1108⟩,⟨(R (R Z1737 u33 33) u38 38),Z5705,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2881 u52 52),Z6769,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z3992 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1222 u8 8),(R Z5013 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2164 u108 108) u110 110),Z5958,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R Z3100 u116 116),(R (R Z6942 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z755,Z4468,Z755,Z755⟩,⟨(R u27 Z1402 27),Z5163,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2431,(R (R Z6153 u52 52) u116 116),Z2431,Z2431⟩,⟨Z3270,Z7126,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,Z7507,(R u1 Z38 1)⟩,⟨(R u91 Z964 91),(R (R Z4775 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),Z5458,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2778 u38 38),(R (R Z6676 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3784,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5760 u36 36),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2931 121),Z6801,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z643,(R Z4084 u36 36),Z643,Z643⟩,⟨Z1249,Z5071,Z1249,Z1249⟩,⟨(R u44 Z2235 44),(R (R Z6014 u52 52) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3144 121),Z6979,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R Z4572 u36 36),Z777,Z777⟩,⟨Z1470,Z5188,Z1470,Z1470⟩,⟨(R u104 Z2470 104),Z6274,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3291,Z7297,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R (R Z7561 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R Z1013 u52 52),(R (R Z4793 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1626,Z5494,Z1626,Z1626⟩,⟨Z2811,(R (R Z6699 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R u74 Z492 74),Z3829,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1158,(R (R Z4883 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5805,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2947 57),Z6845,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,Z4184,Z679,Z679⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨(R Z2325 u110 110),Z6048,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3197,(R (R Z7032 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z813,Z4672,Z813,Z813⟩,⟨Z1509,Z5318,Z1509,Z1509⟩,⟨Z2573,Z6330,Z2573,Z2573⟩,⟨Z3308,(R (R Z7349 u52 52) u116 116),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3637,(R (R Z7682 u52 52) u116 116),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1070 85),(R (R Z4811 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1650,Z5596,Z1650,Z1650⟩,⟨Z2841,Z6729,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z522 27),Z3874,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1189 85),Z4914,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),Z5847,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),Z6900,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4352,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1384 91),Z5131,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2399,Z6096,Z2399,Z2399⟩,⟨Z3245,Z7077,Z3245,Z3245⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4735 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1532,Z5371,Z1532,Z1532⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6386 u52 52) u116 116),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3352,Z7399,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,Z7452,(R u65 Z21 65)⟩,⟨Z927,(R (R Z4762 u8 8) u72 72),Z927,Z927⟩,⟨Z1553,Z5417,Z1553,Z1553⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6520 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3746,(R (R Z7844 u52 52) u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1112,(R (R Z4853 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1761 u102 102),Z5734,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u104 Z2893 104),Z6777,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4008 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1227 u8 8),(R Z5020 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u35 Z2179 35) 44),Z5973,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨Z3105,Z6947,Z3105,Z3105⟩⟩,⟨⟨Z761,Z4520,Z761,Z761⟩,⟨(R u91 Z1422 91),Z5172,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,Z6157,Z2435,Z2435⟩,⟨Z3274,Z7135,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,Z7512,(R u1 Z45 1)⟩,⟨(R u91 Z973 91),(R (R Z4781 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1591 91),(R Z5472 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2783,Z6682,Z2783,Z2783⟩⟩,⟨⟨(R Z352 u69 69),Z3806,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1134,(R (R Z4870 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1898 101),(R Z5765 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2935 121),Z6805,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,⟨(R Z1253 u72 72),Z5076,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6022,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨Z789,(R Z4588 u36 36),Z789,Z789⟩,⟨(R u85 Z1481 85),Z5192,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2488,Z6282,Z2488,Z2488⟩,⟨Z3296,Z7309,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3598,Z7565,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1021,(R (R Z4798 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1634,Z5504,Z1634,Z1634⟩,⟨Z2819,Z6704,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z498 74),Z3837,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1175 85),(R (R Z4888 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),Z5812,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2951 57),Z6875,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z686 46),Z4272,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1351,Z5098,Z1351,Z1351⟩,⟨(R u46 Z2342 46),Z6060,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3206,Z7036,Z3206,Z3206⟩⟩,⟨⟨Z822,Z4688,Z822,Z822⟩,⟨Z1515,Z5326,Z1515,Z1515⟩,⟨Z2585,(R (R Z6335 u52 52) u116 116),Z2585,Z2585⟩,⟨Z3312,(R (R Z7358 u52 52) u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z187,Z3644,(R (R Z7693 u52 52) u116 116),Z187⟩,⟨(R u85 Z1079 85),(R (R Z4815 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1654,Z5636,Z1654,Z1654⟩,⟨Z2853,Z6736,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z546 91),Z3879,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1199,Z4940,Z1199,Z1199⟩,⟨(R u121 Z2106 121),Z5851,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6921,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,Z4380,Z728,Z728⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,Z6100,Z2406,Z2406⟩,⟨Z3257,Z7083,Z3257,Z3257⟩⟩,⟨⟨Z890,(R (R Z4743 u8 8) u72 72),Z890,Z890⟩,⟨Z1536,(R Z5381 u36 36),Z1536,Z1536⟩,⟨(R Z2646 u99 99),Z6392,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3359,(R (R Z7407 u52 52) u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R (R Z7483 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z932,(R (R Z4767 u8 8) u72 72),Z932,Z932⟩,⟨(R u27 Z1560 27),Z5436,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2762,(R (R Z6556 u52 52) u116 116),Z2762,Z2762⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3752,(R (R Z7849 u52 52) u116 116),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1122 85),(R (R Z4858 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5741,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2900,Z6782,Z2900,Z2900⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4024 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1232,Z5029,Z1232,Z1232⟩,⟨(R (R Z2220 u99 99) u108 108),Z5981,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z3117 57),(R (R Z6955 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨(R u91 Z1426 91),Z5177,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2441 44),Z6162,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3278,Z7165,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7526,(R u65 Z65 65)⟩,⟨(R u91 Z982 91),(R (R Z4785 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1598 91),Z5478,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2794,(R (R Z6690 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3814,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1138,(R (R Z4874 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1958,(R Z5773 u36 36),Z1958,Z1958⟩,⟨(R u121 Z2939 121),Z6826,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4140,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5082,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6028,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u46 Z3174 46),Z6998,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z801 u8 8),Z4621,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1493 85),Z5281,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2519 121),Z6296,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3300,Z7317,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7640,(R u65 Z117 65)⟩,⟨Z1032,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨Z1641,Z5530,Z1641,Z1641⟩,⟨Z2829,Z6716,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z504 74),Z3858,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1180,(R (R Z4898 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u104 Z2054 104),Z5816,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2973 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z699,Z4296,Z699,Z699⟩,⟨(R u27 Z1371 27),Z5103,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6084,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R Z3210 u110 110),Z7058,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z828 u72 72),Z4704,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1521,Z5340,Z1521,Z1521⟩,⟨(R Z2589 u116 116),Z6342,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3316,(R (R Z7388 u52 52) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z191,Z3661,(R (R Z7728 u52 52) u116 116),Z191⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4826 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1658,(R Z5670 u36 36),Z1658,Z1658⟩,⟨Z2857,(R (R Z6744 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z555 91),Z3883,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1205,Z4948,Z1205,Z1205⟩,⟨(R u46 (R u44 Z2118 44) 46),Z5870,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6929,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z737,Z4420,Z737,Z737⟩,⟨(R u91 Z1393 91),Z5144,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z6124,Z2415,Z2415⟩,⟨Z3262,Z7092,Z3262,Z3262⟩⟩,⟨⟨Z905,(R (R Z4748 u8 8) u72 72),Z905,Z905⟩,⟨Z1540,Z5386,Z1540,Z1540⟩,⟨(R u37 Z2708 37),(R (R Z6477 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3376,Z7424,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R (R Z7440 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z911,(R (R Z4754 u8 8) u72 72),Z911,Z911⟩,⟨Z1546,Z5393,Z1546,Z1546⟩,⟨(R u101 Z2732 101),Z6484,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3670,Z7762,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,(R (R Z4842 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5696,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2868,Z6765,Z2868,Z2868⟩⟩,⟨⟨Z570,(R (R Z3980 u8 8) u72 72),Z570,Z570⟩,⟨Z1214,Z4963,Z1214,Z1214⟩,⟨(R u44 Z2131 44),Z5942,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R Z3074 u52 52),Z6935,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z752,Z4456,Z752,Z752⟩,⟨(R u27 Z1398 27),(R Z5155 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2424,Z6131,Z2424,Z2424⟩,⟨Z3267,Z7115,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,Z7488,(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z941 27),(R (R Z4772 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),Z5445,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2774 u38 38),Z6566,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3776,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1127 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1879 37),Z5751,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2923 57),Z6794,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z631,(R (R Z4044 u8 8) u72 72),Z631,Z631⟩,⟨Z1242,Z5065,Z1242,Z1242⟩,⟨(R u44 Z2229 44),Z5990,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3138 121),Z6972,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z774,(R Z4556 u36 36),Z774,Z774⟩,⟨Z1446,Z5185,Z1446,Z1446⟩,⟨(R u46 Z2451 46),Z6252,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3283,Z7172,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3575,(R (R Z7557 u52 52) u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1001,(R (R Z4790 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1622,Z5488,Z1622,Z1622⟩,⟨(R Z2805 u102 102),(R (R Z6696 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u74 Z488 74),Z3823,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1148,(R (R Z4880 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z5793,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2944 121),Z6837,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z673,Z4172,Z673,Z673⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨(R u101 Z2317 101),Z6042,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3188,Z7029,Z3188,Z3188⟩⟩,⟨⟨Z807,Z4660,Z807,Z807⟩,⟨Z1504,Z5305,Z1504,Z1504⟩,⟨Z2560,Z6308,Z2560,Z2560⟩,⟨Z3305,Z7340,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3632,(R (R Z7678 u52 52) u116 116),(R Z162 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z4808 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1647,Z5562,Z1647,Z1647⟩,⟨Z2837,Z6726,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z510 74),Z3866,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1186 85),(R (R Z4903 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5834,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2978 121),Z6890,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4316,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1381 91),Z5127,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z6090,Z2388,Z2388⟩,⟨Z3237,Z7070,Z3237,Z3237⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4724,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1529,(R Z5363 u36 36),Z1529,Z1529⟩,⟨Z2594,Z6358,Z2594,Z2594⟩,⟨Z3339,(R (R Z7394 u52 52) u116 116),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R (R Z7449 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z920,(R (R Z4759 u8 8) u72 72),Z920,Z920⟩,⟨Z1550,Z5401,Z1550,Z1550⟩,⟨(R u101 Z2740 101),(R (R Z6517 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3742,Z7767,(R (R Z271 u8 8) u38 38)⟩,⟨Z1109,(R (R Z4850 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1752,Z5707,Z1752,Z1752⟩,⟨Z2887,Z6774,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z3996 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1223,(R Z5014 u36 36),Z1223,Z1223⟩,⟨Z2170,Z5960,Z2170,Z2170⟩,⟨(R Z3101 u108 108),Z6943,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z758,(R Z4476 u36 36),Z758,Z758⟩,⟨(R u27 Z1403 27),Z5165,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2432,(R (R Z6154 u52 52) u116 116),Z2432,Z2432⟩,⟨Z3271,Z7132,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R (R Z7508 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u91 Z967 91),(R (R Z4776 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z5460,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2779 u38 38),Z6677,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3786,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1894 101),(R Z5761 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2932 121),(R (R Z6802 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,Z4088,Z644,Z644⟩,⟨(R Z1250 u72 72),Z5072,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2236 44),(R (R Z6016 u52 52) u116 116),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3149 121),Z6980,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z780,(R Z4576 u36 36),Z780,Z780⟩,⟨(R Z1473 u21 21),Z5189,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2471,Z6276,Z2471,Z2471⟩,⟨Z3293,(R (R Z7303 u52 52) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3591,(R (R Z7562 u52 52) u116 116),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1014 u52 52),(R (R Z4795 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1627,Z5496,Z1627,Z1627⟩,⟨Z2813,(R (R Z6700 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R u74 Z495 74),Z3830,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1167,(R (R Z4885 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5808,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2948 57),Z6846,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4240,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u74 Z1345 74),Z5094,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u46 Z2336 46),Z6054,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3199,(R (R Z7033 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z815,Z4676,Z815,Z815⟩,⟨Z1510,Z5319,Z1510,Z1510⟩,⟨Z2574,Z6332,Z2574,Z2574⟩,⟨Z3309,Z7350,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3639,(R (R Z7683 u52 52) u116 116),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),(R (R Z4812 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1651,Z5601,Z1651,Z1651⟩,⟨Z2847,Z6730,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1190 85),Z4917,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2096 121),Z5848,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2982 121),Z6917,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4356,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1385 91),Z5132,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6097,Z2401,Z2401⟩,⟨Z3246,(R (R Z7078 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z883,(R (R Z4740 u8 8) u72 72),Z883,Z883⟩,⟨Z1533,Z5372,Z1533,Z1533⟩,⟨(R Z2642 u116 116),(R (R Z6387 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3353,Z7400,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R (R Z7479 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z929,(R (R Z4764 u8 8) u72 72),Z929,Z929⟩,⟨(R u27 Z1554 27),Z5425,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2753,Z6550,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3747,(R (R Z7845 u52 52) u116 116),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1113,(R (R Z4855 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1762,Z5735,Z1762,Z1762⟩,⟨Z2894,Z6778,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z603 74),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1228,Z5021,Z1228,Z1228⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨(R u57 Z3106 57),Z6948,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4524,Z764,Z764⟩,⟨(R u91 Z1423 91),Z5174,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6158,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3275,Z7136,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R (R Z7518 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u91 Z977 91),(R (R Z4782 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),Z5473,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2784,Z6684,Z2784,Z2784⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨Z1135,(R (R Z4871 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1899 101),(R Z5767 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2936 121),Z6819,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z657,Z4112,Z657,Z657⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5077,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6023,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3160,Z6990,Z3160,Z3160⟩⟩,⟨⟨Z796,Z4592,Z796,Z796⟩,⟨(R u85 Z1482 85),Z5213,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u57 Z2490 57),Z6284,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,Z7310,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3602,Z7566,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1026,(R (R Z4799 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1635,Z5505,Z1635,Z1635⟩,⟨Z2821,Z6706,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z499 74),Z3839,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1176 85),(R (R Z4890 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 Z2042 104),Z5813,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u57 Z2952 57),Z6876,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z687 46),(R Z4276 u36 36),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u74 Z1352 74),Z5099,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 Z2345 46),Z6062,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R Z3207 u110 110),Z7054,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z824 u72 72),Z4692,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1516,Z5331,Z1516,Z1516⟩,⟨Z2586,(R (R Z6336 u52 52) u116 116),Z2586,Z2586⟩,⟨Z3313,Z7359,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3645,Z7695,(R Z188 u72 72)⟩,⟨(R u85 Z1081 85),(R (R Z4817 u8 8) u72 72),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1655,Z5641,Z1655,Z1655⟩,⟨Z2854,Z6737,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1201,Z4943,Z1201,Z1201⟩,⟨(R u121 Z2109 121),Z5852,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6922,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z729,Z4408,Z729,Z729⟩,⟨(R u91 Z1390 91),Z5137,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z6110,Z2411,Z2411⟩,⟨Z3258,Z7084,Z3258,Z3258⟩⟩,⟨⟨Z896,(R (R Z4744 u8 8) u72 72),Z896,Z896⟩,⟨Z1537,Z5382,Z1537,Z1537⟩,⟨Z2700,Z6454,Z2700,Z2700⟩,⟨Z3372,Z7408,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3475,(R (R Z7484 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z933,(R (R Z4768 u8 8) u72 72),Z933,Z933⟩,⟨(R u27 Z1564 27),Z5440,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2764,Z6558,Z2764,Z2764⟩⟩,⟨⟨Z300,Z3753,(R (R Z7850 u52 52) u116 116),Z300⟩,⟨(R u85 Z1123 85),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5747,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u104 Z2901 104),Z6783,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z618,(R (R Z4028 u8 8) u72 72),Z618,Z618⟩,⟨Z1234,Z5033,Z1234,Z1234⟩,⟨(R (R Z2221 u99 99) u108 108),Z5983,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 Z3118 57),Z6956,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4540,Z770,Z770⟩,⟨(R u91 Z1427 91),Z5180,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2442 44),Z6164,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3279,(R (R Z7167 u52 52) u116 116),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3568,(R (R Z7527 u52 52) u116 116),(R u74 (R u65 Z66 65) 74)⟩,⟨Z985,(R (R Z4786 u8 8) u72 72),Z985,Z985⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨(R Z2800 u102 102),(R (R Z6691 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z443 65),Z3816,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1139,(R (R Z4875 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 (R u35 Z1969 35) 37),(R Z5783 u36 36),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u121 Z2940 121),Z6827,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4156,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5084,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6030,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u46 Z3177 46),Z6999,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z802 u8 8),Z4624,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1496,Z5283,Z1496,Z1496⟩,⟨(R u121 Z2523 121),Z6301,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3301,Z7318,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7647,(R u65 Z125 65)⟩,⟨Z1036,(R (R Z4804 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1642,Z5535,Z1642,Z1642⟩,⟨Z2830,Z6717,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z506 74),Z3859,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1181,(R (R Z4899 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5818,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2974 121),(R (R Z6880 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z700,Z4300,Z700,Z700⟩,⟨(R u27 Z1377 27),Z5104,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6085 u52 52) u116 116),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3211,(R (R Z7064 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z829 u72 72),Z4708,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1524,Z5350,Z1524,Z1524⟩,⟨(R Z2590 u116 116),Z6344,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3663,(R (R Z7729 u52 52) u116 116),(R Z192 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4827 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5674,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2858,Z6745,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z3884,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1206,Z4950,Z1206,Z1206⟩,⟨(R u44 Z2119 44),Z5871,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6930,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4428,Z739,Z739⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨Z2416,Z6126,Z2416,Z2416⟩,⟨Z3263,Z7093,Z3263,Z3263⟩⟩,⟨⟨Z906,(R (R Z4749 u8 8) u72 72),Z906,Z906⟩,⟨Z1541,Z5387,Z1541,Z1541⟩,⟨(R u37 Z2712 37),(R (R Z6478 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3378,Z7429,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39953 ok39953)
