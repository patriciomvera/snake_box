import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 6346436651858344083484) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399365) (lf 122058944790596) (lf 14027399365) (lf 14027399365)) (lf 8389566517)) (node (node (lf 92919001325703) (lf 900806796221415454) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381414440) (lf 1144050653250650208) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916741) (lf 130854501072956) (lf 14295916741) (lf 14295916741)) (lf 14093884496544365527102)) (node (node (lf 14429708439) (lf 1135012668542779456) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 130851279847436) (lf 1548349) (lf 1548349)) (lf 139652943790294) (lf 3408153)) (node (node (lf 53328528777241) (lf 105563719991326) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862469153) (lf 130851414065166) (lf 70922862469153) (lf 70922862469153)) (lf 139104127639781) (lf 3162463))) (node (node (node (lf 1204363) (lf 1966275) (lf 1204363) (lf 1204363)) (node (lf 7315365933) (lf 9150548916650155622428) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 2097280) (lf 1794187) (lf 1794187)) (lf 1693423836756607032)) (node (node (lf 774704907278172292) (lf 107213927219244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 87970057289736) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 9445732872617296904260) (lf 14430036119) (lf 14430036119)) (lf 70927023808609)) (node (node (lf 88520954912905) (lf 1135023663659057236) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570810909) (lf 8707745985290935238668) (lf 68723570810909) (lf 68723570810909)) (lf 15772459235) (lf 3309867)) (node (node (lf 105563922071704) (lf 16107536428) (lf 105563922071704) (lf 105563922071704)) (node (lf 141300197695665) (lf 7231916391796985692180) (lf 141300197695665) (lf 141300197695665)) (lf 13503516619794991923246) (lf 3539303))) (node (node (node (lf 1122437) (lf 878307490654584856) (lf 1122437) (lf 1122437)) (node (lf 1062952877965025420) (lf 7379481350381815316524) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465167) (lf 114359947362336) (lf 5436465167) (lf 5436465167)) (lf 16980599003)) (node (node (lf 14161191059) (lf 900818890849321012) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 7674638242969750470664) (lf 1515671) (lf 1515671)) (node (lf 136353670561944) (lf 122059750096976) (lf 136353670561944) (lf 136353670561944)) (lf 141303956250817)) (node (node (lf 103914654638221) (lf 136352529055840) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971885) (lf 81373390077966) (lf 139100905971885) (lf 139100905971885)) (lf 1892455) (lf 3309885)) (node (node (lf 15369412781) (lf 12483035194) (lf 15369412781) (lf 15369412781)) (node (lf 55531042054213) (lf 8781587009179482718228) (lf 55531042054213) (lf 55531042054213)) (lf 141303419363565) (lf 3506547))) (node (node (node (lf 9597689991) (lf 878294296783290396) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 1144046258291195948) (lf 131403519221903) (lf 131403519221903)) (node (lf 16107839692) (lf 8191246178216592326704) (lf 16107839692) (lf 16107839692)) (lf 17249050875)) (node (node (lf 7822122132367603810436) (lf 963877535123947578) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 129751499767816) (lf 12953526453) (lf 12953526453)) (lf 1135026967093543068) (lf 3260681)) (node (node (lf 122606218043535) (lf 138548666662936) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 96766553096206) (lf 8523341871) (lf 8523341871)) (lf 909419) (lf 3162443)) (node (node (lf 15503532199) (lf 14362083414) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 103365904662576) (lf 127008023060679) (lf 127008023060679)) (lf 1007699) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 13087752250) (lf 548871) (lf 548871)) (node (lf 101716705222793) (lf 9297915703657241051164) (lf 101716705222793) (lf 101716705222793)) (node (lf 936859236700815496) (lf 140750642741316) (lf 936859236700815496) (lf 936859236700815496)) (lf 16712114405)) (node (node (lf 900803497552822404) (lf 107212987695134) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132503030849705) (lf 76974940848136) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745045) (lf 108864805060676) (lf 1745045) (lf 1745045)) (lf 141304358756543)) (node (node (lf 13745439023113) (lf 963880280748900424) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 9445453618654073847820) (lf 68723839311931) (lf 68723839311931)) (lf 70925010329681) (lf 3277089)) (node (node (lf 10625756950164884652056) (lf 138549069316126) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691421873) (lf 103364025614356) (lf 106115691421873) (lf 106115691421873)) (lf 139104396091565) (lf 3408225))) (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1144000075715575836) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712333) (lf 96767761055776) (lf 1712333) (lf 1712333)) (lf 17249018101)) (node (node (lf 7527046286980775231620) (lf 1144008872681259052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685090997) (lf 122054918258696) (lf 12685090997) (lf 12685090997)) (node (lf 14430150809) (lf 8191291226307494019142) (lf 14430150809) (lf 14430150809)) (lf 70926889590849)) (node (node (lf 101715631349897) (lf 1035945571368353878) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187757) (lf 114358605185036) (lf 106115557187757) (lf 106115557187757)) (lf 1876069) (lf 3309873)) (node (node (lf 1368227) (lf 102266258800686) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545776) (lf 8781496937186935144468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507192090799) (lf 3260781))) (node (node (node (lf 13221601413) (lf 963877532842246168) (lf 13221601413) (lf 13221601413)) (node (lf 26941189316623) (lf 9297969755648862617644) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 130852622024736) (lf 7449862223) (lf 7449862223)) (lf 17114816699)) (node (node (lf 29139004497941) (lf 98965375418420) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465954029718) (lf 7674728314962298044424) (lf 104465954029718) (lf 104465954029718)) (node (lf 1827035) (lf 130855843250256) (lf 1827035) (lf 1827035)) (lf 1157563659344281792)) (node (node (lf 12684861589) (lf 139651063988320) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697964) (lf 96766553096206) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 131407143526567) (lf 3440961)) (node (node (lf 1026915284316078212) (lf 117660629778496) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 112713432342661) (lf 129752305074196) (lf 112713432342661) (lf 112713432342661)) (lf 141303419363505) (lf 3424633))) (node (node (node (lf 10134610055) (lf 810733704162213916) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410598) (lf 7084387492795500675124) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 114361021104176) (lf 14430150867) (lf 14430150867)) (lf 17249050861)) (node (node (lf 7822230220957885309060) (lf 1135009370007896122) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526441) (lf 5903597691702104670220) (lf 12953526441) (lf 12953526441)) (lf 69825498701915) (lf 3244301)) (node (node (lf 999903581619609750) (lf 95667980976156) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575583) (lf 8707745986390446866446) (lf 12953575583) (lf 12953575583)) (lf 16846266603) (lf 3342667)) (node (node (lf 15503581351) (lf 16912449632) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 122057602613296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007251) (lf 3309953)))) (node (node (node (node (lf 1138821) (lf 14228676692) (lf 1138821) (lf 1138821)) (node (lf 1342130966160048162) (lf 9150359765465805717532) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1486246157188972610) (lf 1704016) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16980549845)) (node (node (lf 900812294652502148) (lf 864783496760524840) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607917) (lf 81372987424776) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295802005) (lf 8191291225207982391364) (lf 14295802005) (lf 14295802005)) (lf 1153061709118554302)) (node (node (lf 10330428896601853558792) (lf 131954818244680) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 96766418878476) (lf 33539064438813) (lf 33539064438813)) (lf 1585337444088922192) (lf 3408169)) (node (node (lf 106113677910173) (lf 11275075624) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 1212436) (lf 141300197744817) (lf 141300197744817)) (lf 9298240007368016167084) (lf 3375461))) (node (node (node (lf 872488965) (lf 878288798956634136) (lf 872488965) (lf 872488965)) (node (lf 15906250925) (lf 9298275991627431346204) (lf 15906250925) (lf 15906250925)) (node (lf 15906480325) (lf 8781496943784004911136) (lf 15906480325) (lf 15906480325)) (lf 2056315)) (node (node (lf 1216014783430647814) (lf 963865987097739310) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16443220149) (lf 6936696422425988169736) (lf 16443220149) (lf 16443220149)) (node (lf 16711852233) (lf 122059079008326) (lf 16711852233) (lf 16711852233)) (lf 14167680482238152835136)) (node (node (lf 6789122479188201341064) (lf 1144031962425442390) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399599773) (lf 122055186694156) (lf 103916399599773) (lf 103916399599773)) (lf 130307497681093) (lf 3506485)) (node (node (lf 12148121763) (lf 105565196386356) (lf 12148121763) (lf 12148121763)) (node (lf 9445602263833815416992) (lf 107762072190996) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 140203773485287) (lf 3211631))) (node (node (node (lf 1105927) (lf 1035935126880305176) (lf 1105927) (lf 1105927)) (node (lf 4228243471) (lf 1080969475228434476) (lf 4228243471) (lf 4228243471)) (node (lf 1513262256791076936) (lf 103365904662576) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2072701)) (node (node (lf 83417800140907063963435012) (lf 131953476067380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 7674737322161552801800) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 140752387571806) (lf 16846151899) (lf 16846151899)) (lf 3416479)) (node (node (lf 18144022421519) (lf 138554572365948) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 114358739402766) (lf 1564735) (lf 1564735)) (lf 127008761233574) (lf 3195205)) (node (node (lf 1368103) (lf 16107700288) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 96767761055776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507057660081) (lf 3539321))) (node (node (node (lf 13356032135) (lf 963877533110681628) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 9371810782835944980538) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 130853695766576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549821)) (node (node (lf 5838725143) (lf 963875882702389312) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 81373255860236) (lf 16711622825) (lf 16711622825)) (lf 69825498701855) (lf 3162383)) (node (node (lf 1318945) (lf 116558702215196) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 8781541969884674048014) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 3293521)) (node (node (lf 26940786663433) (lf 17047617662) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 107764756545596) (lf 40136939708425) (lf 40136939708425)) (lf 137455329886418) (lf 13087506460)))) (node (node (node (node (lf 1138823) (lf 15301959780) (lf 1138823) (lf 1138823)) (node (lf 4094042157) (lf 954848889352650780) (lf 4094042157) (lf 4094042157)) (node (lf 1679499) (lf 129757271130206) (lf 1679499) (lf 1679499)) (lf 16443416757)) (node (node (lf 147336437276676) (lf 810742500255236140) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080961229026328744) (lf 7674512142180183867400) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967038163) (lf 9445669822222513602628) (lf 14967038163) (lf 14967038163)) (lf 2105473)) (node (node (lf 10268893333) (lf 116557561462868) (lf 10268893333) (lf 10268893333)) (node (lf 35738221912093) (lf 7305793435686459179020) (lf 35738221912093) (lf 35738221912093)) (lf 1585337444088807456) (lf 3522857)) (node (node (lf 88521290514584) (lf 105564659515436) (lf 88521290514584) (lf 88521290514584)) (node (lf 106115557105825) (lf 7674566191972782178324) (lf 106115557105825) (lf 106115557105825)) (lf 9298240007367613317292) (lf 3408231))) (node (node (node (lf 4630618117) (lf 810731505138958360) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 783718700582027304) (lf 12684992653) (lf 12684992653)) (node (lf 15906480269) (lf 107762877497376) (lf 15906480269) (lf 15906480269)) (lf 8523833435)) (node (node (lf 95667109314694) (lf 131953073414190) (lf 95667109314694) (lf 95667109314694)) (node (lf 319511) (lf 87970057289736) (lf 319511) (lf 319511)) (node (lf 136353804878024) (lf 130855172161606) (lf 136353804878024) (lf 136353804878024)) (lf 141304358904001)) (node (node (lf 33537319477261) (lf 126456924258400) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557073053) (lf 129751768203276) (lf 106115557073053) (lf 106115557073053)) (lf 16443613413) (lf 3473719)) (node (node (lf 15369347241) (lf 139650057355316) (lf 15369347241) (lf 15369347241)) (node (lf 1630403) (lf 108861583835156) (lf 1630403) (lf 1630403)) (lf 1080995317913796782) (lf 3482023))) (node (node (node (lf 4764803079) (lf 1134990678310223896) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 9150485875051465343020) (lf 97318524477583) (lf 97318524477583)) (node (lf 184724396580936) (lf 8191237171017337569328) (lf 184724396580936) (lf 184724396580936)) (lf 14020102025499227619388)) (node (node (lf 117108525703317) (lf 1144021519816441908) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705081) (lf 8191291192222633558024) (lf 8120705081) (lf 8120705081)) (lf 138553096569036) (lf 3383707)) (node (node (lf 88521357582479) (lf 1144050657881211000) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 140747018862606) (lf 8523358271) (lf 8523358271)) (lf 8255283307) (lf 3162439)) (node (node (lf 6912598055) (lf 13422559304) (lf 6912598055) (lf 6912598055)) (node (lf 56630687948871) (lf 1310752) (lf 56630687948871) (lf 56630687948871)) (lf 1085498367919390896) (lf 3391869))) (node (node (node (lf 9740205143286557491204) (lf 1116978478823964700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622121) (lf 9298276011418640646208) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287650685304852) (lf 108864268189756) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 70927023726687)) (node (node (lf 14429659287) (lf 1035935129564659776) (lf 14429659287) (lf 14429659287)) (node (lf 12752224443) (lf 114358605185036) (lf 12752224443) (lf 12752224443)) (lf 105785658228184424664121374) (lf 3293455)) (node (node (lf 35736342749209) (lf 136349911810076) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 122055320911886) (lf 1581121) (lf 1581121)) (lf 1639378441399517228) (lf 3359063)) (node (node (lf 1333096278779019272) (lf 7895918118056491204636) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 110514274869385) (lf 129754989428796) (lf 110514274869385) (lf 110514274869385)) (lf 8121131093) (lf 13087604776))))) (node (node (node (node (node (lf 286725) (lf 12080734260) (lf 286725) (lf 286725)) (node (lf 12416589993) (lf 6862945485923151052828) (lf 12416589993) (lf 12416589993)) (node (lf 114912455598217) (lf 1605700) (lf 114912455598217) (lf 114912455598217)) (lf 7852564565)) (node (node (lf 110511187370119) (lf 954849991749959710) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783085) (lf 1144052852273938528) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 140750105870396) (lf 14295916693) (lf 14295916693)) (lf 141304358985951)) (node (node (lf 14429642887) (lf 1144019867797536832) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 140746884644876) (lf 35738222026805) (lf 35738222026805)) (lf 122610177982622) (lf 3424537)) (node (node (lf 53330676293661) (lf 117658348077086) (lf 53330676293661) (lf 53330676293661)) (node (lf 96716463925156082222497824) (lf 140747018862606) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 130307900350637) (lf 3277151))) (node (node (node (lf 1335435) (lf 16644137080) (lf 1335435) (lf 1335435)) (node (lf 7315234829) (lf 9371909845535072895004) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 130857722298476) (lf 1925259) (lf 1925259)) (lf 1693423836756607032)) (node (node (lf 918820095354028164) (lf 131952939196460) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1387172460931514421) (lf 96766150443016) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 999917328870719638) (lf 129755526299716) (lf 999917328870719638) (lf 999917328870719638)) (lf 70927023808577)) (node (node (lf 10805780629) (lf 1144030862913814612) (lf 10805780629) (lf 10805780629)) (node (lf 68723570745373) (lf 8781532961585907662860) (lf 68723570745373) (lf 68723570745373)) (lf 15772475619) (lf 3178801)) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 96766955749396) (lf 141300197695649) (lf 141300197695649)) (lf 13503584176538449985582) (lf 3178861))) (node (node (node (lf 13221568645) (lf 900803497686532120) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1080959579623637036) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 8707800039481580060704) (lf 6375989319) (lf 6375989319)) (lf 16980598971)) (node (node (lf 115458788458643) (lf 954862086377865268) (lf 115458788458643) (lf 115458788458643)) (node (lf 1564839) (lf 96766150443016) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 8707863116264642429008) (lf 1794139) (lf 1794139)) (lf 1157564759124410560)) (node (node (lf 10805813389) (lf 138547794247776) (lf 10805813389) (lf 10805813389)) (node (lf 139100905971869) (lf 7674512145478718750734) (lf 139100905971869) (lf 139100905971869)) (lf 1612349146651181094) (lf 3350935)) (node (node (lf 15369412741) (lf 136351925076026) (lf 15369412741) (lf 15369412741)) (node (lf 11953868501719538221060) (lf 9445669795834234535956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 132507192107217) (lf 3252619))) (node (node (node (lf 10134560903) (lf 774704907143184412) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 9372062976718496792620) (lf 131403384938639) (lf 131403384938639)) (node (lf 16107839688) (lf 108863462883376) (lf 16107839688) (lf 16107839688)) (lf 16980599021)) (node (node (lf 7822230220957885309074) (lf 102263910301754) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622761) (lf 130851011411976) (lf 12416622761) (lf 12416622761)) (lf 138552693850268) (lf 3326217)) (node (node (lf 122608365592719) (lf 86871887822876) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 103363622961166) (lf 8523341855) (lf 8523341855)) (lf 1007723) (lf 3195211)) (node (node (lf 11745419427) (lf 139652339056726) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575462789314) (lf 107763951239216) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1666398940121808978) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 12886040640) (lf 548899) (lf 548899)) (node (lf 828759099802173576) (lf 6420241642551826022428) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 647235) (lf 1622086) (lf 647235) (lf 647235)) (lf 16712114389)) (node (node (lf 900812293645844612) (lf 1116979578335592478) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607919) (lf 78074452492296) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295802005) (lf 8707755023276515573828) (lf 14295802005) (lf 14295802005)) (lf 140204578824415)) (node (node (lf 18143619768329) (lf 109960491696200) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064504365) (lf 7231916387398939181068) (lf 33539064504365) (lf 33539064504365)) (lf 53332689952801) (lf 3293473)) (node (node (lf 10625756967207516225564) (lf 139648580960286) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421857) (lf 107762072190996) (lf 106115691421857) (lf 106115691421857)) (lf 139104127590605) (lf 3440993))) (node (node (node (lf 1597603) (lf 17046790270) (lf 1597603) (lf 1597603)) (node (lf 59927477723149) (lf 9150611967044938924060) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906513101) (lf 8781442900588476366880) (lf 15906513101) (lf 15906513101)) (lf 16712114361)) (node (node (lf 1171471) (lf 810743599766863918) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 1114120) (lf 12416622741) (lf 12416622741)) (node (lf 16711868617) (lf 114362497499206) (lf 16711868617) (lf 16711868617)) (lf 70926889394241)) (node (node (lf 10805780617) (lf 1035945575126450262) (lf 10805780617) (lf 10805780617)) (node (lf 106115557187741) (lf 8707800028486463782924) (lf 106115557187741) (lf 106115557187741)) (lf 59930162520133) (lf 3326257)) (node (node (lf 1859747) (lf 11677728814) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595545760) (lf 7305793440084505690132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140203907735783) (lf 3309933))) (node (node (node (lf 1220741) (lf 83572212629528) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 7084387488397454164012) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 140748226822176) (lf 6375989263) (lf 6375989263)) (lf 16846250171)) (node (node (lf 46731190542357) (lf 107214464090164) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 8191237149027105013768) (lf 1515577) (lf 1515577)) (node (lf 1794259) (lf 140751448047696) (lf 1794259) (lf 1794259)) (lf 3162371)) (node (node (lf 12684861581) (lf 1117018065000661092) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 103363622961166) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 131407143297191) (lf 3522881)) (node (node (lf 1026919682362589316) (lf 12885688384) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 8412670172896167502018) (lf 130851816718356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507191877809) (lf 3449251))) (node (node (node (lf 11208351879) (lf 864776899690758172) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 9297996781644673400884) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916691) (lf 8707800048277673082928) (lf 14295916691) (lf 14295916691)) (lf 141304224653501)) (node (node (lf 1677910035) (lf 1144016569262653498) (lf 1677910035) (lf 1677910035)) (node (lf 12953526425) (lf 7305550241306580729868) (lf 12953526425) (lf 12953526425)) (lf 53332690034719) (lf 3260685)) (node (node (lf 999903581619609742) (lf 102265050841116) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114341567) (lf 8781532962685419290638) (lf 17114341567) (lf 17114341567)) (lf 16040943843) (lf 3178833)) (node (node (lf 15503515783) (lf 17046683744) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575395639430) (lf 1441840) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056419) (lf 10201686040)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (node (lf 1342130966965370924) (lf 9150368772665060474908) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679555) (lf 129756331606096) (lf 1679555) (lf 1679555)) (lf 16980549813)) (node (node (lf 1155211) (lf 92368305651752) (lf 1155211) (lf 1155211)) (node (lf 132504104607913) (lf 5903624711100845686792) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 114362363281476) (lf 1761367) (lf 1761367)) (lf 1153061709118423230)) (node (node (lf 10330428900450345598984) (lf 1135017066589290568) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860077) (lf 8707655913298387664908) (lf 68723570860077) (lf 68723570860077)) (lf 1585320401457250336) (lf 3424553)) (node (node (lf 106113677910169) (lf 16107503656) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 129752305074196) (lf 141300197744801) (lf 141300197744801)) (lf 8855504637150434525356) (lf 3391845))) (node (node (node (lf 1409359877) (lf 774702708119928856) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 9372062967922403770396) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 7305793446681575456800) (lf 13758931085) (lf 13758931085)) (lf 8523849851)) (node (node (lf 1216014783430770703) (lf 963877534318641198) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443154581) (lf 7231844327605877866504) (lf 16443154581) (lf 16443154581)) (node (lf 14295834777) (lf 8781650087062056714310) (lf 14295834777) (lf 14295834777)) (lf 141304359002353)) (node (node (lf 1286173) (lf 1144031966183538774) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 8707863078881247084556) (lf 106115557138605) (lf 106115557138605)) (lf 15906676963) (lf 3522869)) (node (node (lf 15369412771) (lf 109963242962996) (lf 15369412771) (lf 15369412771)) (node (lf 565315) (lf 8781532965983954173972) (lf 565315) (lf 565315)) (lf 140203773485231) (lf 3285391))) (node (node (node (lf 1006706695) (lf 131951597019160) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 9150449846254446313516) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791076936) (lf 8707709976285125509168) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 70926889607277)) (node (node (lf 99516071190675) (lf 1116999922052169780) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 108860778528776) (lf 8120639541) (lf 8120639541)) (node (lf 14698586269) (lf 9445804944504986124382) (lf 14698586269) (lf 14698586269)) (lf 3449251)) (node (node (lf 34636831121423) (lf 138554572824700) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592315) (lf 1163278) (lf 4362592315) (lf 4362592315)) (lf 130857387475110) (lf 3227973)) (node (node (lf 2751782947) (lf 136352327729216) (lf 2751782947) (lf 2751782947)) (node (lf 8412670172895966150788) (lf 103364830920736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 141303419117745) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 85771235885084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 131954281021504) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 140749300564016) (lf 1744981) (lf 1744981)) (lf 16980484285)) (node (node (lf 10268893331) (lf 963877535526600768) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 87970325725196) (lf 16711622809) (lf 16711622809)) (lf 69825364451359) (lf 3211535)) (node (node (lf 18144022470681) (lf 10469769244) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 114358739402766) (lf 17114325167) (lf 17114325167)) (lf 68726792478821) (lf 3342673)) (node (node (lf 31339370061833) (lf 138555109113976) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 108864268189756) (lf 44535120453641) (lf 44535120453641)) (lf 2007157) (lf 10604339230)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 9150539909450900865052) (lf 3288702989) (lf 3288702989)) (node (lf 1794243) (lf 130856782774366) (lf 1794243) (lf 1794243)) (lf 9298276040562678857908)) (node (node (lf 147337511018500) (lf 864785695783780396) (lf 147337511018500) (lf 147337511018500)) (node (lf 1080969475564880044) (lf 81372987424776) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134471) (lf 122058944790596) (lf 14430134471) (lf 14430134471)) (lf 70927023841401)) (node (node (lf 88520954929289) (lf 116561319559252) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311917) (lf 7674728317161321299980) (lf 68723839311917) (lf 68723839311917)) (lf 1859683) (lf 3162411)) (node (node (lf 864779649745649816) (lf 116559775957036) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728433) (lf 87970862596116) (lf 141300197728433) (lf 141300197728433)) (lf 1957999) (lf 3424615))) (node (node (node (lf 4630683653) (lf 837753102903230488) (lf 4630683653) (lf 4630683653)) (node (lf 15906349229) (lf 864783493874843688) (lf 15906349229) (lf 15906349229)) (node (lf 5436465223) (lf 9445615759235775758368) (lf 5436465223) (lf 5436465223)) (lf 8523833403)) (node (node (lf 95668115988618) (lf 1144009972192886830) (lf 95668115988618) (lf 95668115988618)) (node (lf 1396149973103722518) (lf 8707583853505326350344) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 117661972889752) (lf 140750776959046) (lf 117661972889752) (lf 117661972889752)) (lf 141304224751857)) (node (node (lf 33537050976269) (lf 16107266144) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472877) (lf 130851279847436) (lf 139101174472877) (lf 139101174472877)) (lf 15906676933) (lf 3506487)) (node (node (lf 12148088965) (lf 105565599039546) (lf 12148088965) (lf 12148088965)) (node (lf 1728707) (lf 8191291198819703324692) (lf 1728707) (lf 1728707)) (lf 1144046262788374702) (lf 3359091))) (node (node (node (lf 1543626759) (lf 1143997877564981272) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 1135001672419639340) (lf 131403519221927) (lf 131403519221927)) (node (lf 131955422757064) (lf 107763951239216) (lf 131955422757064) (lf 131955422757064)) (lf 14020102025499227553852)) (node (node (lf 99516071190661) (lf 900822189384204346) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825541145) (lf 114358336749576) (lf 3825541145) (lf 3825541145)) (lf 119860996178076) (lf 3178761)) (node (node (lf 105014166282383) (lf 1144052853146370172) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 87970459942926) (lf 4228341807) (lf 4228341807)) (lf 893035) (lf 3211591)) (node (node (lf 11342766243) (lf 16107765832) (lf 11342766243) (lf 11342766243)) (node (lf 98530627489893313900199942) (lf 129753110380576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1153054011731607728) (lf 3416479))) (node (node (node (lf 9740205152082650513412) (lf 1116999920441557020) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416605737) (lf 9372062987713613070400) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 114361826410556) (lf 1745107) (lf 1745107)) (lf 14093889002893577404510)) (node (node (lf 10671546515) (lf 131954281373760) (lf 10671546515) (lf 10671546515)) (node (lf 137451705696443) (lf 122055186694156) (lf 137451705696443) (lf 137451705696443)) (lf 105785658228184424395685918) (lf 3326223)) (node (node (lf 53328528793625) (lf 138548935098396) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221944865) (lf 8781650056275731136526) (lf 35738221944865) (lf 35738221944865)) (lf 13429788191944845590572) (lf 3408215)) (node (node (lf 10920724719606218145800) (lf 711654509474201628) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399367) (lf 130854501072956) (lf 14027399367) (lf 14027399367)) (lf 8121131061) (lf 11543863340))))) (node (node (node (node (node (lf 155655) (lf 13087703092) (lf 155655) (lf 155655)) (node (lf 11879653513) (lf 7822176177757792567324) (lf 11879653513) (lf 11879653513)) (node (lf 13490495625) (lf 129755526299716) (lf 13490495625) (lf 13490495625)) (lf 7852433461)) (node (node (lf 110512261243017) (lf 963877533244899358) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030849709) (lf 9372081032898448162936) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745093) (lf 7674737355146901635140) (lf 1745093) (lf 1745093)) (lf 141304358887647)) (node (node (lf 7895918115861830975622) (lf 1144021520621748288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026797) (lf 7231844329804901122060) (lf 35738222026797) (lf 35738222026797)) (lf 139652943790238) (lf 3490073)) (node (node (lf 53330676293657) (lf 10603986974) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288241696) (lf 87970862596116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139104396091621) (lf 3318163))) (node (node (node (lf 1597579) (lf 16644595832) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 131951865102364) (lf 33538393350157) (lf 33538393350157)) (node (lf 1053962173263921290) (lf 140753327095916) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 206716307144760)) (node (node (lf 918828891447050372) (lf 1116987274916986924) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716799950966136852) (lf 103363220307976) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14430150857) (lf 130855037943876) (lf 14430150857) (lf 14430150857)) (lf 70927023611969)) (node (node (lf 10268876937) (lf 117657073090646) (lf 10268876937) (lf 10268876937)) (node (lf 95509714830349899516968988) (lf 8191246158425383026700) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15504007331) (lf 3211569)) (node (node (lf 319523) (lf 138550008840236) (lf 319523) (lf 319523)) (node (lf 141300197630113) (lf 8707655917696434176020) (lf 141300197630113) (lf 141300197630113)) (lf 13503584176538181550126) (lf 3195245))) (node (node (node (lf 10000375941) (lf 954846693215076376) (lf 10000375941) (lf 10000375941)) (node (lf 3288719375) (lf 6862999537914772619308) (lf 3288719375) (lf 3288719375)) (node (lf 7449731143) (lf 122056528871456) (lf 7449731143) (lf 7449731143)) (lf 17114816747)) (node (node (lf 1220629) (lf 963869285632622644) (lf 1220629) (lf 1220629)) (node (lf 1564823) (lf 103363220307976) (lf 1564823) (lf 1564823)) (node (lf 6376087635) (lf 8781650092559614853200) (lf 6376087635) (lf 6376087635)) (lf 1157564759124345024)) (node (node (lf 12684894365) (lf 138551552344160) (lf 12684894365) (lf 12684894365)) (node (lf 139100905906333) (lf 81373390077966) (lf 139100905906333) (lf 139100905906333)) (lf 1612345298024710182) (lf 3375425)) (node (node (lf 810742502202294404) (lf 138550948364346) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 11953940559313576148996) (lf 122055723565076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507192107185) (lf 3375481))) (node (node (node (lf 11208302727) (lf 783712106397941788) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 864786792409727022) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 8707755012281399296048) (lf 5839167571) (lf 5839167571)) (lf 16980598973)) (node (node (lf 7822230218758660702340) (lf 131953878720570) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 140746616209416) (lf 12416622745) (lf 12416622745)) (lf 1826911) (lf 3178765)) (node (node (lf 855771900802154638) (lf 92369446043676) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953575611) (lf 7305793436785970806798) (lf 12953575611) (lf 12953575611)) (lf 16040960235) (lf 3244363)) (node (node (lf 15503515811) (lf 1966176) (lf 15503515811) (lf 15503515811)) (node (lf 963880284776317062) (lf 108863462883376) (lf 963880284776317062) (lf 963880284776317062)) (lf 2056437) (lf 3441023)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3959808045) (lf 7084324429206577840156) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 129755660517446) (lf 876623) (lf 876623)) (lf 16712114357)) (node (node (lf 7379454317793297612932) (lf 1144001176099864606) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751766697) (lf 5903597689503081414664) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443416725) (lf 8781541999571487998020) (lf 16443416725) (lf 16443416725)) (lf 140203773386943)) (node (node (lf 18143619751945) (lf 109964249792584) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 7305703363693911605260) (lf 33539064504349) (lf 33539064504349)) (lf 70925010329633) (lf 3326241)) (node (node (lf 10625756967207516225560) (lf 94569274638376) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744829) (lf 114359142055956) (lf 141300197744829) (lf 141300197744829)) (lf 139104127590573) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 17047249022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025453) (lf 1117024659453181980) (lf 12685025453) (lf 12685025453)) (node (lf 14027432077) (lf 7231970441589584003104) (lf 14027432077) (lf 14027432077)) (lf 17249018041)) (node (node (lf 1215997190170861574) (lf 900815592314437678) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16443187381) (lf 130851011411976) (lf 16443187381) (lf 16443187381)) (node (lf 14430052505) (lf 8707800060372300988486) (lf 14430052505) (lf 14430052505)) (lf 70926620958785)) (node (node (lf 12416458905) (lf 131955757768790) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472891) (lf 8781587004781436207116) (lf 139101174472891) (lf 139101174472891)) (lf 64328745918533) (lf 3375413)) (node (node (lf 11611218083) (lf 16107552814) (lf 11611218083) (lf 11611218083)) (node (lf 9445602264933595480224) (lf 7674728321559367811092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507192058031) (lf 3342701))) (node (node (node (lf 13221666949) (lf 107212585041944) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060943) (lf 9297996777246626889772) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 9445795903220870905888) (lf 7449731087) (lf 7449731087)) (lf 16846119099)) (node (node (lf 46732801155093) (lf 1026919680415924276) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 107761266884616) (lf 4362543157) (lf 4362543157)) (node (lf 2056411) (lf 129757271130206) (lf 2056411) (lf 2056411)) (lf 3252619)) (node (node (lf 846764701413179532) (lf 1135033559263707238) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9298010295745849426076) (lf 107761669537806) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 130857387704518) (lf 3547567)) (node (node (lf 1026919682631024772) (lf 125357211287616) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 7822338331541218279556) (lf 140747421515796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 141303419347153) (lf 3473785))) (node (node (node (lf 13355835527) (lf 954848892238331932) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731410574) (lf 9298023803242437673012) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 122057602613296) (lf 14698602707) (lf 14698602707)) (lf 17249050813)) (node (node (lf 2080579607) (lf 900825487919087680) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 78074720927756) (lf 16711688377) (lf 16711688377)) (lf 69825498701911) (lf 3293453)) (node (node (lf 8191210140627843072142) (lf 105563585773596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 108861181181966) (lf 12819325087) (lf 12819325087)) (lf 16846282987) (lf 3211601)) (node (node (lf 8486285992611741450374) (lf 16644964472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 129754184122416) (lf 1646665) (lf 1646665)) (lf 2056403) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 1138784) (lf 1335429) (lf 1335429)) (node (lf 1342130966965354530) (lf 9150422815860589019164) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794253) (lf 130855843250256) (lf 1794253) (lf 1794253)) (lf 16443547861)) (node (node (lf 1171595) (lf 1134999474403246120) (lf 1171595) (lf 1171595)) (node (lf 864788446912544936) (lf 6936642379230459625480) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1540282755446358038) (lf 8707800059272789360708) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1153061708313116862)) (node (node (lf 88520954929301) (lf 1144024265844047944) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221977645) (lf 7305757406889440149516) (lf 35738221977645) (lf 35738221977645)) (lf 1585337444088922144) (lf 3457321)) (node (node (lf 106113677893785) (lf 95669054717996) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171377) (lf 130851816718356) (lf 106115557171377) (lf 106115557171377)) (lf 9298240007368015970476) (lf 3457381))) (node (node (node (lf 4630585349) (lf 783709907374686232) (lf 4630585349) (lf 4630585349)) (node (lf 130304812916909) (lf 1144001175227203614) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941709) (lf 7674728328156437577760) (lf 1941709) (lf 1941709)) (lf 8389615707)) (node (node (lf 96217938911367) (lf 95666840535086) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675520925844) (lf 7305631303900850290696) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16711852185) (lf 9445732873716808532038) (lf 16711852185) (lf 16711852185)) (lf 141304359002305)) (node (node (lf 18143888187405) (lf 125357412614240) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557138589) (lf 8781650055176219508748) (lf 106115557138589) (lf 106115557138589)) (lf 15369789637) (lf 3359031)) (node (node (lf 12148121769) (lf 12080382004) (lf 12148121769) (lf 12148121769)) (node (lf 581699) (lf 9445615752638705991700) (lf 581699) (lf 581699)) (lf 140203773452463) (lf 3309935))) (node (node (node (lf 1543577607) (lf 1116976279800709144) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 9298023798844391161900) (lf 61026049777679) (lf 61026049777679)) (node (lf 184723389923400) (lf 7305793455477668479024) (lf 184723389923400) (lf 184723389923400)) (lf 70926889492541)) (node (node (lf 99516339626131) (lf 1135006071473012788) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 8707754990291166740488) (lf 4362543145) (lf 4362543145)) (node (lf 16980336797) (lf 130857722298476) (lf 16980336797) (lf 16980336797)) (lf 3514795)) (node (node (lf 52229017165839) (lf 139654083993726) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592303) (lf 129751902421006) (lf 4362592303) (lf 4362592303)) (lf 1071983720075411622) (lf 3293509)) (node (node (lf 3154452519) (lf 138551351017536) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 107762877497376) (lf 1630279) (lf 1630279)) (lf 1153054011731837136) (lf 3219847))) (node (node (node (lf 1122313) (lf 1035935127148740636) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 1135012667535917120) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 107764756545596) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513900345131196)) (node (node (lf 10671562903) (lf 105562445185088) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 96766418878476) (lf 1531963) (lf 1531963)) (lf 69825364418591) (lf 3244303)) (node (node (lf 35736342749213) (lf 125354795368476) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 8781587005880947834894) (lf 17114325151) (lf 17114325151)) (lf 68726792429613) (lf 3391829)) (node (node (lf 10920724719606218145800) (lf 139654620758136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120437257) (lf 122058407919676) (lf 44535120437257) (lf 44535120437257)) (lf 8389599349) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 9298113862040845713436) (lf 7315267629) (lf 7315267629)) (node (lf 1925315) (lf 1933420) (lf 1925315) (lf 1925315)) (lf 2039929)) (node (node (lf 147337511141389) (lf 878307491996762156) (lf 147337511141389) (lf 147337511141389)) (node (lf 1080969475564880040) (lf 8781316786604770230280) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038151) (lf 8707863109667572662340) (lf 14967038151) (lf 14967038151)) (lf 70927023841377)) (node (node (lf 10805780631) (lf 1035944471856726100) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311901) (lf 8191237151226128269324) (lf 68723839311901) (lf 68723839311901)) (lf 6913040483) (lf 3195179)) (node (node (lf 105563922088092) (lf 117659287601196) (lf 105563922088092) (lf 105563922088092)) (node (lf 141300197728417) (lf 8707583860102396117012) (lf 141300197728417) (lf 141300197728417)) (lf 69826438291503) (lf 3457383))) (node (node (node (lf 9463472261) (lf 878304192119652376) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 1134999473396383784) (lf 15906218125) (lf 15906218125)) (node (lf 6376005711) (lf 108862389141536) (lf 6376005711) (lf 6376005711)) (lf 17114833147)) (node (node (lf 783713206178758790) (lf 837768496066019380) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564857) (lf 8781370829800298774536) (lf 1564857) (lf 1564857)) (node (lf 136353804877976) (lf 9445795924111591833670) (lf 136353804877976) (lf 136353804877976)) (lf 141304224751809)) (node (node (lf 103914654638229) (lf 16107724896) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 140746884644876) (lf 139101174472861) (lf 139101174472861)) (lf 16443547845) (lf 3522871)) (node (node (lf 15369412777) (lf 109963645616186) (lf 15369412777) (lf 15369412777)) (node (lf 1859779) (lf 114359142055956) (lf 1859779) (lf 1859779)) (lf 1144046262788341934) (lf 3391859))) (node (node (node (lf 2617368583) (lf 1144021517937393688) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155279) (lf 1144008871808598060) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027423944) (lf 8707746005082144538672) (lf 14027423944) (lf 14027423944)) (lf 14020088513050675347516)) (node (node (lf 117110136316053) (lf 954865384912748602) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 8707800026287440527368) (lf 8120639529) (lf 8120639529)) (lf 138553096568988) (lf 3211529)) (node (node (lf 122606352326799) (lf 1144052856904466556) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 9445453619753585475598) (lf 8523341883) (lf 8523341883)) (lf 7449960547) (lf 3227975)) (node (node (lf 11745435815) (lf 139651399532616) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 130852622024736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1153054011597390000) (lf 3539325))) (node (node (node (lf 9740205152083657170950) (lf 810734803673841694) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369121227842879528) (lf 9372081002112122585152) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295916741) (lf 122058407919676) (lf 14295916741) (lf 14295916741)) (lf 14093889002893577404478)) (node (node (lf 14429642899) (lf 1116998270033264704) (lf 14429642899) (lf 14429642899)) (node (lf 16778756283) (lf 1146892) (lf 16778756283) (lf 16778756283)) (lf 140202699612319) (lf 3227925)) (node (node (lf 53330676293663) (lf 139648446742556) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567473) (lf 9445732842930482954254) (lf 70922862567473) (lf 70922862567473)) (lf 1639378441399468076) (lf 3473751)) (node (node (lf 11879653543) (lf 9150296715071022415900) (lf 11879653543) (lf 11879653543)) (node (lf 114912455614601) (lf 108864805060676) (lf 114912455614601) (lf 114912455614601)) (lf 8389566565) (lf 13087637548))))) (node (node (node (node (node (lf 286727) (lf 12483387450) (lf 286727) (lf 286727)) (node (lf 12416524425) (lf 756690505747988508) (lf 12416524425) (lf 12416524425)) (node (lf 14027399305) (lf 130855037943876) (lf 14027399305) (lf 14027399305)) (lf 16980582645)) (node (node (lf 756688309476966532) (lf 86870747512862) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 8190984947447971807240) (lf 106114751783081) (lf 106114751783081)) (node (lf 2007253) (lf 8191246189211708604484) (lf 2007253) (lf 2007253)) (lf 141304358887615)) (node (node (lf 1253401) (lf 954873081494143048) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 87970325725196) (lf 35738222026781) (lf 35738222026781)) (lf 139652943757470) (lf 3211553)) (node (node (lf 10625612834976808796184) (lf 16107421726) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268019740704) (lf 96766955749396) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 132507057823917) (lf 3375457))) (node (node (node (lf 1335443) (lf 16912572540) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 1116978477548699676) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027432133) (lf 140753461313646) (lf 14027432133) (lf 14027432133)) (lf 206716776947768)) (node (node (lf 918828892453707914) (lf 1135001673426501676) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1387172460663054356) (lf 107761266884616) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 16711868629) (lf 140750642741316) (lf 16711868629) (lf 16711868629)) (lf 70926889590881)) (node (node (lf 12416393365) (lf 117660831187030) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 108861046964236) (lf 106115557187765) (lf 106115557187765)) (lf 8634112179769926238370) (lf 3260721)) (node (node (lf 811043) (lf 139649520484396) (lf 811043) (lf 811043)) (node (lf 7121298999747529801888) (lf 103364025614356) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735787) (lf 3244397))) (node (node (node (lf 1155205) (lf 963853892469833752) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 7084360466799689891884) (lf 7449485359) (lf 7449485359)) (node (lf 5302181903) (lf 129753110380576) (lf 5302181903) (lf 5302181903)) (lf 17114816731)) (node (node (lf 46730922074131) (lf 963877534721294388) (lf 46730922074131) (lf 46730922074131)) (node (lf 1368215) (lf 7305793433487435923464) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 129756331606096) (lf 8255168603) (lf 8255168603)) (lf 1157564758855909568)) (node (node (lf 10537312397) (lf 139647305891936) (lf 10537312397) (lf 10537312397)) (node (lf 7084401006900703232156) (lf 87970459942926) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 131407143526599) (lf 3408193)) (node (node (lf 1026919682631073954) (lf 139650460008506) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 11953940565910645915652) (lf 8707863083279293595668) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 141303419363537) (lf 3408249))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 855780697969049742) (lf 131953073061934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107603027) (lf 8781541988576371720240) (lf 6107603027) (lf 6107603027)) (lf 17249050869)) (node (node (lf 7822230220957683957892) (lf 1116994971498381370) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 78074720927756) (lf 16711622837) (lf 16711622837)) (lf 53332690034775) (lf 3195149)) (node (node (lf 999887088878010510) (lf 94568469331996) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12953575599) (lf 107761669537806) (lf 12953575599) (lf 12953575599)) (lf 15906726115) (lf 3293515)) (node (node (lf 11745419399) (lf 16643981408) (lf 11745419399) (lf 11745419399)) (node (lf 1035937878814244998) (lf 114361021104176) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2007267) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (node (lf 1342104577880981538) (lf 7822194192156302082076) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 876635) (lf 130855172161606) (lf 876635) (lf 876635)) (lf 16980549861)) (node (node (lf 900812294652502150) (lf 1144021518340046878) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030833321) (lf 78074452492296) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 9445624786226239815748) (lf 16443416773) (lf 16443416773)) (lf 1153061709118554334)) (node (node (lf 10330428900450345598996) (lf 1035937874786959432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 8191147079233580695564) (lf 68723570860085) (lf 68723570860085)) (lf 70925010214945) (lf 3375401)) (node (node (lf 10625756967207516209176) (lf 102265856147496) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 122055723565076) (lf 106115691323553) (lf 106115691323553)) (lf 9298240007368016167116) (lf 3514795))) (node (node (node (lf 1089541) (lf 711652313336627224) (lf 1089541) (lf 1089541)) (node (lf 11879686285) (lf 1144046257217454108) (lf 11879686285) (lf 11879686285)) (node (lf 1679557) (lf 103364830920736) (lf 1679557) (lf 1679557)) (lf 140754200461496)) (node (node (lf 1216014782356905990) (lf 954858787842981934) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12685058197) (lf 6493974564656153624584) (lf 12685058197) (lf 12685058197)) (node (lf 16711868569) (lf 8781587036667273412678) (lf 16711868569) (lf 16711868569)) (lf 14167680482238421270592)) (node (node (lf 12416393353) (lf 1135024763170685014) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 9445669791436188024844) (lf 139100906021045) (lf 139100906021045)) (lf 1603345246266892386) (lf 3391797)) (node (node (lf 12148088995) (lf 102266661453876) (lf 12148088995) (lf 12148088995)) (node (lf 9445602264933327044768) (lf 8191237155624174780436) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140203907735727) (lf 3162479))) (node (node (node (lf 1613957) (lf 1035911486507892760) (lf 1613957) (lf 1613957)) (node (lf 3154436111) (lf 864785692898099244) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 9445804910420125663264) (lf 1712209) (lf 1712209)) (lf 9372081034554964132026)) (node (node (lf 46732801187861) (lf 1035926879670681652) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 8781532959386884407304) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 130856782774366) (lf 14967070931) (lf 14967070931)) (lf 3318163)) (node (node (lf 1302559) (lf 136355549110392) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 108861181181966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 130857387704486) (lf 3178821)) (node (node (lf 1026919682631073924) (lf 126456722931776) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 8412634141899923931268) (lf 9445795896623801139220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 141303419347121) (lf 3506553))) (node (node (node (lf 13355901063) (lf 954870333855924252) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 9298023806540972556346) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 129754184122416) (lf 14430134419) (lf 14430134419)) (lf 16980549869)) (node (node (lf 5838675991) (lf 954868683447631936) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 7674512144379207122956) (lf 12416524441) (lf 12416524441)) (lf 53332690001951) (lf 3326221)) (node (node (lf 999903581552427150) (lf 109961632350236) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 8707754993589701623822) (lf 17114325179) (lf 17114325179)) (lf 1126030764565946594) (lf 3244369)) (node (node (lf 1384489) (lf 16913399932) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 130853695766576) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 10470121500)))) (node (node (node (node (lf 1597573) (lf 1597536) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 864776896805077020) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 1818718) (lf 1925325) (lf 1925325)) (lf 16443547829)) (node (node (lf 1155085) (lf 1144006673658003496) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320616) (lf 7231790284410349322248) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1540278906820018198) (lf 8781587035567761784900) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1148555359906676926)) (node (node (lf 84122774184073) (lf 963886877818667092) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311925) (lf 103363488743436) (lf 68723839311925) (lf 68723839311925)) (lf 12987084341976450596896) (lf 3506473)) (node (node (lf 864779649745649816) (lf 102266124582956) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171361) (lf 140747421515796) (lf 106115557171361) (lf 106115557171361)) (lf 9298226494919463764140) (lf 3359079))) (node (node (node (lf 1409392645) (lf 878297595049787416) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 7379472340983537303592) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679501) (lf 8191237162221244547104) (lf 1679501) (lf 1679501)) (lf 8389615675)) (node (node (lf 86871016292486) (lf 107214061436974) (lf 86871016292486) (lf 86871016292486)) (node (lf 516119) (lf 7674566185375712411656) (lf 516119) (lf 516119)) (node (lf 16711753881) (lf 129755660517446) (lf 16711753881) (lf 16711753881)) (lf 141304358969585)) (node (node (lf 33537319477269) (lf 126453166162016) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472885) (lf 9445732841830971326476) (lf 139101174472885) (lf 139101174472885)) (lf 134706081079493) (lf 3408183)) (node (node (lf 11611218053) (lf 138550545711156) (lf 11611218053) (lf 11611218053)) (node (lf 1614019) (lf 7674737328758622568468) (lf 1614019) (lf 1614019)) (lf 1144046262788374758) (lf 3342703))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585039) (lf 9371810775139363586092) (lf 61027123585039) (lf 61027123585039)) (node (lf 184724396580942) (lf 7674728336952530599984) (lf 184724396580942) (lf 184724396580942)) (lf 114852675792889672658419772)) (node (node (lf 99516339658901) (lf 1144013270727770164) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 9445624753240890982408) (lf 4362543129) (lf 4362543129)) (node (lf 16980287645) (lf 140753461313646) (lf 16980287645) (lf 16980287645)) (lf 3547567)) (node (node (lf 52228882882575) (lf 1144050654123114616) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592287) (lf 130851414065166) (lf 4362592287) (lf 4362592287)) (lf 7449976939) (lf 3342661)) (node (node (lf 6912548903) (lf 139650862661696) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 122056528871456) (lf 56630687899719) (lf 56630687899719)) (lf 1153054011731837104) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 131951865454620) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622125) (lf 1144019866924875840) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 8781532987974186729532) (lf 64327135043605) (lf 64327135043605)) (lf 2089087)) (node (node (lf 10268893319) (lf 107215269396544) (lf 10268893319) (lf 10268893319)) (node (lf 4228358203) (lf 107761535320076) (lf 4228358203) (lf 4228358203)) (lf 105785658228184424664186958) (lf 3260687)) (node (node (lf 53328528793629) (lf 16107405340) (lf 53328528793629) (lf 53328528793629)) (node (lf 9371810785588751483038) (lf 9445669792535699652622) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1639370194860933164) (lf 3490133)) (node (node (lf 1333096279248805926) (lf 139654889193596) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 13490512069) (lf 1540156) (lf 13490512069) (lf 13490512069)) (lf 8121131109) (lf 11275427880)))) (node (node (node (node (lf 1597575) (lf 1966219) (lf 1597575) (lf 1597575)) (node (lf 4094009357) (lf 963856088607408156) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 1949806) (lf 1925339) (lf 1925339)) (lf 206716776947828)) (node (node (lf 1206988891270258692) (lf 94567328907308) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1080969475564863656) (lf 9445399573259522048008) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967038103) (lf 8781650085962545086532) (lf 14967038103) (lf 14967038103)) (lf 70927023841345)) (node (node (lf 10268893321) (lf 131955623551060) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810925) (lf 107761535320076) (lf 68723570810925) (lf 68723570810925)) (lf 15504023779) (lf 3244331)) (node (node (lf 105563922088088) (lf 11543511084) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115288670369) (lf 8781370836397368541204) (lf 106115288670369) (lf 106115288670369)) (lf 13503584176538450182222) (lf 3506535))) (node (node (node (lf 10000343173) (lf 864774700667502616) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884109) (lf 1144006672785342504) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 8191291205416773091360) (lf 7449747535) (lf 7449747535)) (lf 16980599019)) (node (node (lf 10134659219) (lf 864790093830291508) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 7231916385199915925512) (lf 1515687) (lf 1515687)) (node (lf 136353804779672) (lf 9445804931310846591046) (lf 136353804779672) (lf 136353804779672)) (lf 141304224686273)) (node (node (lf 10805813397) (lf 136348770959456) (lf 10805813397) (lf 10805813397)) (node (lf 103915996946589) (lf 9445795892225754628108) (lf 103915996946589) (lf 103915996946589)) (lf 1099008066820260036) (lf 3277117)) (node (node (lf 12148121733) (lf 116560715481146) (lf 12148121733) (lf 12148121733)) (node (lf 1613893) (lf 8707800032884510294036) (lf 1613893) (lf 1613893)) (lf 1144045712696983726) (lf 3473779))) (node (node (node (lf 4764852231) (lf 756690508633669660) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 1117024660526923820) (lf 131404458762415) (lf 131404458762415)) (node (lf 131955422757064) (lf 8781532981377116962864) (lf 131955422757064) (lf 131955422757064)) (lf 14020102025498824900668)) (node (node (lf 6641530511650192507012) (lf 963872584167505978) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 122054918258696) (lf 8120639513) (lf 8120639513)) (lf 138553096503452) (lf 3227913)) (node (node (lf 122608365609119) (lf 105563317338136) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 7231916388498450808846) (lf 4228243487) (lf 4228243487)) (lf 8255299691) (lf 3342663)) (node (node (lf 11342766215) (lf 138552693194836) (lf 11342766215) (lf 11342766215)) (node (lf 98531217821735768159698950) (lf 140748226822176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1007733) (lf 3359103))) (node (node (node (lf 9740205152083657170948) (lf 837756401438113822) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369129474381430828) (lf 139654083887200) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916693) (lf 129754989428796) (lf 14295916693) (lf 14295916693)) (lf 14093889002893577273406)) (node (node (lf 10671546503) (lf 1116999922857476160) (lf 10671546503) (lf 10671546503)) (node (lf 16778772667) (lf 129751768203276) (lf 16778772667) (lf 16778772667)) (lf 140202699579551) (lf 3375385)) (node (node (lf 35736342732825) (lf 95668115193886) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 129751902421006) (lf 70922862567457) (lf 70922862567457)) (lf 139104396091627) (lf 3490135)) (node (node (lf 11342766217) (lf 9371657643955939688476) (lf 11342766217) (lf 11342766217)) (node (lf 13490512009) (lf 114362363281476) (lf 13490512009) (lf 13490512009)) (lf 8389566549) (lf 11678081070))))))
set_option maxRecDepth 524288 in
private def p24192 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac43e81111a86212c381c6a510a6216c31e85f10d26149c281858502ca19d40bcc14509b5044615e82cf01de044448c870302f22484352811312461bfc31e86d905fe1cd446e888186a60aea43ec8ef107e04462328605019a03bc08887010da21dd423c4845905e18ac17682bf0542008c00888450395213e3a38700908f248c30280cd0da9211601180111086147c1fb853f038a16342c389511a9623ea41ac2bf057a1a442f5854e905f0bcc17682bd05721fdc00c8011011a20bc077883500ee2aaa421c51f0aa120ee1eb8ad2906b0b3c476890b0d561a940c289131222245431e82ff0d22236c2d585af06a60c0c48788ad03ae09e415d8d33070520be2498019004a0f9441f8d431096210c352885310b618f434885ab109e0f5c6a08ad28e8f1f6c397472d8c921a4a0bcc2c1057a02540b8817902ca220a381c1d703aa24744578d5b123d146e36c873505750ae6396862f0e060adc17382f305da0b2c15e87f7057212c42558917118a23c442389250c0a033446f86ab0d4a0614181892f125a24c4152863d0e5e1a4436885af0e8e211215cc72d0c5e1c0c15c82b705ce0bcc17682cb057a1fdc00c8011011a146c25388c511e2211c492890911be1aac352818500ee0c0c497892d126218f434885af116209e41c181fb0e8b1d243e587128a3718bc17382f300420044072851b1192246442587451215146e31782f309760b9c17682c1057a0254494851b117e20e435280ed11ae351c43e451b8022008431782e705e60394176851b11de20fc4768745819a357a28dc011004218bc17382f301ca0ae415b82c1057a0254352851b01da22044418d471245146e35282f305960af46b3885310b618f417f86910d2620ec2cd85af093213fc41a85f1105e0c0c13c851b02fa0e0c2a187450f2f1f843cb488181da03344408d5f1229220631e869309fe357c44049298842106426c492192421aac477490791aa1aac45f472d8046183400887058c12072a381c7f7057a0b2c17682f30e5a1c1425884a7121223c442388df124a01dc1a983030d561a940c2892d125e24c4089863d0e061a4436985af0e92211649488b08e0b1fdc39682f305da0b2c15e8705108a245c47784ab120e246403b86ab0d4a061448f89211246044c31e870305fe1a4436988dd0b5e1d241a98303115e24a613c83828e5b0b9c17982ed05960af441c88bf118a12ac46088c900ee1aac352818511a2235446b81130c7a1bfc17f86910db222f42d7873506a622ac0ea82ba8e0b0bb415f82bd0fee0254494870511e2237c39681d5116209c42d6892c8e0b1fdc6b18d67019a008400882e705e603941768019095602346b0801100320bcc255808d0fee24a46b18d67019a181401082e701ca0b2c15f87050bd6153c6b486ab0c8618f42d589509ad3357c48546438d561a9436a864312b524a66b1802100220b9c17980e512511c1615e82ff0fee358c6b380cd0c0a0b2c15f80951ad21b54471872d1276075445a85ad04e11b56352818511d6043c1818705054a1b543984d69857a0044173862b00461a4c24c85f10a3e072a6b3c2f305da0af441f884f1acb212c6a186a510a6216c31e85ab0d21358e010801105ce0bcc07282ed057a075c6b1872d1aca237e15e88df05fe192432189310d3e24ba494c0190022213c49480cd095602346af890e9acb359441d8d430c860bfa6b2c0cd05e60af400c8011095602346af890b11b61a9417f86491229358e17982ed00320044478883f095603340468d6191da357e03b8a9a8e5b1814165835306060aec39a86d90e5a0a8a6aec10f057633fc37f4d5b83d216b42a94d598c0e18ba6abc36b0c7a354c3494d55917622a410688ea9aa7108404a80250046006400885031a36064c0b24d5186e61a5412d82c89a9f04ac0464d4d82ca140a6a5c6ab1275352636a87049a8f13fc0b74d458c9217c26a1c84b10b21aac41f4d4180ee1faa69fc1250119338e3248ce29a7b1e5c3f0870e9a77088c2ad85789a731f843bc426d8c7a1a42135c26b058609b269bc123027e06820f6c1a903d934d632182fc9a6733fc3a243b183ca14942a743ad87620af41d64d318286012405146158c2a14fa697c36b0d2534b6177820a9a57011c39043a187420e441644d29893a0f92693c093047a10e402380a49a4b1e9c3a9c7c30ea5348e174820b05860ea2670c437008a051c0514a71809233821f3c3b907cd23f64ab893f0d4a23f21adc35506b60d845384d2185d20bbc0cf4d1f845e029268ec1e10aa5346e07a80f30a0610840164d19812a02e268bc1e91a2b147c2a74d1384fa344637387d50e49343e04a80b70172022c044810106e20bbc6724ced885a1172390c09319d91c6e3e9871a8d9b026c37486cd0ea60f12367c6cf0e4134362b284249a1717442304d09899e17c238ec7d50e39341e12680b099e333c438e4d058ac2091c10847598fa61d62681c55b0aed340615d872d19ff1f8439a4cfd840a022a67dc71b0fa61b9267cc05f016133de206821099eb1b94679c7d30de1046e08d82c899e31f543794cef8f561e143764ced885a0292675c41708b933a62ff86588f1b1e3c3c64ce788ca1252672c1e10591338e1b782fe85f70dbc32482fa99c310cc1e74cdf8b6a15560f4855499bb14742974cdb80de0faa66cc51d0a85) (q (ReplayFast.packedGroup 6 0x1b5e36b8732910f0dac34a48818c7a1a3a43bc7db0ee9218e19b82e10f93184c15a47bb8602220239ac8e51172083445147158fc21f120fdc2dd03f51b663dc87148c4b0aec39a86d90f8a18923a4c2e107510c360498291061a0902389c5fb0c490c3601180110619163648186ad128d12d63a483838f961f221a0c0ef01da249425a8886865f0cbc4a3869b12850cbe35386a112b505fe10688b482f304442108419004200440bf84db09b205e40a4813f01ca184c197834105c20eac1b58345902a1a844154341842e008c00888531126214c10b80230022251c31e887712750cbe20c842109b2184c1a08853065e227c4a3863d112224ea1a0c3ad05c20eac1b58815060f1a844aa8291115105e6088861d02fe12f420c842109b2136c0498179060e05341a087fb01261634120866f107e0e0a1a0c853065e251c25a819e865f008c00888330c26183c0e54307867a0d141974179822205fc20c842109b6008c008821702f21eec0e2417982f21a8440a41798832108426c8179102a085c01180110d5a0c1c2f2863d112a240a183c21700460044183866f0682218c47d4341842e008c0088894860f19d4309871282ff044423d8489090e05fc183814511060d040d048538d421a8c47a4341804600441a0430780460044183821710a6225641f81c490a7216c26b8d350336225447a88530d4624ec4a3863d06ea19d42e28690912b085c01180110d42224e356890311f618f443bc67510c716140e44853912623d4471827b060a2f82183c307102907ee0fd88478c4a0cb638a87b90f990c1e21084190d4e1a84419883f060e04cc26f832d0ff61636148881e865b008c008832d0c7a19d40e28383804600442c681ca865b024c4aa838311510c1e183832c907f0b8415a4833912a211a196c093065a135c43b886307071624120432d8126008c00888a712a20904186c58703950c1e42984d7114e0a444a8417f88421064049832d029a137c69a883f02fe0c1c44a83ad061a20cc1c1885390ee0a44431483390660a44429430d91320a44468430781260534464884b10e6238c064830c82ff34d4049814d056a0b8444a884b10e6238c47a817f060e2f4a44ac6a10d5a240c44d88fb0c7a22462c48674907f10642108093029a137c0118011042e1c4c15a81c905c220fc35086ad120623ec31e886b8b0a19d241fc84b10e623d418c817f17a51c4e10b86d3804600440e2432d8046004444184d70cca0cb444986ad11220d0619b8712865b0c0416e832d06821b4c464884b10e617ec06482a50e5e1b443e386248da7008c00886ad0da61c4e19d81c48da722fc41f886b070703240c08b8486830cdc1a0832f91361ab444f432d85ba0c0410b832d066e0cbc44a884b11c623d4439817f06a609ec1c187490be21b4c38982dd004600440e4851f126e075c0fb48958d5a20fc435818117b10cb618088ab0d5a220445f832d112922ae44088c8912b1a8444088bd11a2235c1b586910b5e083445548838602108420c84df10b6225419a8882912b224c35388949107220446486a711a9220616e85fb0c4a0a8c43ec7470f8d216e42389430d5223d2423c6a70d5a2402422c0f510770dd40b2430d861a2e9a0b5c36902c9059e0b382c502d51c1e0c486e70faa1c1a25ac375096920e649f842105c20eac1b5836912ae141444584f102f62f5a417c6d70e951eee2108419012605341a184d88e0b0d9417c44b5812a04046a342b985c2186415c41118222208a15cc33709120ad2088c7f7004a006400882b9092604443818705096212d430583e5118220e4046862f119201dc15f82ed107622fc46786a50aa623442d588d68e0b1c0c08882b909261fdc210809511921c14304862f057a0b0417688bf120e1a9446888d70b0a18f433a869302f23532382c7031192230c24980250042108423884230046233438284b7107203bc3dd862f057a0bb445f89070d4a234446b863d0be21a442d585268f771794303890711aa1a7446888d706d61a44349859b0b561394467879d99ce075c66c877d8efa1de63dc879c8e0b106421084bb05e618bc30384d88e071834173862e8223008c00882a102221bfe382862e8dab1b6442244978fb61c02088c7f7059e0a8415c8493084202540108011057a0b04176862b05e620bc25880e50222125c47788f5107e033407786d5120624a431e869309ca140c67381650ef205c436c86ff021d1b5624984210cee13b42808bc4892f124c01080110542039416082bd0e06125c48c80cd1721190e36c87bb0bc5125e07782c1057e0af41678493030a1a94321849705fe1b5448f89230b5620d236ac18501de1814066810f0daa1bfc34986d909ca21163bc8ce6892f03bc2f5885b0aa2119406683d5021e125c69c86fe8c871a940128021084211c416788450bd6216c30280cd108e3514321485b924218f449148478d5606141678605019a043c36a86ff0c7a1b644a688e90e6a075c4404845804a00641f586a50042108423882cf0846008c17f85f10a4e21142818693108d21163558075012a0594413841902f219d4298858508c210220bcc421083205e2381c025004210842388423083202540118d431096359438141118572124c0128021084220bc258847105e618ac17682c1057a1fdc1678423083202540118019108a) (ReplayFast.packedGroup 6 0x17c2492c03d0145248e17583a692430e8c0cf491f808e028a48ec5c7123310a4230491780c23462377c7430ddd245624284da922710f465847098f661c22488c72504fd243e24480e492171e6c3e587e49213132428249078992238a481c6110ce923ee04988fa9203025447d48fd806223b247dc061016d23d621b809511e3050c05148ef8062026a476c40d11bd20d6316883491d705140d048e987ee34a2473c03100f523962e485ba91c71a1428248df91aa026a46ec48b01c1236e116829491af15e4677809c87470e4c1d182c891ab33bc2bc48d19a3216b44ed48cf83de0a02466c6290be1232636485af0d851ca63c28728918b0574281489180722242461c04d085e12441e648c1806e04d404c48bf82b2056c16448bb83ae336245cc7850f5522d602783d09157107c28148a98b4e1092396c36f0e592296021840507a1228e178820a911b035c425c2e5056920662e384608fe701e4378c6f10fa61b6a3efc0950ed30b0415e816e8e5f1da420847018ea21db236fc0390136114c311c6ef0e861dca1a8c36d05f10d0604d86e900f60cf63e186de81931c044138341019205c419e862307590d061a080c902e222a41a88623819205c435a88ab11490d4644687f286830d043f7817710290d0645180c90e0205c44558827067a1ad41d640c98e0205c421080950e5e22ec0b38501019224044a1834112b61a9445c8c72819322ec0b880950842059c3978501020205941b683510586212c2728423019231cc24e880b116a166c2dd85bf0d76210c40c882b100e208c2fb863b0d020b6431187158e2a1f7a45ac1711176212c45a87fe917b1f543d248b5812a22d2064c6990191212e04a884a91771cbc210850511490d061a08900917312bc36148b596c222c61298c70915f12fc25d86b7115b182c39a472f8e5e202a455c421012a1414280849f02d5229e244814c8fd70dac35c83ae8e0305c404a88150e0222ac45687eb02f61fcc4538369074e059419c832b058e1fec4038267041a1ffa456c8a50e0219442108419115a12a426c48ad8842354c1b58500914b05c404a8167114922ae32888a98842106426f4701812a05c440a86510842202c355872f0e02061463986c302ce1fac2578500914f025444cc2c1057a0592446c095113121fe1a9835910fe338c44647e18fc21f7a452c7f311472fa404a81551691227e16283ae9137216404d47518faa1d4244cc369075e0b040b2489190d20262439c48909b521a61e188598dde1d0c3ab484b86e2099c16381648f131d743e186f48e971d2c3a687dc8e5f05c401280230022006404a870102ce13fc1ba81651a3620540c287ea8e031fcc0be88148da304940444345819a0a921a0c943030a216215cc2770ffd07860f0855082ff0d9c0ee828704cd0326064881e82f304ac04440c982fe0444011801105720a4c19d8337019205e42eb40c982fe0ae419b833b004600440bc817f05720cdc19e811105260ba41a283010846108420c85dd089e22440b8838b1132082c0ee81e10b7e18f434984e509b6226c259886910060b4c2fd82a30e5e1b4438087890a26212c1a080c9021d21a643988690a260b4c2fd82a30e8e1e2244dc41908b9226620c8897880e1172448c11105720a4c2ee817f066e0cec1748423083200940118011075e0b0c1b58367041616fc0e684070c1e147c29f84850799222e24e850290ab129422e42b985720d1241cc40704151eee23d85f0868b04441978822860f0dcc2d781dd04e105fe18387030f76044444887bb060e04441718613036a0ad469a858d05260eb41d4836906ce04fc21085051aaa20e41a286a102fd20e647386a111c50d16452893f111621e418883448f77044418382e30c2606f40da82b50846108420c85930cea122431e84db0f76035c09f8703113220e442a430782220c1c197c2f11ab10c1e088832f11320ba418380230022253c3dd836b07520a3444b81cc913324ec4a786ad11f5225e08884230842106449d894f0d5a1eec47d863d09b60ba41b5869107520eac14381950b72130425e81e107c2210a435c60f10d5225616182bd04150cbe19781111123220c15c882291070ba41b5829307510cbe1838111004600442c68293075a20cc0ca84c11a46101c19785dc9067108420c84da8b1b163447e47bb92761a844aa43078c22044418388230e6b0bc4317434589e22fd2183c1110c220c1c1748d3501260d1431e86630e6a238c49d8293075209041b3817f82fe227a39ac2e901261a844aa8293075209041b38d54868b18441838d350cea1cd40118011068a1a841978954868b008c00883448e6b0444174836b0d220ea414385c5051a1cd2183c58d0c7a19d40118011060e0d1649d832f8b0a16240e6430780460044356883311f6085c0bcc5850399044608881790573224440a4179822220541a2832f02f2108420c8883060e218c15c80d709b50c1e3508897060e1eec46b488385d60dac441833d0755220e21084191106355a183cd350d420bac1d683ab06d60d9c4758307041a22ea449c1f7057633fc3874345902a04441a288918d5a202a429c0f119cd1636429858c868b05e419781111122355c1a2489182f206542108419110712a426d432f8222216c197836b02f20bac210841909be065444183aa8e671f1c368872f054d))) (q (ReplayFast.packedGroup 6 0xf8a05ec0950179336e1dc8cda88e30eec23840a78126029a054c0930151028604980a0879b0edc1e643e987720fa21f2c3b907c9149e1de852687970edc1e543d3876e0f4a1e8c3b707a10f3e1db83ce816f025405b40a581260292051c0930145123e1db848e91870edc461432f8d760cba43fc35710fd044634c811099c3024c6704a71876e29c23d9c47309b51e0e3d987829a230ffc0444cff8ea21b72247c04f085e123c29e83d2926f133449b4915885e2452662c25903d930ee12c82c88f6b1e143da4c25885e2f7e1db848507a52f5e33c85a296bb010c21783b7090a10141e64aa182422a825abc39f00c52c2636e86f300f202bc083814f0331018e0318b08968f0e3c12f829c961301941644aa195420382478c093086e23c2579c5570b452ba6473807905b6224a573c4c90a052a8600d8086951b34f40fb4a579a4a15da492c093086e050c49249cf87de00e44a18454939300c44e446e38e861b8a4e4c943127d255621780931a61250e3b686e7013124fe1f98454812331f42848c7a811f023c007809092770edc2178485009e0f320e7c05911cd071e0e78015038d02e604a806b04c602e249bc4cb0be124b649d8443088a331239ec2bb0e9a1cf248fc02701c924163f283830c3d23f61db8427079923e636e86e78faa1b9a1ecc3d917ed23ce1dd8424913b0edc02783ce881b0e0464143d9981622741ec8443088e2de21ecc3d9026622745f08c0b088a111c5ab8429099224c45c284db103218442528d410ce90f665f08c0b088e11141ec889d17021034216846108ba024c26481430146136c00b84a5115214023d5c4c909b5103644e8c0b088e2dfc3d58c0b113a111c20647ab9816111c2228be1113a24745c0440d844e2b9c206809d0dda1e143d588fd0af12276605889d0886305a467c6470d25229e688827e913b2f841ec80bb812a057405d8429099225542308505114e0dcc6a1473f80c200fc043440b8d0e09942dd43d99816110c5f0840b07b204cc435873f02722bea39fcc0b08161cfa385c09511390f662058c0b088e110c5bc8c0b088611145f0840b199e10a413988cf10d6051c23085c7075a23e460c814f0b8e110c5eb837b07b2245c4798aa90f0a1c2c0c3810d17890f662218bd706f609942d681690202273c1ec89c891f309cc21484610b8e0eb422e8095017616b42218bd706f626044e589cf02f60f644af84ad139123ce113840d0f5615e432a8cd0919f302c20588cf08863332467cc0b17c2102c2218445199e1cfc1bd842904e6089c23085c712851cfe2218c4488172f846058445088e1cfc205486b885a2156049891e8e7f04cc21484c909be136c39f861119fe19d434588550a011cfe5ee8139026e2d5c04a8b0119c22e52205c86b06f61cfc5f084c9081610b40498d47181609cc46783ad0f522414479850102022f841bd8273075a10b4605844702ca0af45ac845d094a13646ac87a491e713fc45485ab11e60f6447c49058126141440688a8919f171c3d4486b8e7e302c2238b468f5310b4230473f97c21324205842d0126351c139846108ba171c1d6873f17b60dec3d480b9003e1094454856d0a02129426c86750c0e30943d2c9d713961a844e9473f9a8e102c04984c917c210b423082730b8e0eb422e840d044e1cfc1bd87a90172003c00e801f084a22a42b68501094a1364328867510d615e430981cb0f4a07bc3ea872505011ea62d4880d08491cfe1138d470816024c2648be1085a118413985c7075a11742068c4b06fa19542bc87a50f521f543d987250e7e0c9415089050172003c00e801f084a22a42b68501094a136443588cf039524162d785a90a02109447b89050d4212ac47f48a7817616bc282489d816e02ec00f892c881708641398be11a8e102c48e83ad06f609cc49f440b97b6089c6a38be11816111c206840b123a2a32205cbe1099210a4205837b044e351c139840d012a24741d68937114e19442bc87ab0f0a1bb404e8241149e227421288a90ada295c33a860714a61a8459e4a8d91fa15e43d587850dda027457648fd8caa2e0a46bc48909b121a61be8bde8817089c6a38be11816111c206842908162ba44348a8d11ae10a432a8b5d0b8e101c22d486995d2089c47e865508c2171c5ae440b8852102c22e84071541102e113840b11fa2bca205c0950992194443486510caa2c2403f840b1875351e6058445183d35161bd827e9a871acc136440b87e2102a6a0c68b0a0134d6095819e8f97048c0cc479b8f961e6a395c7430e551ef63de85e29a6700740e44be1981610ec6084955885213245f084d892a31e943ea876c90d30254483816312a101fe217886880fb01fc000807c90d30edc4aa84d8881700e420584df09b204cc2398869013d346e2248cb092ab123c240895499ff171c342845b094a140237ec7c30df9338e1c1878a995307741344bf5894a140a5f0c4c902ba140c2528930914f13244534b858992137a4adc061007a022a4abc18f0ee61c363a1870c92ab253c212495189921a1426c850108d2121c4a78425077a17c417c864e929f15b42b585f0929b025405d494786f6062a453c4df114e13624a1c3ad127f09044cc493b8eea32bc2248ca88eeb10fc21e8cb2892f125c3ba493784822942498c42908b924be3468504925b16a42124929877a) (q (ReplayFast.packedGroup 6 0x9fc39287230e3a33cc6b08dee81ff03fc07a80889ccf022404581dd1ba114de01e85368467052c11980a69ccb158411185a3013e1bbc3db48d591aa027a731c3990535398602f83da9cbf0e740d04e5d82be067a72dc62308ad396601880530fb202bc473807906be03b413a81d50f79395e02c83da9cab1c041e14e538072026229bc4390a6d39461ff808d095e0f923a2c703038916662fb861e8b23164420b85988c8300b40f182c8870f1d141c3463f8c7e1904212467d86c219f2727c00f003a0732132c26502b62532726c4370286136a725c3b307ea1b32724c06d1a31391e319867c868b17fc16b83170689391634f83590709390e2d586949c830d5c1c24d31884e34c21a1c343111938fe066810e896b1aa416c8621096a0e1271ec44108aa38840584e3b8aca165271cc63d0d252a3637486e70ea62a341e24e37899210922dec6850b79386670c8774815308bc0544e3586ea1a5a719c4db09c6130c32887390f4615e23a6c0470e9922ae455850106ea1a42718c1a503b20842388c1a7034a1c42546c0590dba1d6c03c807b07ba0b6c546471183ee1c442974e2f82ba067a2c9c41f0b251c463c287109c5b107c26d4045808a051c0544dab806636aa715c47b090e364a6d2c1431b490476096811d059138a66ab86da9c4f057405b4e258bde15ba711ccf51ad5388637d87729c3f1b8c3b94e1d80b235f60188d7c9c3719a426c4e198eba1dba70bc77108a93856311809a9c2705743ed4e11806e026a707ccf30e45383622581550165382e0038dee9c1333cc0594e0799e637ea702c5650b75380e05f82c89c0330ec6ffc161016d37f63a883c48e77156c10e857711721cea6fdc05f088e02ba6fcc703097937de264814710e537d62ad876091f723ec1b889169be7058c47d4df1849a02ca6f7c55b043a08426f6c55b04211ee603383e70f720f926f5c06707720ffc6944d07889a341a6f4c2d30c41379e1298cf89bcb0b1c13445b1899212741f585b10a01378e23983c29bc31e4c32b4537846e0292298c5310a6e17c26efc6f3117a374a6eec5a10f6a1be26edc48507ee0f326ecc4731baf1d4c1e14dd58aae130c39c4dd38aae15da6e8c12f023e0b226e7c6e7118130ee05b8c3b1a31373613182650591372e0308d0e9b9305840b182c898770dc461d4dc78082018467e4dc5899213626e1c1b30059370615e81689afb04d46be8daa9b7f01a403582c88bc71ddc2f14a8d83ae2a3445d477b88ca125423c88770ef536f600e81ca99f7156c111821519f602726ddc3b91a1936e638486f69a7f00fc69f4db7808202226dac071059136ce2258155015d11c624c84709b6314ec2484daf80a601e26d6cd97013136ae08680789b5300f40514da7887208f40534da5887208dc0534da39b2a33e26d0c1af0059367e0ae89009b3b02e445f89009b3704ac6874d998136365e42c83c49b2b1bcc373809a9b2715a42b385f09b2307140e485390569363e1ee82430a8216e26c6c21b0ac223bc377872e9b1724dc2f885690849362624d84709b0f07bc03d48dd809a237244ec4310a762272074c3dd0f1233e2071c0e90026038a6c2c8ef11f2239a6c1c06d0f82346412c88bf073e04b40d04d7f886a14e42998d7e9b03198c2f848f38cde198c49b88f30be135fe49b84df09b6198c3dd4d7d91f202626b2c565046235926bdc6e519e635b2612c04f0a7630926bcccf519f135de20280889aeb10d46b9c6690b1d1efe37686e50d9e33cc3df4d71800e02c21fcc43107f214ec698492d846224b26b7cd6d0de61b9c04e4795809e14ec1e946498d921b1c31e869686df0dbc32486968ec714bc3ca87629adb091467c4cf799ee1f626b5c44d04a61f6239bc7790e6d35a605b80690591359e2b28d658b8a164a6a1c44d1a852d1e0958086925b01042e2820505322d1c14f825b125a046e094811a9ac71d5c37780989ac3001c0564d5f808e08bc0504d5b8d0a14026abccf3015d2f7e024843717bd35560f7827c9aa7006c04443e3893a0f8a005c24500161bcc058400b8e3a156c1228761001608426a6c3f10785352e095808e9a8f018c0434d4380a6341a6a0c7af0f3134f62a083df89260f7a68fc06d048602f239ec3a50b920a7229ec04d07a514d629a853d0be1055e0ab873c9a1f0104102808696af0e3c5ab4ae980620262248c42f009a12441e949c984c2346249fc053015d24b65ab80868fd308a447747db84c225323ecc05301611f5603680bc8fa7132c26685350be11f0e1268cf88413155c12685a28403080410482c88f8301b405b47bf8162001c10847bd80622ba23dcc0611a1d1b3601c86cc8f1f10ec4e44775887624fa3a6c0931a3d0f0e1d983c2878f0ecc1e343c587660f121efc3b507bd0f761da83dc87b70ed41ed4743925a10ec3ba47198e9a1c6237dc7430df51d863ea87608eff1e3c3bf47778f1e1dda3cac7b90f291ebe3ed87bc8f271f6c3ec47858fb61e4a3c0c7850fd11d063c287408ebb1f0c3ae47398fa61ce2006c7d300191d9e3e987ae8ecb1f4c3c045e38f82178a3b1c7bf0bc510463b284108ec31d8c208473b8ece104239cc76108210aee39d82ba8e6f1ce415d46cb8e6e0aea006c6cb001933e62238cf89a63010c1e748a5876e229245ac3b71169220e35c888287d70ee41f543e38772) (ReplayFast.packedGroup 6 0x105420f85968c47188c77a4fa59cb602627d1c15d12990aa615481c69f433e7c1f54d69917e35a27cfc10105913e763358e389f3710d4339814517092f5e2248bd69f3319e44f84f9780720fbc3808e7e9f2b101c22f4f93855e071a32bc69f0cad39164408e44870b1aa41c24e5180ce39421e6c447079917ee16985fa9d4f00ec753487d86d221f27acc3591eb1138e22384e28c770d7431d4233886e08ca389c2d30e2511c626784709bef10dc6fb4a5794ae0f12022c43700893e4621b82388687184c1a14f8f8c121cd27c6c67913ef27d44eb86a913ed3e2e38084549e8f10d47a34f8987320a7a7c3c06707fa33f2380c70107893e161c0827e9ebb01047ae4f8387fa24c27c0c12b11d53dfe1ff8d3e9e17012c78547b39dd61ecc7294d3187662242201c4031a613df602c8e9c9ef710ec1f98ee09ef310a4771445f8856174422f4cfd808233f27bbc5cb08c50f7e2a083df0a0502366e8808c82f301840bc4e0b8ed633cc3b6871d048a382c7844d0b8856342a584c05316113dd607687bc9ee7034c0164453887a114a7b8c0531b653dbe32187d70cb124a61dd892899db0fec676423d847a165a7b6c5cb08bd1e5621887949bb710bc6ed4e618ea61dbc22a44538a16114a1e6c3f11cc10126024848507993dae22580ae9ed301844e4487d83260baa2fdc5fb10fa37a2722c6950e5a0dac1a545b38b66109232bc6330cae39127b3c6370cb13d9627788529ec7186406e884a9ec30b7431043838706189a3a5cd390fad0e1616c85f5061218dc1c286578e96195a2fdc5fb05453d7e06b814c9ebb08140e44f5b86e61a527acc69f1eaf18cc33f4e759cea2ba278fc44d1e3d12d62fa84b49eab07bc1f6808c9ea713842948473078d3d4633684de8c7718ec33f4a4b8b8a292a7a7c5291b5933de3728cf30dda1b3c67b438785aa0e1c0fb4f4d85ce0ad2158c44705613d2e2e589189e93090c14e4f478ce616526b7c21b1add205640b881500593d161fd84629ccf0dc473346d1807e1b427a1c68902be141219cc339075902ce0598e0f04fd3d0602082a9040e071279fc27d05aa09fa796c6671e593cf633885f09e7712842a582c89e6f350c1268f369d233c246798e909e733c2479bce0f04f93cd62f8894f077a38da799c24504f908e6023823901493cc62878a169e5f01ac1344f2d8cc217c2789c05907e63c4c3ba4f2b8d7e0682781c06d0ee23c0c3da840f0b3d3c7e78f80b09e5312747644f2789260faa792c05b02a202ba791c125011d38a671480789e43053c083819a9a67003c6994f1f8df21ed42d14f1d803a0ec41f34f1b8d4a168a78cc3fd1e2f019c1f34f158882014c22a8f139c3e01ea788c4551c3e239a390c03d0e413c3e1268d1301393c3610d8b2091d70e644754f0b855e0712784c24501613c1e102829e9e0b14e429985f09e071dc43b587b50eca13e427b814f092602f41f582430a821692780c43d08ad3bfe21f843d193d164e20a85929dfb075c28e85449df7054c49f4ef9887e115a737c4471cdd3bde2158673028a165c26f85390a6624da77ac21b0135363e2ab855f0ec50ac602f8cf30eb2363c058423f8392071c0d582b10be1029e21c823f014d3bce1bd82809de310b43a64951843a156c22b89510aed3bbe01a83f507853bb648b88fb1ccd3bae01c83c29a8314742ac8d4119b139be3ac8cf300be398405784931cdd3ba67188cd89dcf10a422d4ee5886a107c2bf84e09dc70fec22e4ee180b20f7276fc22901351ece09987b291db08a44764edd816e067c034806b07453b6e68083449db310b41fe845c9daf05743e048e9877223a276ac06d1a530ee46944395872a080c14f4ed38992386e21a8e1a9c7f0b4471f4da9885a36a26dac06f1b690f3621983cc9da300dc04c8ecf8c4639fa766c2c704153b2e1f78cb69d9313242804ec787ea014c22086e50dd233cc19e80b1015e01ec74e80ed06be075416d8d5c9d7f0fec75f4ec580b20fc403c4ec3888a0f6a48fc04b123e0732760c84703ed3afe24e84b89d7b119423c4ebb8772109275cc10d031d18960f886249d6f01b41f24eb587ea2b82175c2eb07551e163c287c687970fdc1e54eb387ea114a6dec00f1b793ac621f84549d5f10bc1e94ead8096039401381ca9d57111c7304ea98882114a753c13b013125d64b78971078225d2752c4370286029a751c14901c53a862fc86209d3f0dd434a4a558a6a293602783d2949708c471d4a498446087c63f4a47828a0d2a522ca4514aa29241818a4c948b2914525830f148d2916184831714893a761fa803500f13a6e01c809a9d33110405847f380a61fcc0584e97828a3a5633684dc9d2704cc26e4e918ed61152747c6e70eda1152746c5c11c7536b601c8dac9d1703f401640ad80a602b2744c6331c8e19643c987e29d0f13b467347878fc21e1a742c44108a937a62fd8de89d071b5c3ee4e818072226c1e14e7f8876115270bc05300f5037e02580de8d9b0ecc3664be184fe2f843948e169cfb09fc7078cf89c07012c70180e09cf7018c04643e189460f842604e798b8e116a73bc557087e1ce273ac0531aae1b92472c68511c939ce0a7849309f539c611485789cdf053c2814e6d8dd21d4c1e1847309b9138e02f83dc89bb137420a84e29cd7088c04d4e6986e209a26b0c21d048a)))) (q (q (ReplayFast.packedGroup 6 0x37ac6668f01188d098e1318bea9bdf10fc0b048ed9c2a39fa205c49b094201b4255862d0c520f9c4a7854b08160b221ecc43b1519098e01e8c1d00723b7c373876d04523a0422a88ed0ca210f4758847304c637bc1ec8ed71835399624e8ae69bdf10f46f7879d182d37be32883d987b220d60a284dc84c700f460e80391dbe1b9c3b68459045211544768651087a39fc75886ed0e52098c6f78c0f1c92090c13f83790d56333c72487c106e201b46ff849d07d63b242ec8cd703d21b2441a82c89bdf00e476f86e70eda08a4740845511da194421e8e7f0dd61c24374833d0dda1b3c39484731cca302c0368e490486401c6228def128e13745e281491ff1401e24e83eb0b6a3b22732cadf09922b4c0368e49093a0fac2da85009b3b0b8416448d18072188c22a426391a2098c1ff900484c7402c80388d1007a04ac03081291b3a010404381ff1b3e098c01c88bf017a31b4638824304d237941b38921032e31cc09986791cc9402e637900791a204ac030803d007230741148edf0dda1ca468c824304fa07bc020808691a323445f547b987fe1ee2468d00b1bd600f401c90071dbe1b9c3b68eb108aa10f466783ff00c223441f35007a01637ac01e8ccd087a401a805cbeb007a00e460e8edf0dce1db473f8c0aa013143c22c5007988e333410d850b0dbd39a603683e71c9207a47345005808205e2801c0071bd924be264892ea003057405e448d891a0acc0724fff8aae16826c7c39d0966068201ec03d1b1e2bf27fec92515f9363e02388f48f3b01b43ce43dd80b20f723cec49d02ba141c1f585b501790f7601a807b1cae0f747be80ef0f3915762ae8d8e9ff71ad41364ff59ec60ad430984dc825301040948fac9fc30d9c1d44d2586ce09a201ec03d182115ee1e28d250af53f462ab84450e713bce3bf88528e4f1c243934ea380f201ec08381ef1d5911fe23f8ef29c631224751403d807a3f447188afc9e6b19843338f349c6338c45f54ee999ce1df4774464b8c960bf27d8c54b07d538c67188bd89de703042384e93844e3bca718cff51c623ac460f4e319fea30745558f910eda22f47fb86510ea23bbc23987730e1a1dbc19e871d086e38c46f78ffb117a3fdc328855b0ea23bbc23983b31f621d8426184d89bdf04346d5807d000e37bc12182791d261f52718c76d006a1d441e2852b1dde180c3b7833d0ee21ed439483d91c623f846074ff5983a2aac7c88437012a3fd4229845507b201b460b8fe587723f927fac76d0ea23bbc2398ff50eda22f47fb865117223fee0a384dc9ff310f463e4fe1887601647f04ff78ab608742bc4ff58eda1d4477784730ee61c343b7833d0e3a22f40868dab00fa001c028855b043a37bc2bc824304f2194405e8e93829e3a4c0c34ff39faa15041f34ff188e63ab27f7c4991ab53fb623285e31d793fae2ab85789fd33e44562468b8d16193a7f3c247043209fa7f2c5b11c6d031e063800c8ef31de43e64fe385563ab2718c5570ea23bbc38e88bd076608741238def04263f543b085791e7e09fc71880070c6e0d4c2338e9d0f5e042c3654fe1806a1dd4789876d0ed61dbc0f887510eb20cf41e183c51dc2395c6d5860319b23af43bb879e99bb180c3cbccdd19b21e5c3c8403d807a3042776c33f039500f67e88fe115fa00f460e4de5858a37922bec755117215f26f9c7a300061c6c6f749938bde14fa01ec03d17b1256e38e8dec92270cb431048fb89661362131c43b087a318201ecbeb132600f421d8912807b00f422a87710e5207bc48b8243043a09f201ec95b00c200f4043811f11f6098c48b49939dda3f9448b8dff1be600f4131c0611fc6098c2ec89929fcb37cc6ff8a38932701d451c80871fc6264c25b81d113ca27b428782dd03f20cb43134fe39ba2021a08bc03f022e02fc0704a39840e07fc164427784f609dc51c4d4581ea0b224a3c2271a8904de09b894694af155c52b4fe195fa3f7e1ff8eec9fab15847ea4d1f84fe053c68f4ea3855e3a8a7eec37306ce1b0a681c21d1a053ed603683f507da3ed47808ab89fb70fbc5934fd9848e168a0c5c3810a1a062a734c7c11cd239227eac2470b413f467e883ed1faa2ca47768fd799560fc456d4fd587da0fd41f78ad3164e3bb6030803d1dd93f467ea83ed00da39243e0837107ca04043dc8fd09fab0fb47e987b980821ee27e9c3f51555254628589509fa303440b446719f9e136c33889369f9f137c26e8487126d3f3612e894d06d20a6a6e1c1c31b853f2e10182ab038d361e0288d871a653f2609c8135171137fe0348dfe9f8f0abc09e8fc29f8b0ee4204880e9f870e641a74fc1882a107c2ca4fbf80d630ea7dec06d0f82056461d4ee5886a16447728596952304ec5484c27983614246134859813e21641e14fbb84ba056c05e473f82421cfa24fc2350ce616420b0c0390233385422a410580d2058424f80bf023204127dcc4350ce63eac7dbc2351e8d362e21a8d8a9f6b34a456f4fb3886a163c20f84d89c03111472b47018e02114a48fc2af123e071c08381ef00f903461f68adb07e23b546554005821a36ac00280d08553080c154412f9b9604bc0308e009f6310fc5e54cff87ea012c0e381cd03de009c06f80e7020e11cc03e8cff1ddd3ebe1f78e7e9f5b081c0434fab883e137a780c50b1e013ea601c8ef49f4f) (q (ReplayFast.packedGroup 6 0x2fdc32a8c0b088a15ea2b9c0ad044602d44a6815b1a3201ac01c8a570a52294c69940b58072295c29480ad0eaa1a6412e85730d2a02d41428918816b090c52f80b7016a195446a4a5f8d3234cc7278289050e1c0c5288a610d46297a05ac159016a2fdc1548c3a8ae7097412c857314a7080c6b448db9dae235446d865517ed236e1548fbc91ab155c7f587a30ece2f5c60b47a78ca221623aacc11015a1d541f68dc71fa51d5611180ad0eaa09847248fa30822058421d8cb08eab37bc05684110aee333a38fc6551fd515f616e8ec08aef389c7d1806b04ba04746b4839f1c5d15ce713815d1f4637fc007801d00d634cc12e81cb05920a0c172819e88a30e6446d4411887a05821a5c50908a1085657283f1197502b605683ed1262085212fc25317ad085610a8c1084b71c0c0e54215815a0fb47a483f5042a40f45724215815a0fd411183ed1e9200e481e8215013611042ad86ed0dce22e43b685771a76115c29486510caa1a9c3558ac5073208b441a848714a60aa4317421587ea40fc5474015803a005404441d380ce366a08dc06707d102b612d8f4b04b602b411182151e9209cc01c811b03a6335c81d8ae5040a101c6a541d384be00e41a581d319010d2e01c855720862fda12fcbcb174e113432a857a84b702b411182151e9200e480e8b83168a2d8c0e9c55b2085046e5c18b451702411c5b140ad828a046c1cc822d015a3c1c2e58205052a088c01c834b033a19441b8827103523d74294857d078902b601c8223073208b45a9811b015a3d2c214834b15c6194422688d482372d4c1168223042a3d2413980390ae6046c38f814503a5046e1168399040a0a5412d825f0236104238fd03115b5074e01c83b300a623bc82086cd1d021b9437486e70a5214b419e876d00f607bc16d81c70e061c7c06580c71422074c760471f9d0a2ef2056c8ef0dca1ba4679833d015915ce116839904e615c42ea8f0720562b6c81d8cc88237046c00e8d0e882301041028d4686970e640ce834b06da10a481c819d170a05ba10acf4904462d4c6108411042a00e481885730caa3d2c63d4573807215cc099871f013d15ce01c804b0f4e2aac1028aa108e60f0c2b987548f4f23bc38fc6ed0ae722e469d44118d9a085413980390822335c81d8ae5024208140479023080e332a208c039076640c438f86510ae619546408c7b089a04fc72c8e15098611cc6eb84108e3f00e438f8133013e1bb445c8feb183d1c7e60f804b00723fac38f87a7040a3764550471f807240c42268feb0f5a1bbc4778adb0af710a446a421580720e64116813d055e3f0c1a3865105ea012c2ad857b0a52073401381a301ce08542398dd70e3d412e2b88a489cb310a426f419782762ef2056c0531b5e239c08381ef032e02b414a4e2980a638a26f1c6dd0de6396246ac0390766155c2bc88d50f4e04cc3a98de31c652a3601c8a8ca093132473750478aae410a822c13f1541410e32a813b11a92a362238a8ca08323bc47c8daea077406c4774f93845a3e4a6ccc5291b313d2681d8f49207f0fb481ec2051a9540ee81d8f49080e40da81dcb530446407601c90311821351e7a08d469e932d4c7a4901d0ba62b6c2e985c90446332471188eea037113402986e50dd233cc19e80af0162406c03c501d96a63d2480e46c58d921b1431686871e7736d41f28f3b07cd40e681c81a0a03b088c81d83a5203940ee1f6903718214076555803911de014c37286e919e60cf403c807b020e07bc80e503981ea067281bc5d308c53d261118f48a06b1dac3b78cf3067a39627a4cb531e9200e4139902b07ea2b8c811c253204540ae04d86e9067a1b9467984411ff240ac5714f4984463d227bac053015e3dd403c5033807240c604d902f8dce40b63b68e84a057014c3ec80af00f2093c1288f749e933f4c01c809b0dce172422083a51e922aaa67dc13b019a0c0c03c800719f540a633686c4a04f1134812c2530f7f1efc04d5023888235c604d86ed0dca1b3c6798d711bd940862398e559caa11526a3c11b1a8d355e0a78d56a03f014c71e501d833e0a74056c14f048602b280dc0ed06be406612a87bc87b300e41ec501788862a327a4c0530dba1bcc47387d903de3d2280ac41308c1404e26c9011890e1eea806c4291cf1216601c84d909be11cc099885891af10a446b4ff188523712775c039078a3bac2948ff09ff310fc08c4fb58292137275ac1ef0542071a74ac1491d2939de24484dc9c2b04fc26e41cf87e2073a063c0c700f11e1e030890102b2099409580411472021a33fc6ed0abf1ed47ea440b877a06ac016418d8a1a0e040c6403d807a30421d1c55f098e1ce2131c4a3097100f65f5803d04c60fd41f68039076638548028fb500da0f9c69485411d6a3b7c37686e50dce1ed43b683a3081516d633f87870a29102e5718adf087e155c73b900d1df10e8e1f6806d07ca128469483e715be152c21e84570a122b941d18e490b6a16b420586c69d6b0fb48028eb49f6b098c1fa83ed07de38548028ad29a27344c76f4e15807a098c01c8e151dbe1b9c3b68ff91f6a3fe4131900f87de0fd45694ff99ff22f62806c4e90b3d3fe601e80391c2a3b7c373876d1e023fe4805cdeb182d401e0928e309ff3098c73fc3ef1815385613183ef07ea00f401c8ae10436026c373876d196e) (ReplayFast.packedGroup 6 0x11042948dfd1bc5185679080ae8af719cc21a8fab0ae719cc21a85968823090c0f7829687b319cc77240c78852101c7b64005800a031c1d8c429112d0e6e102829c825f05546fd40c7982200141cd8f69018e00e42bd809b1ff21b9c3b68453025e333a1cdcc11018e40cc5a9439180ce3dfa063c0c720950d6614c829f06ce0e8417542a986d616ea0d1c25904ba3742063c2230d9a001411680c71b9614a41548061023e30ea063c223000a09cc0208205045a0e6c1c886cd0a5234cc0e481a307620d6401c809b0dca1d6467986ed0d9e1b342968e8100ea156c6f680c7049e32ac1ff8a371ca207ec52c43b1844640cc1c8c22d000a081411186cd0a5234cc1c8835916e50e46111803901361b9c3b6839b08a63fe48048b7917022e0c34285c907210e6e1168005040a088c05686cd0a5234cc1cd835918810e6e1118039206202b45ad4391873640a21c3c039204d0d662038cfc8543053c6fd429d880e3c8a10acf930a5236b409980e6834b04d409c8a9482b302b455c40d588e63fc2063c44700be138c7558de71e4a36cc774400595560014139803904461b34740809b0a5214b429586ed0dca1ba445c86cf067a085406a8f790762239c03c81ef018e35f40858bb906b22f2c2b985cb04c202e44e48bc5129a0a74007801d00d2058c1ec40c791ce00e403c82db015a09cc1d98b9b08ea031c21481a503ee118438785d30c8634ec3298c4a81ab001410a80390446026c374833d0dda1d043678e8108e61b342948273020a15ec06a83b111ce3a8c1c381ef05420aac1c88573082204e40ac86150b96098405c89c9129a0a7403483690591185666b85e38ba62462208cc8118fa0984208894c87230a8463c8cb9027205642e582610172272465d829d00d20e446ce43b1800e014468c82431bd90e1e01c809b1d021b34296852b0dca1ba419e80c501aa15ec03c810b06b2302a06ac03901361ba419e8e8108e61b3429486ed0d9e392412190031c92097412c83b90096025403689c90f8201e475181070556380c61d8f9f01aa336c1d8802c842b00e4111809b0dd20cf43728cf3000a09cc1c382151ef2185402990411afa042c5dc85e3151918565a28e1d16d9178e029844d1df640640584215815a09cc01c8b5b042a40ec62485b18b963d121c3c0390446026c13980c50b620e1c5a98a8d18150e1e01c809b0dd20cf43728cf30d9a14ac2968e811ad61d6401c838716d90856056827300722d6c10a8c3c8b6300147a28005044615ec01c809b0dd20cf474084730d9a14a408286e519e61bb445c85cb0ba616c40298db31d461c0c75f8e23199d16c65c08b630e3e2e0a2bdc0ad17b10f666ce81ca870f01641ac8e0101de01e21acc759076611147e88e010af6119c75e83a30bc50d061fd845a85ef00e47c982af1e1614a401383c501be1d5c08386e31b5d00160028c10820b08b448f4005955609cc01c82231bde3a0404d86e90dd61b9c1ec833d0dfa1c243b6810505ee185480484530e7a00141168359029e0d042d88387172116c66418c7918fa1724342806d0b6216ea1a0c2731bde00e404d83d90dce1db430a900908a60d041acc7d51976241c65843418072026c373876d08a61ba43a982731bde0f6460b834104060d62002c03901361b9c3b6861508a61ba419e82731bde0f6472585291b0e001405e8b911f96305c1a0cc0b0682372239ecdef183d185601c809b04e637bc1ec80ad1c9230f21a0c06d03fa152c66242f7844600e417b85eb16a50bde01c809b0dd20cf43728cf3015a09cc5ad8441203e093c1288f74820b088c01c809b0dce1db437487530dda1b3c72585291bde02b4121901f05ee0964130825d1892156c1088453000e333c6be8341179607bc08242f781361ba419e86ed0d9e09cc5ad855b0426084400381a51afa0d0403c8b4503de042c7c987bd05ee2d8a2f5c09b0dce1db43728cf30882410449f817b1d51039e02582af1f263c2c01381ab0c2a039a002c039026a04344608dad0dd214a419e86fd00fa3ad4002410586b20414164457b8eb21dec70045738072405a208c04b1a32007403581cb055637221c3c135021a001467d818686b30aac0938eea842b40ec546420188821db43b5876f0dce33cc19e8ae9127e05cc6d741598caa0dfc19240d181ea04c205ac6770f4a1a8c35289e6815b02b41ac83ed01a202d40308fbb017a056410040b5815a0344724835907da02d48078fd7206e0852068c35907da02b46e380ad04ba098412c835907da02d449883ed1fa603447eb87c100da3adc1f381590936153c164811d0bd60e7c34b8ccb0c5a360c1f084d70d850d66056835904c202e41328e491f460e1c2e58573082e16e42dd85510bd635a434982030e790e1e05683590fb60564130826501720e1c39e820305910e1e056835904c23e8c05a8223199610446684359983e0d641c38918872b08b41ca8d68870f02d42e98c2086b3088c6f78c10850b0d641c340b58eaa02d41f68f77015a0a1405a83ed120205640308fbb040308046a54285815a02d446a8c1f015a088c05a83ed0eaa15ec121806d07ce345c46d828508c52356724857b98160fc455540b5815a1d5434c80b504c202e413285cb1c923e8c2b984170b7216ec2a885eb0d2515ce2e58460816b307c11180ad0eaa02d47248573045a))) (q (q (ReplayFast.packedGroup 6 0x36be22a8e1f1b5d23f62ab8e70809b013447e4427884e392a6f8c44d1be13a9e20080489aef088c8124d53808635da009c0131aa53a8e17188be8f131e247554e9f9dda072274ac5af06e61a42748cdd904d13a361b8826e9cdb0dc47cf48d58072235404f4d638072358c1e342898256101c047846305120774736900504cd39b61b383711a69393e3b48d2091fb100447e4e4b8802117247ec48b11f938be0388bbc9b9f373c3794e2b8a1a19e44c28e9f13d50e5e1cb81a09c330dec0594e15826a1c1c4604e0f8cd2137a704c37f031d381e126827e9ae308a41228d70914f0e044534e038e5209fa517c6e519e6350c80d4a2d9c161152335c6e5048a3822292c66b1d190b462e18460854f07942928550819b0b4406682a6944b28bc51686a1144937f602582af039903de07a80f7016d37be05a89ea9bc7159c293495b92b61bca128c22304a1376e1db842f1c6d376668c8371016d11be21a86691d1903f623780fd018502a602380a89baf014c7b54dcb9c323dea6e3c06d07cd038e09f812301c537062a08fd49b773ac43b681190e3a34160018d0481c71224071414183460032053c141014d366e10d82509b33014c7484d838aca10d471b4d7d834600f26b3c9c1136a0c3c4f44d5d807236b404d81331cd92cd61f98b34936326c44dd830f13a9351e70789469a770fbc0064d1784a6158410f87be9a1f087c1284cff9c0e1b9267dc4351b7533de3008f6699b7142c64d4cc582722fc261dc3f500092fe6115871e977b148c2a74b93809e376a5bfc309042519261d0864896c700c47fc4b3580b21dd470f8daa95d30b947fa4ab1893222aa46ac8d50dd12a86018807911f23842549c4c7092929062e78a409523173c52c4a8d8ce6125a530c76d0ede1b9c3a8833d15d23bbc0658f7c94bf088c7fc4a598cd210d452bcfb31c56163a529c76d1d6529063348590946f0fcc64949a187e2387248fc2dd03ed241e021840502f12406287845691cf17b433a48db87de32e227cc40f09f123563a983c691233f6c59447c1887e10f459a47bd8cf2142453f47b3874a06823aac1351725125e01c86e70ea202641e283c30266125a3a7c1491f711cf621a87aa8347372c0d189168e23122470d46fd85823702371c36902d1194e3328f3c8bcf19d42f3856e8683396c04d41a5834a0d04549457b843e2ac2060c4830182038224fca9115490e6e5fc813917b50bde0298daa852f10a482486e50e9e1eca138c44d1c51085610181fd059108062448e94801b1b8c5a98653001a00e4138820101361ba43a983c50a5208c421a8d671a160852100c29704020bdc2948dad02660e6c09a873c8737342c5de42f7893e087c6858c7a84e32d4c819865316a60034371829705ee080437e82710a5236b409a813b185d09c610b84351ace164410281c71eba19bc41f82b5035209c214bc2010ba21d54608803920623a1410b876d0dce02644608ea7026615ec6174201852e080411889a084030a5c1ec8201043e0ac463d42018072080414b83d90e221ef214bc0390ba2171414b85d10f7a085c3e0839b1d0a1db43738ea717ed1f062e785c50ba210d4339814507322e147e1857b198239143818cc91f1a332a3dec75507b22e9c10f825117963d2c8198bbc8eab00e42e88bbd20623a1410b876d0dce0264099857b0df91b8e00686530dc62d4a39ec13b1f7230ba371c6e31a163042388c13b17ed0bde11a82f68dfb087c5d346e3888200e48188e85042e1db437186e701323a9c099857b17ed1b8e81a8a9a8bd7019c1fe83e4892f14a42398ee487b305141cc82350ce60d3c24f81bd1f110e6e10f8c7a870f087c6414341834a04ec55842f7893e0bdc2bd42bb886a16447e082f709bd041606583c2801b04145a9800d07364072158c40708c50a7639a84c0852f40c410ac2511991003608280391b322d4c0068105018a00e414e85d10856085404d82970dca15941a082b115a5085601c904111de1b943748e8119e61d6419e8215046217442158d67068235ac65c429d96a604140628aab092e304214bc25115c50a3e11a83d8842b00e470b82db00a6111c1e68ee11bf633e407781d706be085415d8db31de509c614b82bd04e1085616d80530fb202bc0ea8214821f3af4077810e849f107c270400d820a0014006824f2066331c203829d08c6172c147828919aa094c52042518ac20e1a127c00516fd03ae01f9044801b04140028039076609cc5bf8ae1208223bc02986e50dd23a0419e87531c2e0f1416d86030e22003467b80eb049e09443de449791de00e42f58ec6842b03b41af8d5c821f125c0874105843e04145fb4177889638a2082c21502ee3e540824215820a085c1df820504290bde0998f4e820b05dc01c83b30ca617445a982f7112236b404c84730a521ba419e810515550bde10b803902661bf43ab86e305ee2aaa37ec3c50a52127a329c005183905de0bb8b5317ee194c6088149042e15ee01c857b0a520f143a9876f1d09194e1028149042e0efc07341778ca62d4c60886fd02ee2aaa37ec039040340bc04c4177888200e41008eb302ee0604714465397ee085c01c82af0ca62d6c6208ab90882378c373875101320f14099852919fd194e1578217000a04f47e386730ca50bde01c82f703de385a329c21700722b846638b7f19fe) (ReplayFast.packedGroup 6 0x10542c984ad01a607ac0b5850303be12dc209841912de0fb417281e30c8208341e483a51aa2289406d41e583ca0b0c0e88073082a164c256870501ae034c0f5816b0a06077c25b8413083225bc13982e5035207f40f68de1005a083415a8863037e0e942f982991c8621b450f41e58b2612b438280d703d605ac25b896f04e63d8c4898a6b03ca0a44149898c83cb079403980d3082610640ef82991b3a0e3c0d8820d85ca37840168041026107ae0ef8d1906ce09646ce41e783261b8a0efc1e70b26035c0ef84b712de09cc7b18d7683cf0d9c0f38d9c83bf077c0f2c073082a164c25689130a02035c1468d5f052625bc1f68f63037a36741b4838f1f9a27e41e881e481a70b9406981ea82d7064c0b541e59806003459840f180e23ec206dc9f90a0e2cdc0068ca080e708542c9812501b621f457f807307720edc204407381b621f410a812301a605ac2c98aff012a01cc09284ad1ec607946e189a881b708540398f6304e625bc06b80f10b260fb46af8313041a0bac10a80d301b6035c4b782e506ce1fbc32042eb9ec609cc4b780d701e2164c1f68d5f042a01cc189820d095a187442f8de1036206a4175891314d627e4283821f16610c4e14381bd017a14f46f14073842a049409180db01ae357c2c983ed1ec600741898293051a06f40fe853d180601cc0368974862703c430e80d712de09cc7b18313137e34ca189c21502460704189828b03ce0d62189cf6312de035c078861d04e635da106c86110de08342fc8a4d0afa075c43a42eb9402283c4238a0a841b219c430884710dd03c610a80d712de164c3828f63096e286c17580f10c0628ac0e08a111b3a28541b3820d142503c606b896f0b2612dc51384ad14420bac4898a3309da3d8c50d80c506260da44fe80f10ef50c4e6ce82eb92de1c1406b8593096e285443d88791ec6286c2568a21144e048c06282c303520bac6f0869900d605ac4fe80f11eca13bc3bf87e70c7628cc35a8a310bfe1dea10ac0d71abe25bc2c982730e0a3d8c17282b510c617a42f985e50c1a185c52a8f2102620e3c0c983a5095a047410a81d1149221944368a3113fa28845088a2b144e28542ba86371eca0c4c3a5865c90db15f45018a091402281c18986a71905219650c8a1b140a2874353832c90bf21b443c885f108e2192790c59303460fb46f1c9751805035e0ca80d7029a2f5621b874c94470b945114aff8ba611820f2c06d03ca0faa574c1a315da05045b34a4984e626fe1418d76935314f4204499b82662ba24cac13917a9263e0d481c887370e6c57f496f826625bc0918ae892df04cc6af8a3683cb07941d0459385ca25bc15a81230b260a2c4b7888d1abe0a4c1398a48931b35dc4c6898f132a211c4cd8311137d26564d183111385263e4d48311132926364c68311131d29267b18a49146e35de4b2897112d225e4423c1d5123e0b742fc884694931b0438149e1889a26162ab8d76849f105c127485389ea214a2c9c59312df185c159896e92eb003457e496f85ca2ba40ca8131040a33f4699822f0299164e17282b50246164a461c9eb13c213d44c245939ec622341728de31dce164c15a88c312de357c51b8c031e4229244ba81c112cd3c8654483f5165125be6af8a3712dd378e17281250569164e4468f630462164a51bcafd17ee04e45ec4593886a35fc2c984da93f7378c4fd8a37191129ae28389f918f9244e1b58d9c83eb0b7448981f4949b0d9c0f48d9c943f287c5184a23832a035c098407385ca04c40698409202a01cc23043d1840a0b9409880d303fa06bc0dd83b7149a0f441fb8073883200b40398fcd14d5287e28389f9142228541898c7c83d70ad42f480c283cb07940f549ff801a2d9a0f5c1eb1bc127ee6f18acc865b247c2fa832d0c3d27e64fc89fb143e13d451449fb89e213bc51149f993f627e427689fe9e1701ac05b4e47895a0f9c2514de181b63dca0edc1df03b50d7631b835d1c8e1f8c10e8de09cdf39bc36d4f07825610140474d1180ce04ac6884f038b5e09a277dc4c90286245277bc679190505de0aa81769b6733d46d94d95807236546d94ef38b9a31fa6adc4471d5603a4249841f1ab50a5e26482969b2f00d46cb88ee9c17110470584569ddb05546f84eeb98f631d463c8d0d162d076e0ed802c9dd319143474d31886a13243348ed309be11cc0998d3084df07741374d0d87de001241dc0951a1901be037883a9c5b105c7164ee58ba61ea276bc4f1183537e621688969a6f057c51c4199827e066208bc0e3091204fc08b80c1094637e20ccc12301c639dc69b8199066e0b841b483a89bb7253c6ed4ed582560662168c42b05a139b62438dc49ba3023c04580651ba1197e281850709a23a520fbc1d504ea07da32dc1dd1cd9177e32d85df0cbd29ae17182c894d30c7c1898a68862b0c1418d831514d53b1e2298e211b65314e10f8c5299ef0c3c67b448d809612326f1d00f1fad0e161a983848413113410446058a66378a066c605019924be0af892e9cef04fc73b4d418a5a3502760c4491e053afe11d8ef68017087400542898512245a75bc64508493ad62648e4c8da30ffc36840e980be1a142dd85b7048615040744ea9876a3f42738c3fb1da9314e111821b18a5392e1f790329c3f00e41f788ec9bc706ac2a38de29c1f173c3348fc11c1d)) (q (ReplayFast.packedGroup 6 0x2d8c4768119180e2ff421e879d1801066e09a8bd9006e04cc1cc85b50336085c04d86e9067a183413089ff11d6041c09680791f7a014402c89c9181a297c607426181361b94679844100a61854820419b8b6a17e4336829f0c1a0e64130800d169a110402981db1d0a041c3b58d57033509861cc844f0baa02ac139826113920a5402881ef1b0a3c4421e85a4853f17e43328399089e01d43068411053e0a6c12e82ff068e0b8c7de840913b510460068b4d00a638f42088f148bf30e647e185b50c1a17e430b826113921f6c14a806b1d45185e0068b4d180a088c81845f98bf20014611843f204220d22fccc0514be301a2dac399086a08d43398f9b1c1e3f0c523872d0bf21c0c2da860d87ea300a2dac5b51d621db424b8c011812142433c8a8115061aa453b45f98b8a38ea2dacc071836309c24b843d14a516961118c1916aa384c5f645998d4e33da2c9c2ef05e212fa060c937086a03046c084e08afb0b8417481ca8a97110451645498c7e240a29ec0f91c8d13fe1aa84b4823719e45eb85a5081e150427b8493023513c62208b088387155c220822304a61efc0018001038637b2277c2291ba61e8c3d68cf30dde341c0008ede897311041fa8e6088f3133c212446b88022272218cdd902d1108e038854b07cd106633f8ef487a314a46ba43c9849a35521e3c06707fe33f2190c5650b8a3eda152c21b1a0a3bd20bdce67016d035e0bd869d01ad033e19080cf054905d616c81751c810e96176862e87370dc46a2438d8c020c5c15140cd819a213c71f438b89a21402089c0ef02250e2627a836310a63d5c3bf87e686bf18347a6410382063a2a152c5ff054a1cc436b87770fba11e42f0865886b33ba44408594866b0fc4006433387e23b82193c3ed0019036606c81308627155c226872e860733d46eb42eb84d22532172c6790a1a28d2131c3fb1b8d073e01881cf013508364778cef1ba507f6126844d1e71073e47c81ce83ef0fd478a41f586fa09fa0e1ccf11d3106ee1028f068367090c6798e98835311046b840dd936e0c0c4e240af89fe0dd408086930bda128a039c3f5006a014c22084551c7a076c78a876b03aa0b6c67981f7015e1c3c1af80ed0a3501961fa81da805f01940dd802f00e60cd419b82e509ba03740d981c3026212cc1cc838b073a07f410681a905d607d211fc6a70c4d083649884dd090a35fc6da823e80cb04ac03241f589be10646e1406580e60cd419b806509661372032c02f00ca070c0de808a835f08741118b0a80cb0b940398065071a018a0b5c03911360f1a032c06500e60abc0dd802f06660cd4193833706020c4c0b5836906d60e2426e8d7f095207d41d281ae83eb141c06d81af16660874587416b80e60cd401781c306b20cdc26e84b31ba101961728073005e070c1ac8333066a07d425484b304c6022c0b580651226141c4fc839b075e0d9c5f48969041a259a175c41309bd07d61728073066a07d4145897683eb01cc1ac807503760ccc19a833703e9098e0d18263075d07d64b4896512f60bac4bc897312ce09d40ea86a703e90e96111875517b50e6e1c48dd085170d9c14583ae86b306f401741bb80e60abc01784b700e60b940dd835902610e3e327853486b3070c0de8dd1071a1c0a0ddc1bb00e50c4e02380a084c70da41b3829883db1664671851883770e7438141af933a26944cb899f037606bc4d387d709da07b20edc4411b5d06ee353869d14c506be4d28997134617d47b341a98842106c016419395fa088c60e40838996030a040cc39026a2ec2017c26300e60cd419b82e509ba03740408131090a11ec25984a903260e2c061802f035e06ec6728d9d0106076c2938fce805f0e2c6ce83331a660e741c58399066a0cdc26e8619131e00bc0d48e5907ca08fe2ee89fb13b506a60d48f91083e13244678937016e24c41f285270a92036c6668b31199e2de456f89fb145e39aa040c0730666010404081ff131d02060398335066e137402080dd066611ec1898421083613340618081047d0c4e0398335066e137406e847b12260c9c26f84170c9e01040398333018608fc2098419010301040408da084c701cc1998335066e3e9c21a84de83fb03f4061846b09710796215889682c30fd40b041db8832104c0ed4083884610740ed407385ca01cc04182c3074e098c091886281af18cc27883630b69029627883631ead020e039826310c607f40f28083014a035c7b182eb92e217e44bc41fd8d7a07f214cc061017907961758083014a035c6ce836912261c144b981e5053225aa175c0d7010602944bc429983c625f2146c4310a79098e04180a51ec613720f1c6a103c50856628821d18fd083613a896483fb048c1d641ed8fc218ea052c1951ebd020e0698f63012610dc0f681950686223451185e90c1a01046e284d90836020c10681b10149020e033808304c507b621b885483d731fc10c8b1283cb25cc4b184f112f9028e051824083c7187c38a863a81af04cc06b891300e63d8c0f183ad03ca137471686690d7e16ec120839b03da08840fe81eb15ea04e45e841fd960204e45ee41ed98a208745fd81eb848e290a0f2cce11335078e091899a83bf105428240db9186036c4c584ed130502460488c8281b713bc27889e281af0d9c6ce407383ca0d9c6ce80d703ca357c145836700e6) (ReplayFast.packedGroup 6 0x1d43d6d0150c3107463fc802b002e0ee448f81c903a2075c421881c8f570ef41dc81d503ae200466f881c81a312cc256881110263d9475e87f5018a0342346c4cb0d191e8e20f88aa8f430dcc781479d806a3b1215bc69d056d11e60a28f5088730eec23c423d887208f23bdc31b14d103ce01c83c4814b1a7405240d381e6034a3bbc4290f55129e30384a68eab0dac7fd42a78ca20a9a398c44f17c11cbe0188a2e8c4b07cc31240e9888e03a2371c5571a811a362f68ab08ccb10ec4e7460b887e24021d1c44907450f0646d8cc8868b20a4153cc21068a02bc153841b082613621aac41b0826051426f40af815e20321a2c8250d4e199212dc4b109b102be4148c210d561cbc05787310eaa3a542f2873504b502be397834518421aac34683bd07721cc445b80af06aa249c3718f8f0e061cd40f089351196182c49c82cd123607641e0890d096e21340778eda8dc7308412d8754868b1cbc61086ab0eaa22dc444834504b7096c49a87770dc5096e294802b002e096a1a2c35518421aac34683bd07723e3c381873503c224d4465860b12720b3448d81d90782243425b884d068a03b468047778b0e1822198c33105f51cbe3978c208eab254c355893c8c130ef41db86090a7d06be0d78f0d18b90d9e20e82a986ce0aa20b9c17317b11d2e14883ac819b03b40664555877a0ee42d685548e8b075c0fd47318e62257435289448e631aac34f894884db0dd413645818b02094c1238b5e8dc73e3c371472f8d522092396c63d12510e36166838c897f12fc174828b0b7d1c8610d8b188dc700ac00b87448daf12dc04346bd994a094c5b3468d876e300a343c227190519fe10d8039048a368a338c44701fd19960158017003e00a440a465d8836141225cc0310fe50f761bd8c4a82af07c40f9803509720f0c1e2805f08821dd46e58e3d0ed61dbc45d824b19e61d6419e83dd0f42055c49f4643888e273a30cc3b7077227ec7e2461799ea23ba0dfc60f0a7d06c60d881bf00591856160889e879710bc24283ca8c1b17a4473458b8856173423040c18246122409f80c0869710f41a5413b82762ec2238d01108e1160662f824516d5154e4ff8b608aa3183c2c585810022005c29989370849148e2a885530a461a342dd454f85861a1c2a741fd845207f412680011a2517e66d988c087370bbc1cd42b789da1f8469c8f57056e3a1a2efc5f50b2718cc32c452786d206441d344bf85d20a4c3f544bb86d20d9c4a644a78d7a0e92151c5df1d060a8a23ec33106a1118e0ca89228807121426e438f9d1e02721a4cdb507d50a9e30583a4817b36fc05e429f9716032c57b4115822a00ba0f4c5b703d216ea0f3c2a70aa20ef401640f581ea079a14ec42910e50a266a1824d089a3772110c669086a173c1188215952216547e085391b2611ec70d40ff845209146b8855b000600041088cf11e11018e61c80158256101c04780151a42190414e829e802b129c203812b011e118c25f860d01fe17542f585c71a3a1aec25d860b115e33ac00a8a390bf2193c03185270f75018e203812b08c6023c25384bf0c1a40dc07f8a390bf2018c30a86c1034204cc2e686bb097611cc2f582890a5206f40dc8721069208545228b1711aa186210ac2210429018e203812b011e118c30684bf0d7622bc2c984bb19d617542018d5308fa018c2fc838e81ff010407f4615880e118c095808f094e18342e68c1c894f101c095808f094e17a40808041147234440af84a2894f101c23185d50c2a185c25386bb0c4d186630c8bfc8c83010468846278852136230ccbe31ade2d3230bc4070c2a04042ea812b011e13042348f8309463d0c51c46158202101c095808f0e6a13042348f831a6e128a14ec5d505860b140cf892106d6183430a85e908d20a7230ac5050945183625d88ad097d17e61b2836d1a69175620a845c8b6b10d449489371075169600685d107da118a1cdc1dd0735151e11d859089e300e476f44e1848e2f5a20cc4c50c850d06266863f09c1076e26684e0833b11041a040cb81962aac0ce81db18210e5e1ff85471e2d076e0ed813517b204ec1cb441193d2279c35489ca872f3e045fb41db833a00dc0ed8beb072e00f420881a916a510460ed8c1c873310f42848e5b1dbd076e099813b026a2f640ed839796ba300a0edcbeb17ee3e6c60b8673086a00dc21e81db07da0fbc6058fcf1e2e15042a38419183d0a7e0318db6833b032c0cdc3b11555002667985570e72002468340cb826a2f6409d81330196066c5fb829f16a624c448c819d0732099405c811d9ad204741cb439984c2175c6c78834833b0e64475819d207204b40ad8fbf1ad1066e0cd8c108197066c608813b01962fda138cfcf0ce211ec32940cb926204cc01b813517b210a41f680cb17d63d2c1cc88eb033a041c259814f0f5609c4714844b1835032e099813517b2109c1f680cb053e3072065c05304522a840658e8118050d1e055800c85c73d2c5f5429f8ce63afc20f8e5884c319cc33685d6833704ec5fb81330336121448a84cd099610bc52a419b8c1a04d45ec81330336300c0edc673086a20d426f84731d02085c6bf8fa68337066c01b813517b20984099829f03b62f8c0398b4883b700dc1148c0516aa12e477780cb03b50a7e130809b0dce13c45a94261889e00f45f18c050452))))) (q (q (q (ReplayFast.packedGroup 6 0x236206bc41b0a02249c4a4838901ea2222067c0cf0b32035c470887106ca0cac23140d79a723d9415b80f5111d03460428017003e028c043808b09662042052c085002e007c0518087011612dc41240a3868a05b40808821010a07440158017003e00a434c87f9105207844008555103a028c35b86c10c122054416880d103609ec2fe87fd014a1f943cd88bb0b36034418e830901ae1fc2068c0a50fc61e4c2c940a5814a05f47ac40a39042040404287f910520784400869902da00ac00b801f0052209416e85f50c421f1c3e787d10f261e3441780a3101a03443f8831d02ea1fd41b8881511921b0c0c186590a2a18c4272869681af202423e80b704d5034604287f9020205b4410882903c22004051880d04f61ff434c88250bea0b7431087c70f26074446486c301ae0cc44068825101218dc1a98ce9096a03446f2881102e2061415f80d881af0c0418482fb1011028e34c8825105217d404287f905ba18843e287e1104207440158017003e00a435c882d102a02943fa80d70c76202405187fd03ce0c8c180831f0fe2149c170880483cf17d416e86210f8e1e4c2ef40a38826005c05141e18d3200ac00b801f005209e440686b90d8220b440a882506c20b742fa86210f8a1f840528f5702fb035c3fa40a3865211f4051416d90420d142e686188203208404281d1077a0edc1dc87f910520a9c30c85c70a9a20740eb810118c6316c56183f1101e20341538699065a209435b84b7105a06141424101810a1fe440e81d710520a9c34c88210d820cb441240d789ca13b40808812804b107400b8025003e00a41dc81e903ce16da068c01f050502160428820815f07842dc4085810a20a2044c2c11d990216209808908ba101c057808501120a9c2e681d1054e1a641de83b903c2207440687ed05d21b0435c820b04b6209441681dd05be18843198291100102be042817d0826022422e82a703a2106c0158017003e00a42038895015e1adc25588a30a020b1c0ee8d1902da20b43f6881501ae1fd2057c2a706f202242e6825b077a0ee40f080d1100a06f40da80ae81a30a9c34c82cd071a1d1c3e38354810b05f4209808908ba0a9c2e681d105de12dc042825b1a5a0b1c09880c503f612cc15386990056005c00f8029102a2044068882505b23a82068c7c50f8e34e443b80d083f70a9c34c882503f62014017880c83f70b4c3998de882fb104c044845d083623ec0e88089082611740be82e908360a9c35c83690a0a0c1c2e38393003e02dc13785cd0d820ef41dc81e105ae096c15382e902e2113c34c823f03f50c1e1dd83b9060d0da60e8817d05d20a9c1ce841b0826149c26f410187760ee408084a285231c54148430789460b1c41c42d7925624cc49388b3110a167476b425b877a0edc2f985f50bfa14fc4a5423f847e2174276884c847f08fc153869904b61f143e787e10f1a0b5c49c8949116e18cc14842d7854e1a6428c423f92b213b44a041fb904a08fc428885d03f6213211fc0ef047e096e16f8620847f1f143e787e11a721e3424a85170bc224e44a48291116d05f60b882a70112171c22783bd03a20eec00f819f02fa1b0c1ba823f09ca389c341826f0be217cc17f82a70d32096c16b88250c421f3c3c68517102d08fe0e88089089e0a9c2e3817102fa1b0c0cf85cd077a0edc1b78e350bca18c429f823f04b60b5c18385f50bfa252a16bc2df05ae23fa183c2a70d320c1c1aac62110490c1e0b882a70d32074400b87c70f9e1e4c3c688f106aa146432c824111ee0c6c450425b9082215c41e8837061213fa11fc1dd0f41060630085f511a505f604482a703a2107420d83bd07761adc0be864f119905f60cf836d05e2104c22e841b080e12ac1058501058e007c164816f0227077468c40898112044c0be8677054e106c209825b0d8502260be83bd07720784044417b82f63462044c677083a0edc00b801f077220744078619011206041cd85bf100216741e08ca48303207433b83bb003e0ee43fa865d0a7a204c1eb84f51961044e0be8633054e1a641de83b903c200ac00b801f00521b0408986190112207441288150bea187c3e287e1014a0a443fa839b1001044e15386c105d205f43198699077a0ee40f081d1076e00ac00b801f005210242e98075103a209440a87ed05be08fc3e287cf0fc2352405282910fea20041b4865b102613b4089863b02e2060440483a706561fc20fdc5f5054e1a644828633054e1a640528831052220dc0fd865b0b362124276867a8523167433e417d854e0a442ba8307105a061440681710056005c00f8029102a05f442287f48ba70edc1dc85d2830b00ac00b801f005206122e9c08508110c1e2ba882d054e1adc1838825101a200427f831b062e1ff40da88048aeb074400f8d1903ba1e844164185901a20540c287ec85231ae441642839d2209aa0fdc1dd1d1902be057869910522074412881b101a1ff42fa82d90aea147431087850a5d07460e88829054e07ec3d6820503a107ee2e982050c31074641482a703a220940fd86190ba640520fdc017003e07ea0e8c82903a20a9c30e85f50d921fe413983bd077217242e9854d0c32207403a874483a30a9c14181d110490a0e00b801f0d82405430c81fb8dae022a0e8c2a70d321fe413985f51ec21f3436c81d105220a0c40081d503f6) (q (ReplayFast.packedGroup 6 0x79e04381e7184a2ec223ec59b09cd021e0bc808708fa032c44e83ed1da205e223ecba3010e22741f6842582fa05e421d823e810f05e423e80cb010d08fe10d8dba810f2ec40bc823f084a021c70f447d82f213ac01b817901321b9c3b686e519e605f423e84350082316c3e18eb116ce0fb404a810f17b203447808ca719363b4c264832b08f6364c14244eb82f219945d844e7834605e4019849509ce190c01b80990dca33cc35e8cf889cf2ec4321849488fb19940bc417d82fa11f460e44e1834634ec651447d850611f42708ca503cf079c0bc44e18462081401985650b8a3d1c27080eb146d13862b282310b8a3d1c0bc892d1f922f62075c48901d511f60bc847d096b00cc24ac1a315d20fbc5b3447d8c86300a0bec17d08e30a0c60e446380c2081e7488d1882fb05f460141fb8e7e081c0ff88bf1da905f60bc81fb02fa106e33f8c6e82fb05e411f8e4b02fa021a0fdc44f08360fbc0bc8435047e07ec334842516c231c46288c730f0e0aec5ec83ad09aa0cfc09c8f30884b05e410d8e1e883b114c668417d82f200e40be441b868a328a209c4710be10d3e3398546869b05c451b42ff8ce6052411d82af069a0d3c1b282fe881b3c14201c23b0ae50b7e26382de87a313ac27383d086ab10d42e08354876f15a41db43df8ac23f621ebc56109c10f463c48dfa81cb039465343bd846a398a1ddc3df0b7108fe1f7823e82fb0fbc21d8faf0ed633cc3ac8cf909c609240be42a58dce1c7415243b9806e01221a0cd3f18ea07bc74941e38dca017c6798759016237ec121814f0b7234f457341858a1206720bcc03315f901261148118806700cc077803307da01220abc6f9048a380a087c17916cd03be1f78c02806710dc3a6803317d501ee2b58270806700cc5ec807b07762cd41a0407b871200cc5ec807b166a09cc67080ee80f73e4421d838908aa1dc439485710066113c03d810f17e235f42a58b4a821f10ec1c484550ee21ca40198bd9128e090c48b83890a962d4a077c3bd171501ee7c8857117b209cc2278aa7154a00f44a38245151500ce4aa843b07a211543b7833d028605c41398ce107ae01640238f9111ea028410b810f006601ec07783b9169903be1ea815716960614077415780b2055a087c10f1715055e0f1815687af0f442b8892504e6113c553803d0a962a2a1e8cc1d0783050c6d343bd8ae23384227803d170e152c5a043bb99c22e42087c03500b210ec3ba8f131caa3e2c3b5876f03e6180c3ac833d1cae043c74e43b98a962f8a1dbc4d105090e7613a8a64873717242de438d9c162faa077c03501dd0e266938c1c86e313442b6828486df00d4380436d806a0fcc21d8f1303ae05f21b4c03d18050d9e0d18b1086c3143c2858b3686ab15946b94345807a2d520bac03502ea3c4a1a0cb5d1555028e21b80a283b30764673877d0a850cfe16e8c7306fe3142198c43701260a22197c50f0a16334a196ca8f16ba2d9a195c66f1cd90ca63468d92863f068c5f5431d87023dba183c50b13c905de086817685f71f0c1268d4685bf158c3b042dd86f61032021cd090509004e202804300250b6678d827e8303087c04e40e583022392009c48b024a22940478013037a03920d8c01311b9005e00b81b085af005c1a042d3802e1522081c01702050aee00b883a856f005c6c142a7802e362a149c0170b650a4600b863e8513005c71b4287802e22a2142c017084900b600b802c8507101444e427986ea13f4067426f8996133412dcf051f4d08fe33981fb83f6085c70f41fb892e1db47d741e787de05020f1c24d1c7907862948d0283a3193417e4185848e155c75887310eda22f438e8b7f1fd5060e336840281df10ec1f983b50eea372c7c58e551e261db43b5876f0a3a14b445d8df50eb20cf43cc879f08ce395c3ce87af0efe03bc5494181883e238a0bfc3a31fd905f67c58cdd1ca905d621d83f31f5e3e2c72a8dcb0ed61dbc301851d03ae1d6419e852f0f2e38043ce879101de1b520b6c669086a0aec10b88591aba107c1e8410189ca055471540f58aae0a2206cce211dd9035e09a850b1f4903464a1860a819f005c4678eb70d25029619f835e8147052c7a84065827208ac04e402f99b630e2015c03500c900a60ee85b8804b093400fc0391b45005e012880d0056005c00f8029102a033c01780a30d5a0292067cc21005e19843338928815f17dc0f140a3804a203401786a50e5a20b2042c6bf0e950096012802f010a1d540518820814b181c41240a38b3600bc31e83bd077616ac2f8881d0c1e181c309881b104a201445d87790e2502164168085102e308401786a1094e2092042c02f0d7e2082012c7f9004a20840178755105a1afc1978c2101462092012c7f9005e009435f832f1842209405280850e59029641680a38d42205a012c7f9004a0d9c05182e9005e10741de801f07721ad471c83af1c4e05fc05740a3883a0ef41dc8293050e02ba043c21f18a1021601786130c1e00ac00b888306760732017c0850ff202140518017003e022c04384b3102202140518017003e021c04584b7068a00bc36188290d3201d42ff80a505ba18843e686d90f5607e2017c085002e007c0518087011612b408f84b710520d1434c882103a21ae4017818101a2029420d850105ba18843e287c70f26035c06788c7056e) (ReplayFast.packedGroup 6 0x23cc49b83370be1005e13d83cb086a35942b2840306aa005c69181c902e218142c78e771f9e06540c880730bd2179424382fd1a5e0ab41d48fe1058a16fc1a0835f0112030425580db18fa359c0418cd08183099c6b3808307e626cc18789bc811326244db8961019a277a041c69d13720c3c4e34073926e20fc1868cfa802f10d413d8d65002e22542b2840306aa03042f2866f05fa39dc039835f010610141f084251841020e6418091082101ce13d84351aca15942018017112a03043378e770bca0bf424385f306aa05c42b8861b056a10c41ba819e802f09ec0e484351aca0d542b28017036a02240db81ad01c601cc727816f03ba3cec0cf8e39119e23ea00bc27b0392159420182f9086a0d542b880c10be6179433784870d2639dc26c82ad1b6a10840b882b5002e020c06980fb033d0ad606e8091132226d44f589cb13d20b3c32b42ad8c560ab430d40c18aca100c302893719f6004401180c103960ad442587df033d07262b28403086a35941aa86050b2e125447980110046072444a8e3907dd09ee3028539096e11bc182827b0a7218142578d2305c23f8449b827519f50b8630282e1126e1b4c67d43058a72181418284b78b0e12d649b881f19f50c1613d83050c0a14e449b8cfb0046004415e84af018222546c8430584f611bc29c8605126e33ec01080190022008c17c88150ff6201c4058305012112be29c84350c0a1594525866311e624dc7828337a02200846c4427b8a7218140a28673086a24dc26f41e980ce0ffc6a7408d80ce0ffc211808c838b08ec2b281e90b29010e3fd880b0fee116413d8c72805314e411d86050aca00a42ca8043066e15440e244958e0603c40e344598222216c22c40b58f4a02d46f786ad13e907a67ce81e889231c0c39a81c687e70fcc665447d9606032c5cb41dd912a02241058ce503ba16fa23bc9e513e21a744f744759f1e3942238c041074e248c7d64073812a01b403982ba84eb1fec5f587f704ea1ffa22ccf8f10450ee64038803061e209a014c89505d200a21b6c0b71bb20db21c2c36b19060ee41f08999134a0e144cb445193a227b435189f081e3228c07884ab084510ee4f789ed0d522742218c35f095e12dc6de83e4884b1ab435389d4880b27044e5830913d10c5618a8c7a81fb116463d402d81fa00b21f9cca707ea2b921f7cd230ff616341dc43e1938627cc18489d284e325e44bd827112f90f561ba80ce877331cc10c8c82872713443454371867e30a44348c2e86db392405c85ad1f410dae05a89f684cf0dac63d41e983d2099c2dd436b862a31f4641835d8a1227621a0c3e1097903764d880dd06120c5c4d74029811200a4105432d87263f841b58e048053339401441c58046071218ac32d15890c2e18a8a450ef629b41858a6e862b0de418a8a44865b0fd463a42af80a6112c70b86f101610a3634d835c845b08b451d42718d363082116ca3d0d3e28fa115c49309ed07ee298828c83eb10c405b41e783de1cfa0f0c3ff07c9060e09a8b908303019c368417f9bd6039a0bec1551c2905ee287850b196905e60a2839704e1039e0738c0a82eb1da40cf415782aa2f620a0c435057613341aa85330a7216d206fcd7b1de9009e11d80df004e37f2097c47508ee1eba021c3710085043e0ab8f0881d7349c57e40e780263042039c0830059004e0bc801300e600c40738e6a80e701cc60e4087827e03aa039c10f00e604bc0bc80cb010d04ee0a28182825f30945e44087810e004a087cdb100e503ae24784910fa62452073c3f31d9d02062b4901080e7300c0bc801300e605e40408d0d021d0206040801281cb08940fa407380e6392a043c78f02f1004e0098aaa810301640bc803907de10ec1da84551caa3e5c6e5876b14c2180c1b6851d0eb205d40bf8ec280272d7400940339af22302009c01302f2021c10285710066113c1ea808101ca04cc0738eeb027203ac5ec40e7845a039a040c179010e004c6868033089e0f540a080e5010204bc09d8eea810303940bc80870026343404040e58282004c0bc8087006610ec22783d501ca2f640978eeb045640fc1c7412f8026017c1028451048640fc71e40e5828205e404380131a1a068c21d8223013a1b943738cf30eda33e46fd812f1202090c35e814f01ca326a0a0c4b5002705ec009814082f706040bd817d18b506060bd80870ae2113c09ecc5b007a2d8206fc2af027a037a0bdc179010e10ec07f814103c204840bd813302f2021c1148e1f030207ec5b341e1828205ec0bc80870452387c5ec8139036304cc0928181200e2fc20bdc179010e08a470f8075087605ec1f681b1200a35bc19641b1828205e404382291c3e10ec0bd83ed17b235bc114809d0dda1ca445c81b10916078445241b196ce401c0308340830310140d8414196ba060462d808702f210ec07f8140830305040bec08702f2088c725410f88760fbc087417b84520e3a0a0c087008205041f683ef16ce01840bd414182f210ec0878c5b07722ec2087c571089e00e401e80490aa503be1f683ef021d021e2388179010e13845ae817c810f021c6d880ef010e079c80382051b6203ac5ec8179030204e40a08c748303021c0f390071b6205e40a081e702f200cc24a8c75205a1b9c0c041e7850605f6077842517d5021e0be808703ce30940bc80cb08f9))) (q (ReplayFast.packedGroup 6 0x158412382d91df1046e040812917d103ce15287b081033044040869900221424079811b1eb606420cfc06d0a12112433c87710ed63b043da87650a822f5c1f5840f045506461238a6682eb0ffc734411b8f7a0202079c11b01e6020434c80111a4e05d4585803507ea0d2c3b68751078a14a421a87bd1dd222042c741759a4e08c404085090cf21a640088b1f006a0fd41a5876d0ea20f142948591110229fa0adc529069d04a60ba801681e703cc00880810cf2112428481290237046c04080170d3200443de86951eb6056c14c8ac28237020433c8699002208c408d41798d2a3d6c0ad829882531a6401884571f4a1db43b886e70f02026c10b811b18a20c8c18c86ae823727c44438f5b053503ce08d8081047600e428484490cf21a6400880f2823708ec0408509089219e400b86990022046c09481a318b504a60ba8abe823700c4079cfa5026604a2040c08101e6005c008811b087a14240c88509087a05e46938b3a832b0fb4802419198ee0df46938b23044a115c3b687710dce1ca44778e1105022b3c0f38bb2823710d43398145023505e601c862308ad03ce079808082eb0ef412e8259072903ce0088c0701e631c20b9c3f50dbd03ce21e85090022369459d80170346004457184350d320fd475986df0eda085c3a8849706b203cc33785290922040a08dc11b09bd05be3b887291fcd04c653f888714e504a672289f082430c0c47740818022332200bc699002e30840088881010211440908d58822307bc1574081894e040a014ccaf0052325a00bc3c1086a005c29d87950902123c6c9858e802f004400b888702de020423b8110823710d420f84cd09963c142c74081802e004444384350c8211dc1f98a57086a004444385290a6614e44ed893709b2137c23984a50266046a00bc16f002e0204088c12918e502060888081002e05bc320801107e604c410b8b3d19ae2e0c572872f11dd04c621a81710ae20d642ca864b070904a665d8013165e2ddc33f8c9882231c0c0408017190610d409480dd0c96163a00bc43b02de10d4040801104d6005c52b84350a6614e40dc8583126e04441424017802204c421a85910b2a14e4325801682df10d41188595012315a42c885331f82404a014cb2d0cfe2dd200bcf8f002e320c62880910051046e0c880db0235050612689ac82631a5434782bd0bca18ba094c5390c5e04861798174823732846b18b36810308ec2c885331e8e0514040824e822b1264462410393ca27b435089f081fb068c23140fb87ea0dba078c4350655021619d808481c312247da40d3812610b414385c70b5e09e44a640cd8892046a060c5f70c49020e161852280e70d7c17381211cf5004600880e68053010c014822c80872974527869f14b500a613b839c8047008c628821b1629008e10c821f1619008608184a2802f1c0c1d2830a8023005c6f58010802f01cc0088067008210d43028565002e00a433786690cc619cc47985f1075a0084011812907520cb42c28589039a20fc08a813f019900a600b80730022019c2b280290086170423782a9047611c2021c011008218142b2859b075a0c0411d84031e8e14e423a893719f6008c5f58f41104e208c3fd83af0fd617d41b2882b051a201a00bc073002e010c041866900520302066c48301c1020e00880830b8202261ff86c48107010c21080170022190403980cc808715943028011002e10d44798ebb005210d426684cb1e0a08f40c0814d1f9d00a63208010802f01cc0088041086a18142b2859b060208ec20186730a4a3d1c29c8475126e33ec15d817902ce202c3fd8823104e21fc42d85f518e63a2415c85af105500460218017056e02240118011004218142b2808300521c141c984130a720d542be83ad125e0ea2014c4350aca08ec201852500523e6c0694043802e10d41958043002e0adc04180210c0a1594209839306a23992021c017056e022404184350aca15c4180823b080614940214083802e0adc01086050cde020a044c017056e008421a86051aca292c29c80838cc6104a00bc0170106022421a86050aca03c434c85c102820d5423786690552071429c81c1126e0be41d38cfb05da208c1dc85fb100503c600b8083011215941d6823b1e8e034e069856501120eb4201853904763d1c302893705c233ec145827481a7185444a82e919ca12fa044c4350aca171411883211aca0aa423785390756080c17040838c0a020c2e083550a7212d2041c073002e10d430285650106022406088f28113020c302801700e6159404480cd126e133421a858f20220ab4069806d06d9034e00b8073010602243028565047a033449b84cd20220ab40b380d305660d7c0a680f1119e0b140988bd9067e26044b6817312bd03c60a6836b08fa09c2069c01700e6020c04486050aca033449b84cd20220ab424785f3039207442618421042e10d42c785710c3603740788c7b18fa314404883151b7a10f407e87710ed61ca43b280d301f619dc2d58f2709ed03ee06e8c8306ee090c7c282b481a7033c79d84ab01b5033667d80c186e2202a044c6050a7224dc67d882710160cfc5e983170636200c0e087fa810701cc30285650ae20c0411d84030ce614e449b8cfb0087010c413880b08b206f44018601059a0a8a039c435095e359200bc565086a181400b866f0cc6) (q (ReplayFast.packedGroup 6 0x19040118011194600a4009817e8053324c011cffd004600f4008806100822d1c0ff80fc8047033401f802900720104492801701c6176406f8023043600e404d86ed0e5207a40f7827d01df091c5c04023802603bc5b880231ff1033601f8041002e038c2ec80df019a086c01c809b0dda1ca40f483c9183d037e21a86690351033601480130072249473f8023206100fe014803f002604f201fc0290022037a014cb51007e00a4020801701c617643348435019a31ec0d4c23b04de11e2066c225037a0332014c03f124a366c014403f8c822dcc008803f04f5067623484d8832f080c58d4179802232e20afc4411e1e3d541c7414182d63232043c509010d04f63208b6c81bf01046888441007206a406f40e7843a314c0f540e38bba00442ed40cd9d3601ce07186ec807f01cc6554017802e00fc1fc80cc802f033401f80e71bd6005a08bcd0f18a1033606680a117ce03360668907022d033601f80cd002204f2066c0cd022e241c5b940cd815600fc008826b0199045e01f801101ce005c6cf8117027b004c13589ad048a091c5b84117807e039c00b8d9f002209ac5a880cd8282305201fcb5d007d01ce3388b72807f24940398c6f00e62f8c0398b11007e04f401c80e70026318c6f58c6d0a12088c0ce407380e600fc0738041019a2c840098c8b1bd60ffc0f48c9d200a07bc21e850916d2115c3b880e38e52075a066c073167201cc6be803f01ce038c1a28deb04360332071c01316de110406fcecb11a1033601c819d0a123332039c0cd00e62c7a066c03f002601cc07380cd01be0ffc8028b4c81bf1a645b28d9f0f0e321c0bc8f99191903360e0803e810f033422b407380e635f401f80e701be37ac5988509010d037e0398d7d007e2244009854b15d501ce01f8d7d01ce00e41cc80731bd60712039c01304b100fe6348925007e2dcc01e8bfe807f331c01f8af91bd60724660403f85062ca4039803f01be08a40a281b70ca22e1420b80e3019625da071c0ab175a2edc13c8e9b088e078a039cb2901ce037c01f8c7b06fa089c32a84e502e201d40cb809d0dda22e439487410f022fe42bc828104fe0c942ac81d504960b3c0fc870f0e2e1c643f0878d0fa21a0428987130d6100fe06f812b1c6200fc073869918f60df41138e7701c6184c33a863d071624240af874908a229440da84ab00e5037e08b81cd16562efc01b80df1959073608b80e70516073457c80cb028a25da145cc7b0caa06dc57c41cd815607345dd411781ce1a6401f812b022d0a0e5958c9504f719fc65640ef81de2db212cc1c1169d05fe5b2844104b1039e0bf80e6805b0f9478e802c80b71bb402d86e484f32f045db8b43004a2eb210ccfef129d039e0248d2701cd05ae126844d0ac2086c15287bf0de60862073c049050605ac0738b3d07fe012463980111cd200446538cd71b362e0a0b5cafd0092039c09584350cd22964294827908e611ec2438d930b2a085c0b58c0284f319a421a83ff09b2130421084cb0c523c5c28f82a684ef004c605427599fe02720f0c06703c109c601e8c5a8143004c631404997d601240508c0284cf1ec41ef405b8e521ed4679805a84bb08a4708425981fe2d92127ca39011908ae5828995185907de01a81f683cf041c0eec50b02f902860508c1c81b3142c06c40a19822305c11581e703ba028401e830716b5028602381430142085c21b843d0766093c01a83f51caa11cc2ad8e32849f00f4547423d80262db20eecc1103ce077455541e783ce30441158c17007a0c1c4928b5a83cf305c01e822b124a079a115c22b045b00f45a9422b98222bf401c81a881b3036477c42198002341a0dcc3b303723bb2101c013163107f60098bfc83bb0fd42a5400983ba0022024cc1d0092304460b843d17be14a44aa895117b1079e0ab8167130d077610484f31be104ee0098b2680932d7402440879c162bb2024cc17182201241838bd88093021c59e8c11010e305c009843d17262b5c018804907da24ea043cc1718222e4c49d813b07da021c21e801308aa1db43738b27045223bc24f809c83af086c79941cd95de2d0c0e4c44b01fd07165bc81c1888203fa0dec1ef03d1016e1148557049a113427781fd1a0e08243e18df11e7e16840eb8efd00b60d8c39b41b98df60c4a0dbc2290ab63fdc1228df311bd06b61c08191848e086c152891082eb04e4068416f806a05ba068c03901a105be1fa8f8a812310d4339823501223eda0adc4930a820fa2094cee90d1e191c14240cd8ee21dac3da87650199046e21a80391d36394c10b81330b223f047a940a786fe255a047c06d0cf210f4284876b033e3b043b282430a821f5473983ea8103004460f40178102330404080170022023c053811b025231f41be815b124a2bea0adcc1b155231f41fa816f1d6104a66938b1c823702045f48081011e369459840a7814e0f643e08b1d02362a1c00981751649046e01a83f502b63e2a047c081002e1a64008811b18fa04a41be8225002606b401c8e9b0dda1ca4140827f03de090c0db843f1ff205841f68adf0532274443e808e825331f46008c1b032204a45544191887e06420dbce49196506b60098eff193e321c11f82a500da0fb43d88ff28323087c0b0412983462fa208dc0810022046c600803904363bd437686e70e521ed43b68ccf087e) (ReplayFast.packedGroup 6 0x2304373876d1e022de2044c01300ca00ac2278d7d005e2db2041c02b01e60194041844f1afa00bc5ad4083827a00ac22780ad002d0196044813d01e6020c01580fb1bd603bc076802b045204f4032809d03622e2a077c13d118203b6373876d01d902260968083827a00ac2278083034609c2041c13d16ce00be079844101fe03cc015844f0106019c0178023185237ac1ff818118da36dc0f38ba2805f020c079802f025e00ac033800507da02b46db83e501f2108c01c8441023e03bc73586e70eda240422b802b0a1633442e483a1011104be015820501060e44079802b010600bc01c80ad000a0fb408f80671b6e041c0e18bcb1bd60774667411f8056019c6db8205008237ac08f8c4503863124211808d072e0f9c7288223030a312c091c5c90742153c363402f8056081404180f3025e048c1c8802b00ce04f41ff8db7020e2ec40b8813d005e05f464d412f810604f461c81d3005502260f0849b072e3cb40444123805637ac041c0a1005603cc102808301f60014056812317b20fb4009802b196205542858d9500a234fc6db8bb9020e3852091c22301e5020e0158205008203cc009844102462f6407d8039000a0fb4128855b044639ac3df8cb90dce090c3b68901197617241cd80831ba1048e009813d015a322207ec59f02b613ea079c02b089e05046be8b5301e6048c0a08afd025e03f4285838c81e700ac227812f01e503f6097844f005635f409c8b7901fa31b209cc44f0056008c622412f80560f1c13b40fd9f2231f411380fc825b00ac09e844f04e6008c61c4123805637ac13b411986e6077a07ec245128e1c8c679871b20063a6207dc13d03f901c60ef807081e7008c5ec40ef9bd600aa024c679009101c62828507099e01c2004ccf3001100ae015814080e3134403840ed9e02326a071c00f200101be079806e814f0914077406f887e029c11f402b955600ac037844107ea366206fc6e70fd101be037844f005609cc11640a9826a0342053c3ed1b82371a047c5410abe1dc2037c06f155501f668f818680df01bc227808080df00ac01a83f50ae20ecc21f8eb102de39543b687710f6a180c2b0806f08ce1d82037c2470aba1d842d185a10c7214743b1406d827e048c79540619bca07d202bc15f17c9015626484351e523994388848901d900ae5f58bd5005501162e78669042900ae0158141006a0fd422780450022015c02a801300c21d0c036817b1d661db4373875107860f1423985290276394c0998139051e2fca036c0130b9e01b459280fb0a522a42030c05500ae113c008807d00de018419780e3089e00441fa81731d66085c3b684970dce19cc729813917f501861fa808f00c205d43058c7d0eda08d4546408f806a0fd4047876d0839023e37387511ca60f0c1e28133027211cc294828f190501f602a8057089e004403e8b3b089e00443e083611d662cc40478b3c80fb015c02a8a910a5203ec598405580ae113c00883f5077e015457e8013032a102403e8cbf06ba32ca03ec3f5089e00443a1819508aa05843b682170dce125c72986730cc6220417e89dd137a0c4477b8c7c80ab015c227801100aa01f4624844f0022015c02a806f00fa00d41fa843f18963ac43b6808f0232085c10f8197092d01f61fa8fbd073e04b40d081331ca61b9c3b6807d01c6115203ece530dce1db4758406f8b9e01b61fa816c80ab015c1fa806d089e0044724824316762cc402a8b0280db113c583806d00223ef47dd80de80af10d42278011012a0fd4264828500ae34c4078832880af04ec227801101f901560cf8eb0808b30740a08c3b15f900ae0a083f502fe10dc01580a700aa08dc02280571f2202a40998b41021a01bc07d84530a1614a43b98b4b14821c347048b5880df113c0088b7b18fa08840378b7c80af36945ad405582fe08bc0a0817f0056029c0da8437006a0fd41d98045015204cc5a0810d16f210f407d84530a161db43b7877316aa1d4416f833d0e1a14ac1e18dab00fa063c0c4812f00ae015416a83570d9506d61178ea516b5029e0158141014e014c1fa8ec7182d029e0bf822f02fe3a945ec406f8a1e029c305402b805605fc0da8437012606dc00981bd00de08f20dec15f16e106de0da859b02be08f2015c14102fe00ac0da8437012606dc13b806f8992222c7f2806f1e5106de00981b502be303a0dac1431abd06a621b8143170a3ad430884c901260a2410c82d2832f19cc63e41958b9e05b2076c26d1b8900ae21f83f51d621dac679805303ee00ac71e893f01da0b6c12b82551125037e15f82c10c5a037a0bfc14107ea25d20b2c56104bd02c64ad80b082bf10dc049849d09923994794828511320dd41a48165058e2ef20a0cc03027b2e4c13b412b816a308207ec43501f904760a2811c81fb025426483b7050a159c24e90111da61e8a071c43d1835037e2e78648819b088c46f409b82ae375a038c04f14aa14d425283ce80c3023c30540498bb2012202dc3f711d229c41f180711a2900fe37d82a08053016c12e402396ba005e00b8c69002619046314017924a008c00b87b9032e005c3dc8d9f004600a40ca8013190e1e1c21e823f1919005e01480170026008c49286411631005e014801701c6008c020803f0bb219a45a6821b002601840338925025639dc14f815f180d01860a08b64807f)))) (q (q (ReplayFast.packedGroup 6 0x2b4a016c06300822b4c033802d0016018c54d803f02b22b0a01fc8c10dca2b0c05585cb00de0032016c00b00c606540058063008200b40458ac2805b0194077812f005a017c2fc816f005d002e031804115a6031c0338063021e018c033808d00162b0c0749049007e1c8c572821d0161002e031804115a6002c0318a9a8017031c046806700c62b0c005810f957203fe0a1886a801703a402f8447001635b456f83d10dee05547c88709026e2b12074c05f088e0fb48068ae5070203a2063c063151102360338063036901be1f6806e80f710dc0a181a900f60cc2033c08700c7019c651804100ce0234063806301ad031e06380d7080e3b9c80680ff18aa2eac647822911821bb439480b081ff10a404b80ff099206bc0d0813504ea053c48482870302032207fc05f0ce22e842fc8c58818f035c6fc8b1e811b019c06380d680cf010403380d9011a031c5dc818f0cfe2e92046c0d900ce0104046808b002a0622046c04100ce0364045808d196e23043768729080e40341118cbb18c602c61228f84811b019c06c808b083623043728cf31bf6053c02f85f9080e0232037c45b082a105c037408d812e10a4773808d09922424143867f019102360878c6c811702ac00683ed1eed019e06c80411bf22ce400a8b07018e0ac42e38b2700ce2c42037c05f088e33cc3ac8dfb19f2053c12183ba80cf091410e8e7d07022cf2020c06f011a019c0208ae100e60654561407387f634a400c84291e8a3ca4264828680830234037804119462f8c6f5819e8083019c046806f007237ac00a807317da01045ce8bc7048a3bd467a8e0c80832fb42f584a1002a37ac78c80411e8a16b42d5824f0196394c37687290d9e02ac0b38245043609fc1bc837705ea083c60c8bd9000e17e2039cbeb002a37ac1fe900d09e21bb4394822901fe0914225827f19a20e046224067811a01bc0438067024a04ec6f581c901f9019e03380231bd6051c0a0813d02b6230422581550cd5019e020806707fe022c0f7808f00e613c2046c08d15563b6457e408d80de021c0548deb004600ac047808101063e44122821d0896055470c816c80df16c40d980871bd6019c102804107fe39441cb81e103d202342118f171b6e1284083812301060344054808100de04d40aa82230a1a02c20d9c1b31f0e06d67788a8883670f1c04341b18c96074414241a3804604ba066c55b019906865d586711741067e0e48c9a832f10a4144419583922b7a0c7c671174500fe2e38685007d06266238c3d0ce230a20c2cb95026a2c02073c27301cd06063388bfc82ff1c9413e40e78482039c4cc41538e4e3e12087c671166103a610e810e807f03a46ad841f0ebe00fc28240b18e0e027202ec557049a11341bd822705f6251c05987250e4605540a988bd19e61d9c2bc871f1ba6341c7ff82090a5601747ab890b0a8900263b3800880072fc44a38c048003113412989e10446000c00080b082fb343c0b6417b804604b2004c44d0011040634c810081cf09cc0734115899e0452008c2d1002105e62e180108203166c080402980522eaa0bac44d130a31920b9c00d01ad05be0b080ad0259035632880d4802f005c2814013802607b20b6c01318f50596009851082c3004c56e415b8026330a0a3c013188505060098bbe827b004c635413b8026315a09cc013187d04be0098ad8825b004c56441258026325208fc013190903f60098c9081f7004c61a40f980262eb2079c013178103be0098a9881db004c5e140eb80262e6206cc0131821035e0098bfe81a3004c5c640a98026304a050c0131829023e0098c68810f004c56d408380263302040c013188101be0098cca80cb004c5684045802632aa017c013156d00b60098ac08057004c594401784da1402009c013089e02040174013802600b4022806f04ed004e016806500720114009844f005609cc011843f002e2d6c5b681811bd62d1406b8b7880cb01140168017027a2d9c03780fa808b00ac18f801716a500b6015802d008a3f7c13b4045808a113c015802d0346008c21f8b0700262c9c6f583ff1662371c0478f00808b00ac01681a3008a3f7c050404580560d9c016c017005e01140098da7028e00b45a7404595da005e0158065030200ac227806500ce03ac1ff8db7020e37ac00b8045005e004466781dd179500b6015806707fe00bc0498041089e00440164065805e004c2278179008b005c009802b008a03648058c0a808b2fac0418065005e08c40158537040a005c0098435008a021c8038391069a034465d4087810602ac032800d07da00bc21a8231008a00ac00b8013010e019c6f58db7020e02a4068860b026a1dc45e287b502c902a65e681dd19a1021e5dc80a91975020e00b8013005e10d41188045010e01940158205088204f422b876d0ee21dac37387b50eca2304041839117f9020e00b8013010e110409e802b17562ed40338deb07fe020c5d74065805e08c40158537088210d4022813b167a37ac1ff80651661005e00b8bd880cb094c0324017805e04f4227802b002e08c41028041207a0fb45a38e8500a22d5c3b581b3052903ae075802e811311fc0a6408382aa19e40414087827a00ac285850f191e37ac650408389f203f2032c087005500be60e80f301060194015844f1afa00bc04480671bd60ffc6db8125168a) (q (ReplayFast.packedGroup 6 0x2ce07f8bd9001209cc04d80b306f63a9c0648da902962e9a064c00906f6027454b8a95019206e2059c33f153e052c6d44009816603440338bcb1de22e8c7c88009013a089c5c440c98986028a063c2270013027470380090e4502ce0008af08163139405581671301029e12680b2813f107c2b385690afe404a04dceed049a026a04ec3890045026e37b87830df21ed422686790a1a055427c8bd6805b0fc40164017899210b422e87a902863ad45c284a509663cac00b40998cf2143453b403b80760fc40bb40978f461404048c4d10c8a0a12046c5ef0ade10e203dc0d91de2008a02ac3b3076a30ca029cddf1a8500ce2ab8bd68047000457e401f80be300a006c053049a3c7a005c3fb07c50006063816b003e0004685800d003e008c005400d8002007c006802987da02c2006c029015600345f540299b36031a005c001003e002c05884011762031c6cd801f0156000405883ed001600345d1401f8066021c02a8031005200040638033003e122439e813301321b946798d43011d01560148001018e166c019801f00aa02ac00080290066007c21a848908fe3714331807b13f605ca03dc48b03f5019614885e6809b08a414e88d70266194401bc09d19de23f2000cc1d0002031a019c3b101b100a600580d0804701345f1401f8046000460e802908d601ec014801f0156169200fc01f006e045c011401f806e00a4011859b003e002c0198b86803f00a400585d1003e1d3c5c7401f846a00a42e88aab0062007c22f80651f120fb41218110803f00a42e88aab01361bcc3738751003d01ee01b8029155600c4011800b17c62e2c2e8874f089a345c5f8403782d6008a019c42901c209842304029801603440118489000202a46d8802902fa035a014c43502920bfc33981da804b19cc070402380ce02840338ccf00f6019c011844b085212240128e75024204cc41982d70446087c61182ff17f500960a78157027e1f2a011cbcb001702347bc800a803334a400c810e8017019c011800b189200940058023015630f40918c39066a00ca012c023001600a40338abd004a000455d4025801600a40118ab5011a00942e88023006e031404881a5012e1bcc373857b013d025e01180671bce2af2012c02300ce2af40468aaf004a109c5594033985230f461c802584360092014c0670016008c624808d001607940118001188d002e0468427019202b4046800b0192079404b400b81922a9c00580c9006e00a41f682f702ee029c36d40298052032401980978002328a019c45f0119002e00580c9011a32342148897158e094c08d402980ce02340788125049a109c48c8033049a032409a808d006e031404b8029194617343908c8f114e027a092c1230192301a091c427011903c604680c9015603c42138581006503c6064808d084e3152064c08d006e0efc0058123027603240928c67026e246407885cd02e903c604684c908520a1463380370d1a05d40788d92826f23043728cf30276048c1df800b024a319c09b8c60824b048c09d88c10dca33cc092413b815600341f68931011904961df800b024904de1298e0c824b22c467c4123848a366c46086e519e633e41df800b1971023603380a1011a008c040408d824623043728cf3011a094c70680871bd6020a091c8c10dca33cc6f38044823711346e787d8811b008c0408dcf00ce35ac0504023811a019c050825300460234074c0670141008e011844d0fb21bcc373803701d1043e1f18d291c5e0a22082c067199d03a60658098816310ac22e40ad80ce3292046c0b10196008c033808d015a03a47118e5281d3023403380ad00022fac22f893b194502b65f7845f1276308c0568c06816302c4063c067183d02c6011821b00a6185c68340a7a092326a046c0a700460fb422680b1011a093403380ab001a22c2058c4011805029e200806707da029c1a38ca4814f0fec2008067194a019c1f6802318e202ac65c8447014e023601b87d909721bcc3738751020a394a011c023002a2aaa032c5d10779008e043802300ca035a03dc06715c50196055808d00f602b4058800d02c201947bc8ad4816302ac03d800d00f60fb422f808d010d01ee0468ac31b3601ea046c063015608141938d4a8117005406c407b80f60efc0058015014101ee1df800b15c501ce779816c80df09fc7ac8af280cf002c02fc42701b1008e0dd8022803f19cc08d400b81b23de400f8c890016007c02f81791946019c33885cb18b5019e06b801f9816017c00f80d880cb0fc4570401f8016172c0bc842908ba0fb460e859b17d6111c01c83b304523b7c74086cd003e1b94301852b04921d6475584e308ca3364371879911be1ce431a87ae80c70054011405f92320362020cbd515f9002e57e8ce10022002c601402d9cde0bda005cc1d1722010401680d9001601cc02f82971815017e1f88c0a808300b4020807b15f9010601680d9001601cc272859b18162f6401fc3f1088e00d408682f71c521b7436d81510ea233cc3ac83c5078633e41e683330a560762016c0d9007e00b433881c91ef232c201fcb9101b2002c016804100be03fc60b8c0b1e8a171c5ec803f1841017e7bc8b26808303640058afd182e0fc401a817701fe2f6201fc10d02aa3dc46dc818c805b0b8c06c400b80c62b340318ae100c60104005802d0cfe) (ReplayFast.packedGroup 6 0x1465440fb800a185205ec0bd000103e625d800081ef001462840f581ee0002079cdd9000103c66ff800081df372400040ed80ce102a075cdcd000100f60008005007903a60338f3481c7392400040df800a0ce206ac067052103461328000817302e400040cf8e160002064c0051145031e00285d680d701ac000406980d2000205dc00517d502de0338284816700141d340b1800a0eb2056c00518b5023e002808e8157001412040a7800a082a051c94d0001027605b800081373464000409782c6000204ac0051851024e00084bb1fba1b0c1ba894c80a700040028052811b00040358112807f019c00083d5007e253203ec07d0d4e1a843568a7c80fb01f435286ab150901f653c869d14f5002600082291ca61bac38486ed0e5222e437283b30892374c00483a30e7214ac296807d098a0dec18e40898ca60532020c4271805001606c84271a163074020893107da0014601405d8002019c214805d0c4e12f41488e250945021e17782f10979020e59f8cbd189a26845e740819662311464d8cb113422f1203fc0670bda023203dce71000101c60018bd880df04740004067812a0002032c2290419015e2ab805680c7000c044406193960ce44b9405d812a0a1202dc21b048e016a001c0030001016e152817e80af08a43d388de808b18340ce40038aee03647d1804500ae057402d81190005011605d804480b73e8c0ae8f0b00ae09a2022c05b008a05742548edc808b016c249815d00ae367c02e8795022a12742bb808700e21a0c52a8535086622d41f680a9008a0284700875b0056037c047405d8aee3b4c1b4405b8aee389c0ae85070d12015c7978fa280af384c04a82b7017600f406b815d022a02542648909085e015c14980e280af025426484851bb601fc3078eae80a70b1c0348206805f1a440b1802e8093049c7f1403b828a10a401d85d6807f0dcc067403780c23462017c373129900b6103806902d20baa011c4450e75005e45e87511fd603541e140158bd2264a006c095051100060008b528017166c1c086790a1a04c2004c229006d000e0ae846108ba3e8c785865f04d234942568e5c8003008c0048ea7000600047c88c748013000c7c8816c8007000400a800904e6002c00680031df605ea001c00d00160004001801500120274033801716ba016c02282fb005d005e004809d025a03ec6f582fb023d0036005800100060054004809d00ce02ac7538df9002e2acc0af82fb158d002e00080090006093404e801500ce350c37c8729128e002c75380171871002e004809d000609346a186f90e52251c040801500023bec06b40018012000c126809d0aae113400a84c90002002c113802d1a8603d40068f3700a61bcc37c86f50cee22f439487b50eba14042bc849300de0f343f2879b1df900b6001800b00ae005403380d9002e37e455c400b802a027406c80090006155c2648f91005a350c07a800d0dea150433b875d0016140424983cd18f100b67c88df91589000e033802d000603a2016c067014200540338017189200540338017015637dc016815f013a00040338cb9007e2f2a016c0671bf22b8a00ac00100ce306c00080151f2231f200ac0491d4e00540048273000202740168acb00c63b6461b82fb190d00b602e80570059017607f804880af002402e809c8093002400a8273000202740d1812f02722d7407e8f9100ba31f200ac0010106002400a824d013a00047c88c7d1a861be4394894701fe00b200ac0010209002600a8009000231b200ac0231de20052016c00118890026011843701260274033857109920054142800904663b9402489308013008c0338015002e30a400a800900ae008c6fc84c91bee2b0c0168ba280af00540118ea718b5005603d808e8013005400484c9004610dc049809d00ce15c402282331dca24c41428049803212940328ff08033025c14240098992008c21b809300ce02ac24e8f29051202443d1815f0012006200ac08f0046019c055801700ad00060118ce10001000e7538ca48003036427280ab0002000c00a816702ae019c60f8067015609ac5f5824d12fd000e01180d901fe008c0338bd90136000c55680491fd1000e01180d91d4e027403385711ee21be439480a3180e3e4412680028147008c04e8067183e01747c88bf6813700045f5403b88f2397c74b84b30ba9000606c85e3000100260a187b309663932000c0d900463bc400080a317b1000604e80a7015a019c0558001049a3bb40dc86f90f6a082413580088003008c06c809b1b5231cc0568001014e0554051842d0126139403380ab02ce2a8c172803b0d1e3ba43238ebb17c9026e05380a30046052c1d6809a814f028c03380a71856055c051809d00ce313c0118f9118620df46b040a78146008c7c883ad067e055405180b08137139404e8067067e026c6398c510cf219542868a77110229d204dc15508960274053809b0d0d02b605180d900463a9c0568ca7020230e2053c2dd014d028e06c80ff0045012604e837b018d002627489aa80030004578800901a23bc45d1400989ca0274033857104e6028c00480f30aae01240064009801203fc5cd400980120dec7c88ba68147002403380a301e62a7400a8da9173e052c1bd8ba8814709cc004809d016603bc5ae806301f203ac0dc809b06f6130c07680a302d9))) (q (q (ReplayFast.packedGroup 6 0x13340298e530dda1bac3948709004202ec2068f05029a02c40808113050209fc1ad81ef04860124012814f030e041c03b810b1d5a36b4060870313a500961bb80bc8043085c12d401d802a05e4006843501b21734087801d004e008401480d9003a109c5d88d27005a00941154021803a03642138d2715fa00846628025053d00860b88029003a005406c85cd084e349c57e8021176a009424480b102020e1c26e85891419008606c801d001a109c64d801d00420e040b88029002a05e4006843501b2173408784270a1a285c51480b10cf219cc0708bb2805310d406c8d2715fa007400a8179001a173408780cb004f109c4be8ca7193619e4652401d886a036400e8007002a05e4006801b0b9a043c26584cd00a6103463e80b1185e320c080809917f5007605d801501b2173400383010162349c57e800d02f2089474d86ed0e5200741238cd706020df451b8ccf1892143450b401d844a09fc07283dc803700540298435016d003600a843500a6003200ac0d9086a1182009c071000e3112008c4291f521b9401c83b300ae11246ea400f885201d4003891d08ba11841f68015001e041c07a806d095a00d4764810500a201e436e86e10dce1c2405d800700e63a6c5838b3101b6053c0c68b3c801f10a448e8461002a019422e83ed00ea001c008819b017600740078473094a004c76480b501f603e40398e8102d2036c598400f803a10a42308065000e004403a800f097a006c0068dc50eee12642b5808880370b04251846d0035007603a819b08521184032842708ba001c008891d002a12c4255800f05820af4764816901b6020200dc6fd019d005601f85a70019004e01a800701060f0c3ab86ef0fd22cf2007c42908c2019422e83ed123a02e403a8007084e01b405d800f013602740148243029e03bc03984bd1ab2137409980150102004c5ec401598962f3459e8e1d1975004e0a9818a801f10a4036801308c2019448e80b9084e003c00e806901d60b240518097002a12f438186fe802b128c236801509b63a7c022401188521184032891d017201d421380110036009c7188489091a02ac31784bd005201a46998015008e0444251402981e63e7c04e40278852117423080110036004c02c401b80960aac48740118852006c01b809b0b520032003c055000e30742138002800f05c46938afd017601c40038029085615c401a8ee3002232e4667821b1dea110c7408d97039e1b9430181f10eb21e5c7704007805215842c58571006a0ecc10d8ef5054a016c0c882471d02365c37686e50dba07cc0f886030a521b3c109821106a6001c0d380790a5e041c3c8803119a2146c1be810918fa009c5e2403188920e8c20c8d8c8027023402e4003800a2464001803b000601bc018800500fa02ac01c893107da24640b8807300aa00b406388ef0d32365c374899f002614a419e89a31b0e0d7c04d80f301fa071a001c0050852000c03e8073103200fc03580ab0176267c4d38c210d4a1a7435080e7134a129c4d1406f80fa2bf2018c005006201bc48c4031800a01f403980ab00aa2bdc214811312620fb44cb802111de1ba419e86ed0e5222e401880cd1a0614a46c3809b048609fc1848c7480fb036403ac0ff000310b4000819a80e701cc054821d011d01ce0c982171a5501be035803a80db016422e406b81a202e4037406581c616b40334061848e087413f405d80ea029a02cc407155501560458aaa80171a64005404d809a0362029c417013d00be017810e805b00b406c40478a4214fa01bc01b017e0412017c091005d00b648c811500da39da011c60300b2110c77083db0e7214742638fec804302b4213808e802f028403280a8800b00f406b400199c2011c6768d2b042e21ac11c8d2700ea109c48c893102260fb4011800101aa13540428021016e03c40168005018e01fc2b786bb0d66030c076850100a2124c05d84e5084e246401b837b00e631d463c8c81006a005c3ad8ec2806f275c4e589bb139a02bc4e9400581aa206406986750c0e04aa000c0230472044c48c886b026634ac000881901a6037c00280dd080a029403e8c20800b040464189d713aa1a74030400192620fb411c8113008e33b448c8d2b042e349c06380530d32001400084e5001a13246e2807f17ea129406185010cee191435c856f01da01ac07782cb006e01cc07b842718ea31e46408035002e11141334037880a0f840b283830f15001611c81131a5621ac052800501ba2fda011c2390226109c0238ced00ea2464695886b1a4e015402e8071010e130c0498095006e000400e806b014a03240e58529188e31240118c3c8127206406980df18960dac05280dd185d021e49880b709b2121c23d84b1129e00060638037012601ac000405d80ea01c4010c86b1a4e08e426b84d519da24646958021014a0d0c3e482c10dfa033c02e4021884e349c43584d5016e00b406a84d7123200842b780b9019e16a437e809b014e36f2010c04719da17bc0d580210396023404380a6805b14840df400581f20bb40594001800a00b40004037800a00dc000402f805e0002030c00500c1019e13180008077001401d400d801a000200cc067003102460338090822b00140cc411380ce06c2088c067032d043e033812881a7034c000402180ce0082082c1f500010406002833e81fb) (ReplayFast.packedGroup 4 0x3e14583400b80020034003807d160e00440078699018e2cc40058b3a8023003400780010d32031c008891900090046006800f00021a6406384c9085e24ec00c802f0956040a007c0d900820034007400180be300c03e800d000e0004625800d007a00042148819001a001c623800d007a005405d800715fa3ea437687b500e23114624801108920fc461e8dc100cd000600080d8803701f40154001884e00046014009801a0072000c01b0012060c000401b801230846708171040228da004c009001a3072004cc21003e002405d83b30042394c372801b0aae013426184c91d52346c39c401b80123384244800d007a10a4100801b1b8a1ddc03180e9183d006e00a8009003e008472986e90ea61b9406280350766302c60b83f11a9a36b4295801a8043338457e401f8012338457e800d007a10a41fd8e79001202ec60f8e530dca003401e807b0766155c02684c30e72112460b400981760024000c17115fa0034000803c80132e4400a800d007a04344d08c0b00f6305c610800d007a0fec2148e79183e155c004401b8c061d6400a84430046006c72b401d884e328a00dc5591fd900460088012800f001c01e401583360362006c01f01b2001c5ec80d9003e001c6938afd0036007426984d5026600540bc800d086a1734087806d0996)) (q (ReplayFast.packedGroup 3 0xf4c2948016800300240038001035a000c0098009001a000c0398e9b0dda1ed400383d70001001e006800f19aa00340018007001e312400c86510022003c667800107020024006807300063a6c3758709000e143400540198012003403980031d361bb445c8ff68017000434c8011001e10a4087800d00e601f400580b10156010a005c00f002a03845ca81851d71000e213800f180e109c0068ca30012109c00680730022000400a88ef0dda1ed400582470066000c61b400b80020054004800d00e623bc376872907020182004c427001a01cc03e8011001e00040058009163a2c8c2248679048e0f7c3db80030e56) (ReplayFast.packedGroup 1 0xbb000200142178002800b00340024003802a000400d800d007a003c06b804f090a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24192 : (runProg 6 (evenMask 217) (s24192,get4 s24192 0) p24192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h56 h72 h77 h82 h85 h103 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u110 := (R (R (R (R (R Z7384 u13 13) u46 46) u52 52) u77 77) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3996 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,Z5073,Z1021,Z1021⟩,⟨(R u108 Z1855 108),(R (R Z7357 u13 13) u77 77),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z175,Z4214,Z175,Z175⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5851 u112 112),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u110 Z2148 110),(R (R Z7728 u52 52) u116 116),(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u91 Z557 91),Z4546,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,(R (R Z6930 u13 13) u77 77),Z1500,Z1500⟩,(R (R Z2429 u103 103) u112 112),Z3433⟩,⟨⟨Z790,(R (R Z4773 u8 8) u72 72),Z790,Z790⟩,⟨Z1626,(R (R Z7168 u52 52) u116 116),Z1626,Z1626⟩,Z2784,Z3750⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1104 21),Z5169,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R Z294 u72 72),(R Z4344 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R (R Z6764 u13 13) u77 77),Z1307,Z1307⟩,⟨(R u108 Z2205 108),Z7762,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3270⟩,⟨⟨Z602,Z4614,Z602,Z602⟩,⟨Z1519,Z6998,Z1519,Z1519⟩,(R u121 Z2519 121),Z3524⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1650,Z7228,Z1650,Z1650⟩,(R Z2829 u56 56),Z3792⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4080,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1145 u85 85),Z5421,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z7464 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z441 65),Z4430,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z6821,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7808 u52 52) u116 116),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3308⟩,⟨⟨Z711,(R Z4664 u112 112),Z711,Z711⟩,⟨Z1544,(R (R Z7037 u13 13) u77 77),Z1544,Z1544⟩,Z2594,Z3603⟩,⟨⟨(R u82 Z927 82),(R (R (R Z4842 u8 8) u72 72) u112 112),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1726,Z7270,Z1726,Z1726⟩,Z2887,Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R Z5505 u56 56),Z1184,Z1184⟩,⟨(R (R (R Z2061 u72 72) u103 103) u112 112),Z7655,(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z2061 u72 72) u103 103) u112 112)⟩,(R u110 Z3187 110)⟩,⟨⟨Z507,Z4484,Z507,Z507⟩,⟨(R u91 Z1421 91),(R (R Z6878 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u110 Z2380 110),Z3355⟩,⟨⟨Z768,(R (R Z4749 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1571 27),(R (R Z7114 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3661⟩,⟨⟨(R u91 Z971 91),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,(R (R Z7332 u13 13) u77 77),Z1799,Z1799⟩,(R u57 Z2924 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4004 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1032,Z5086,Z1032,Z1032⟩,⟨(R Z1867 u116 116),(R (R Z7361 u13 13) u77 77),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z189 u72 72),(R Z4228 u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1234,(R (R Z6727 u52 52) u116 116),Z1234,Z1234⟩,⟨(R u110 (R u108 Z2156 108) 110),(R (R Z7737 u52 52) u116 116),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3247⟩,⟨⟨Z567,Z4558,Z567,Z567⟩,⟨Z1504,Z6945,Z1504,Z1504⟩,Z2443,Z3472⟩,⟨⟨(R Z799 u8 8),(R (R Z4782 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1634,(R (R Z7177 u13 13) u77 77),Z1634,Z1634⟩,Z2794,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4044 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,(R Z5177 u112 112),Z1111,Z1111⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z7430 u52 52) u116 116),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u108 Z3090 108)⟩,⟨⟨Z298,Z4366,Z298,Z298⟩,⟨(R u82 Z1344 82),(R (R Z6774 u13 13) u77 77),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2253 108),Z7771,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3277⟩,⟨⟨Z608,Z4630,Z608,Z608⟩,⟨Z1528,(R (R Z7012 u52 52) u116 116),Z1528,Z1528⟩,Z2541,Z3550⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4814 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1654,Z7246,Z1654,Z1654⟩,Z2836,Z3814⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1154,Z5441,Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R (R Z7484 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z471,(R Z4442 u112 112),Z471,Z471⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6840,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z7813 u52 52) u116 116),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u110 Z716 110),(R Z4672 u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1548,(R (R Z7056 u13 13) u77 77),Z1548,Z1548⟩,Z2633,Z3616⟩,⟨⟨(R u82 Z932 82),(R (R Z4851 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1751,(R (R Z7287 u52 52) u116 116),Z1751,Z1751⟩,Z2894,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u85 85),Z5587,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z7663 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u110 Z3198 110)⟩,⟨⟨Z511,Z4506,Z511,Z511⟩,⟨(R u91 Z1425 91),Z6886,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2385,Z3375⟩,⟨⟨(R Z773 u77 77),(R (R Z4754 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u91 Z1585 91),Z7134,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2734 101),Z3670⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,(R (R Z7338 u13 13) u77 77),Z1815,Z1815⟩,(R u121 Z2933 121),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4016 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5099,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z193 u72 72),Z4270,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1242,(R (R Z6748 u13 13) u77 77),Z1242,Z1242⟩,⟨(R u110 Z2161 110),Z7743,(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z589 u44 44),(R Z4574 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,(R (R Z6978 u52 52) u116 116),Z1508,Z1508⟩,(R (R Z2456 u44 44) u46 46),Z3509⟩,⟨⟨Z806,(R (R (R Z4792 u8 8) u72 72) u112 112),Z806,Z806⟩,⟨Z1641,(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),Z1641,Z1641⟩,Z2801,Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1134 82),Z5190,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1937 101),Z7442,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z3105⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4390,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u82 Z1351 82),Z6782,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2263 108),(R (R Z7787 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3289 u56 56)⟩,⟨⟨Z612,Z4646,Z612,Z612⟩,⟨Z1534,(R (R Z7027 u52 52) u116 116),Z1534,Z1534⟩,Z2573,Z3569⟩,⟨⟨(R u82 Z914 82),(R (R Z4827 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1658,(R (R Z7253 u52 52) u116 116),Z1658,Z1658⟩,Z2843,Z3820⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,⟨(R u21 Z1162 21),(R Z5460 u56 56),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7639 u52 52) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z3158⟩,⟨⟨Z480,(R Z4454 u56 56),Z480,Z480⟩,⟨(R u27 Z1397 27),Z6848,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),(R (R Z7845 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3331⟩,⟨⟨Z729,(R Z4714 u56 56),Z729,Z729⟩,⟨Z1553,(R (R Z7060 u13 13) u77 77),Z1553,Z1553⟩,(R (R Z2644 u116 116) u123 123),Z3633⟩,⟨⟨Z936,(R (R (R Z4855 u8 8) u56 56) u72 72),Z936,Z936⟩,⟨Z1762,(R (R Z7295 u13 13) u77 77),Z1762,Z1762⟩,Z2901,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u85 85),Z5662,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,(R (R Z7683 u52 52) u116 116),Z2112,Z2112⟩,(R u110 Z3203 110)⟩,⟨⟨(R u27 Z531 27),Z4522,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2392,Z3382⟩,⟨⟨Z777,(R (R Z4759 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1596 91),Z7143,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2753,Z3694⟩,⟨⟨Z995,(R (R (R Z4900 u8 8) u56 56) u72 72),Z995,Z995⟩,⟨Z1822,(R (R Z7343 u13 13) u77 77),Z1822,Z1822⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4026 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1097 21),(R Z5158 u112 112),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1893 101),(R (R Z7389 u13 13) u77 77),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4318,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1250 u72 72),Z6756,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2197 108),Z7747,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3264⟩,⟨⟨(R u108 Z595 108),(R Z4594 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1514,Z6992,Z1514,Z1514⟩,(R (R Z2461 u44 44) u46 46),Z3515⟩,⟨⟨(R (R Z825 u72 72) u112 112),(R (R Z4802 u8 8) u72 72),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1646,Z7194,Z1646,Z1646⟩,Z2805,Z3786⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1138 82),(R Z5333 u112 112),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1941 101),(R (R Z7449 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4406 u56 56),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1374 27),(R (R Z6789 u52 52) u116 116),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z7792 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3299⟩,⟨⟨Z685,(R Z4656 u112 112),Z685,Z685⟩,⟨Z1540,(R (R Z7031 u52 52) u116 116),Z1540,Z1540⟩,(R u82 Z2585 82),Z3577⟩,⟨⟨(R u82 Z922 82),(R (R Z4837 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7261 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2855 u103 103),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,Z5470,Z1180,Z1180⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7647,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R Z3181 u46 46)⟩,⟨⟨Z498,Z4468,Z498,Z498⟩,⟨(R u27 Z1401 27),Z6858,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R u110 Z2376 110) u112 112),Z3341⟩,⟨⟨Z755,Z4728,Z755,Z755⟩,⟨(R u27 Z1560 27),(R (R Z7067 u13 13) u77 77),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 Z2708 37),Z3642⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1782,(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),Z1782,Z1782⟩,(R Z2908 u116 116),Z3874⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4178,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1206,Z5750,Z1206,Z1206⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z7701 u52 52) u116 116),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3219⟩,⟨⟨(R u91 Z548 91),Z4536,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z6924 u13 13) u77 77),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,Z2406,Z3388⟩,⟨⟨Z783,(R (R Z4765 u8 8) u72 72),Z783,Z783⟩,⟨Z1606,(R (R Z7163 u52 52) u116 116),Z1606,Z1606⟩,(R (R Z2777 u38 38) u56 56),Z3716⟩,⟨⟨(R (R Z1013 u18 18) u52 52),Z5065,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1848,(R (R Z7350 u13 13) u77 77),Z1848,Z1848⟩,(R u57 Z2949 57),(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3998 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1026 82),Z5076,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1857,(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),Z1857,Z1857⟩,(R u57 Z2954 57)⟩,⟨⟨Z176,Z4218,Z176,Z176⟩,⟨Z1229,(R Z5852 u112 112),Z1229,Z1229⟩,⟨(R u110 Z2150 110),(R (R Z7729 u52 52) u116 116),(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3240⟩,⟨⟨(R u91 Z558 91),Z4550,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,(R (R Z6931 u13 13) u77 77),Z1501,Z1501⟩,(R (R Z2430 u103 103) u112 112),Z3434⟩,⟨⟨Z793,(R (R Z4776 u8 8) u72 72),Z793,Z793⟩,⟨Z1627,(R (R Z7169 u52 52) u116 116),Z1627,Z1627⟩,Z2786,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1105 21),Z5171,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1903 101),(R (R Z7395 u13 13) u77 77),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z295 u72 72),(R Z4354 u56 56),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z6767 u13 13) u77 77),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R Z2222 u123 123),(R (R Z7763 u52 52) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3271⟩,⟨⟨(R u108 Z604 108),Z4618,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1520,Z6999,Z1520,Z1520⟩,(R u121 Z2525 121),Z3545⟩,⟨⟨Z830,(R (R Z4810 u8 8) u72 72),Z830,Z830⟩,⟨Z1651,(R (R Z7234 u52 52) u116 116),Z1651,Z1651⟩,(R Z2830 u56 56),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z5427 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1969 37),Z7465,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4434,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u91 Z1387 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z7809,Z2276,Z2276⟩,(R Z3313 u112 112)⟩,⟨⟨(R u110 Z712 110),(R Z4666 u112 112),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1545,Z7045,Z1545,Z1545⟩,(R (R Z2616 u52 52) u59 59),Z3613⟩,⟨⟨(R u82 Z929 82),(R (R Z4846 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R Z1734 u38 38),Z7271,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2888,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z5507,Z1193,Z1193⟩,⟨(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R Z7656 u52 52) u116 116),(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R (R Z2062 u72 72) u103 103) u112 112)⟩,(R u110 Z3192 110)⟩,⟨⟨Z508,(R Z4486 u112 112),Z508,Z508⟩,⟨(R u91 Z1422 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R u110 Z2381 110) u112 112),Z3359⟩,⟨⟨Z770,(R (R Z4751 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1572 27),(R (R Z7124 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u37 (R u21 Z2720 21) 37),Z3663⟩,⟨⟨(R u91 Z973 91),(R (R Z4882 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1812 u103 103),(R (R Z7333 u13 13) u77 77),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4006 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1040 u116 116),Z5088,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1878 37),(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z190 u72 72),Z4242,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1236,(R (R Z6732 u13 13) u77 77),Z1236,Z1236⟩,⟨(R u108 Z2158 108),Z7738,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3251⟩,⟨⟨Z570,(R Z4562 u112 112),Z570,Z570⟩,⟨Z1505,Z6972,Z1505,Z1505⟩,Z2444,Z3473⟩,⟨⟨(R Z801 u8 8),(R (R Z4783 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1635,(R (R Z7178 u13 13) u77 77),Z1635,Z1635⟩,Z2796,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4046 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,Z5180,Z1115,Z1115⟩,⟨(R u101 Z1934 101),Z7432,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨(R u82 Z1347 82),(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2257 108),(R (R Z7772 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3280⟩,⟨⟨(R u108 Z609 108),Z4632,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1529,Z7013,Z1529,Z1529⟩,Z2547,Z3551⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z4819 u8 8) u72 72) u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1655,Z7248,Z1655,Z1655⟩,Z2837,Z3816⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4094 u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1156,Z5443,Z1156,Z1156⟩,⟨(R u37 Z1973 37),(R (R Z7485 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z472,(R Z4444 u112 112),Z472,Z472⟩,⟨Z1394,Z6843,Z1394,Z1394⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z7814 u52 52) u116 116),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3317⟩,⟨⟨(R u110 Z717 110),Z4684,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1550,(R (R Z7057 u13 13) u77 77),Z1550,Z1550⟩,Z2639,Z3619⟩,⟨⟨(R u82 Z933 82),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1759,(R (R Z7288 u52 52) u116 116),Z1759,Z1759⟩,Z2895,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),Z5596,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2100 121),Z7664,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3199⟩,⟨⟨(R u27 Z515 27),Z4510,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1426 91),Z6892,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2386,Z3376⟩,⟨⟨(R Z774 u77 77),(R (R Z4756 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u91 Z1586 91),Z7135,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2738 101),Z3689⟩,⟨⟨(R u91 Z982 91),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1817 u103 103),(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2939 121),(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4020 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5112,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R (R Z7374 u13 13) u77 77),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4286 u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1245,Z6749,Z1245,Z1245⟩,⟨Z2170,(R (R Z7744 u52 52) u116 116),Z2170,Z2170⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z590 u44 44),Z4582,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1509,Z6979,Z1509,Z1509⟩,(R (R Z2457 u44 44) u46 46),Z3510⟩,⟨⟨Z809,(R (R (R Z4795 u8 8) u56 56) u72 72),Z809,Z809⟩,⟨Z1642,(R (R Z7185 u13 13) u77 77),Z1642,Z1642⟩,Z2802,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1135,Z5191,Z1135,Z1135⟩,⟨(R u101 Z1938 101),Z7444,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4392,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u82 Z1353 82),Z6783,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2264 108),Z7789,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3292⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨Z1537,Z7028,Z1537,Z1537⟩,(R u82 Z2574 82),Z3570⟩,⟨⟨(R u82 Z918 82),(R (R Z4828 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7255,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2847,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4106 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),Z5461,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7640,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3160⟩,⟨⟨Z488,Z4460,Z488,Z488⟩,⟨(R u27 Z1398 27),(R (R Z6852 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2362 110),Z7848,(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3333⟩,⟨⟨Z732,(R Z4716 u56 56),Z732,Z732⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2645 u116 116) u123 123),Z3635⟩,⟨⟨(R u27 Z938 27),(R (R Z4856 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1763,(R (R Z7296 u13 13) u77 77),Z1763,Z1763⟩,Z2905,Z3866⟩⟩,⟨⟨⟨Z139,(R Z4162 u112 112),Z139,Z139⟩,⟨Z1201,(R (R Z5734 u56 56) u112 112),Z1201,Z1201⟩,⟨Z2117,(R (R Z7684 u52 52) u116 116),Z2117,Z2117⟩,(R u110 Z3204 110)⟩,⟨⟨(R u91 Z541 91),Z4524,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),(R (R Z6917 u13 13) u77 77),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2398,Z3384⟩,⟨⟨Z778,(R (R (R Z4761 u8 8) u72 72) u112 112),Z778,Z778⟩,⟨(R u91 Z1597 91),(R (R Z7148 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2758,Z3696⟩,⟨⟨Z1006,(R (R Z4901 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1825,(R (R Z7344 u13 13) u77 77),Z1825,Z1825⟩,Z2946,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4028 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1098 21),Z5162,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1898 101),(R (R Z7390 u13 13) u77 77),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2998⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4326,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1251 u72 72),(R (R Z6760 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2198 108),(R (R Z7759 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3265⟩,⟨⟨Z596,(R Z4596 u112 112),Z596,Z596⟩,⟨Z1515,Z6993,Z1515,Z1515⟩,Z2488,Z3517⟩,⟨⟨(R Z826 u112 112),(R (R Z4804 u8 8) u72 72),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1647,(R (R Z7198 u52 52) u116 116),Z1647,Z1647⟩,Z2806,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1139 82),(R Z5366 u112 112),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1959 37),Z7452,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4418,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6790,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z7793 u52 52) u116 116),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3301⟩,⟨⟨Z688,(R (R Z4658 u56 56) u112 112),Z688,Z688⟩,⟨Z1541,(R (R Z7032 u52 52) u116 116),Z1541,Z1541⟩,(R u82 Z2586 82),Z3578⟩,⟨⟨(R u82 Z923 82),(R (R Z4838 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7267,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2856 u103 103),Z3833⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,(R Z5492 u112 112),Z1181,Z1181⟩,⟨(R (R Z2058 u103 103) u112 112),(R (R Z7648 u52 52) u116 116),(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,(R Z3182 u46 46)⟩,⟨⟨Z499,Z4474,Z499,Z499⟩,⟨(R u27 Z1402 27),(R (R Z6859 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R u110 Z2377 110) u112 112),Z3351⟩,⟨⟨Z758,Z4730,Z758,Z758⟩,⟨(R u27 Z1564 27),(R (R Z7078 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3644⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1787,(R (R Z7304 u13 13) u77 77),Z1787,Z1787⟩,(R Z2910 u116 116),Z3875⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4180,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1212,Z5751,Z1212,Z1212⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z7708 u52 52) u116 116),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R Z3232 u59 59)⟩,⟨⟨(R u91 Z550 91),(R Z4538 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z6927 u13 13) u77 77),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,Z2407,Z3390⟩,⟨⟨Z784,(R (R Z4766 u8 8) u72 72),Z784,Z784⟩,⟨Z1620,Z7165,Z1620,Z1620⟩,(R Z2778 u38 38),Z3718⟩,⟨⟨(R Z1014 u52 52),(R Z5066 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1849 108),(R (R Z7351 u13 13) u77 77),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2950 57),(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4000 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1027 82),Z5079,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u108 Z1859 108),(R (R Z7359 u13 13) u77 77),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z187,Z4224,Z187,Z187⟩,⟨Z1231,Z5872,Z1231,Z1231⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7733,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3245⟩,⟨⟨Z560,Z4552,Z560,Z560⟩,⟨Z1502,Z6936,Z1502,Z1502⟩,(R (R Z2432 u103 103) u112 112),Z3437⟩,⟨⟨Z796,(R (R (R Z4777 u8 8) u72 72) u112 112),Z796,Z796⟩,⟨Z1629,(R (R Z7173 u13 13) u77 77),Z1629,Z1629⟩,Z2790,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4040 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,(R (R Z5174 u56 56) u112 112),Z1109,Z1109⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z7396 u13 13) u77 77),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z296 u72 72),Z4358,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1330 u25 25),(R (R Z6768 u13 13) u77 77),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2251 108),(R (R Z7764 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3274⟩,⟨⟨(R u108 Z606 108),(R Z4622 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1526,Z7004,Z1526,Z1526⟩,(R u121 Z2529 121),Z3546⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4811 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1652,Z7235,Z1652,Z1652⟩,(R Z2831 u56 56),Z3811⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4086,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1151 21),Z5431,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1970 37),(R (R Z7479 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z459,Z4438,Z459,Z459⟩,⟨(R u91 Z1388 91),(R (R Z6835 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2287 37),Z7810,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u110 Z713 110),(R Z4668 u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1546,(R (R Z7049 u52 52) u116 116),Z1546,Z1546⟩,(R (R Z2618 u52 52) u59 59),Z3614⟩,⟨⟨(R u82 Z930 82),(R (R Z4847 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R Z1735 u38 38),(R (R Z7283 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2889,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,(R Z5535 u112 112),Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z7657,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u110 Z3194 110)⟩,⟨⟨Z509,(R Z4498 u56 56),Z509,Z509⟩,⟨(R u91 Z1423 91),(R (R Z6880 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2382,Z3372⟩,⟨⟨(R Z771 u77 77),(R (R Z4752 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u91 Z1580 91),Z7128,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2729 101),Z3665⟩,⟨⟨(R u91 Z977 91),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1813 u103 103),(R (R Z7334 u13 13) u77 77),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2931 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4008 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1044 21),Z5091,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),(R (R Z7367 u13 13) u77 77),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z191,Z4250,Z191,Z191⟩,⟨Z1238,Z6733,Z1238,Z1238⟩,⟨(R u108 Z2159 108),Z7739,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3257⟩,⟨⟨Z576,(R Z4564 u112 112),Z576,Z576⟩,⟨Z1506,Z6973,Z1506,Z1506⟩,Z2445,Z3475⟩,⟨⟨(R Z802 u8 8),(R (R Z4784 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1636,(R (R Z7180 u13 13) u77 77),Z1636,Z1636⟩,Z2797,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4048 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z1132 82),(R Z5187 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1935 101),Z7434,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4382,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u82 Z1348 82),(R (R Z6777 u13 13) u77 77),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2258 108),Z7773,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3283⟩,⟨⟨(R u108 Z610 108),(R Z4634 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1530,Z7014,Z1530,Z1530⟩,Z2558,Z3563⟩,⟨⟨(R u82 Z910 82),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1656,Z7249,Z1656,Z1656⟩,Z2839,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4096 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1158,Z5452,Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z7487,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z475,Z4446,Z475,Z475⟩,⟨(R u27 Z1395 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z7843 u52 52) u116 116),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3322⟩,⟨⟨(R Z718 u77 77),Z4702,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1551,(R (R Z7058 u13 13) u77 77),Z1551,Z1551⟩,(R (R Z2641 u116 116) u123 123),Z3620⟩,⟨⟨(R u82 Z934 82),(R (R Z4853 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1760,(R (R Z7289 u52 52) u116 116),Z1760,Z1760⟩,Z2899,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u85 85),Z5606,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2102 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u110 Z3200 110)⟩,⟨⟨(R u27 Z518 27),Z4514,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R (R Z6897 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2388,Z3378⟩,⟨⟨Z775,(R (R Z4757 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1591 91),(R (R Z7141 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2740 101),Z3690⟩,⟨⟨Z985,(R (R (R Z4898 u8 8) u56 56) u72 72),Z985,Z985⟩,⟨Z1818,(R (R Z7340 u13 13) u77 77),Z1818,Z1818⟩,(R u121 Z2940 121),(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5135,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R (R Z7375 u13 13) u77 77),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4306,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1248 u72 72),Z6753,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7745,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R Z3262 u123 123)⟩,⟨⟨Z592,Z4586,Z592,Z592⟩,⟨Z1511,Z6983,Z1511,Z1511⟩,(R (R Z2458 u44 44) u46 46),Z3512⟩,⟨⟨Z815,(R (R Z4799 u8 8) u72 72),Z815,Z815⟩,⟨Z1643,(R (R Z7186 u13 13) u77 77),Z1643,Z1643⟩,Z2803,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1136,(R Z5297 u112 112),Z1136,Z1136⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7445,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u57 Z3111 57)⟩,⟨⟨Z343,(R Z4394 u112 112),Z343,Z343⟩,⟨(R Z1356 u89 89),Z6784,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2265 108),Z7790,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3294⟩,⟨⟨Z682,(R Z4652 u112 112),Z682,Z682⟩,⟨Z1538,Z7029,Z1538,Z1538⟩,(R u82 Z2577 82),Z3572⟩,⟨⟨(R u82 Z920 82),(R (R (R Z4831 u8 8) u72 72) u112 112),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7256,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2850,Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4110,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5462,Z1167,Z1167⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7643,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,Z3173⟩,⟨⟨Z491,Z4462,Z491,Z491⟩,⟨(R u27 Z1399 27),Z6853,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2365 110),(R (R Z7849 u52 52) u116 116),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3337⟩,⟨⟨Z733,(R Z4718 u56 56),Z733,Z733⟩,⟨(R u27 Z1558 27),(R (R Z7065 u13 13) u77 77),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2646 u123 123),Z3639⟩,⟨⟨(R u27 Z941 27),(R (R Z4857 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R (R Z7297 u13 13) u77 77),Z1765,Z1765⟩,(R Z2906 u116 116),Z3868⟩⟩,⟨⟨⟨Z141,Z4172,Z141,Z141⟩,⟨Z1202,(R Z5736 u112 112),Z1202,Z1202⟩,⟨Z2126,(R (R Z7693 u52 52) u116 116),Z2126,Z2126⟩,Z3206⟩,⟨⟨(R u91 Z544 91),(R Z4526 u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,(R (R Z6920 u13 13) u77 77),Z1447,Z1447⟩,Z2401,Z3385⟩,⟨⟨Z780,(R (R Z4762 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1598 91),Z7150,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2771,Z3708⟩,⟨⟨(R Z1010 u18 18),(R (R Z4902 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1831,(R (R Z7348 u13 13) u77 77),Z1831,Z1831⟩,(R u57 Z2947 57),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4032 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1099 21),Z5163,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1899 101),(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3052⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4328,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1252 u72 72),Z6762,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2201 108),Z7760,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3267⟩,⟨⟨(R u108 Z598 108),Z4602,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1516,Z6996,Z1516,Z1516⟩,(R u57 Z2490 57),Z3519⟩,⟨⟨(R (R Z827 u72 72) u112 112),(R (R Z4805 u8 8) u72 72),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1648,Z7199,Z1648,Z1648⟩,Z2824,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4076,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1140 82),(R Z5401 u112 112),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1960 37),(R (R Z7457 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z352 u103 103),Z4422,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1379 91),Z6791,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7795,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3303⟩,⟨⟨Z709,(R (R Z4660 u56 56) u112 112),Z709,Z709⟩,⟨Z1542,(R (R Z7033 u52 52) u116 116),Z1542,Z1542⟩,(R u82 Z2587 82),Z3579⟩,⟨⟨(R u82 Z924 82),(R (R Z4839 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7268 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2857 u103 103),Z3835⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4120,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1182,(R Z5493 u112 112),Z1182,Z1182⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z7649,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,(R Z3183 u46 46)⟩,⟨⟨Z501,Z4478,Z501,Z501⟩,⟨(R u27 Z1403 27),Z6860,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R u110 Z2378 110) u112 112),Z3352⟩,⟨⟨Z759,Z4732,Z759,Z759⟩,⟨(R u27 Z1566 27),Z7081,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2712 37),Z3645⟩,⟨⟨(R u91 Z967 91),(R (R Z4867 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1788,(R (R Z7305 u13 13) u77 77),Z1788,Z1788⟩,(R Z2911 u116 116),Z3879⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4202,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5752,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),(R (R Z7723 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u91 Z554 91),Z4542,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,Z2424,Z3415⟩,⟨⟨Z787,(R (R Z4767 u8 8) u72 72),Z787,Z787⟩,⟨Z1621,Z7166,Z1621,Z1621⟩,(R (R Z2779 u38 38) u56 56),Z3721⟩,⟨⟨(R u82 Z1016 82),Z5070,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1851,(R (R Z7353 u13 13) u77 77),Z1851,Z1851⟩,(R u57 Z2951 57),(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4002 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1029 82),(R Z5081 u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u108 Z1862 108),(R (R Z7360 u13 13) u77 77),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z188 u72 72),(R Z4226 u112 112),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1232,Z6726,Z1232,Z1232⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7736,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3246⟩,⟨⟨Z565,Z4554,Z565,Z565⟩,⟨Z1503,(R (R Z6942 u52 52) u116 116),Z1503,Z1503⟩,(R (R Z2433 u103 103) u112 112),Z3470⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1631,(R (R Z7176 u13 13) u77 77),Z1631,Z1631⟩,Z2792,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4042 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R Z5175 u112 112),Z1110,Z1110⟩,⟨(R u101 Z1932 101),(R (R Z7397 u13 13) u77 77),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z297 u72 72),Z4362,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z6769 u13 13) u77 77),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u108 Z2252 108),(R (R Z7765 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3276⟩,⟨⟨(R u108 Z607 108),(R Z4624 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1527,(R (R Z7005 u52 52) u116 116),Z1527,Z1527⟩,Z2537,Z3548⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4812 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1653,(R (R Z7244 u52 52) u116 116),Z1653,Z1653⟩,Z2834,Z3813⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4090,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 Z1152 21),Z5432,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1971 37),(R (R Z7483 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z463,Z4440,Z463,Z463⟩,⟨(R u91 Z1390 91),Z6839,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),(R (R Z7812 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u110 Z715 110),(R Z4670 u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1547,(R (R Z7053 u13 13) u77 77),Z1547,Z1547⟩,Z2632,Z3615⟩,⟨⟨(R u82 Z931 82),(R (R Z4848 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R Z1737 u38 38),Z7284,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2893,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u85 85),(R (R Z5568 u56 56) u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2070 57),Z7658,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u110 Z3196 110)⟩,⟨⟨Z510,Z4502,Z510,Z510⟩,⟨(R u91 Z1424 91),(R (R Z6885 u13 13) u77 77),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2383,Z3373⟩,⟨⟨(R Z772 u77 77),(R (R Z4753 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u91 Z1584 91),(R (R Z7133 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2732 101),Z3668⟩,⟨⟨(R u91 Z979 91),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1814 u103 103),(R (R Z7335 u13 13) u77 77),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2932 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4012 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5093,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R (R Z7368 u13 13) u77 77),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z192 u72 72),Z4252,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1240,(R (R Z6744 u52 52) u116 116),Z1240,Z1240⟩,⟨(R u110 Z2160 110),Z7740,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R Z3258 u123 123)⟩,⟨⟨(R Z588 u44 44),Z4570,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,Z6977,Z1507,Z1507⟩,Z2455,Z3508⟩,⟨⟨(R Z803 u8 8),(R (R Z4787 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,(R (R Z7183 u13 13) u77 77),Z1640,Z1640⟩,Z2800,Z3763⟩⟩,⟨⟨⟨Z35,Z4054,Z35,Z35⟩,⟨(R u82 Z1133 82),(R Z5189 u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z7440 u52 52) u116 116),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4386,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1350 82),Z6781,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2259 108),Z7774,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u108 Z611 108),Z4642,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1533,Z7015,Z1533,Z1533⟩,(R (R Z2563 u18 18) u52 52),Z3564⟩,⟨⟨(R u82 Z911 82),(R (R Z4826 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1657,Z7252,Z1657,Z1657⟩,Z2841,Z3818⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4102,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1160 21),(R Z5457 u112 112),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2011,Z7488,Z2011,Z2011⟩,Z3155⟩,⟨⟨Z478,Z4450,Z478,Z478⟩,⟨(R u27 Z1396 27),Z6846,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R Z7844 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3326⟩,⟨⟨Z724,(R Z4710 u56 56),Z724,Z724⟩,⟨Z1552,(R (R Z7059 u13 13) u77 77),Z1552,Z1552⟩,(R (R Z2642 u116 116) u123 123),Z3632⟩,⟨⟨(R u82 Z935 82),(R (R Z4854 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1761,Z7291,Z1761,Z1761⟩,Z2900,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,Z5661,Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R (R Z7682 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u27 Z522 27),Z4518,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z6909,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2389,Z3380⟩,⟨⟨(R Z776 u77 77),(R (R Z4758 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u91 Z1592 91),Z7142,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2748 u85 85),Z3691⟩,⟨⟨Z989,(R (R (R Z4899 u8 8) u56 56) u72 72),Z989,Z989⟩,⟨Z1819,(R (R Z7341 u13 13) u77 77),Z1819,Z1819⟩,(R u121 Z2942 121),(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5141 u112 112),Z1095,Z1095⟩,⟨(R u101 Z1892 101),(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z247,Z4310,Z247,Z247⟩,⟨Z1249,Z6754,Z1249,Z1249⟩,⟨(R (R Z2194 u44 44) u59 59),Z7746,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R Z3263 u123 123)⟩,⟨⟨Z593,Z4590,Z593,Z593⟩,⟨Z1513,(R (R Z6988 u52 52) u116 116),Z1513,Z1513⟩,(R Z2460 u44 44),Z3514⟩,⟨⟨(R Z824 u72 72),(R (R Z4801 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1644,(R (R Z7187 u13 13) u77 77),Z1644,Z1644⟩,Z2804,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4068,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1137,Z5317,Z1137,Z1137⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7448,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4396 u112 112),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1372 27),Z6785,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2269 108),(R (R Z7791 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3295⟩,⟨⟨Z683,(R Z4654 u112 112),Z683,Z683⟩,⟨Z1539,Z7030,Z1539,Z1539⟩,Z2584,Z3574⟩,⟨⟨(R u82 Z921 82),(R (R Z4836 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7257,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2853 u103 103),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,Z5463,Z1168,Z1168⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7644,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3180⟩,⟨⟨Z497,Z4466,Z497,Z497⟩,⟨(R u27 Z1400 27),Z6855,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2374 110),(R (R Z7851 u52 52) u116 116),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3339⟩,⟨⟨Z742,Z4726,Z742,Z742⟩,⟨(R u27 Z1559 27),(R (R Z7066 u13 13) u77 77),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 Z2703 37),Z3641⟩,⟨⟨(R u27 Z945 27),(R (R Z4858 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,(R (R Z7302 u13 13) u77 77),Z1773,Z1773⟩,(R Z2907 u116 116),Z3873⟩⟩,⟨⟨⟨Z161,(R Z4174 u56 56),Z161,Z161⟩,⟨Z1203,(R Z5737 u112 112),Z1203,Z1203⟩,⟨Z2137,Z7695,Z2137,Z2137⟩,Z3211⟩,⟨⟨(R u91 Z546 91),(R Z4528 u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1449 21),(R (R Z6922 u13 13) u77 77),(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2403,Z3386⟩,⟨⟨Z781,(R (R (R Z4764 u8 8) u56 56) u72 72),Z781,Z781⟩,⟨Z1603,Z7151,Z1603,Z1603⟩,(R (R Z2776 u38 38) u56 56),Z3713⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R (R Z4903 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u108 Z1846 108),(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2948 57),(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1103 21),(R Z5165 u112 112),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1901 101),(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4342 u112 112),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1253 u72 72),Z6763,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2203 108),Z7761,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3268⟩,⟨⟨(R u108 Z600 108),(R Z4606 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1518,(R (R Z6997 u52 52) u116 116),Z1518,Z1518⟩,(R u121 Z2516 121),Z3521⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R (R Z4806 u8 8) u72 72) u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1649,Z7200,Z1649,Z1649⟩,(R Z2827 u56 56),Z3791⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,(R Z5402 u112 112),Z1141,Z1141⟩,⟨(R u37 Z1961 37),Z7463,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),Z6819,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z7796,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3305⟩,⟨⟨(R u110 Z710 110),(R Z4662 u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1543,Z7035,Z1543,Z1543⟩,(R Z2588 u116 116),Z3602⟩,⟨⟨(R u82 Z926 82),(R (R Z4840 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1712,Z7269,Z1712,Z1712⟩,(R Z2858 u103 103),Z3839⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4126,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,(R Z5503 u56 56),Z1183,Z1183⟩,⟨(R (R Z2060 u72 72) u103 103),Z7650,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,(R Z3184 u46 46)⟩,⟨⟨Z506,Z4482,Z506,Z506⟩,⟨(R u27 Z1404 27),(R (R Z6874 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R u110 Z2379 110) u112 112),Z3353⟩,⟨⟨Z760,(R (R Z4740 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1570 27),Z7108,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2714 37),Z3651⟩,⟨⟨(R u91 Z970 91),(R (R Z4874 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1791,(R (R Z7306 u13 13) u77 77),Z1791,Z1791⟩,(R u57 Z2915 57),Z3880⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4206,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5849 u56 56) u112 112),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2147 108),(R (R Z7727 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u91 Z555 91),Z4544,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z6929 u13 13) u77 77),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,Z2427,Z3432⟩,⟨⟨Z789,(R (R Z4770 u8 8) u72 72),Z789,Z789⟩,⟨Z1622,(R (R Z7167 u52 52) u116 116),Z1622,Z1622⟩,Z2781,Z3722⟩,⟨⟨(R u82 Z1018 82),Z5072,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u108 Z1853 108),(R (R Z7354 u13 13) u77 77),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2952 57),(R (R Z3994 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24192 ok24192)
