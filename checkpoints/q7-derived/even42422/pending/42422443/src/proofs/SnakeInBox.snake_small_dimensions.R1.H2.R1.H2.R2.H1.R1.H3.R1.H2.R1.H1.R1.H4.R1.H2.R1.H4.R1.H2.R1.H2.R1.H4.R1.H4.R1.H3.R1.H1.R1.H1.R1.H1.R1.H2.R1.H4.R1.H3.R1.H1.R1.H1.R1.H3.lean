import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s31704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7674584206371291693076) (lf 57349)) (node (lf 3825541129) (lf 1035944475614822484) (lf 3825541129) (lf 3825541129)) (node (lf 13893165199) (lf 9150422822457658785832) (lf 13893165199) (lf 13893165199)) (node (lf 16040960209) (lf 1071971067906097203) (lf 16040960209) (lf 16040960209))) (node (node (lf 1188972293469052932) (lf 3506553) (lf 127553684439066) (lf 1188972293469052932)) (node (lf 134702591025317) (lf 8264898033328603856920) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 1144024268192858158) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 999873890375729160) (lf 2023639) (lf 2023639))) (node (node (lf 10671562903) (lf 136352529055772) (lf 1071971067906097220) (lf 10671562903)) (node (lf 1126003273486450842) (lf 123156845821980) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585337444088922192) (lf 9298276029010826690656) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 115457138711704186634747966) (lf 9445471633052583362572) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140077751713934) (lf 878304193596047406) (lf 127558247841886) (lf 8191210140077751713934)) (node (lf 1597507) (lf 6862945487022662680606) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 135799618699284) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277077) (lf 90169483493412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3473751) (lf 8560181044298291658772) (lf 1204359)) (node (lf 7181131823) (lf 1135030264486920288) (lf 7181131823) (lf 7181131823)) (node (lf 5839167571) (lf 9150593959243499175976) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 7674476113383164837896) (lf 1007699) (lf 1007699))) (node (node (lf 13758734477) (lf 3539327) (lf 990882084149559332) (lf 13758734477)) (node (lf 1564857) (lf 8264979098121896673304) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 8265096207105371308084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833435) (lf 8707800026287440527368) (lf 8523833435) (lf 8523833435))) (node (node (lf 10268876937) (lf 1026907585788018718) (lf 8117504250012521594950) (lf 10268876937)) (node (lf 11658900736126696718364) (lf 1008905279020367900) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 55531981545509) (lf 936847137911209992) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023841345) (lf 108861046964236) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 1008905281906409524) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093634) (lf 9297969747952281223198) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016041) (lf 891811143516471332) (lf 16712016041) (lf 16712016041)) (node (lf 3195173) (lf 114358739402820) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 8560289130689348747284) (lf 2483134469)) (node (lf 385063) (lf 1135043458626453624) (lf 385063) (lf 385063)) (node (lf 120960574963860) (lf 109964049088576) (lf 120960574963860) (lf 120960574963860)) (node (lf 1859763) (lf 1062927586512699400) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1008889888743620632) (lf 8191345250811324891172) (lf 10134659219)) (node (lf 3825639465) (lf 9298194924635115274264) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 9298167921729048674362) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 738668413609869324) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 981871590588432522) (lf 954870334661230632) (lf 9445723866517553774662) (lf 981871590588432522)) (node (lf 1135012671898681516) (lf 1008911876090232860) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 130307497681061) (lf 1112497969007476748) (lf 130307497681061) (lf 130307497681061)) (node (lf 17249067233) (lf 127552744914956) (lf 17249067233) (lf 17249067233))) (node (node (lf 125905692598437) (lf 1135014320964337722) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486246157188972610) (lf 9150593953745941037086) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846282987) (lf 2023492) (lf 16846282987) (lf 16846282987)) (node (lf 3375413) (lf 13959807056) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3211631) (lf 1044919782925172762) (lf 9597689991)) (node (lf 1466419) (lf 1026904284635299864) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1135030262943416416) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 8191047997842755108872) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980840616371454885892) (lf 107214463729692) (lf 130854501072956) (lf 83418980840616371454885892)) (node (lf 12416524441) (lf 810740295393411100) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 1117015866312949856) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653533) (lf 81373255860236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020038557708) (lf 107214867365946) (lf 8560280156475442823248) (lf 10478164998020038557708)) (node (lf 12819325087) (lf 1035945568885194780) (lf 12819325087) (lf 12819325087)) (node (lf 108203214755541699262988326) (lf 108863664799814) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260675) (lf 9933275156) (lf 3260675) (lf 3260675))) (node (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 14832771277) (lf 6862972514117985091624) (lf 14832771277) (lf 14832771277)) (node (lf 1957999) (lf 1112510067527876678) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 1062971567380463710) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 7305757411287486660628) (lf 155655)) (node (lf 128104447402149) (lf 1144030866671910996) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 8265006128515753967656) (lf 1712209) (lf 1712209)) (node (lf 17248919785) (lf 15570108467) (lf 17248919785) (lf 17248919785))) (node (node (lf 13490135177) (lf 3375485) (lf 8191345245313766752282) (lf 13490135177)) (node (lf 134702322458773) (lf 9297942723055982067736) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846119067) (lf 9298194936729743179822) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710259515448) (lf 7674737322161552801800) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671546503) (lf 139651063988252) (lf 15570108484) (lf 10671546503)) (node (lf 35738222026781) (lf 837765192095219740) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321425) (lf 9298276031209849946212) (lf 15101321425) (lf 15101321425)) (node (lf 141304358887647) (lf 8117414146134136815628) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1581215) (lf 1008913530592428078) (lf 129757942218856) (lf 1581215)) (node (lf 1728707) (lf 9150341752166807830558) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311464) (lf 990873289868673044) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3490073) (lf 990882087505199140) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3277149) (lf 8191291198819703324692) (lf 1335435)) (node (lf 163834346553378) (lf 1035953271707844708) (lf 163834346553378) (lf 163834346553378)) (node (lf 14430134419) (lf 9298185926231953539112) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8707493781512778776584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9597722761) (lf 83572212072472) (lf 8191246171619522560036) (lf 9597722761)) (node (lf 1564851) (lf 9297996766251510611992) (lf 1564851) (lf 1564851)) (node (lf 139103322218715) (lf 9298167918430513791028) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 122054918258696) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673631771) (lf 1134993976845107230) (lf 8781587036667273412678) (lf 32437673631771)) (node (lf 103916399665325) (lf 1135006070465789980) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 1044933528968298504) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889590881) (lf 8707754992490189996044) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528088969221) (lf 1116999922052169780) (lf 55528088969221) (lf 55528088969221)) (node (lf 8486466157489704943750) (lf 8486340030305348829214) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 999897534573559844) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 127552879132740) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3424615) (lf 7305649328194964455450) (lf 4630814725)) (node (lf 131404458745999) (lf 1144052856904466556) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283796) (lf 1144019870012129344) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389599349) (lf 666607516205088776) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 1134990678310223896) (lf 1044938474622844988) (lf 14161207443)) (node (lf 4362543129) (lf 810734797835190300) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 9150620990736868098106) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 936826797214531596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 1026927928699289640) (lf 9445732873716808532038) (lf 15944730714125)) (node (lf 8523358271) (lf 1144019866924613660) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 9396215820) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751809) (lf 8191345237617185357836) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229502117) (lf 954870336271843392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925325) (lf 9150620975343705309214) (lf 1925325) (lf 1925325)) (node (lf 200119438647396) (lf 122053777408068) (lf 200119438647396) (lf 200119438647396)) (node (lf 3506485) (lf 14765113436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 8117459189826991996954) (lf 10134610055)) (node (lf 417811) (lf 6198817661073102192664) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 1144052855360962684) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 7305649318299359805448) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 13422911516) (lf 13288128580) (lf 810731505810817156)) (node (lf 1531963) (lf 954855485616750620) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 1117018065336205412) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527037) (lf 9445399575458545303564) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551960982613777399830) (lf 13423370412) (lf 8560289163674697580624) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 1117015860944044060) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 1466510) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 1062930885450235924) (lf 3383707) (lf 3383707))) (node (node (lf 11342766215) (lf 125357748936804) (lf 11342766215) (lf 11342766215)) (node (lf 1062970472298815628) (lf 9297942731852075089960) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13503584176538449985582) (lf 1153057307581481030) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375425) (lf 1153051256509431916) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 9932668948) (lf 548899)) (node (lf 128104447385737) (lf 1135024766928781398) (lf 128104447385737) (lf 128104447385737)) (node (lf 184724396580942) (lf 1026930677478359080) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753462198504) (lf 1044957171353976926) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1171595) (lf 3473789) (lf 8560289133987883630618) (lf 1171595)) (node (lf 9002839869819446395028) (lf 8264952076524132401176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555816989) (lf 8412553066105004310580) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 8560181037701221892104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 878300893987373086) (lf 1044956066809086020) (lf 31337759285257)) (node (lf 68723570860061) (lf 1008901980485435420) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 98415821258760) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140203773386943) (lf 9395798028) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15101075609) (lf 1116999921649516590) (lf 140753327095916) (lf 15101075609)) (node (lf 1459221259480481796) (lf 1144008873956327454) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257865) (lf 846761400327438362) (lf 15638257865) (lf 15638257865)) (node (lf 3277083) (lf 1071946880798015524) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3318163) (lf 120956211920916) (lf 1597603)) (node (lf 130303739076749) (lf 1135032463510175844) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995625029) (lf 9372080988917983051816) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 738668413341433864) (lf 2007251) (lf 2007251))) (node (node (lf 1712271) (lf 878288798956634136) (lf 8117504231320823922724) (lf 1712271)) (node (lf 1564823) (lf 8412724187497681911832) (lf 1564823) (lf 1564823)) (node (lf 1008927827197329612) (lf 1117002671233892410) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114816699) (lf 8191345235418162102280) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404368998033204142098) (lf 107213927809064) (lf 127556637229126) (lf 10404368998033204142098)) (node (lf 139101174472885) (lf 1008908577555300380) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328208785445) (lf 98415821291532) (lf 64328208785445) (lf 64328208785445)) (node (lf 14167680482238421467200) (lf 8117504218126684389388) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 10773348927598900822020) (lf 109964250529850) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249747592) (lf 1135017067864358942) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893035) (lf 990895284127760444) (lf 893035) (lf 893035)) (node (lf 3309867) (lf 936857583674327110) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 7305757414586021543962) (lf 11074117765)) (node (lf 130854635823246) (lf 783709901133414424) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232641372183) (lf 136352865026168) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 8117233999950018412552) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944596496389) (lf 86865915133980) (lf 8117459208518689669180) (lf 15944596496389)) (node (lf 8120639513) (lf 963857187447488540) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424395685918) (lf 1117002671636545600) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768237) (lf 1044913188271620108) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129237069837) (lf 1134999473396146216) (lf 9445795924111591833670) (lf 51129237069837)) (node (lf 4228243487) (lf 125357748158492) (lf 4228243487) (lf 4228243487)) (node (lf 1099005867797004452) (lf 1112511163147206668) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 17249018049) (lf 9445732841830971326476) (lf 17249018049) (lf 17249018049))) (node (node (lf 8412526040113757855906) (lf 1026926277485690944) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 810742502201393192) (lf 1925327) (lf 1925327)) (node (lf 15906676909) (lf 130853897093188) (lf 15906676909) (lf 15906676909)) (node (lf 3424567) (lf 15973073006) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3473779) (lf 114359544709146) (lf 13356032135)) (node (lf 1466515) (lf 900806797093486616) (lf 1466515) (lf 1466515)) (node (lf 8255168603) (lf 8486313017503677579310) (lf 8255168603) (lf 8255168603)) (node (lf 9298276040562678857908) (lf 9445471630853560107016) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087049461892) (lf 117660831105052) (lf 1062958370958917700) (lf 954862087049461892)) (node (lf 8254873627) (lf 1116985074618007580) (lf 8254873627) (lf 8254873627)) (node (lf 9371950412022486253726) (lf 1144050658216755320) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131196) (lf 84671790792716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12819095707) (lf 125355869429860) (lf 8707908152260916215888) (lf 12819095707)) (node (lf 8657575999) (lf 1117018059967332380) (lf 8657575999) (lf 8657575999)) (node (lf 131407143297191) (lf 129754385727596) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326217) (lf 84671925354522) (lf 3326217) (lf 3326217))) (node (node (lf 15503515783) (lf 136352865214584) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 8486313014205142695976) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 16577593424) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 84672327663636) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1071938082557165588) (lf 1204357)) (node (lf 1044928033423917192) (lf 1035951072684589152) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206729) (lf 1144024267790204968) (lf 15101206729) (lf 15101206729)) (node (lf 140753327947984) (lf 5682227753418909384712) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 17985282052) (lf 3408255) (lf 8117414159328276348964) (lf 17985282052)) (node (lf 516119) (lf 9297969744653746339864) (lf 516119) (lf 516119)) (node (lf 53332555767837) (lf 7822284277342989189172) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 114358336749576) (lf 2056315) (lf 2056315))) (node (node (lf 1261038683667218440) (lf 954870333990141982) (lf 1044957166320730180) (lf 1261038683667218440)) (node (lf 68723570810909) (lf 864790088797028380) (lf 68723570810909) (lf 68723570810909)) (node (lf 8634112179769926238370) (lf 98415418048520) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9408965512754617893054) (lf 1062926485121695756) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 878304193998700596) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 8264952079822667284510) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241481) (lf 1112492473059868708) (lf 15638241481) (lf 15638241481)) (node (lf 3490077) (lf 12617629756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8560280123490093989908) (lf 1409359877)) (node (lf 129753983254668) (lf 1135033559263707238) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308438262509879316) (lf 1008905284121002036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056419) (lf 9530572808) (lf 2056419) (lf 2056419))) (node (node (lf 114358739894408) (lf 878304192119652376) (lf 120957285662756) (lf 114358739894408)) (node (lf 2023575) (lf 8486529178191163850776) (lf 2023575) (lf 2023575)) (node (lf 1135030266232471756) (lf 8486457139288823463994) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70926889607277) (lf 9445732839631948070920) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 120407194820755) (lf 864783491928686632) (lf 8191345269503022563398) (lf 120407194820755)) (node (lf 9298023808194401697964) (lf 1135009369000722460) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678058756990325784612) (lf 846775145632071692) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304359002337) (lf 8781587004781436207116) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413499043) (lf 1008913531397734458) (lf 99517413499043) (lf 99517413499043)) (node (lf 647235) (lf 9150548917749667250206) (lf 647235) (lf 647235)) (node (lf 16040960235) (lf 135802974158916) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 1044943974731415622) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3260781) (lf 8781496940485470027802) (lf 1543577607)) (node (lf 167130062766120) (lf 109961363554328) (lf 167130062766120) (lf 167130062766120)) (node (lf 122609976631447) (lf 1144031964640034902) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 693629113969360904) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 13087637532) (lf 120958896275516) (lf 46732801155093)) (node (lf 16711622837) (lf 1116979577059786780) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 9371954901322555981888) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180221) (lf 5682263784414951669772) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569877) (lf 107214062059566) (lf 129756331606096) (lf 51131384569877)) (node (lf 12953575599) (lf 139651399532572) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 98417297702948) (lf 61029942616135) (lf 61029942616135)) (node (lf 3187075) (lf 738671712278970388) (lf 3187075) (lf 3187075))) (node (node (lf 8412526040113757855876) (lf 1116999922857476160) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925339) (lf 1008900885806055464) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 936857582130823238) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359035) (lf 1062970467868835932) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061028098481635332) (lf 3408249) (lf 8781587012478017601562) (lf 9740061028098481635332)) (node (lf 93091568007182266614972436) (lf 9150296712871999160344) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967087323) (lf 8486340039101441851438) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 891787497708224520) (lf 974935) (lf 974935))) (node (node (lf 1677910023) (lf 125357412614172) (lf 990906273405468740) (lf 1677910023)) (node (lf 138001394393243) (lf 102266124582940) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 9150621006130030886998) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872510601273245884) (lf 8707556834106585333772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12819095695) (lf 138550008963196) (lf 127558113624156) (lf 12819095695)) (node (lf 12953575613) (lf 1135043453861691420) (lf 12953575613) (lf 12953575613)) (node (lf 9076870068535266164902) (lf 693635714461679636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 990876589947060250) (lf 3260685) (lf 3260685))) (node (node (lf 3825541157) (lf 139651400097918) (lf 3825541157) (lf 3825541157)) (node (lf 14027448519) (lf 900822191330246696) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 1044949474772582480) (lf 140203773452463) (lf 140203773452463)) (node (lf 3260741) (lf 9445426601454356086804) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 90169885884436) (lf 155653)) (node (lf 7046766601) (lf 1117009268907638868) (lf 7046766601) (lf 7046766601)) (node (lf 16040845519) (lf 9297996775047603634216) (lf 16040845519) (lf 16040845519)) (node (lf 17248936169) (lf 1071971072536854608) (lf 17248936169) (lf 17248936169))) (node (node (lf 11342520455) (lf 3539321) (lf 129752707727386) (lf 11342520455)) (node (lf 103915996881045) (lf 8486258962213521129496) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 8486511175887282241582) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 1044909887320522760) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 138547794247708) (lf 1153035862406725700) (lf 14429659287)) (node (lf 1126004372998078618) (lf 136350985551900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212113) (lf 9372063005305799114848) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634616894) (lf 846753700323491852) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302681) (lf 878307492130979886) (lf 129757271130206) (lf 1302681)) (node (lf 565315) (lf 8264898036627138740254) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 1112497969544347668) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375385) (lf 891802895702868004) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335431) (lf 3490135) (lf 9445624759837960749076) (lf 1335431)) (node (lf 163831125229602) (lf 1144037459983581280) (lf 163831125229602) (lf 163831125229602)) (node (lf 6107603027) (lf 9298167911833444024360) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 76974940848136) (lf 1007667) (lf 1007667))) (node (node (lf 918828891447050372) (lf 3277185) (lf 1071946878650187812) (lf 918828891447050372)) (node (lf 1515687) (lf 8412553050711841521688) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 9298122882434240004148) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 8781587002582412951560) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416393365) (lf 1035935127282958366) (lf 8191291226307494019142) (lf 12416393365)) (node (lf 106115557187765) (lf 1026919677798285340) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745951333) (lf 12013600776) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023808609) (lf 8117459182130410602508) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351717) (lf 1008913530995081268) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 900822190659158046) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638012073) (lf 936847139790258212) (lf 15638012073) (lf 15638012073)) (node (lf 3227941) (lf 1163332) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 9445732846229017837588) (lf 4630618117)) (node (lf 516143) (lf 1144050654123114616) (lf 516143) (lf 516143)) (node (lf 1098999269653364884) (lf 1008911881190768704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 1071934785767456776) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 891816085010546748) (lf 10403094675)) (node (lf 3825639449) (lf 756691601501437980) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 9371954898024021098554) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 846754804666957836) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 981886983952621706) (lf 963877533915988008) (lf 8560289158177139441734) (lf 981886983952621706)) (node (lf 4362592315) (lf 1026926274868150300) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 936847138179645452) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249067201) (lf 129751768203276) (lf 17249067201) (lf 17249067201))) (node (node (lf 99517145063557) (lf 1144021520219095098) (lf 99517145063557) (lf 99517145063557)) (node (lf 1695949) (lf 9298167906335885885470) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 135804450734148) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 990906276761010256) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 1071941381092048922) (lf 10134560903)) (node (lf 434227) (lf 1035911484024258584) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 1144037462198173792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 8559982879317617229832) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136283283) (lf 107214866432028) (lf 140750105870396) (lf 117110136283283)) (node (lf 16711622825) (lf 837761893560287260) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579599) (lf 1135030264822464608) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224653501) (lf 8117234002149041668108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302559) (lf 105564660129856) (lf 8707854109065387671632) (lf 1302559)) (node (lf 17114325179) (lf 1135024762163740700) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118569510) (lf 135802974748742) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3318163) (lf 990873291412176916) (lf 3318163) (lf 3318163))) (node (node (lf 6912598055) (lf 116561655914580) (lf 6912598055) (lf 6912598055)) (node (lf 15906611405) (lf 7084333443002902364200) (lf 15906611405) (lf 15906611405)) (node (lf 69826438291503) (lf 999907980940656710) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277117) (lf 1153043559928037470) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286727) (lf 3342667) (lf 103364025614356) (lf 286727)) (node (lf 128104447402121) (lf 1008923977362178134) (lf 128104447402121) (lf 128104447402121)) (node (lf 184724396580942) (lf 9150449844055423057960) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906709713) (lf 15570722920) (lf 15906709713) (lf 15906709713))) (node (node (lf 13490266249) (lf 3391869) (lf 8560280126788628873242) (lf 13490266249)) (node (lf 6936804533563976614036) (lf 6862999526919656341528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675162) (lf 900822192135553076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 108860778528776) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429708439) (lf 878294296917508126) (lf 15838576708) (lf 14429708439)) (node (lf 68723839311931) (lf 109962840096796) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 9298276032309361573990) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 8560136003903971360780) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1843359) (lf 1026916381881040942) (lf 130857453863016) (lf 1843359)) (node (lf 1859779) (lf 9297915704756752678942) (lf 1859779) (lf 1859779)) (node (lf 15638257893) (lf 999897533499818004) (lf 15638257893) (lf 15638257893)) (node (lf 3522841) (lf 999889286759956516) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3293533) (lf 8707800032884510294036) (lf 1597579)) (node (lf 1342130966965370914) (lf 1117018061242564708) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698569875) (lf 9150620980841263448104) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 9445363544462503018504) (lf 2023669) (lf 2023669))) (node (node (lf 1171597) (lf 107212584484888) (lf 8707755005684329529380) (lf 1171597)) (node (lf 1466535) (lf 7822284261949826400280) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 9150620987438333214772) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 129751499767816) (lf 16980598971) (lf 16980598971))) (node (node (lf 32437539397651) (lf 1135014319085289502) (lf 9445669823322025230406) (lf 32437539397651)) (node (lf 139100906021045) (lf 864793387331960860) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745918533) (lf 1112516660436992008) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590849) (lf 8781541968785162420236) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10773132748219717271556) (lf 1135014320561684532) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147913) (lf 9150422816960100646942) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1044933530847346724) (lf 7449976939) (lf 7449976939)) (node (lf 3522857) (lf 129751902421060) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 90170288537626) (lf 10000343173)) (node (lf 104465350049934) (lf 711652306021744664) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 123158725492832) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 7305577260705321746440) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 1071960072789721148) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 837756396002066460) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 9298194943326812946490) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 9530605580) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537051025429) (lf 1035935127954047016) (lf 8707908146763358076998) (lf 33537051025429)) (node (lf 4228341807) (lf 116561655005212) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611234) (lf 990890333708189708) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17249050849) (lf 8560280119092047478796) (lf 17249050849) (lf 17249050849))) (node (node (lf 125905692565637) (lf 963877535526600768) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679499) (lf 9298194927933650157598) (lf 1679499) (lf 1679499)) (node (lf 16980484331) (lf 135804584968260) (lf 16980484331) (lf 16980484331)) (node (lf 3522869) (lf 14899331166) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3359091) (lf 8191246166121964421146) (lf 11208351879)) (node (lf 1482931) (lf 6420178589958019465240) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 6862999539014284247086) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 7674584199774221926408) (lf 16443547861) (lf 16443547861))) (node (node (lf 954846693886673028) (lf 13423370268) (lf 990900775847247940) (lf 954846693886673028)) (node (lf 67624193466427) (lf 1008898681950502940) (lf 67624193466427) (lf 67624193466427)) (node (lf 9371954918371161194654) (lf 1144039663100477540) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664395965) (lf 6936669403027247153164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1288081174635470870) (lf 116561320181844) (lf 8707863116264642429008) (lf 1288081174635470870)) (node (lf 9371810785588751483038) (lf 1135030259721961500) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608413863) (lf 1163383) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178761) (lf 1071938084704993300) (lf 3178761) (lf 3178761))) (node (node (lf 15503532199) (lf 126457260105830) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 9371729708147047514152) (lf 1695823) (lf 1695823)) (node (lf 13503584176538181550126) (lf 13959299123) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408193) (lf 6936669407425293664276) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293521) (lf 990873288056537108) (lf 9518817198302440767492)) (node (lf 128105521160329) (lf 1144031966183538774) (lf 128105521160329) (lf 128105521160329)) (node (lf 22549364817) (lf 1035937876733116456) (lf 22549364817) (lf 22549364817)) (node (lf 130857723298000) (lf 1071978769118249054) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1269899) (lf 3539325) (lf 9445732849527552720922) (lf 1269899)) (node (lf 9002857884217955877012) (lf 8412526029114077249560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605909) (lf 8486340042399976734772) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284664) (lf 8707754990291166740488) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428896601853558792) (lf 864777999202385950) (lf 1062970465587003460) (lf 10330428896601853558792)) (node (lf 35738221977629) (lf 1035923578652311580) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 806225706286743560) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 990868890010025996) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843393) (lf 1135002772938129454) (lf 9445732885811436437596) (lf 1843393)) (node (lf 11953940565910645915652) (lf 7895990176750040891422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257833) (lf 98416626008090) (lf 15638257833) (lf 15638257833)) (node (lf 3326235) (lf 1153011674090831908) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 130851816718356) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 1144039659006836836) (lf 130304812884109) (lf 130304812884109)) (node (lf 46734814781461) (lf 109962841129006) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 846754804398522376) (lf 2007219) (lf 2007219))) (node (node (lf 1155209) (lf 878294296514854936) (lf 8707800041680603316260) (lf 1155209)) (node (lf 2023615) (lf 8486511163792654336024) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520916) (lf 1135017069743407162) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 8560280116893024223240) (lf 16846119099) (lf 16846119099))) (node (node (lf 10404369013426501156891) (lf 878297596123529256) (lf 129755660517446) (lf 10404369013426501156891)) (node (lf 139101174472877) (lf 1026922976333217820) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280644) (lf 806225706555179020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14167680482238421270592) (lf 8191291194421656813580) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 95119098552483) (lf 954870335869190202) (lf 95119098552483) (lf 95119098552483)) (node (lf 127556839325832) (lf 1144024267119116318) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960547) (lf 1112510066856788028) (lf 7449960547) (lf 7449960547)) (node (lf 3326251) (lf 13288718406) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 103364428267546) (lf 11074183301)) (node (lf 1071961176664227982) (lf 810731499300290584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 138551888281724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 8559955857719852957704) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004497941) (lf 107212987154460) (lf 8191246184813662093372) (lf 29139004497941)) (node (lf 12953526453) (lf 1008893184392282140) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195735) (lf 1144024269400817728) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768221) (lf 1062927586781134860) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51131384569883) (lf 1135014319756378152) (lf 120960238452816) (lf 51131384569883)) (node (lf 8523341871) (lf 126457259802652) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 1044933529236733964) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 17248821441) (lf 9445777877827245113356) (lf 17248821441) (lf 17248821441))) (node (node (lf 8412490009117514285188) (lf 1026927930309902400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695883) (lf 837764099965665320) (lf 1695883) (lf 1695883)) (node (lf 16980484301) (lf 135805658841156) (lf 16980484301) (lf 16980484301)) (node (lf 3473719) (lf 17181032576) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 8117504225823265783834) (lf 7305658333200028598407)) (node (lf 1482805) (lf 8264852997332330070040) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 900822191732899886) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 846751501300236296) (lf 991351) (lf 991351))) (node (node (lf 954862087250813060) (lf 123154631229468) (lf 1071965570347876420) (lf 954862087250813060)) (node (lf 94905178124558541550665754) (lf 1134999473395925020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 1144052857240010876) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 8117261023746805940236) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14966579355) (lf 125357413204068) (lf 8781713142954398154832) (lf 14966579355)) (node (lf 4362575929) (lf 1135032458745249820) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266394310) (lf 130853897355374) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 891797398144729114) (lf 3178765) (lf 3178765))) (node (node (lf 8486285992611741450374) (lf 138551888011388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 9150395800859894513704) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 990906279244038224) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 8117261028144852451348) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1153002877057794068) (lf 1335429)) (node (lf 1044936279962468488) (lf 1117015862219309152) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101206729) (lf 8265096200508301541416) (lf 15101206729) (lf 15101206729)) (node (lf 958563) (lf 6051162634893771505672) (lf 958563) (lf 958563))) (node (node (lf 17985404941) (lf 3441023) (lf 891802890871013412) (lf 17985404941)) (node (lf 319511) (lf 900822190256504856) (lf 319511) (lf 319511)) (node (lf 68725987057693) (lf 8265006135112823734324) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 8117504215927661133832) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893333) (lf 963877533244899358) (lf 1153043558988234820) (lf 10268893333)) (node (lf 11658630518499585720348) (lf 109963242799132) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876069) (lf 135798813392904) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 1071933684510654476) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 878307492533633076) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 8412526032412612132894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241449) (lf 90164517298212) (lf 15638241449) (lf 15638241449)) (node (lf 3359007) (lf 990895281644732476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 8707854076080038838292) (lf 2483101701)) (node (lf 129754989961356) (lf 1135033563021803622) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510330785941) (lf 1135006073687605300) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 990869992474640392) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 878307490654584856) (lf 122056797306916) (lf 1204243)) (node (lf 9076653869361316282518) (lf 9150611964845915668504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 8265105217603160948794) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 9445777875628221857800) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120409073901723) (lf 878307491728326696) (lf 8560280150977884684358) (lf 120409073901723)) (node (lf 1135012671898730676) (lf 1144016568389681180) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 107598678076773038304034852) (lf 98415686483980) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304359002305) (lf 9445669791436188024844) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229436579) (lf 1026922978950807610) (lf 125906229436579) (lf 125906229436579)) (node (lf 745551) (lf 9298122870339612098590) (lf 745551) (lf 745551)) (node (lf 15906726115) (lf 114361222430788) (lf 15906726115) (lf 15906726115)) (node (lf 3260721) (lf 1062958373240930374) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 936833390257668122) (lf 2617319431)) (node (lf 20401471528) (lf 954846689523630104) (lf 20401471528) (lf 20401471528)) (node (lf 118211661586583) (lf 1026943871886327904) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 7305604282303086018568) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801187861) (lf 95666840125468) (lf 122058407919676) (lf 46732801187861)) (node (lf 12953526441) (lf 1134993975837704220) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 1008922878186094676) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067049149) (lf 6936642381429482881036) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 98967590363188) (lf 130855843250256) (lf 51131384569869)) (node (lf 12953575583) (lf 1008922871206674460) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 9530015795) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195139) (lf 81373390471188) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 1135012668542779456) (lf 1368103) (lf 1368103)) (node (lf 1794187) (lf 1026915284315570216) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 1112503470458011718) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391803) (lf 1071977667123593308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496369373188) (lf 3424633) (lf 9445669799132769419290) (lf 1188963496369373188)) (node (lf 93091568025196665124454420) (lf 9297870665461944008728) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832853203) (lf 9150422825756193669166) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 936823494653018120) (lf 2040055) (lf 2040055))) (node (node (lf 5838675991) (lf 126453166161948) (lf 999913472794427460) (lf 5838675991)) (node (lf 855787295844221082) (lf 105564659515420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313297) (lf 9150612004428334268512) (lf 70925010313297) (lf 70925010313297)) (node (lf 2089087) (lf 9445426597056309575692) (lf 2089087) (lf 2089087))) (node (node (lf 14966579343) (lf 138551552737404) (lf 129757136912476) (lf 14966579343)) (node (lf 12953559225) (lf 1144050653250650140) (lf 12953559225) (lf 12953559225)) (node (lf 9076870067985174806694) (lf 806234503185203220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293453) (lf 1062934183985119258) (lf 3293453) (lf 3293453))) (node (node (lf 2751766537) (lf 1008922877850550356) (lf 2751766537) (lf 2751766537)) (node (lf 14966989007) (lf 8264979106917989695528) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 1062963868517138483) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3293509) (lf 6936714443421567451156) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 8117306064141126238228) (lf 286725)) (node (lf 89464347826474012186542088) (lf 1135023663659057236) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14966972559) (lf 9371783751342576058408) (lf 14966972559) (lf 14966972559)) (node (lf 16040927441) (lf 1071971068510322768) (lf 16040927441) (lf 16040927441))) (node (node (lf 13490004101) (lf 3187075) (lf 130852219371546) (lf 13490004101)) (node (lf 134702859460773) (lf 9150341748868272947224) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 8486529190285791756334) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259515496) (lf 1071931485487398920) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10671546515) (lf 138551552344092) (lf 14764703812) (lf 10671546515)) (node (lf 1548349) (lf 138550008840220) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 9372081019704308629600) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985967) (lf 7305757406889440149516) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12953313433) (lf 109964250431534) (lf 130856782774366) (lf 12953313433)) (node (lf 581699) (lf 8412471989217083588638) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 936847138716516372) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408153) (lf 936838891976654884) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3539287) (lf 114359142055956) (lf 1597575)) (node (lf 163834346455074) (lf 1144037463741677664) (lf 163834346455074) (lf 163834346455074)) (node (lf 14430150867) (lf 9371954888128416448552) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 8117197971152999383048) (lf 811091) (lf 811091))) (node (node (lf 11745353871) (lf 3309953) (lf 108862657576996) (lf 11745353871)) (node (lf 1515671) (lf 8486340027006813945880) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 8486511179185817124916) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114833147) (lf 9445669789237164769288) (lf 17114833147) (lf 17114833147))) (node (node (lf 101715094446217) (lf 1116979578335592478) (lf 8560226107782356140102) (lf 101715094446217)) (node (lf 106115557187757) (lf 1035926877187244060) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430971973) (lf 990890333439754248) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808577) (lf 8191246158425383026700) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528088969251) (lf 1026919680415924276) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486430125394151096454) (lf 8264979101420431556638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 12013830180) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309861) (lf 120955809267780) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 9445777882225291624468) (lf 2483200005)) (node (lf 909359) (lf 1144050657881211000) (lf 909359) (lf 909359)) (node (lf 134154714497172) (lf 1116998272247857216) (lf 134154714497172) (lf 134154714497172)) (node (lf 9224480056518695862450) (lf 1152999579060273160) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 1035935126880305176) (lf 12617023548) (lf 14161191059)) (node (lf 8120639541) (lf 94568603435036) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 8486529196882861523002) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727329366109) (lf 78074721370124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 981886983751221386) (lf 1008913530189774888) (lf 8707863110767084290118) (lf 981886983751221386)) (node (lf 4362592303) (lf 1116998268757737500) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132901) (lf 9395658764) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249050873) (lf 130851279847436) (lf 17249050873) (lf 17249050873))) (node (node (lf 125906229469349) (lf 109964048818240) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 8486529181489698734110) (lf 1679555) (lf 1679555)) (node (lf 200118431989860) (lf 122052099473459) (lf 200118431989860) (lf 200118431989860)) (node (lf 3424565) (lf 1044949472289554512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 1153006175592677402) (lf 11208302727)) (node (lf 483379) (lf 1116976278524887064) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 1135043457082949752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 8781343808202534502408) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136316053) (lf 105562444922908) (lf 8781641074365243818044) (lf 117110136316053)) (node (lf 16711622809) (lf 864783491727163420) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 1144037464077221984) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224522429) (lf 8559955859918876213260) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52228882915351) (lf 107215270019136) (lf 8781641085360360095824) (lf 52228882915351)) (node (lf 12819226783) (lf 1026943867054456860) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777123) (lf 114361222938704) (lf 131407277777123) (lf 131407277777123)) (node (lf 3514795) (lf 999880490666934292) (lf 3514795) (lf 3514795))) (node (node (lf 11342766243) (lf 117661167542358) (lf 11342766243) (lf 11342766243)) (node (lf 14832738445) (lf 8264925063722461151272) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538450182222) (lf 1044943977214443590) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3309885) (lf 1062977064938602600) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548871) (lf 3178833) (lf 8117414150532183326740) (lf 548871)) (node (lf 101716168319113) (lf 1035945575126450262) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580942) (lf 9298023796645367906344) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248919761) (lf 15839158380) (lf 17248919761) (lf 17248919761))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 8781641055673546145818) (lf 7379454317793297612932)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 7822257255745224917044) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259417144) (lf 8117459179931387346952) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7895918115861830975622) (lf 107213927727134) (lf 15972810820) (lf 7895918115861830975622)) (node (lf 33539064504349) (lf 954858784151683100) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305041) (lf 98417297514532) (lf 15101305041) (lf 15101305041)) (node (lf 140204578824415) (lf 891789696731480076) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1581209) (lf 1026927929101942830) (lf 140753058660456) (lf 1581209)) (node (lf 1459221260487139394) (lf 963864888861179934) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608659625) (lf 1071955127537877012) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162395) (lf 1044925283033743396) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3342685) (lf 8781587009179482718228) (lf 1335443)) (node (lf 103915460010125) (lf 1117018065000661092) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 9298275998224501112872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 666610819303374856) (lf 2056437) (lf 2056437))) (node (node (lf 14026924173) (lf 711652313336627224) (lf 9445624768634053771300) (lf 14026924173)) (node (lf 1466519) (lf 1144024266716463128) (lf 1466519) (lf 1466519)) (node (lf 139103322218701) (lf 9298276004821570879540) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816747) (lf 130851011411976) (lf 17114816747) (lf 17114816747))) (node (node (lf 50031738724379) (lf 1144021518340046878) (lf 120959567364166) (lf 50031738724379)) (node (lf 139100906021037) (lf 109963645501468) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918501) (lf 1062947927477813256) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889394241) (lf 9445624755439914237964) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10773348921001831055364) (lf 1144021519816441908) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127557309112518) (lf 9297996769550045495326) (lf 127557309112518) (lf 127557309112518)) (node (lf 7315742819) (lf 1071955128611618852) (lf 7315742819) (lf 7315742819)) (node (lf 3162411) (lf 130851414065220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3506535) (lf 8191093043734633545754) (lf 11074084997)) (node (lf 130854635823270) (lf 756688302966538264) (lf 130854635823270) (lf 130854635823270)) (node (lf 52232641470535) (lf 125357748748388) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131093) (lf 7674512142180183867400) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 1144021517937393688) (lf 1153024867290349628) (lf 1220629)) (node (lf 3825541145) (lf 109961766223900) (lf 3825541145) (lf 3825541145)) (node (lf 105784551419033653416149022) (lf 9298276008120105762874) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 990869992743075852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 1116985074618228776) (lf 9445777909713082318918) (lf 51129237069845)) (node (lf 4228341791) (lf 117661166649372) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229092) (lf 999897532962947084) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249050817) (lf 9445723834631716569100) (lf 17249050817) (lf 17249050817))) (node (node (lf 125906229436549) (lf 1008911878976176192) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695939) (lf 9298275992726942973982) (lf 1695939) (lf 1695939)) (node (lf 16980484325) (lf 127555362160708) (lf 16980484325) (lf 16980484325)) (node (lf 3359031) (lf 15570419816) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3391859) (lf 8560181047596826542106) (lf 13355835527)) (node (lf 1532083) (lf 6641539518842936737816) (lf 1532083) (lf 1532083)) (node (lf 6241869907) (lf 900818893197967406) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 90169080578056) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087250813074) (lf 116557561364508) (lf 999907975236206660) (lf 954862087250813074)) (node (lf 4094124059) (lf 1026913080728420380) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161129118) (lf 1117019164847833190) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104127525053) (lf 693631312992616460) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10671579287) (lf 123156846174304) (lf 8781650092559614853200) (lf 10671579287)) (node (lf 1581121) (lf 1144037459110920220) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 2023566) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211529) (lf 738675010813853722) (lf 3211529) (lf 3211529))) (node (node (lf 15503515811) (lf 126457260564582) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 6862999535715749363752) (lf 5436465223) (lf 5436465223)) (node (lf 17114718443) (lf 13960110160) (lf 17114718443) (lf 17114718443)) (node (lf 3440961) (lf 693635711039127572) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1044916484390289428) (lf 1106053)) (node (lf 828755251310133384) (lf 1026943869671735392) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712335) (lf 1117002670025932840) (lf 1712335) (lf 1712335)) (node (lf 140753462198480) (lf 639588122027458568) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1155085) (lf 3359103) (lf 846766894463025188) (lf 1155085)) (node (lf 466967) (lf 8486313005409049673752) (lf 466967) (lf 466967)) (node (lf 68725718605853) (lf 9150422829054728552500) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933496) (lf 8781541966586139164680) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1261038683667218452) (lf 878307491057238046) (lf 1071977664975962180) (lf 1261038683667218452)) (node (lf 68723839311925) (lf 1116988373152940060) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 806234502379896840) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 999876089398984716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123158188507288) (lf 1135014320159031342) (lf 9445777921807710224476) (lf 123158188507288)) (node (lf 1630279) (lf 8264925058224903012382) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 135800021352474) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375389) (lf 103363623026748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3440993) (lf 140747421515796) (lf 1089541)) (node (lf 103365704188044) (lf 1144039662764933220) (lf 103365704188044) (lf 103365704188044)) (node (lf 51132995510293) (lf 837768498280611892) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 78074452934664) (lf 2056439) (lf 2056439))) (node (node (lf 1712269) (lf 107213927677976) (lf 8781587017975575740452) (lf 1712269)) (node (lf 1368215) (lf 9150593950447406153752) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520908) (lf 1144024268998164538) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9372081034554964132026) (lf 9445723832432693313544) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404369013426366930962) (lf 878300894658461736) (lf 130855172161606) (lf 10404369013426366930962)) (node (lf 139100905971885) (lf 1035930175722176540) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 806229005090111500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002361) (lf 8560226075896518934540) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517145063587) (lf 963877535123947578) (lf 99517145063587) (lf 99517145063587)) (node (lf 1044949476249747592) (lf 8265096195010743402526) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8255299691) (lf 1071960077420576828) (lf 8255299691) (lf 8255299691)) (node (lf 3178801) (lf 990900779202871366) (lf 3178801) (lf 3178801)))) (node (node (node (lf 738671712145571973) (lf 3195245) (lf 8117414153830718210074) (lf 738671712145571973)) (node (lf 4362461225) (lf 837753097467166744) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248573974) (lf 139651399909502) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 8707529810309797806088) (lf 8389566517) (lf 8389566517))) (node (node (lf 46731190542357) (lf 107213658325020) (lf 8560181066288524214332) (lf 46731190542357)) (node (lf 12416622761) (lf 1026907583170199580) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 9150593972437638709312) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768189) (lf 1071934786035892236) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 33537050976269) (lf 1144021519011135528) (lf 122059750096976) (lf 33537050976269)) (node (lf 8523341855) (lf 136352864600092) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611172) (lf 1071955127001006092) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9482770506747171569856) (lf 9445804899425009385484) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8412526037914533249156) (lf 1035935129564659776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794243) (lf 864785697729937448) (lf 1794243) (lf 1794243)) (node (lf 16980484269) (lf 936857579513495603) (lf 16980484269) (lf 16980484269)) (node (lf 3506487) (lf 999920073085534300) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8191291202118238208026) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 8412426949922274918424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586587) (lf 7822257252446690033710) (lf 6107586587) (lf 6107586587)) (node (lf 1040503) (lf 7305757404690416893960) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 123158389325852) (lf 1153030364848504900) (lf 1237015)) (node (lf 105016045559963) (lf 95669054717980) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051153) (lf 9298167936022699835476) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513899808129212) (lf 8191048000041778364428) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671546511) (lf 126456924831846) (lf 9445795929609149972560) (lf 10671546511)) (node (lf 8657575997) (lf 1117019159478976540) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266394278) (lf 140747018862643) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 936833394418515994) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 138551888470140) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 9297969753449839362088) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 999913472794427443) (lf 17114718415) (lf 17114718415)) (node (lf 3195205) (lf 8559982885914686996500) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 7674737328758622568468) (lf 1597573)) (node (lf 1044936279962452104) (lf 1117015865977405536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712329) (lf 9298113868637915480104) (lf 1712329) (lf 1712329)) (node (lf 958547) (lf 6936606350433440595976) (lf 958547) (lf 958547))) (node (node (lf 147336437276676) (lf 3473791) (lf 936838887815807012) (lf 147336437276676)) (node (lf 93696104730989123072213014) (lf 7822257240352062128152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 1135017069340753972) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 8191291192222633558024) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 1008893187278503966) (lf 1153049056546455620) (lf 84122774184073)) (node (lf 11658900736126696767516) (lf 954862082686615580) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 59930162520133) (lf 891811141637423112) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841401) (lf 1152998479011282956) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 811043) (lf 109964250480692) (lf 811043) (lf 811043)) (node (lf 12027736550504384708614) (lf 8486313008707584557086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 98417297096740) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440927) (lf 1044938477173276732) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 8781641052375011262484) (lf 4630585349)) (node (lf 1062952877763625100) (lf 1144040762276560998) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007206549) (lf 864793394579767354) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056371) (lf 999877191729397768) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 109964250251288) (lf 127554355527716) (lf 1812111379)) (node (lf 1515577) (lf 9298185917435860516888) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 8486511182484352008250) (lf 53332690034775) (lf 53332690034775)) (node (lf 68727732019261) (lf 666610819571810316) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120409073868947) (lf 109962438205480) (lf 8707854103567829532742) (lf 120409073868947)) (node (lf 1135012671898730668) (lf 109964048203804) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 130307766132963) (lf 135799081828364) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249067257) (lf 120955675049996) (lf 17249067257) (lf 17249067257))) (node (node (lf 99517413531813) (lf 1116994971498381370) (lf 99517413531813) (lf 99517413531813)) (node (lf 876623) (lf 8412724190796216795166) (lf 876623) (lf 876623)) (node (lf 16846266603) (lf 135803645329476) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 1071965572495687750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 10335322138) (lf 4764803079)) (node (lf 20401618990) (lf 963853888912588824) (lf 20401618990) (lf 20401618990)) (node (lf 122609976533143) (lf 1035951071141085280) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 7674539163777948139528) (lf 16980582645) (lf 16980582645))) (node (node (lf 83417800140907063963435012) (lf 107214061027356) (lf 127555966140476) (lf 83417800140907063963435012)) (node (lf 12953526425) (lf 94569274605596) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 1135023667752697940) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 666609715228344332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 107214464712756) (lf 140751448047696) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 1117009263874179100) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 12013649988) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227907) (lf 891794099609845780) (lf 3227907) (lf 3227907))) (node (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 1144008874627416104) (lf 1925259) (lf 1925259)) (node (lf 139104127393965) (lf 13289021510) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440955) (lf 1153042460416409692) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188972292462395396) (lf 3449251) (lf 120956614574106) (lf 1188972292462395396)) (node (lf 103916265447589) (lf 6641584554839210524696) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846135515) (lf 900825490267832366) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 9127362568) (lf 2089207) (lf 2089207))) (node (node (lf 2080563219) (lf 126456924258332) (lf 1044949469739221060) (lf 2080563219)) (node (lf 1126004373065261234) (lf 13423181852) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1585320401457348688) (lf 9298185957018279116896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 70927023726687) (lf 7674584201973245181964) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14966841503) (lf 139651064365182) (lf 130856648556636) (lf 14966841503)) (node (lf 17248559293) (lf 1144052852273938460) (lf 17248559293) (lf 17248559293)) (node (lf 1908841) (lf 846775146168942612) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 1071941383239876634) (lf 3326221) (lf 3326221))) (node (node (lf 7046766629) (lf 1026937272601968724) (lf 7046766629) (lf 7046766629)) (node (lf 14966972615) (lf 8412553059507934543912) (lf 14966972615) (lf 14966972615)) (node (lf 16040960233) (lf 1062963873282097232) (lf 16040960233) (lf 16040960233)) (node (lf 3342661) (lf 738671707312914452) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 846758098370002964) (lf 548869)) (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714383) (lf 900825489865179176) (lf 16040714383) (lf 16040714383)) (node (lf 17248936145) (lf 1153035865829670992) (lf 17248936145) (lf 17248936145))) (node (node (lf 11342651529) (lf 3219847) (lf 140747824168986) (lf 11342651529)) (node (lf 134702859460757) (lf 6862972505321892069400) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569883) (lf 9150620984139798331438) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 1152996279988027400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 139647305891868) (lf 14898937924) (lf 14429642899)) (node (lf 35738222026805) (lf 810743593928343580) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321437) (lf 9150621013826612281444) (lf 15101321437) (lf 15101321437)) (node (lf 141304358985951) (lf 103363488743436) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15100797081) (lf 954870335063883822) (lf 140752387571806) (lf 15100797081)) (node (lf 1630403) (lf 8486258965512056012830) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 12013699092) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3424537) (lf 11007016996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3195229) (lf 8117504222524730900500) (lf 1204363)) (node (lf 163834346553390) (lf 1035953267949748324) (lf 163834346553390) (lf 163834346553390)) (node (lf 14698602707) (lf 8486529186987256873000) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 8190984947447971807240) (lf 679987) (lf 679987))) (node (node (lf 7600842271574514024582) (lf 3342721) (lf 8117459195324550135844) (lf 7600842271574514024582)) (node (lf 2023609) (lf 9150422813661565763608) (lf 2023609) (lf 2023609)) (node (lf 123709890978005) (lf 9150593965840568942644) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 120955406614536) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393353) (lf 1116999920575774750) (lf 8707800060372300988486) (lf 12416393353)) (node (lf 139101174472891) (lf 1116991671687872540) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930430971941) (lf 999897532694511624) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023611969) (lf 8560181039900245147660) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894308389) (lf 1035935128759353396) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 8412553054010376405022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 16577232932) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326245) (lf 122055320911940) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 738675005847797786) (lf 4630683653)) (node (lf 131403384938639) (lf 1144052853146370172) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1135012670757371968) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 6051198663690790535176) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 1116999920173121560) (lf 990895278289092668) (lf 10403111059)) (node (lf 4362543145) (lf 783713199668314140) (lf 4362543145) (lf 4362543145)) (node (lf 52232909938719) (lf 9150611983537613340730) (lf 52232909938719) (lf 52232909938719)) (node (lf 68727329366077) (lf 891790800940744716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618172539877081226) (lf 1026913083346157608) (lf 8781650087062056714310) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 1135012667535654940) (lf 4362592287) (lf 4362592287)) (node (lf 134705812644005) (lf 12013633548) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224751841) (lf 140746884644876) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 99517413499013) (lf 109964250579008) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794253) (lf 9150611968144450551838) (lf 1794253) (lf 1794253)) (node (lf 200119438647402) (lf 122057803939908) (lf 200119438647402) (lf 200119438647402)) (node (lf 3473717) (lf 1153035863346643024) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 7674737332057157451802) (lf 13355786375)) (node (lf 417827) (lf 1134990677302804504) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 1144050656337707128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 6936714436824497684488) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136283269) (lf 107215269134364) (lf 936857579513495620) (lf 117110136283269)) (node (lf 9150449853405299277976) (lf 109962437394460) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194702) (lf 1035953272043389028) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527069) (lf 8707529812508821061644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1288063580369010710) (lf 13423181963) (lf 9445723872015111913552) (lf 1288063580369010710)) (node (lf 17114325167) (lf 1035951066443415580) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 1163315) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 1044916486940721172) (lf 3547567) (lf 3547567))) (node (node (lf 11745435815) (lf 123158725681248) (lf 11745435815) (lf 11745435815)) (node (lf 15906480269) (lf 9150368779262130241576) (lf 15906480269) (lf 15906480269)) (node (lf 13503516619794991923246) (lf 1071965574978715718) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3350935) (lf 1153049057486176360) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 936830091722784788) (lf 286739)) (node (lf 128105521160357) (lf 1117010368419266646) (lf 128105521160357) (lf 128105521160357)) (node (lf 22549241934) (lf 9371810772940340330536) (lf 22549241934) (lf 22549241934)) (node (lf 17248886993) (lf 15972884590) (lf 17248886993) (lf 17248886993))) (node (node (lf 1155211) (lf 3441021) (lf 9445723842328297963546) (lf 1155211)) (node (lf 9002857885867424759956) (lf 7896017195049270280216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555817045) (lf 8264979113515059462196) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284712) (lf 8191246156226359771144) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 810734803673841694) (lf 17180917828) (lf 1253401)) (node (lf 68723570860085) (lf 963865983540641820) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821469) (lf 806221308240166920) (lf 17248821469) (lf 17248821469)) (node (lf 140204578824383) (lf 936825693676273676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1843353) (lf 1035935128356700206) (lf 130857722298476) (lf 1843353)) (node (lf 1459212463387459588) (lf 1008900885134966814) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016103) (lf 846775146571595802) (lf 16712016103) (lf 16712016103)) (node (lf 3195163) (lf 1062939681543258148) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3162463) (lf 9445669795834234535956) (lf 1597587)) (node (lf 130304812884133) (lf 1135032459752079460) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 9372062974519473537064) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 693632417067646984) (lf 2007267) (lf 2007267))) (node (node (lf 1171593) (lf 711652308504789016) (lf 114360215797796) (lf 1171593)) (node (lf 1564839) (lf 8265105198911463276568) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344076) (lf 8265006138411358617658) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816731) (lf 140746616209416) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404224882845128286226) (lf 94569275416616) (lf 122059079008326) (lf 10404224882845128286226)) (node (lf 106115557138605) (lf 954865381221548060) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162274341) (lf 1071955126732570632) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926620958785) (lf 114358605185036) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414891845003001860) (lf 878307492936286266) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362699792520) (lf 1008916278297755678) (lf 114362699792520) (lf 114362699792520)) (node (lf 8255283307) (lf 12617932860) (lf 8255283307) (lf 8255283307)) (node (lf 3195179) (lf 140747018862660) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3539303) (lf 846761396904886298) (lf 10000375941)) (node (lf 130853629116558) (lf 94568200765464) (lf 130853629116558) (lf 130853629116558)) (node (lf 47834326425623) (lf 126457260376166) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131061) (lf 81372987424776) (lf 8121131061) (lf 8121131061))) (node (node (lf 46730922074131) (lf 86870746972188) (lf 108864268189756) (lf 46730922074131)) (node (lf 8120639529) (lf 954849988058529820) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664121374) (lf 1008916280579457088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852565098911132447113276) (lf 999877191997833228) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537051025421) (lf 1116999921246863400) (lf 8781713137456840015942) (lf 33537051025421)) (node (lf 8523341883) (lf 123158724870172) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070778040484) (lf 999876091076919308) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 17249018081) (lf 8781650055176219508748) (lf 17249018081) (lf 17249018081))) (node (node (lf 6641602578041397330052) (lf 1008913531800387648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 783720904437121064) (lf 1794255) (lf 1794255)) (node (lf 15906676941) (lf 135805256138820) (lf 15906676941) (lf 15906676941)) (node (lf 3408183) (lf 15838855276) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3424627) (lf 8707755000186771390490) (lf 13355901063)) (node (lf 1466531) (lf 6862900447727854010392) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 8264952088618760306734) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 8117306057544056471560) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 116561319460892) (lf 1044943972181000260) (lf 7822230218758660702340)) (node (lf 4228341787) (lf 1035920280117379100) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918370892693662) (lf 1144040762612105318) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345131228) (lf 7674539165976971395084) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671579279) (lf 123158389948512) (lf 9445732879214366670928) (lf 10671579279)) (node (lf 4362592317) (lf 1035953265466703900) (lf 4362592317) (lf 4362592317)) (node (lf 131407143526567) (lf 127555362472040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227913) (lf 846761401870942234) (lf 3227913) (lf 3227913))) (node (node (lf 15503581351) (lf 136352864755832) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 7084360464600666636328) (lf 6376005711) (lf 6376005711)) (node (lf 17114718439) (lf 13959618640) (lf 17114718439) (lf 17114718439)) (node (lf 3522881) (lf 7674539170375017906196) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1062930883168206868) (lf 1138821)) (node (lf 1044936279962468516) (lf 1026943873429831776) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712333) (lf 1135017068535447592) (lf 1712333) (lf 1712333)) (node (lf 140753462165712) (lf 5460866824533992112136) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 147336437276676) (lf 3383707) (lf 7305757420083579682852) (lf 147336437276676)) (node (lf 516135) (lf 9150395792063801491480) (lf 516135) (lf 516135)) (node (lf 68725987057749) (lf 9297996781644673400884) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 9445624753240890982408) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330428896601853558792) (lf 109964250300446) (lf 1153042459476590660) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 837768490630152220) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504007331) (lf 846775145363636232) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 1044912086343778316) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1335331) (lf 1144021519413788718) (lf 1335331) (lf 1335331)) (node (lf 56630687883271) (lf 6862999530218191224862) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016101) (lf 846775147242684452) (lf 16712016101) (lf 16712016101)) (node (lf 3391773) (lf 891816089842401340) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3490145) (lf 8191345242015231868948) (lf 872488965)) (node (lf 129754989961380) (lf 1117019164512288870) (lf 129754989961380) (lf 129754989961380)) (node (lf 12544308438262509879364) (lf 864790096044884020) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023635) (lf 891790800672309256) (lf 2023635) (lf 2023635))) (node (node (lf 1712265) (lf 878300893584719896) (lf 9445669804630327558180) (lf 1712265)) (node (lf 2023591) (lf 9298167903037351002136) (lf 2023591) (lf 2023591)) (node (lf 1135028616763703500) (lf 8412670162993851039802) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 2072701) (lf 8560289124092278980616) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426501148690) (lf 878304193193394216) (lf 140750776959046) (lf 10404369013426501148690)) (node (lf 864795044787683500) (lf 1116994970222805020) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 107598382910851810972958756) (lf 806234502648332300) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17249067261) (lf 8707800028486463782924) (lf 17249067261) (lf 17249067261))) (node (node (lf 125905424130211) (lf 1008908580441292858) (lf 125905424130211) (lf 125905424130211)) (node (lf 127557309112456) (lf 8265105202209998159902) (lf 127557309112456) (lf 127557309112456)) (node (lf 909419) (lf 108863664209988) (lf 909419) (lf 909419)) (node (lf 3211569) (lf 999907978457628742) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3244397) (lf 8560136011600552755226) (lf 1105927)) (node (lf 167130062766120) (lf 864774695634042904) (lf 167130062766120) (lf 167130062766120)) (node (lf 122609976631495) (lf 1008923975818674262) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 6051225685288554807304) (lf 7852564565) (lf 7852564565))) (node (node (lf 29138736029701) (lf 11543863324) (lf 114361826410556) (lf 29138736029701)) (node (lf 12416622745) (lf 1035914782559158300) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 9298167925027583557696) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180253) (lf 1152999579328708620) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 95669055479854) (lf 127557308317776) (lf 51129237020685)) (node (lf 12953575611) (lf 138551887888412) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 98416223961108) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 693635716005183508) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 1116998270033264704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925315) (lf 109962706878504) (lf 1925315) (lf 1925315)) (node (lf 15906480301) (lf 936857586157355078) (lf 15906480301) (lf 15906480301)) (node (lf 3522871) (lf 1044956069359321180) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666164741) (lf 3375481) (lf 8707800036183045177370) (lf 22541666164741)) (node (lf 93091568025198314593337364) (lf 8486213926217247342616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255135771) (lf 8412553062806469427246) (lf 8255135771) (lf 8255135771)) (node (lf 974951) (lf 103363220307976) (lf 974951) (lf 974951))) (node (node (lf 2080579607) (lf 125353654517788) (lf 13959299140) (lf 2080579607)) (node (lf 138001528627387) (lf 98967589650460) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329693) (lf 9298167937122211463254) (lf 70925010329693) (lf 70925010329693)) (node (lf 9335178535360133824700) (lf 8559982881516640485388) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966579351) (lf 136352529481848) (lf 122060555403356) (lf 14966579351)) (node (lf 11806492703664705601592) (lf 1135033558256893980) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076843046387410583718) (lf 806229005626982420) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244301) (lf 10335928346) (lf 3244301) (lf 3244301))) (node (node (lf 2751782921) (lf 139651399639166) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 7084387486198430908456) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 999913474472263760) (lf 17114718383) (lf 17114718383)) (node (lf 3227973) (lf 8707556838504631844884) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 8117459186528457113620) (lf 1138823)) (node (lf 3959808035) (lf 1135030260728823904) (lf 3959808035) (lf 3959808035)) (node (lf 1843409) (lf 8486511172588747358248) (lf 1843409) (lf 1843409)) (node (lf 1007715) (lf 7305541231908302716936) (lf 1007715) (lf 1007715))) (node (node (lf 11610988677) (lf 3506559) (lf 11006410788) (lf 11610988677)) (node (lf 1515699) (lf 7896044216647034552344) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 1144024268595511348) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 8560226073697495678984) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 1008913529518686238) (lf 114362497499206) (lf 10268893321)) (node (lf 11658900734477227950108) (lf 963869282075574300) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 59930162520101) (lf 1112497968739041288) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841377) (lf 7674737324360576057356) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11208532131) (lf 954870335466537012) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 9150395795362336374814) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 135800692441124) (lf 16712016073) (lf 16712016073)) (node (lf 3490079) (lf 108861181182020) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 9445723839029763080212) (lf 1409392645)) (node (lf 1433647) (lf 1135043454868357240) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 1135009372222488634) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859795) (lf 1044913188003184648) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 954870333587488792) (lf 130852890460196) (lf 1812127763)) (node (lf 4362543157) (lf 9150620972045170425880) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 9150593969139103825978) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 693632417336082444) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 837756402512576650) (lf 109964250382376) (lf 8781641079862801956934) (lf 837756402512576650)) (node (lf 1135011022429913260) (lf 954868679756480540) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474425509) (lf 891811141905858572) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358969537) (lf 122055186694156) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 95119098552453) (lf 1116999922454822970) (lf 95119098552453) (lf 95119098552453)) (node (lf 876635) (lf 8486511167091189219358) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 1466436) (lf 16040943843) (lf 16040943843)) (node (lf 3326257) (lf 1153030365788504134) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 999883785980379162) (lf 4764917767)) (node (lf 20401618984) (lf 1008889885857382424) (lf 20401618984) (lf 20401618984)) (node (lf 1108007568553951430) (lf 1117015864433901664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 84671522357256) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980732527781374738436) (lf 98965375057948) (lf 129754989428796) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 783718697226534940) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 1144030867007455316) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 7674512144379207122956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020038606860) (lf 102266125246522) (lf 8191345275000580702288) (lf 10478164998020038606860)) (node (lf 12819325103) (lf 1026938369496236060) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 9530433604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3252619) (lf 936830095883632660) (lf 3252619) (lf 3252619))) (node (node (lf 2751782919) (lf 1144019867797536832) (lf 2751782919) (lf 2751782919)) (node (lf 8634058124478226382986) (lf 6641611585233067819048) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298226494919463764140) (lf 13288529990) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3506491) (lf 1044957168870948958) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188972293469052934) (lf 3473785) (lf 122056126218266) (lf 1188972293469052934)) (node (lf 101716973625493) (lf 6862945483724127797272) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853147) (lf 1117002670428586030) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 990866690986770440) (lf 2023655) (lf 2023655))) (node (node (lf 5838725143) (lf 136348770959388) (lf 1062963868517138500) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 116559775957020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337444088922204) (lf 9150621011627589025888) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138711704186634747998) (lf 90169349013516) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 122608365592719) (lf 878300895061114926) (lf 140752253354076) (lf 122608365592719)) (node (lf 1153027620231151800) (lf 6641584558137745408030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500755045) (lf 98416223354900) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227925) (lf 846766899429081124) (lf 3227925) (lf 3227925))) (node (node (lf 57727112224777) (lf 1026937276360065108) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 8486340035802906968104) (lf 16040714439) (lf 16040714439)) (node (lf 17248936173) (lf 1062963869255565392) (lf 17248936173) (lf 17248936173)) (node (lf 3162439) (lf 7305649324896429572116) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e42099cfa3258a0fc427983c707864ba42768709221903f6099813501fa4806900816aa5d305ec96252e781361dcc442878d05da04ca972c3e51e214b8e38484ec8dab1b5436f8644a5c3092c2fd52df83fa47b296ec1a30471000e429885b110a20c43c6877b00054b5696a8098a5b71b240ad92d98b8e46b404d52d784e209bc01952d5a35a171a969d2bf233d4b461f7912ea3d700dc8f552cf8d6e171a963d2c707c64414966c4fb221d4b2e01b823f23d7080c8f552c990621ef2963c5ff07e24432962c3ef220d4b0e0bd84e8a3fb010c8fe52c1870e469415d83a5074e07941e983fd006610a423042138426049404652bf82ea05e415d524983c2465a277c83110b513ae27783cf09d548ce1e883d909d148962fa85ed07bd291e0838460948719f41b192328e2b19f438a49df81260bee13682fa93b7290c52389db0e3a277a523c7250e56291a489c91313af275c92492251435244e0c5891312521cac49252bd8a0e12d2405c80b07814aee3fa880ea573010c95bc099256b1034959c77d0fce205217dc36105f51a4e33d86928b4b19ec2d252b180fa1dbe43a876ea4e749cc47f46978cf60b7c2cf8696a4eb19ec34b4895a4ea2252957c88710a9470633d91c0a55b0b948e0490791e61c7c48352ab8cc24aa62d092a285e7099409482f2a54f099417952a5912e22524ebd24913ad4a8e33d82e30d21000e04b800302611fd644387f4a543482c1c8529d826246bc3b951fda53a025a2d2c5a523f94a7e2128462a53b0e3c94dc77d0fce1ff294cc82f110a20323f7c7ef0fe2224a3e2c87d0f894a5e06c82768fb3225c3ec529586ca092a949c1511fd94a462c9928f83d615da946d23704ed4a061ac92808a7b14f4322528b81b24052944d24b04ed48ae33d82e324554a1e0699285a47a09da2cec67b0b3a1a42941c67b245549ae132834d025219cc16880f724d54a060f3824aa49b19cc162924ca4ff19ec171865d0b421a42927c665249d494e0479252a4fb0b6c930c35d06fd47ee93091fa903719cc32691a90d1649d440d526b82d2480614e92010f394986930926aa4f70564779527391e61ca448147cb86c649ca3b3c7670f9509de1318276a4f3223440b527784d60cc41698669051d1f3614e868b0f9a49d644b88768f5321a43d45273812649c613686b1060549be047823b011e00a400b85d103aa08d2936c0db093204a47f9526b93be1cbc51152698fda21ee43e887aa4cf024492d52658232498e3b28880852709ac14952618e461c944e6525f8b32497620e8618a4b717dc1275259812649061369240a4af1a94378525584d60b4c14752538baa08ea928c5d103a9493e2e686f0a49b1a2c13a924b8f8621e2924d249143e1cac4e652498e521cbc4ed4feb9fd6054480652478cd21bca922c7670fdd490e0a48f488f0f21f43c3524186ae0bea410c821109721a4425523f8cf6198c16c8690a47b48dc08a523b911a1e12435c78302291da63b4886b0c5148e690e8782a46f1f0c3c252358a2a15da3e1c88d0f8548ce3588714a4631da43e6829c908b225c422522fa00a13ec800522d822a46de14e91b70f0515e60f785f30af148ae32e86908f1318f415d47658eca1e228d1c26d234548a6136867d0d621912146c26b05190a461358290a44f023c014801703aa074c19a823a948728fc521872113ad468e35891a2a44b1cb451f522384720cbc0ea5221908a225c3c1521f8b62171a90ec897103509463528712849f093c1578250a437067c0f9478190c61e0290cc4250889485e23f81408df305c40b6814504da0bf431a82ba851709ac14546f58df218b437a521595ca2fbc1868bf6a42709b43558300a4230b2c1628beea41f1a04081842508c1483613682faa3e719ec8f945558c5a18ec221454f8a9e18bc2aa48518cd6152a170c2e10435161e3fd85870ec71d8c428520b90ae482643a87f6a40f0b6c10d9205855e0dfa22ac67908a9480e16f8696a40321f43e843a5870e0e928ffc67b23fb0b8c34b51fb9486286c39389d688931a042f683df084e137c357846105621c52220c4410c62112210ec62d0c7610fa10cc219054608728fcc2e30d2947de0728444a3eb0b9434b51f385ca1a528f8c1ef0a2a15d24f5c65f0d1d24f649e858313d547be08584e506d2118431d8714a3db01048f5c09904b647a63ba88870f6d479e44287aca3cb0e0c292803d0721478e29285c4a3c31de48efc863105147761c1852f00920e428edc20300f9476601d81ff00f9475e3b187b0a3ab16e41ef51d3824203a28e8c3910ebf1d7c3fb51cf8ff61e9641887a4a39b120432247af910e1eba8e5c48507bd1e8e02087a30131472602491c783f6471602e807c8eb31dcc3ac87ad238716dc1228224a383197434951bf809207f429481ac903b114c314881d237b2234436475f8ebe1ddc04c47ff910a1ffa8ddc5b10b8946e614e87c1236f225c3e651b58f5a22143b951a786d21a948d351b3877a08928d8c11f057546be442878ca35b216c418877a8f4706b43bb88750f4546ae24b86530d9920de41c8836a353108422951a78cfa137439c8714a34b19fc0f582baa3470d8c18151a186c61ac417f519f880e029a8cec67d0bf2466e0f7857aa333040c23051978a26157a0dfc1b3037e00ca342c6730d092a5e15f82c9152d) (ReplayFast.packedGroup 6 0x1b0479d803701361dec3ba91031062221c3de876d23a201f412e91c90a3607d411f90b725d6029a03cc0af00060fb442d8091077a01e406f8e211d364b6c75040df8006024442d83ed015e01e41f983bd2272000c048885b07da0fac057807906de0dcc1ba83f3077602ec06f8dfb1bfe3cdc8ba8037203a026c24287730eea41dc442888705da1e343b680fd03ee471206fc00307da0ef42e3885710ea1fdc97f8f3b0c063cd48f28f0e81770fb406f86c91e6e45d401b809b0eea180c44380bb22e1037e1f68f3122ce00dc04d87750c06221c8b080bb8eda454203cc37507e60fb41f580791d3a4c24752407986de0dcc1ba836d07e60fb47008f3322d645bc97f80370a1e026c35b830b0ee61dd43bb8885110e21d43c6876d0efe01e483a847f0966485c0ca842f0176030c08780df205101e61f683f31bee37d402e83bb00f138061ba83ed07d60ee42838479261245d479d92ff006e026c35b877d0fce440c3fe838f085e12ca42dc09107ea0fcc1f683bd22e63ce48b6817b25b6459442d814f02aa40b242dc3bd07da0fd48b98f3907d60fcc8b6817b015e3a8c01b80990ef620c442d85c50a361ddc43a877f0eea221c3b68773110a1e343de92ff25b645940488e0104ba097c11f81f503f6029c97590b49c030fcc1fa83ed22da141c02e8e011c0a0eec1b6837306160dbc18a907900f303f40fb8079021e065283cd079242e065481680bb021e037294fd3110b8d454610191c490db21b4314514f809e030c078514ba0e64bf4813514785da41ea89fc2ed20e544f601181d2a273457c79992db22d51e7e41c879ea25340bc981907aa05b41e4981902c9c6f12c43338e36a24f010c29291d0a1e300941ef50ab904e203a040c855110e203a001c003219d01fe040800100fd41be8f185252541000e0018fb2a0d321d43bf5067817a04d27d8c87b10693ca63c688850fe5207e43e881e9bab079c12640038162000a17ec26d05f9000e88f80031baa44cc364912c9bab0fbc6ea80030d6e0f9474480ab1f6d3a4e2738dd98d024a7a6eac00307d60ef46ea8dd91e520fc41f78e93227e02447d8932720ce05ec80e80af090a4c6401b80990ef61dd441888870f621db483492db20de4c3c05380570c06476c8a5506981220fac834930f014e015c30191db2275419e1de9138a03b05ec9714fb18d821b0c89e4f29a24e1b248904e939f761b247da4dd99e521b247914dd5800637547498dd89d2b1adc25a4e938d6e3a2623c92bc9bab000c6ea8dd9a28e4b448938f1f21ce1b048958043077a02643bd883110b6478c30191249bab000c74991271e3e1b0489590e7008602643bd87730eee20c444288750f7a1e343bf8fb10a0e12ec1f5817b015e4c247449129048a097418b8dd91baa0f1c1e5848d0d6e0eec12e825b06e60c2c1b7831503ee03f483384b3203a050421780bb01c13a4e1f883cb07d60ee474a8fbb1e52453c878817b015e010c9848e93013245443bd877d06ea20c43f387bd0ffa097412f8391047e07d40fd851b014e42ac975c01500464cba74ac3f10a0e4bac1e380030d6e0fac3608e951f7a3efc971870902ee139c94f84b29d2b000c36083f10a0e4bac25d83c707961adc1f5817b015e13a474a9331006e4bb404c83170ef612cc41884250f7a097411f9315014d4cc679692e31e554bb604d877d0fce205400186b725d94cbe11d81d2a5db0f1c9768412a477075413f82baa28f451c89483f72245451e1f883ef228d205e91d88169c6f11e4984925709d9000e00180b51c6d000e001911ea65b00bc1ef532b821e03aa971c50b25c5451638884eca273451496d9138a64f0ef4796915125b6450298cc3bd1c3e3a4c96d8e8c9c6f000c98c9327016e38da994c8d30312239a71bcfbb1d8e4bfc71b5327a24e3c7c978804321cd4c9635582fca6470e2c322532189ee128a98fc2db06fd4c768f38852a637049415d53198156000c05780b1224e3c7c97f8e88a27f0ef48a78f2b25b644fa80ed067203a4c0c890530190c61f8a97dc7e70ef9000e0018fb2a1a70484075506b829e026a001d30102c60fbc1dd817b02de434c97d906b0156000c79247ad8f5a22143da4003829e000a413c887104d4c5e00a802306414c560348462a6271a04231531190b2477c251530f877a08fc1768226a61b11e42764e959d1e3a5474b930988f21c24984530b88f24c2628284eca6034c047d953078a0e0f9423c84ed096212d438686670de14c0605583bd2266171c42d88310ef64c047638f9725e2026c96d814f007e3ed47b98f5d260b024c9815301877a44cc2e3885b10621dec0489301015e387c73a92f101364b6c0a7803f1d1a396c72593038186485a980d1331e424bfe01b92f086430c84139823b039d4bf6061848502814bee1de85c722894be601b8098a5ef104c97ac25f25e74b2440952f1877a4b52977c6810cfa13c2976c3b909e612d42598133085e47f2975c3c707864b96340867d09cd161e2c38390a59b175c2e98340a58f025c3b98775110a221c3c6876d0262002403e4133a59a4bb496383ef077a04cc88392e525d601b47d152e5a5ca4412975c3cb07863e8c885817b014e02bc11f92eb1cf904ce099910ea59b04cc96652ed87da43a2975c03701321dec418885b0f7a171c396825ca5d300dc03e479190c6)) (q (ReplayFast.packedGroup 6 0x19e422948398cf246a2344c6730d111a36339868c8d0f19cc343468b8ce61a2a381c6750e051bfe33a86fe8e0319d4380439d870a0e721cdc385073509ee131827a84eb098c13a427984c609e21ccc3850731201e13693248fe3100c98447e18fe21f823d5c7f10f551e2e3f8878a8fcf21f440347cf90fa1f3a3d9c7e70f651e9e3f387a68f271f9c3c943c1910e0f023adc8870eb51e8644387a0904720e44114819907220623ccc8390f312106434884090db22344364863911a222a41fc88d107d1f6e44687da8f2f22343cb479b912e1e6a418c83111491f9641887e490bf218c451475d90ea1d72401c87510051f4e44287d28eaf22143ab482f910a217a404c885105d18a64398628900f21bc314480590e218a21e0c80707811f5640483c08fa720141e0429d8faa0a723e8c7d305391f3e3e8829c8ec31f3c14e40138ec2004a3adc75b00251d763ae80128eaf1d5c0094e218706149401e8e20a25319ec95646978ea21a5a87fc67f251d433633f9290948f10a452342518cfa09422cec2e30b3915e633f8578a18f19fc91a50b58e8649f2859c093242d42261679210a0f319f48f750778cf647d24f5c67b13d541d633d9202a05b19ec8fc502b8cfe47c20a1c093028504fe049813e828b024c0a241478126051a1d4c38707510e861c383a0a03b02448cf40a78122029a54bc2cb152d0c0e1368302860309b418047198cfa1c62389c67d0e2505060498140885b0e2421640a3811e028a34ac67b0d291a4633d86908d1f19ec34747178cfa1c5a065c27101950a3e135828e8aef19fc2bb4fdd8cfe466a2bdc67f0af515ce33f85728aeb19fc2ba43a7870e0e9a1d1c387074514661c585189efb1a048cc445f8d02117a233c68108cd1186340846088cb1a042324f6b8e8a49fa7a4c42f09613ce60a480bd253a0272799c2bb024609fc0744ef58fea1db2751c3ff07bd212623e88489bf702446fd4ea187860f3c25848659062219274ec6fd0bd13a6e20284790a0e4b0a749c0430a5e4742032c06300ca0aea72ec5ab0bd138861c88e01a41617123b8c7e70ee136ce02e92e89b630a7431491bd0f9d076610782ba83a3076400d81d0909311ec32247d7853a1fc43eb478f910e1e3a001c00310923e6242ac76d0eeb221c3ba47bd9b6236cc15d460787120f7a231c03722a103f686386bf2199000e001884901fa0fcc7e540fd80f202d400183f5109203f4710807907d60ef405b87bd0c0e380423185c710aa221c3db86051cba0dd412f8e9302b638541018ed09d273b3497f8e3a9cbb3b5c0ad8fdc9c9b09b48d04e019da6056c7ec4607800601e442480fd07ea181c71047bd8a120f8423c8e011d1212c40bb86670f7938de4e789e10e462762710ced5029e05540ad8f7d1ed63f6c0498173260520a641488630ff103f603c80b501f9381623c84b081fb000c1fa807910923f4405b80fd1da639043038fe906ea216c3028fe481fb01e400183f510923f443038e2102ee381428483eb07c211e474484b10cce1bc431a863b01f9388630383eb1c02381637a8463083a2d5a700c50907c211e471b8e889bff37fc7a481531de937fe0a7815b211137ee0b793029bef1abc38a4df58d92171a42dc037040602648f4825e90b300dc9634849816201e23fbcc2d18461c8c61842ff84da0d8417f47bd8f7a1bc43868e928fc724c44b287bf84aa25623dec7091d251ec61de83bb0d924a7a3c6c069262613aa3bfc6390b8215dc2fd477d84da0bfa231c6c10d923f7203cc00307da01e486b40fd88c61c34273407980060fb403c8fc081bf4c249834079815601e205dc87d109101e600183f307da01e40b1817b02de41d4799814f07764b9a03cc00310b602441f983ed015e01e406f80bb1c42053c0aa8e5d2606393206fc0df22be056c79940df81be3cc40a981591dde4bf476f40df829e05540ad914a817702ec04880df1e66053c0aa9075260640a206fc0910efa0fac283847926124bbc8a280fd01bd1df679b814f02aa41dc981902a81fb0fac1de86c10b8e4bfc42e80fd06431f9c3df40fd9a86024412e825f047e07d40fd80a71dfa008400a802300d601a40a082bb1dde08ec0a581cf04fe3b7a06fcf3b029e055489440bb87d602bc1ba80bb1c423a74752815b26123a6a05dc31706ea0fac06f80bb01fa4bfc0ad916281fb3cc479d8153203a121477740df9e664bfc8b540bb87d64c2479d92ff22e901e6057800307da216c1f983bd00f2388474e8ea101764b6c74d40bb87d602bc1de93091d4a1b0496c407980f2000c1f683f301be02ec8af8f3322d61b2497f40bb800601e406f83ed10b602441f580fd22c63cdc04d877b10621ef43f2825d04be08fc0fa81fb014e42cc00a802306421b0c05d40fd800601e406f83ed10b602441f583bd01fa0fb41f583bd07761b043648f3122ce026c80e877b0ee61214418888520e644fc3d8878d077304d4007822881bf0fb442d83f301be3ccc8b592ff01361b043bd916f10621ef412f82030c0645a206fc3ed10b602441f583b92612037c79b803701361dec3be88310fce1ef43fe825d04be08fc0fa81fb014e42cc00a802321fe0e4428d932e81bf0fb404883eb077a037c07ed2ff0b8e215442c888710c61edc3f1825d04be08fc0fa81fb014e4c5c77e40df80ba0fb404883eb0772) (ReplayFast.packedGroup 6 0x30dc57b830715f530de61a8309061a30da3c8c0bd007e1e4409a4c3b84d630fca048c3b06222bda61acaf9186a0c4c61e5409987e0c3c1868b04987f09b41358c3f186a0c6457c53fb84da09ac9fd5407a80e311c61d8307187d501ea038c3d061e30daa03c30b062a30d2a02c263061a2212a01c03d00f550060218098a7ff01746b0519984d609c48cc40f381e600f401d8d9ca7fb1b9425953fb86fa1b9419d53999ae2359468893991ab94fe63ba880f081d4fde2928390a7eb022c10c530780864c1a3c8c7910ef202729f9c3d9079e4fc633f867d0bf54fbe25f883890674a9441953ed8096013c05c4cb386320c346594b3396e62c8c1878b32a7d74aec20753e9881e011c9e453e796422cc49f2c30f16d54d4e3279352a7c71d9c449475f80861d7c1c753e180a603a244bc383112d4dbe12e807925924dba9efc5250a4e36729eecadb15920c3c56553db80ca02329ecc21101714f5e2d583f10fa54f560b1844b09a14f4e0a8846f026147860ab915123c2128225cc46b07de0f02259c4b3078e12e29e8d06701c20c3c252517388de45ca9e7c2ed10161ecc11353cd8b6208a29e5c05d07314f2695d838ea78f170c11c53c583c2160410253c3839e074c2cb923ea78303ec16181150f061e1490e87c308a6187413b53bf890a050a354c0f702311a9e35386a907bd4ef61a98700a77715fc43453b9802a008c0eb53b7848a089a452c3ab00ce22929dac3e5096146b6020852723591ce635287390ddd4ece327868aa7631a8c95353af86ae1df29d6c69b0e014eae39b83670bee09429d4c64d022a498c34453a78e424e961a48376a74718b431884d708c20ac438a53a18bde1c5a9cfc34706ed33b6912871299d318ac31b844499cf03dc60ac0d90229304e6738c15182615fc6084ce799d216142c18ce699d333b42c08ce8a73b0d1c9cdc72b05961a249348376a73347947109209272f0ef49cac811081d4e4e3528714a64311ac990539188f2100c1ef538f808202629c6c3f1081d4e2e02e91452713200c445538789f6102a9c2c7d310a6171a9c1c55f0c4a114a919c3d12466139c1b48712a703066c0f182248eb71d6c0e947a98f521f1a9a5d34b227d123e247838e8c4f189c229537f88fe12c29bec04f01454dee9b9840ca2eb100c8ba537982e644fa3adc1970eb54b0e24292c2a6ef1d743bb537583321d6a3d3c7a710b94c2601d930911164dce3b88814a6d34da41cd47a383fe1e8a9b8c1990359200e4018810a6df204c20751ad8b8a46b404c536da56602629b5c46f078146f60bd91bca6d316048e2536787fa0e929b2c02101194d8e1068207037e030415d536187221fec3fe87a50ee206b49afc00b00f94d7635b85dea39f473c0d6535b8ee201f29acc7d711054cae01e838f00f610bc99553578b620f029aac5b104494c3e0a2930f02814d4e1628686a6a312d425886670d4e19129a7c6b1269b0d8c389534b86c205128fac04723e94d2643186ca80271e4400953478a5e4d12232c10b08c94d162d585c4a3c716c48f1534387ee1f4a9a0c2d7051d4cfe244835f05f94cf6123824905754cee0618144a67310141ef442d88ae10b299bc1bb00654cd63e08274a6674a9c3f08628a66316dc112532f80d24c9e03582baa28b0fd48a253258046075298cc5b1045246d404d52fd870e4bf298bc11d05754c5603882baa62316e48b5c09322d54c3e1b08806a61307fc8e25307a5a6025a452c3ff114936c617782f11b614c0e1f3823100a2028a97ec5b91d454a6e94d8392a5db025c3c08778a53f198c94f52eb828a062c25a8171100d4b9e074866f01d54b8e28784b4a5b3010c294809925a74a6c1c852d18eea0262963c0e901d619bc14652c382e60502956c5b725f24bec40552a1909219142de83dea53f0b64349529d805a074a901c1fb1deb480c6d940f39dea01ea076c0f3003203b2948c1fb251f4be442a92e8a4ff05bc053527d890e1912926c847107e14d2303c6e70dae21243038644a49305bc89f523580a6074c01680eaa42f0d7c4034463a406118a908d1c92407215497c51f982ae10d48fe51f7890619128fac435071d47c63b9809c8e330d8c35887188a7b150c29e45758a2a15d28f7c535108220128e8c84b0fa1472e21284609deb3bd41c751bd880a13b28d8c127236146a622e810ca3434bec04b519f8a520e428cdc7ff0ed5466602780f0a32f475c11251758e12139a8b9c0bd029a04c217fc6b305fd45c611f8224821304140848032a2db0664112516b8806472a8b4c0670065037e20180dea2cb08943d9880a8a7f068429f516390da211a8b0c7ed06ed457e0cf8032a2a3055c01f809c90eb121443a4393886a0e4a8a5d2450c513cce0298f32a0cf11bc83351458ab20e6a89fc0c3028144e601b8096911b11cc446411b8236048c15d456587fe0e8a29fc53f0aca1462893c40100da029a79cc6b106c60bf2749c02d01d122962b383a48df3024c37c45878706161a451c09125a511262fa84488eff18d43bf489780864742446c03f1e71222e1f6840e910f0e0c89348858c9e493243ec3831d25084e025821290eb100c971487388064512438c677249121be33791f690d319dc8cb45618cee15822b1c6770ac5157e33b855e871f0e0c1c7439387060e4a1c6c38307190e461c1839088a7))) (q (q (ReplayFast.packedGroup 6 0x67604786950472068c11d83050e3602443e2887b033a28ac1659475134a0cd40de8a2f128e192412a86871316160c12785f3144d067604786950472068c11d83050e8a28bc0ce8947037a51ea0cec08f0d2a08e411d8029002e02440fa81d504aa0a144c58d6b033951f696e8274a8f7269415f865504e951e632a8276a05b251c0de89a493bf28cc50a83db01260f4c0c488f7124213b409484c320fd1a5638d83db07a602442ff824f13161a54515902d13be26eca3c89d1032606243a68743142a23dc49084ed145e28cc18884c321b551e61a585c30fde28bc2ea89708fdf0b2c324830b0d3e0ddc3f786ca93bf28ac049925913be484c4e88921145e192447b8317273940b604885ff049e262c304860d0b861c6c18286e3286e28bc4e8864905960d141bb87eb10c61b2c34f869b13761f2c5194695812217fc127898b0c12170c38d83dd07961d443a7873d0e8a27445198a2f0bbe0d1434d8695060a40b432386630d96269444982bf248a0dda816d02d04aa251a34aca2f011e00a400b82350d2a26ec1859479033a40b40ea5479945e28541ed83cb0cc227f4257849721b11a56049920d06020a843168694a8ef16848ff54758c9e09d2a39c2d3051b19a414654718e920b7c8e0546d81ba2692a34c3151376088c51754218c9e5082a33c7c504ed4e6e049946ca6331a7c953530b86ce1c5a980c72124a71a6c38150698c9e04be0978274844f00a400b929f23fe0752111c093065a484a097c7c3025d04d68f391af044e088c1df800f026935ae301824e81bb023c06e9468936f1a2441ac6cd10c621e23f3c14f02aa3fc23bcc4ef243d1d76324939a8d8f109421f46bd8dca12d218fc6a30e050c6e16a866d038a0a42178c66303390b663c1811883bf46dc08c41b185b20a3a0cec2d90d2904be3f5837681f30b64331828c81bb09cc04980911eee04bc7c38199008203747cc814f05da02743bd87a523ae1f940d5822304aa0c6a06ec09101263ddc9298017004e03740a48f61033a03aa06ec091025e3e1c020819904e602743bd87730eee1e948d781ab036203747b080f9033b10bc3af8fa281f3494c00b802701d503768348091033235ac0498f771ace09cc05e80e101ba10bc32b82cd033a0bbc1788fa3070610cc290875d10da03e40ef8760825f02440498f77025e3e641418f61029209cc05e9471013a1ddc83480e1085e0c7c7e484351f450c7ea3383db079612da0cec09101263ddc1ed83cb20ce3f2446b8335096d04be0488d6b01263ddc6b3827307a6053c17687791f9e41ac98c8773000a003c0ce91af063e04d409786bd0d921b1c360847308ea058c7e48fd31f961f9c282930b106a1f2c27f89b68ef302440498f7705da053c139809b0ef6475c3f293b706363f441ba85ff1fa50c7e0a782ed013a0c7c9808778a8e300fc0208f6105063e1aa37c08f037a08d2a35c32324b14bb602092b6a4a74bb407283db0796023c048818f096251ac76592531f9151b61af920ca4a7054447988d7140a0cd4929546b812602447bb546981223b2aa33c33511ad4bb6139810f0126023c0488f611d963ddc01f80bd02924bb406e5465829a3bc2502d4650932126c502546591da125c4815463870e0e24a0a526185be1cfc93051f38cc247caa30d2f304b9517e12d82c704b951760cc91c2a8b708242b5921a8dd71bac32240bf817e03dc098541980b25062a2cc06d006551560289454a8af0f5c2fd5455845a028a9dbc5b7276d466e9b9841290cf01748cd888a844b16dc0cc85e710ce0892a1ec06d102650f443283bf0bc942ae85584a2a8a70d742028716a8a3030c89f84872166513e973944d887e03aa668c72719a144f600a913ca8970fd48d048678f66219a8e2c0670749145628a8572a3374dcc03e514580ba47148cd9144a893475c114544785da054c09a5445818e05b40a0428b85aa0a2aa21c283039d5106060811d01dd50fe2a485410c894ad695a9150a87b1004409880d10ca202426784cb02c6112c05383a9047e155c2f5543b8316029aa1cc4f507de1042099c40f0266104aa1bc37d0c2d50d6162827887f30edc1fc83b2a86709941a687d6a85f0784a175431833e3ccaa17c5130ac14fde19986f4a6d3101c036856d07494cb601e880f101a20443fa87ff0ede4da41c842f98126122417c932c9c4316c471045b58b5616d48f753eba7d64fdaa16c27305d21adc19f542b81021712a14c03d071d509e021838ea84b144c29285af22c621a29c0d38110d1468602e839aa057162c815482da34220b2221c66708850e36904838c982b0b0c60a542381fe20e237fc69b0dfd50861628688a62b01bc98a541f807e025c959d2b311155076441868aa837060c274537ba6f601eaa0cc05b24613a8e1f693ca967f00b400d80ee951b108421c4a57967e295c06a8a8c99334ad404b4a8d81a6326252bca8d14ad2aae1c38ea2951b2a3406d8aaaa82f01b420083a2a82b040c989541383aa08daa08c68b107e21e2996d32d0289503e00a93249007200c207540d80a603bca05c02d03a950262d18218967f295c58c80d9167d4d9e32686889f1f12ac33386ee9f1b13741b48716987f30fc7c08f8d0a4a3e3a61fcc3f0a5214bc7f24c3f9f56149c7d44c3d87ca028a61bd31326ce11823e7c67305a203dc3e74c35986a) (ReplayFast.packedGroup 6 0x487aa8ac5570749543ea8784ecaa271b24a88c5ab0b8d543e37d823f0bd1543638686b4aa17091412e550981e200b40eb40cf819e1d5a926c513249a157aa83c9712a0b212c43f514b8b5609149db87d30b8e0974a2f85e90d3e0c2c211914b274d540e436884710e1540642294ff90ee1a2aa7ed02523ea454aa72c6fb0bf5049609294e4a9f711bc9eb54f9a9aa102aa7bc315144d3806024852f1c0153d6135826f03a953ce02393eaa9e3103ca77d2f304b553b6135826f0c6619042a581d4a9d7012c08e80c101d5525644592bba5765252a74c20d040e0aea3b0c24104861d82a73c5b12971539613f93e0a9c70474060810ca9c316c48b65397a3ba01242979209272e3802a6fc5ab1c01537604091e2a99b16dca66417f82fe536e1249126a1cb100487254d98d82171aa6bc2450bd14e162d59384a9ab4f5c40654d3845a4a6a0ecc20903b1486ea5c880c8ad315a490d531d848a4c72a68c0c327c1533e23f8142a63b4cc498e9346a99b09142f3548787ca521aa65c04d047120be4178852a67711fc99d40618122018402692d6a66f073499b529d80324a72a64c26b04de075aa24c67d0d0205ec27850e58cfe1a0403683a8a11b05bc0a15059a0b2053c0ad908ca0b341640a890e4a2e7010c0a782ed28920272794d1f51e5245ca75cc4f509f63ae2a63c3ed07de3a3aa62c04329874db420754c1833241a2a5fc67f07514cc60cc9330a5430f8c95054bd87ea4f2aa5dc3ef297311cc3e9534388d616dc9a1410584e209b40a24101820a04049f051b59ace02c46f5804301321dd440791b5077a103a93ec48924f952de3ba94aaa96b0e3ca59d2bb082552c64078412a36b09941338043236952be1e394ad87b2177aa55c80f287152a60b889df1e6520563d98814a94f0edc1d254a5803a00c40e754a384fa07421e8c3c307a2177aa50c68102160aea371c6e32725527e1f186ed1d113a761fb8e9ca93b010ca42888aa9370e44a4cd2bb2871525e14181d0a8f7041ca3d5069809241a23f7c72b0fdd1e460a48790a7530b449d44ce78586339a9cec64927394e1e1f89386944f0b14513544788de511a113c9eb044d5256024919ea92700ec8cf51a980de46a28fcc38323f10e4e0238392910b098c442544180965102980c34926010c7e1a7831ea85f1604a1754358c9e50d29fec50f27f94ece16293b2a7630d3c9d8487582e621d2833c14d20cd21c62c088709c0338041c8549187ca4df2a47c3e528a951ce1989472a91b1d1c89445bf8206376229fc5bf0a7d291e3408a468b3b197c2ce548ba90a103a3b5c7570ed601f2a44c38707bd520e2db9482a90f11fc55551b5813246d41145485a5760e42a24c77b0b6e5122a41c26504ce08a2a40c47f096951fe95d938c899b11ac266547b8206116ca275443823603a294dc05328854546021929b22a13d267a49426a3fb0e0c8fe547580ba500aa37c3ed234151b617a8171027d51ae2428140a8d315140e9546785ca1a4aa15d44505754f661fe83dea6f350643f4837690ab215403f44a989520f7a9adc42f0ebd1e8e0cc85290f454cae1ef932387124c8a6b5c2031ad64792946c0c32655496611885dea4970eec2065227800e003403e5217a856222a8e7c03b22c307ec433515f8cc21a3a837c4dd0e290bfe2429378827704ec17f5069a39e0e42816d1f5022935ae9ad87fc946711ac9a14a2f870641ba515c32d242d289ea3a924b26a528561f380a293fb030c09f49df870e01c48af49d18d3e1b324ddc65904ed26962609422931719bc072934092e3192c2c28947859e1a1a49ec2d126cd23de90e88888d2b03ec08a42238fb21f020cec0d3251a044a097c971144e23dc4e8869514560b2c1118a2f0e56277c09789bb068645840488a2711ee274434a8a2b044628bc395819d011e277c11c812f13760d0c4a3898b049e068c32482cb0f8a21eca3a8687134a15f42f981bd0c32107449e494783460b2c12a8947037a41a44d249df8d2a28ac47b89d1044628bc39586490596289c2e189fd14661f2c4dd869f13bd27f6324869b13bf1b2c447892190f61a22111c08f0446175411c42238baa067447b89d10d2a28ac49081bd144e0b2c0d189a528ea1f0c3f5822313760d0c047809106ee1cbc50a841f27b21862490c08f0baa489c11c469591ee27440ce929f011e00a400b809128ee251c0ea8239124249d415182a104961a52490c947012217f4127869491ef06740478029002e35ac4ef8a2b28e20b7c83a86930cc223dc11a85a103a923de4fe8a2f134a0f6c1e58093002e009c19289bb11ee03c425b849d01b63fcc0c481291241277e6b589a5144e06744ef8333064a28bc4dd869f032623dc517864f058a0f6c1e58093011e285425a872909363d3484786cd0292519c44749df9ad606740478029002e08d492c81d5032626ec98f835d13bd35ae0ce946b05a60cbc4dd837f06ba064c4ef4a27860a289c4e8925911ee26ec186946c944f0c146b589a528de289c4a34d6b860e51a2513c08f060a08ec2ea8a2f061626ec9cd869584aa262a0cec71b0d2a06744dd8971025f1f2c5198223145e023c11d8239060a0c9419481a313a226941a482bf0caa04ba0cec19d13a21a54047897106fa08ea0cec97106861a5438d808f047608e4182819d0fda0ddc15f82c72059)) (q (ReplayFast.packedGroup 6 0x42ce22c84e8a0e74a7c349865f03a94096135826f039d3d2685891f920013d0e8e086930cc212da034c05329ea008c034923a9bf74a9438147478e8e4a7a6f8c15b029e41ca6f7cf4310ca37ae409938c9b670fbca624db189f2102a6a2c6bf2a2134ae8c68eaf114a44da1d3c067074d34a66958d290575223628683e109691dc6235849e8bcb53549c6401b805a006c078452b82aa056c81f451d81863cca263c47f288a014c049847f227e030ca544433877a171a0ecd153086a40920cdd3c9081d04d6176814f026a47c20bfc7f51e91059633a86770bc9048e14194d0822343946f04003a2ca4564057916500063a643b890ae800735140579165008637ec2038def1bd63a6497c88970ebe1dec3bb852b0a3a475c3b7920900064094a7e8433024601b4a90954122aa291c8599071111a11cc0b181650f22449c11f93550016066c03d81111b61048e74c92f90eee40943b787730ffe1d7c44b8deb1bde17840218383223e0ebc6d9805d03ee01ec9af80d5024645541f9953f27961f4c83884c702de2b32091d2f90eee4824a7e85071d36112c8c140039d32221c8ab875f085e225c28d8ded1be2101c0488053000601b4a908123148e277caa180ea824701b40bf845d22964cf40ec827f02465032001c0cd25f21ddc3b7875f085e225c28e852b0a361dcc44380430706447c6d9805d040207dc03d9527000654b28c1c04301321ddc90494fd0ee61ffc3af842f223e4f2ca9592f080070a0c0014dfb9a8a02bc8b28e9922b616ac97c877b09de171c9a2851d0a561ddc904877323ae21949648def07061d7c2178dfb29fa460c8aa83f72a39460e35b91829bf716ac1c1918f22aa530451990711bf6454a8c7c0cd085e1adc6f58def03460bfc8c1907122a610c40a8849725b61afc35d90d722ba18a4141850b0ece09ec59051838a0e12ca8c0c149298247c242ac1fb10aa4e3a8b2d1811a8a4594021809929861d7c3ba83f1085e203c8c7841325e213cc24b86b7096645f28b2c04323060264a61875f26da1dec3ba83ef25e210bc964880f0826125c27986b7232245942599176a2cb101c0bd91270c0608fc12e872d22ca45fa8c8c4b32259462e1768134a307010ca739133230601b4203817b2296180c8c89165013245ec3ba84fb296146068c08d450086552444394c307e2462aaa4d1811a8a010c8c7918987e2530a8c0cd45080e010c8c48099110e530c3af936d0eea0fbc9789131101e46040368413015e05ec8a584f3092e0edc8bc83a508f217e4276518980864624aa49183a306552e1f794c2aa9302bc0bd8eab29ce44ccaa3d2cb224d201e1ab8327100d54b63ff91a12796108407d81150f061e14422921d24f2157c41c952d08714d7e295805d0ffe0ef41df93cb08424d7a846c47f211955162398790819f033c03d553f87e652e2a9ec203228920ce381883309fd3d0e1f88f428b6b015c8a545b38b6616d2a9bc115102e2a32a87c5930c25539e021936da6da222a6a2c0ab1a8953061fb94b89a8b35147975425818a10fa9f5c50708f221ca8b2c50708f254f28b1c2ed276d452e202817b014d35160558d449e8716ac2f34829a3ea20a47a1502d81ee4ea2266c44b02c613327a1c46f086a05342504e21a62613c2040c0810815353e12285b7033245926a4c529298135166a283f11e8a54e47a18d491e7a38847a08d4f09de180c4098f471e5713ec2094d499a8a0fc47a28d4507da0fbc1f58f212a7e3cfa6a2d539007a3d0c207880f1026203495787af0fea4b2443294290722195c28e8d491a893c96412878b205935266a49539007a3d0c207880f255e4fac6a7cf411e7a180c7a386bf243d3526a9c8f431a9e3c9401e840f101e1fd41c8851d2852195c406881310ca4b243d792af1a8b0e0c6a28d4922963d12792c03d081e203c3fa83912852195c408876f101a1ffc1c185e11e4a008402b9547216601f49e5839b03ee35146a48ef108425094a5c4f25880e12ec207880d00ea0e0c7928f212a42291c85994e71de13c962f0803d081e203c3fa83910a3a50a432b880d0ffe4fac1c1805d27960e6c6a28d490842458a6a7cf432a7200f4207880f0fea0e4428e94290cae204c43292c90f5e4abc40683832a6e551caa28f251a9e10040bd850708f2449c276823f0df639747a24f259e4a3cac202817b0a0e11e42d5950f014d551e0368f20aa8b54e420795371e42550479f55438246046c451c24911455506203953f82f6141c23c91272a7b17dc2765537901a1ffc9e595371e7d488643892212059208602e803d104201f26a7cd4f2a3a3d3aa9dc0fb107120869e5839b28ea03ec4105539815e388aa9bc44b1d3542ce0b790b2aa6b262c1478669096554ce0f38216aa630d641bf4d519aa2353495f552f86b20932a96c5ab146554ae35b84b2a6bf0e0c3ff87d3284a0e6a834c02d27c11ff62d583f507811dc601e91dd0a5e07ec3fe90690ee24d7aa69c28300a203b4078810f005a01fc0fa94d2aa174b24a85552986ba1c5aa93c07b00fa043c0fa940ca2c71ebc2d89357270211c48b1552589ea102c25c880ea59f0f9423f92cf096d548e9ab880ea9b316c4a6c552187460ea42b383b6aa3f15c41d4551da906452a410c839104221c2a8dc3b7182154669af81aaaa2f068428c520b896a10bc35b94292416) (ReplayFast.packedGroup 6 0x42c90d4dfd80aa37f29b7c5c326dd4b0698a92c0a83b0fdca1e535187b24d429ecc6ad07bd4ed623c93b4a723130486d52bba576103a9c4c0490a52463a9bdc03b03f601f22b6c1a10ada1462992c3ed26f540ae2f9902aa5c70bfc86d521b89b2472a8e9c63f019546fe94f80e88c8717dc1b387128c5718ac32194e886cb0d9412951b38e3a1c8c66b5199a2fe443c21a9034a30f0b6ca98516580965142878c6e125c51c2620185fb0e121862794c2e9276d3c2600180b89dd71214049838727b13b6e0a891388a2f07b428b85769c2703dca19941c9c2309dc0ae87990f9137963a885970d21378e06994349bbb1caca7b47a984ea1ea41024dab8586036413c4da98b2e27aa6d0c6770a26540a315c62b22c9190e3218633087d362e52f8aa1061a2a426b0c0530506075a6a9cf091db605347754d519aa245fc27a915c9aa313dc27c91529a9b461c8aa84fb22ed14662dd85189a9701741f6932d081d136e02693250119135626d84d507bd1ece0a7809c820f10a408380ca8f27198434943b98f261ecc1dc4d49a71251ba69cc3c9078e0d7469ac3570d6934be03684010749015602a8dbe9a4f024420390f120393476319864304d609c421f80f08b6b4e3440794c30f5e00148e144c58096474a0d2c6ed096503ce1358271009e03a202ad56b1c1a015407984c50b6a146c07982ab053e014c2a2821b1ade0694a2c8d53293a37922dac2ab053e09bc13585b500a634940eb81f5043608c468e8d0f008602643bd92c904b609142fe8d2e9a3b00f44338d1d1ac234fc6d9928f1a9a378c02b823f22953476a2c85fd2ac235322dac0f3098b16d46d58d15007a131469b94c307e217f46d645b581e6012426285b529864db404c83bd07e20fbc3bd91d722da08fc68e8d271ade1fec7084d1d9ac2378c6d08d1d2296015c9474d278bfa35cc70987fb82f6449a2dacd0f1aa607ec6a682450bfa3552262c0f3233202ac217838f241220449c68d730bfa35ba079c2ab053e09ac138857d043613142da8d251a4e34c48cc842f1a6a013c0749429021e1fec07987a51ab2002c8df4d3590423452693d2d91ab13496137826b00a607522dac4c505560a7c2be821b081219043198551034a02e2262c2ab053e15f410d826f04d602ac262805324a2073a262c57d0c8218cc2a884c51a6e345410191eb1b664a3c11f85b51b511316155829f0afa086c204852903fa546a02ad56b1c1a1314155829f0afa086c02a81a501563564410c1fd1a910696137826b00a208c40e7405580aa06946aa8d0f271634fc4108d30834b01540d28ddd298620841f88d7280ab01546918d2505560a7c2be821b040637746938d57224e05ec6d98d8a9a4f0694691826b01321ddc3b7920900fe0e3c06a80d915c134962dc81a505560aa411f824b012247ac68991f91a4a3774a6183e3070e0fbc9c88d2680ab0694155829f0afa086c6878d330406219c69f8d3128b201b402a8d35047e353269ac26d203a058c0b78d351e52352c6a88d391c1708bcab34d5185da052c5714d4d84b61edc3dc92c90f5e1dbc409807d081e002c8d944c59ad255ac7068e0b1aa20694055921b1bba0aac154824d070609bc1358d551a1e354c69f83f1271a151412285b710ce203c409880d078207d443287ff03aa17a4a5e8015098a452c6a6521b834a3774ab84d519aa23d3e0558d689aa3208469881a5109b46246b94821834a0aac154806d049a449c8a5882101321dd4407840f271a0fbc709482182de0e0c155829f1aaa3d3c6a88d3524364e320d2c03d008e344a067c3ed081e203c3fa838f0722195c408876f101a1ffc1c1805d10ce51bc9e59475059a208443881e108a221349268765034a033c08a55719a1e34fc8b08d369c17382c7064ddd80864db46ee4e0b8bfa382aab7c1fb23d95166048826f04e20e1ca2c556d8b720f8c9c8556b815e35a20efc2c303bd55a602094c2aacf09b413586ed067d55960cc81fb2ac7470c12287ad04b536960fd8da4aac309146b9555f845e0ce2aaec5770bf5556e1898becaab300e41018866aaaf34bc0fd8dac9b4334740fd8da0aaab0f8c97e516984de09c41c3916896572d1c1878b2aaaa719544e84a1584662852a23c47f020945ce021809d22e61dcc00791af288d554607582d701e1553e0ff807eaa9b00349eb554986d2449aaa1c5472431550601b83f5298554fe01b9188a9f753ec40655358b56485aa96ce93253554ae16b95348dd70f8c375508d85d24232a93c14920e1486e2db921aa53325740d3897289a34a64268547f834e289a8eed47f23b93d3e1f883ef1e9d54860a490549fd73fac0a7815b1fe5206e07d881aaa3b069c85e550986c20c0a375c6ed29011b6e36d86ea8f132d045b5872116d918d631a8788a9fb0c5458254eb8876031407554b38506014ca5954d5877e08a2a68c48509cd52ce1c8838f0a3610bca8454b187da1032a54c02d028152261f68eb9881a0fe6407877525f10ece1fc948907653ad632e86f29d633ae475884f91d691be637c8140a88b012ca7580f104e20aea990c4f9257120b6021815b105a4c829e4ca8d01f6205a9afc78b02294c8636193209ac735846b18644902f205c08a4e058a06381291dc0c301d147c624084f0a3230eac1d1518fa9660e428c1c6ed07c6177a8b2c637087d)))) (q (q (q (ReplayFast.packedGroup 6 0x1ef41629353144e21dc43c87c30d462f54606833b17b51a8e38d80ad06fa1d0c6da86a318622f6c5ee46a38d4651743d6c7ad04b11ef638d80ad181625343de8c2d06fa1d0c444869f1b6a30bc95286a3254e494c12c94c10f691fae136826b0ea22f3a3f0c57d0e3609b413587dd0fc221ec44993530f7a1d443a28bce8f7b302c3a6871b18162bc46168753293a126c610449184d62fbc1be87bd1b690c7e2be826d04d60db418f8bed09222f3a3dec2ab055209ac122824d17bd12461a1871b0e8a2fcc16583770fda21ec346431f86da15f402a871b057e2e3c1a183770fda1fa43f587c510f61f64952886326a6124435b87370e8a171c4a68c2f10a64ec4a5d831e8923015438d80ad05560aa414f82ad04da09ac19d8db507e212443de949d288e25445798d8f025a4e12248c5c309221a7ca3c8bdb254e053456e449192a22bcc61693850e9e12446114bdb8caa09d40d18236971f0db4136826b0afa2e3c5e7c33b1b5d2e3e15f871b0e6e1d146028c01171e4e92320c26d04d61904184955a8c8309b41358ae1060e2b8a2a6c26d04d61d346018bf5061a2bca130c0ad0c7a0aac154829f0e2618542e180551c06381c126824504c22f3c6d1822f06fe190486b4261815a0aac154824528ba09345e78beb23ce17543da8be90e420962056c0ad0c02170c02a826101563592056c2610a9a37f40568d708c830dd45f1454d84c23d3c2a680ab1add153668a8d0d1e9e098414f82ab0436153402894ec8a9b0a7c155821b1a5218cc320854d18220ec49ef8bdb013e51649cc4c11a7be304268ac0b504c13436059826184c235a2293c099271e010c6ce42619e9e09842e186010bfe01547038df9015e34b42e180550a4e350a5e8c7b70f5e45b2293c5c300aa09b41358dbb0f46216c6d1836d06ea435c117833684c33d3c70680b10c321c6c05786410c66152cad1829f0556086c001826129ea00d46dd8d3b26da3464a6191eb07de08fc3fd8dc684c30a7c155821b04c209b41358d2904722f4c5ed8bd10a4e345469b8d0d23d6216c121928f057e0c1c9bc55a380063732696c0551a4218046964d29a9ee0aac154829f055a34a40fe8d14aad70144a7a4f4f8bfa1814ab58f4f017256860018dbeab3f00dca61536d9a3234ec6dd8db7006e4db2acecd31000634eaacdc4e506d2042c38a863b08cd56661a880f72461565e26f8df6ab2b32fc0948bc0aa330e2c2a886090aa549ee1c483c5096a111a93cc6b526453fae1ae871499bb1abc8e64cdb9dda3c4c0a68edc983b01347f5487fa4f621fc24e849919c521fe66e849b19b510de43f8879108249e429c8625086d306ea8c825e95d3307460d849b092e2ba260ecc1d184612645794c1b98362baa10bc3db07aa00ca0f2c1e5042d3fae1038feaab270fbc95d5591a0fa3fc40ab9464ab1f563c0a8814d1dd1563e7a68149207d0f761e583dd0bbd519677094651e7952b61e283d70bbd0f461e89521295a13b28f6c24523d956361e583c503c920ce34d84c306aa20ca179c34d05e5562e261835524a53ec67d884fe91d323a44758032aafb562cabe8b70ab17562c576857f15dd562e2c1858516dd515e1e69456840b0b3c0ee8204ab131ca438f8b7aab0315f42bb8c12912b225418f4b51ab022d425b2cb6916ca161457555878b8608da60dcc1b093a308aac2c3111e15560e394917eaa430f0c1e384ec9bff37fc86d4d51a1c6436c27c90d69a9b35446a64b7d8e462df2a8fcb6916d61c745b64f4b80e20ffca8f40bb8176157a47bc49711ee1b3a785c72921c53bde77b8f0b02a63d2a7f5c19f03a53b661e283d50961354e76c8d531fd6055ca904d539db2354a845c14f02b6422a5aacb4f16aa1ca45ab51138992508a07ed11301fa437a889c6c30d82444a93dcb4b16ae125c5a74ed9ab0649ec76c81531dc549ee0a5927aab0705547f54c258e3a3092ac0cae70b0a2d52abfc4fb21b155f65ba858115e12cee5988b370e462ceaabdc49d093627ea0f4c39f262507960f481e486cb079c05283648d471a8c9528245277955e623584f523c145960909164aaef17dc12655758b820f7aa58c5f3224d4c9611881d29e4b0fb401e805d29624c94407880d10221fd43ff876f071e4f2c03e843101f60b347928452a5a700f496992f8aae706f414641e583ca00caab8c4ab088126ee18680d31375559e1f184790dc212d29a1c3832685478621a91e0a3ab024420391d4aaa70b7c7a153498c9e4d4c9a48878aa3300ec3db87b90f421dbca8c54e3aaa6538c737555383fa07ec7594cd7a12a0bb482344d999520c1c66b446589b21192a8dc63f0c72122a9bec62d0c72154a995c2af054208526b5c03d1ad51e9e9b887a72375172e36b85cb0dce4caa934c17702fa53a2631c0b3075d207607d881c98b3092480e4c5787ce08cc9be48518cd6111c31f8850851b0b541464b9184d60b5415d4b8fa4d24d4a5c6cb8d18ae2e3c2648c62971b31645c684bf1721316626084c318b11dae1c2805d0ed5540e407888aa38f00ec8e354f783f6538e10190bca3671c948d950f187c643c2a4ec30f2aa515a61048568a90f024ca4347ef86861fba9dac507276915b62a0856ca8a302b40014de585be37929a5c0c3269536ae32d8daaa7d705f49f5544980c6538aa1ec6610d8d50d62029448a437) (ReplayFast.packedGroup 6 0xca29dc6bf09f631fa115c657299a144c29a8841045514de29b861b0a75319e1878af6988f311c633401b8506006c6164c7fa5e24ada1b1c363060531f663e814918fe397a35ec50f0d7934360c7808c98ff3434a938d0d029231fc68780031eed343e0a4905c98ff05540a4815720ba31fc0578f6e98ff00fc63f4d0d829231f405b8e5e98fb052463e80b11eed31f663e95269a0752bc25a4cd98d0219fc1d04c7d82ae05540bf8149007e31f482e8c7fa93e1bb463f935b096531fe279907f07de4ada63ec1491eee1024001905c98e7340c682872b19b1055e0a4815720f931b681881511fe131a60018f6098cb036c13b4c4798ca311c38e8c4498cb1c943908c6498cf31a4624872b18cd30ee16982db03a930de09687d298634c3c9094c2f982208bca564c2d845e358236ec667087d1b4636886dd2645098611880f91e7209844ec4c118db21ba49914bd197a2096a402c03d26c108ae3d785b7048a05941e085e908461a84402826704ca08aa607c669051d303605e846f086a47d43f987f9235e1e048ef93d098170abc150821a958b2b1417d8af8980b078c2f1886897ef036413180fb05a219cc0ee829d0fae48c43b288830f82045c9d981ff1b552fd61a692a702d21e7c3ef475d868a1d725f7c7f92412477c408924b093d2fae27a92b497d3019c1d5808c82ff05fc8624be38f5e51724fed2cb0ff5200627a92b682ff3e645f48f0702fe43645f58be323f210040369053201649fc0b79249267e27f20bfcbe91e0e00f40bf954b21b505fe7cc8be91e0e2fbc1f180911d36141c23c844b02fe2004407938d21c2555475190ce97df10240014be39f3210245f14beb88123e645f5905317c72f8c0014beba19e2fa478391f92912402c27a92e297d302ac7cc4be381563c1c76d8775101e50e486d888b219e1fec9c6823f21c247ac2fe90dc97bb1cfc3894bdb8d3e0bca5eac2db03ce08521fdc3fb082e0f7a5e7c0a524b52dee5e78b7b0e4e2da25e7c7250e5e2db2282c5052acd15c60388571074908961228224971f4e34926946e944f16c46fa4833892e1c7c41949b781f614442469536895b034c08a9263284110e624d831901b610e2254c4ad095125461688649136d2536165939e92730b2c326889f99ce48dc94b429981aa1cac3ae82992751225616f869090bb0d746fb484d8caa0c5413a483f8cc2519a40ccdab246e3052405c0fb02311fae26483552226494c411889e8e771cec198837e8363198c0d847e18c961a2a08bc0fb022d194e2128c368873194c13b87c90ece206444984390c421b323dec3f11da91e9e255843e8d4716dc1fa880a8c8301546f6463d89a6472a2a6c06d0802529a293c4050a0e05ec986427184e254421e9c5812a3909c62778dea80e735a4058807284c31c744f040f38c92081438e87ab1106251a039c0731bd902b62ea871d13b901ce07981f5015a0aac14f80550b86184ca8785a304c2085403982711a5e170c00180ab26d909c66888d5d007a153402b93ff1aae0e941c3805307a64b5a039c0ad01e601542e186150c26543c2cd85a10b4609842be871b05560a7c10a81f5055a149c0478051299218f413880ab00e509c6028808f034609bc136826b04e206fc4ce89b113e2289c18688e88c7b0e1c69792d700ae344401c854d80fa1dbc6b988112719149e2938d2f1a6200fc4264527a6da149c02394e72312379a293cd0f1a7e00e4433434f89de4d12130c1f50422098405780b31a620154293877b09de1532130cdad04c201040598d5484c3374402a852f0f4d03ce05680f31bda01542e18261069e35cc0018dd0869f18f402a8d5d0c82011ca6f851b069d190602a8d5d263a356231ec0550b8656822a6cd59268e35721a7c04d29e909860568ded04c20d3c6888d7303f60154a9f938d101e4abc9a2851b1a6255ac6ac4491908e20fc29c434f815a37b40798261069e3694691434f80aa170c0018dd1069e55ac028851b28b254d46db434f80aa170c0018d1900724624ace431f86ea0972079cded015a01542e1861504c2184c18f93fb0afa1c6c15582a904da09ac1a78491292203cc0c680ab04a615340d18d250b2e1664ab08c6d18fa31fc6398307144d1536ac380548923131405680550b861854130826d04d6124411e8641186a1d3461d4491898a09ac138805301e210bc2488d0f0ebe3462248c0550b8656743af953f1ba10d3e02a85c31b1a35f42d5834f0b8e171435b851b187608ec059956b1a2607ec6bd434fa88e35dc42e92fb20d634cc0558d56863f361c1a78491063e13142a69556898b09ac13884c48a9b0154320863d0d6e1534a8846419b2e07ec68b463d84da09ac1be833a8a9b217497d85271a8d124602a863d0c66170c18286f7063e30ec11e834f809e347218fc0531a39098613080ad1bda01542e1861300aa0d3c2d8831e869f09b41358641242a15341a7830f06222b821a7c26d04d62fb418c8ae2863f15f438d826d04d60c7c1a78bf717da2b8c3a187510e9a1d4c6028c0118062fec34d864f26a6126c41a434f863e15f402a871b015a12443f087bd0fd61a8c1a5834f04b21edc3d7889518161d0c6174895a2da289a3dec71b0d6e1d3439b87450b8e24e46078c0b10a64ec49a994bb11291a8e18f80ad09221f842be80550b861c6c136826b0fd6)) (q (ReplayFast.packedGroup 6 0x18945ef4a7589d20f7c1c393128f3f1a9435686af0c5a18ec2fb85f510be1c341ef8aab096a00bc00e846701d249ec3cf89231a9a268c48f88c31312282c4fd834d17ed248e30080b504751e7e4a9894515d2560a06fc35d0e8642d468a926f06fe0a8c04286390d5e1ab42ba86a5031a062479c82bd0326498406f8cbd0f3e17d442f83df146e252c514858512451e7e1ae87431a2a498485a8193031a06241bf82bd24de3ce415180850c721abc3568575197a037c3529529097622e42eb8a750c2e15f449183df09c610141298a850f3e2a0c5ba8abf19f22a4e06993c0950b2e7454a8bf095071e7c8718a8315661ca45604a838f3e2a0c3948bc516ed2a0e5df8c1f190633145b34a75883a0fec609892391fa28dc51d88c5134e0c445e248b98c2a184420e85a68aeb17bc9d0857b070e0ff41ef83fb047b175c30a40df86ba1d0c68a90b5031a062479c837f057a0a8c0c9926101be32f42f7858b0ae9037e2e880850d4a1ab4357835d0e86345485a926f031a062479c837f057a0a8c0c9926101be54a430886150afa162c05880b507f6094c11e8a371246252c46289a70346332a06fc1430bde217c91284b511fa28dc51d831114e902161ae87431a2a42d40c681891e720dfc15e819324c20db438a86430e2612ec9df85ef10be021465e8a830a3617449278e8901be22e467f8cab16ea2afc5e48d0b09361e7c32a812901a6384245cc8b914ea0c441878b2494eb438c86f86bf0e5241545df812916cd22e65bb8bcb19123314560479f861a0c3c5bb40df983e2fc46158ac314e902161ae87431a2a42d4937818d03123ce4321871310be1c541bf82bd0326498404280df0ba2493c92f8bf904f232c40f086770b061e7c64547e1a4ca1a2a3cfc79f154229543ddca9315511e7e13180f7276610cc43b80d32b322c22312c0d308674ecc931811484f32e5c5d58acb14de2eb42c183191789037e2f0827901be2e5c5d58ba7159629bc43881a7108e1f0c6f140df81be078433b85e10866331c64a8aa718f621c413180f70f3d10ce2f08433192221c432595008867178413184330c491e7e1a891d08c4b078433b85e115462a1c45c887106a2489442784df0fae03fc54f443384c6078433b93b310ee2114acc887118ed09e633b8b8114fe30045fe8bed17c2193c2bf826303c65664a7f40df8b061604663409f8092066a042c35d0e86345485a926f031a062479c86430e26217c2f685ef0bc21c549df84bb06fe0af415182a50326498433e86fb00e60db43f08433013e17f42ea85d11d120214991922509be337413c95170c4a538a042c7151e72190c389885f0baa3a242e885fd0c0217843f085ef097601cc338808501be1896059823481bf17f42f785e129c609e4acb80de84f307843dd82792afa160c684849b19f509e61a682650cee2a1455d80f70fae0a7442788250f3e157c0b486250252114c5af40858ce2191c74481e10bc24efc33e81a3260609e426f87bb157a503c80e80b900ea02140ea802d1e66354c591957d16661ea255ecc13231a42040948b5484f3100c27480dfa5fa376204fc36d0df61d0c1ae8d1524c242d40c9818d06fe0af432187130e2a12ec93781891e724efc2f087e10866217c33e8073047608dc05a809f01be18649fb853f04f2489401893230a8e30ea13cc57d034607841a682650cee12ec33e84df19ba1eec3238547150a2aec07b92310f8209e413a80d316652aee55e8a6115622aec549c7290632438a542ca9314fb0d34132867701ee1f5c14e884f104a1e7c2af81690c4a04a42298b1e8f77078433b8871109e50cc07b80ff0f762a3a42fc0a10bae08ea3ddc871108a21dc42387c30b02069c32c8275061a4ecc5324433869a099433b885f0f7610cc5788be7150a078c07b91b9137510ce1a682650cee15fc2198a4d15be03dc0f18c7088670c3409490e320ae097c2fe86050f6e4b2486f90d7255e204c209840f0e5210ca42fcae114fa2fcc5768bde8f772b0c871825f0f762dfc42f8af118422a1439881290936344a5bfca7515d62a045f28aed83c649aa561c30d061e2bcc9278aec94eb438c394825f0f6e4abc2e490df0baa174461447e18fc22b0c5c48b7f170629a418690e3178a1ca42bf8b8b249e2e123f0c7e1170e29d45e08a79178e2b6406985d1249e0c345e6849b184e51e253ac64f0b0629d45698bbd14e60c342e8924f01a6438c86f8bc304ee1afc613c7c90f32058404a823a94eb29d456a924f15b72b6c9ee8f0a94eb0c348718729178a29d49278a7a978b193c0698b9ba5124eca5c3cb9f17322e6c564924f157356145d047e18b0221c442388450f8621dc55c87e1173d2ae632c81a704ea0c349d98ad895071c4c2f78715277e12ec3218cbd15062f245c38b9d15ae2f142c281a728092a0e55c8aef17e22a0c61380d3137603dc91e4ab9952a321c6838ab9190a33145b74c87869a099468b8c8716ea2afc0ee830d025226ec07b8d912371345e0d38585199650145314ccb8ce60d3413280f7280a2c4c0ee8c71a6b24eca54acc7119562c9454a8cc583ba49aa65ecd1719262a946648b3517fe32f407b864f01a612b408a87290f0a332c3e186a5249e09e40d38cc49a2f3ce45d44d1585a60cbc1bf4d1381a6195418c8e109a231064687c599075931fe28b85770716) (ReplayFast.packedGroup 6 0xccc06f8189025a15d2190c35d0e86345403b8305064a0ccc06f8189025a050c1bd8193031a1bec1b6842f09660c8448e8a7317322f0c06a82c3093a51e43e184fd172a15d632186ad087113f66c482650cfa01cc11f82450ec240f47b180f50bea4c9c053432184ca04a41908a91156e036c24e8ff2864303547f98ff91af2127465487330586196c453827706421f0412f862504b904b60a1819306ba1d0c0c6836d005e00741e280e9096a15d4a9487130c5a1a6493d812d1186247c47a8a2113f60354094957b1fe504b625d83c5096a007401780e90702050c3d48639047e217c24c8885125622c4488865501aa0b0ca3c903d1fe61f243b3812d04ba20dc44987b509fa4f5c3674885893249b409488b701aa3fca42fc919117e1e7e094879e8c730f1425a801d005e03a401281432296217c31c89188f5322ac99488e1120a23bc1618ce701b248dca3c4575878a12d400e802f01d200940a182650bc217bc2fb901d0aea1ea442f88fd11564ca447088dd0cee078c1a680f7058646dc673485f89323d8c3ddc0db01aa22da3d4c575003a00bc07487a91256234c45889190d3e49ec0428661124d1ea600e802f01d218e447e88ab11c22374477867703c60b0c93d8a830cc219ac4278901277623e231cc3c5096a007401780e902523d5c31c88cb09363de231cc0d31356267c34f927b010a19844d4457584ca230c50c891f134623d4510898901ee19dc0f1834d0586034c219d1b928f109e646a88e1034e23e211ec659034e1ea206fc18900ee0ccc192830506ba1d0c68a80df047a09e464a89bf17562cdc66689bd04c60b0c07b80d328f21f043e48765022601d421986390d5e1ab421c8c7b053633242f793a10aea0fec0f88615229608cc05c44398e8617dca9483fb0c2a175c99c824e8867190c3898c7b0bde332414dc6770f7509e611e835d0e86063403b8333064a0c1468a819304f20a6c323862d0cc2197c3218713096603b42f0843908662c5c64b8c8f191a126c311c0d5206110ce03b8325060a10cc311885f0f821f24422876510d2078c6738c7490bf0b0c13b929701a62cba311c7430afa41d2219c2c304c619dc65b8c77252e078c21944398cc212cc5cb8ba515962eb424d80d320610a6e3a182df0d2509e616f874306ba1a4c323862d0cc21c4c2f78c93175232e4161889e847b01dc192835d0e86063468a80df154e0ccc0c9823d15522954550849b151612cc0768a9d01b640c211ec2df0f25037e1ae8743031a01dc1998325060a345413c87150c861c4c25d85e10bde064c11e8a8b14aa2aa45438aa515420b1439481e3153612b453f80df0b0610e211ec30505a20a6c2568b2d047a03dc5d1423d85a208f464b8c8f0c921ca424d8fb10d110a6e339829b17da2e5c58b8c9718d6324c64780f70c9207741a8858301be1ca43118835a6b21a1a14dc67304c60a6c59c8b3515962cc45718b09150a160c394959910ee4d4a14dc64f04c619cc06982770f820a6c5ff8b8117c21eee0f195988537193c06982770f82098c339829b175231e4312c1dd2b3110e630f93532a0a157a13cc077064a0d743a18d1504f20b141688a8a84f3064c13c429b8c9e034c2c18b9a81bf0a6c53780df154909e603b8305064a0ccc1ae87431a2a10e46478b31174a09e455044ad8116168ca04822f24b910e634c862d0c760c1421c8b171672295439489512842123424b8879165e1f0ca3c80cd088d10e634c862d0c760a6c5458aa90c9e1ca424d84390d9a2a7444787c528f203342224433ab321f0214dc085175a325c13cc0f7047b193c94340df81be29fc5458aa90b06193c394849b106a1a1a06fc0f70536325c042c7290936254203bc35d0e8634541b6837f24c242d40c9818d03120a8c15e8f39010a1abc352814301be08f403b8279095a323c5988bfb1542034c2c180f7086512b633b84ad162e2ce452a8ae304c6193c39481e10b061a1c43b95992aee2c22256c4ad0f762a2a13cc279170112b607b829b17da325c2c186490e521a2c87188810eca04540a590868537034c25684330e52160c60140778cee32545538c01197e2eac59b8ccd04c6034c0f080f709360c64a3c87c10f9256643b2879904ba044c0b087b700ee4b4211ec0df010a1a9435686af06ba1d0c68a90b524de06340c48f3906fe0af40c99261047a0a6ca9485f510be0f7c25a8a1d1246353214dc6af02861a94356869909761c3414d888d016a0fec017801d120203a46a9429b8cee050c30a86170b8617442eb857d096a0a6c5788ad916e22c9c53281e1034e144c32c8a83108614d214dc62505362f04aca8ab50f3f03dc5fa462586220c34656429ba1c6435c44284fb02522f1c5cf8a79179a19644dd93e30d9d08f606f835d0e8642d468a926f06fe0a8c04286af0d5a1a9431d818d03120af415281930f3e54a414d841704790a6e25d8f39028629d420a84e3080a185430b82530ba215f414d86251526438c54a8a730e5229ea54ac1291edd2a4e188830d1531221687190d709f64152312ca4d14c2299c52981a7061e221214dc2650cee0a6c3128adb069a03dc542923110ee1a2c9d9864b16452a160f081e315bd2a0e07b94328c4b19dc5888ad31642078cacc887727650a6e14d926b0c4a2e645db830d1525189655c830d17890a6e14d81e103c6))) (q (q (ReplayFast.packedGroup 6 0x1ca407a88348a3301cc33e85f70bea138c32380a10bda17bc13282c30a32186c05c860107f6236c467863911f5186e2f685f70bde099403a80b70e12175c91288db119e23ec2b1c0f705b30a6c16c4519858601cc33e85f70bea138c27486470c6202842f785e104ca15f430283e9017201d4452931301ea1f845ba8b1515b219dc0f1829b15061e0c4278ce710d22d743358b7089c74cbc05343e98c0a17f4050866109661ab41f492248873191c2f685f70bde17845648a53160e237c59281e307f6489433b85d70e1215f40e58a830482213c59388690b2e2c8a0e5c2d1059a2c9ca3b8ae0825f0d743a18d1500ee0c14192833301be0624096827b014217dc2f785e1032606340e58feb0d3204bc21c9225082e18642be84e31592294c5838b250a320b441668b2725522b8228cc67703c62a0c427855f10d2186c59182411bca2c9a271c7430c3215f42fb85ef0312037c0c6807706661a4c2718ad71626298c161824116ea167c5a9424184ca19cc345887704825662271c07706661a4c3a186191fd618ec2fb85e10312037c0c6830525ba15f413284e314a2292c1a581e30a320b141608a652552293228cc67704ea1f0442292310ac603d407f839508ce2972271c57d058609d43e087c3108a21e434584e303c60a6c4348ad91bca2b52271cb150b3e2c2a21cc18901be09941ae8743031a01dc19983051a2a22a446f88db119e23ec11c82c30d26068c14d9334825f17bc3a185c30ba2175c2fe9225112a237c48188fb11fe49cc097857f2691072e1ae87431a2a01dc18283250666037c0c4812d04f602842fa85ed0bee17bc0c9818d0cfa01cc38684e90872109432281cb0ba2175c28c80292449072e0e582388143023c0509224839714fca8b8709039622341fd8851004e03a221cc189032609ec2f685f70bde059c1ae87431a2a01dc18283250666037c096818d096603b421c84e30c0a1ab491280a107d11d8629f82388d5b023c45488df119e23b411c80f703462062271c4b3112a1c241fd88ed24e6466221cc4b30bde1d0c2e885d70bfa489444a812f11f6281447f92730afe465213dc16706ba1d0c68a8077060a0c9419980df031204b40c695290e2612ec31d862d0d321ab413d88a914ce294c52583fb0caa18542e185d7293e0f7c2718a5d087e10e452d427b86ba1d0c38986ad0d3218b431d95290976059c68a8077060a0c9419980df031204b413d8ac91652237c1fd86150b8617442eb949f16460f7c32884e3163e10e421f8b1c887323dca11427b8e860d7468a8077060a0c9419980df031204b4a9487130c7618b435684390ec21a4c13d476189760c1458388db07f618542eb949f07be138c58793c1019a03642238b0c88730d743a18d1500ee0c14192833301be0624096926708711a4e32c86550c9e2dcc6f28b7884f70d743a187130d5a18b431d95290976345403b8305064a0ccc06f8189025a06343498027002e233c07480f704f61e0c673832111d91a4e16184bb060a0fec30a85d70466527c1ef84e3080a02e403a869302321aa407d8ad08d270b0c3c187850f864a5c13b80cd088e2b3c2bac0f704f70d2c0b5c79b02d5059e1ae87431a2a01dc18283250666037c0c4812d06f6064c0c6816711e6297c5698b6b164213f41618655162209ec06680d90aea2d6a31cc29b0c4b1f04a3e4575962223cc3c98b690ce60c8438a871319da17bc2f684170bae2d9c38481e30afa384a190c63b0c5a111213dc2c3069a03dc13285550f821e6c14d8b67274207a625d816a82cf01dc1bd819303120d743a1818d06660c1468a867d00e60c8406680ed02ce24745398b99178613f416185550f921d9434a8bb7084a045407a82bb2626449c5d780ed084a4c4c038841d095a07a49f68e9303e5059e1ae8743031a345403b8321019a064c06f8333060a0d34094827b156e32a407b85750f3a059a2bac2c30f8a09dc4dd864f19fa36a4680427b81be04a41ae8743031a345403b832101da03340c9830517b61f743e2857515221954a3c827b058a189455a45758f8a037c34f834d06ba1d0c68a8077019a0c141bd819304ca03dc5fa84bb1fd64e84a94862d0bee15546528c6f03c61f3c3498ca68aab0b0ca3c43218326037c03b8333060a0d743a18d15064215d431c8555194233d416180d30caa2f6c11182768c73037c2ba812906ba1d0c68a8077060a0c941998189025a050c0c9818d156e1a7c5ed87df0f321e542eb863918fa3fe40ae86bf1fed18e6050815f0c721d823cac8c10e860d749128ced2a521ab425d83df17ea138c07f8aae8ec302842eb8ef88c4b19846f292a91562069c540455581be15d4094835d0e86345403b8305064a0ccc0c48143032603dc31285550ec21e54a94871309761a645fa47958bee17b46938f568ec3105c05085d707d115563a1835d1a2a01dc182833301be064c0c48325028615d431280f70252034c654869f17ea12ec2aa8fea8c731afc77d46258252123444684b50bae189463e80d302be32a43ca87d917b518966348fec8aeb0c841ae87431a2a01dc182833301be06240c98265031a24745398b9917862ed416180d328f21f0442284fd172a0d2c220888d096a02842eb82390c2a18642f085ef0afa2efc33b81e3246221a407d8bbd2a862eda27ec35d0e86345403b8305064a) (ReplayFast.packedGroup 6 0x1d0c68a8077060a06340c480a110ba137c25d8013019a021405d8ad114964f0456440bb80ee1d0c050885d09be0d7435787130bde021420b818d1a2a004c07680cd0c8612ec1bd80df04ca0ccc182834d0176299c5298a5114c629740b381e301fe10ca05dc0bb01ae2c1c08a82d10f262c9a08ac0f70aea21aa06bc5550f8215d49e08b0e81772ca49e08b62810b0d743a1818d1a2a01dc00980ed019a028442e84bb0666137c1bd81930312037c18280bb010a0d3409480f707d205a4310869f0f3a1e1c40f8453022a0b0c65140858e86217425d84df06ba34540428ba127822eea042c07306ba1d0c42e86af0e2617bc32184bb1a2a1a7c042812d06421e4c5cf40858d3e217425d84df04ca0b0c06b855506961f040428bbf176e19dc0f180fb246102162aa876711261f243cc865506ba1abc389885d0976137c33e93c1093602140b086cf177202542e186610472337429f889481770d743a1818d1a2a01dc00980ed019a028435787130bde190c42e84bb09be064c0c480df04ca0ccc182816b0176072c53988af14d629ec53b849b069619dc0ae812b03e651e43e087c928321e640b0821f006e4ddc97c41f3858a0b0453c92ab14d1057698c815d0f321f7a0e5c1cb01bd02ee06f80bb039704a403b837b01421d0c42e86af0312190c2f684851eed02ee03b837b01421d0c42e86af0312190c2f68333078e3a240c9818d14e629ec24d81cb0176077e0598e3a8397107453840bb86ba1d0c0c681890142217426f86af0e2617bc00980730cfa01dc1bd86430bda34549f680b901d20194a24802d057607cc2568a70802701dc050874310ba0ccc1e38e89090a004c03a80b304f602ea0b5ca8f14da03fc1fd412d973232a409480f70a31035e9e08b9281770d743a180a10d5e190c42e84bb0312037c0c68d1501762c1c5288ac7058603dc1a686a902d61e0a05dc35d0e86028435787130bde217425d818901be063468a80bb15ae2c9453182c30aea04b205dc0df06961d0c050885d09be0d7435787130bde105c25d818904ca063468a81e30176035c52e80ff2402059e1ae8743031a345452982c50a02059a06bc0d70396158a096c7830d51035e07b82c305b102ee5688a4b159203ec0ef4013817601cc33e835d00ee0dec05083cf0e86217426f86af0e2617bc1d085e10312190c2f684bb06660f1c744848508d20f6406f8265031a0c1468a836d017208cc1168709053a1054177821515a2292c56b8ac911a22b1c07d81e30586087c9e0812d017a035c1cb80130261085617784170afa085422a8b2516ee298c16186550aea09043e08b7504ea165c2d08b6f034e2bba22ac57d04ca078c22a8a5314ba03fc28087d7109e21a4530925f14b1140616282c114ca1684526445583c615f422a81cb14f9115607b81e304ca0b0c9004215882e2c1c5288b13161e0b0c07b82151506213c4129382842b076c10a8a84882f19dc33c8b60882b10547e1814d1ebd105620a83ed070a222c407881307824b24110825c882b3d740a68fb487434c541d4429d9eea3dcc7bd83ed070a4d5ca8140bb86ba1d0c05086af0e2617bc0c4807706f6190c2f6885d09760ccc1e38e89090a137c1e7819301be06341828d1506da102420e80b5016e181430083a1017609ec5a78b4d163629645a98b0b0cf24f0416181e31506036441d8b4b0a022d54330889482cf41d4532412d8cf204b205dc0bb159904b614e882308a902ee05d8167025a054472f885b1fe904b6773812d1dd1059e63e814d1df63be4096c6bf176102ee05d8c7d1d9902ee81c8ee31ca2118c80f40a18142499c27e40a18e8601dc1ae8d15060a0c9419980df031204b4050812f02ce0dec0c680bb0bda02e420b84150c3e223430d8569121e24a445680d309363d8a30fd3d919d9186e013801701d117b63a1835d0cfa01cc27185f528a5028611980b5014218522b4c12f031201dc192814301be04a4ac840bb825e059c1ae87431a2a01dc18283250666037c0c4812d0286064c0c680b7016602eca1b86190bde175c25a9225004e005c07490750bda04a40ce849b0c3628e44c981e30ad1186e27b84f520f517b64928929115a1a7c04245698252067424d8a3f24d623220cecff318fa3bca05dc0b300ee02dc097816701be06240c9818d06ba1d0c68a830506660dec05d819c88731e640afc15d18fa057a190ca6d010a2e820cec32502860dec199835d0e8634540ce85d70bfa12d4389821d01da09eea328c7d18d9067633e807300ca18542fa88a50ec2067415d8569047106760ce863b0e1a353422f84b328920c820cec67d0e2a42cc32240bb8afa01d433e86310c8e18b438a8713097617842f785f50bfa229427494cb262603d405d819d04f60fec16887e087f729b41fd8a9884f732b41fd8b9e833b01cca3b859f27b502ee05d82c3033902ee21c85ed069609ec0f182c50582186c09483e902d2187c05d879c8c3729e4a3b8a688bdb29ac1fd8a888a331a7c5fa4439958229dc1fdc69f07d304a45fa427b8696099433b81e324621892097c16706ba1d0c68a8077060a0c9419980df031204b41bd819304ca063433e807304f617bc2fb85ed0bea028409786310c8e18b438a84e90872138c28c88a914ce294453183fb244a0d2c33b81e30172175c384857d07d222945329313058a)) (q (ReplayFast.packedGroup 6 0x941e68189014d22be2ac9108915326544cb871d1321227e1b38dd4910b252c01283cd06b20d741ad893312aa515c05388238bc63eb22acc38b070e15f42ac8885104617544bb889f115216144f690ff127d22a641185cd0baa01cc2ac857d07ae0f141c58031003a00ac1e68387113e1614454867d0d4a181c608924703ae22bc2b9c5ef0ae522be9fa894a915317342ea807303ee22a43928723114e22bc4a58a1911621064a2b861691630b6c018801d05b2075ca9948af87160e1c33f8577182222b6151920491530e2c1c38a3d21fe2552453c38b070e275487f893a913f173403981f707160e1c514867f0ae615dc2f78c1105460abc51a837f0e4a274a411c3870afa0e2c2ac8885113e229c2b986010bde07dc1d68822914f07dc1c38a37147616143948a2913da344450c489f910a15642be81f7113e28dc3b38a3b0e52064c50c489f87160e1c2b9838b070e43fc2f7894f12a61c744aa48858afa0e2c1c388850aee0a8c93a488f92a61c844aa48858ab222142ea8974910b15f42ac81f71476221451e872120ea2752442c559147615f41eb83c5110a275408a80130bbd221691f89a70caa07dc1c48387057e1cb418a8a1920ee457c4628a01252e1f243b2812d141a217e26b845e8fdb19f43c3c6a5264515663c387ed0afa1564a56922b0f2a1074412468393b215fc4e94559910a1fb43c385570afa07dc2ea822f0ab21a0c2bf888f0f2a28c420c872b0c2e227c4e945598fda1e1c2be855910be20943ca484d857e213244fd187216a515a2acc885045e17543f6878703ee18042ac8375113e51dc3ca489f913e51dc520489f883207dca3b8a1d13b21c7c85a8a44911f15fc50b8729146122162be87ed04321e1c42f808b0f2b1e544f4485fa8ee1fb63c3857d006200741c387ed0baa217c2c08583145a27a491f915f03aa0eb42c089ff13d228c41ea83c50832285c25781fd092e428242fc57d070e24fc428c41d07591fb63c389730b0224c23c3c5d10aae1fb42be85510f0d20ee2c189f0906b125c47a482f867e42d23f6c7ed0c0217442be8969104b0e1c04583b0904727c44fa871d13f11fb62ce85cd0ba215f40fb879d0c2d1f1e1228fac8f530a2c4c1479d92f625dc4b48729083225ba3b5c76b12a515661c390c30ab2432a2a8c38b006200749e1865f0aa11e562bf89f08c670a7c31986908ecf1d9c51d478792ee25d42c189308ed724ec395894e8ecf28dc39589d48ec3271c4f8872b13e91d2602e932c8e6b1c34a1f470991ea106c47546f78cd20752356c3d5005e239c18c8c3113b91a764b2830712b9196633f82b3056e19f4970422baa0e21c20fbc1f701560e1c32c910f1f7e3f1c0598e451a963f9c01e83ed1aea0e04433840f1a92066ca4581f503f6203c40686571f264abc3ff86ad27963fa430a842126ae487c2f0869d1b4107de1c38659221e07dc1c08f3b1e5a3b5c1f680af000638ac2e1803d1a963d4c37b81a30bfa103c0cd948b1eaa203c409886504551bde88781f7070e196476b80af1c5600f479d8f2d22c23c02356c031003a151499241f7a21e010c00e802f070e1ab40fb90ad1f7e4e3c057877b0eee3a5c3d2876f0ebe07ec42a937b085e043c00581ab04e60364077902283ef1ab488786591fa602bc00185c30dee42dc0fb8e708def19648878fd3015e4844a738ea48d5b1ab47e986f7070e44da37bc659221e000c88780af1d5e170c0d181f79a96500444b875f1dea1dcc3ba865703ee1ffc4078b8e8d5f19bc22246ad8cb24572354c43527d11a560cc869383f61daa346c387075919660588fd28c73052c0238c0c8c4b19942a54621803a0e240178121289d187e47389af0622277230ec4050122120caba45ed823a46a20e3c1b9038e00ca089c0f7022515d603391908ad33bbc76f814d1e61158e5958307062a2ce22b0caf729fa2bea29fc09308fe555228cc173277d1406076942501d1137e0298283045e54b2256c59d2785126e01e949a88ab1184775931288a70fbc6d84433a05e13dc8144417a07e13e481b415782ae4a4c8094415831605021fdc749112907660ec90f6872f1204a1f434b890650fa190c0551a42350c9698dba85df1a9432e87350de10b66198874d05a654c214ec6ab0ded0a2e4ca872b132109d639b825084831934345421f8cd6486210ac0f7068e48c20f9c6490e521a220f2c2c301a6195418c9284825b03ec60a412b883e1862073ccd303e6327c62a80e7025a05ac5ac8c19061204aa096ccf3062e2d62073cce519a633c40f98c9f01ce220c922872f05960ddc1a28343190232d462a832914561d5487140e799a6339439782cb13f227dc9b38cdf0d121a34325857d19d604b460c831b05aa071407180e703c904b616586890c9633ac346858319de40ac09641f399e23394669872f284233c46698ce5042a2ab40f9872f0596220c922939f03062eca10ac1f30c9e1cbc165942110f21f0c13b80d316b107ce1898b5883970fc4a7c416b866a55ca0b4c64b0d0d059e0de828a825b0954640412b84aa32d45158c80810b03fc260872f129a0b2c3f6887b103e021208ac65f1bc9037e163851303c2069c32c82750f821f1c422884110e2158429a82550b560fd472e882f0b8d035e9fc809a817703ec34a87830f164874441808588a61874344401386ba) (q (ReplayFast.packedGroup 6 0x1ac426b81e10a2626bc4e5853304ca09823c9c025079a1eb44c1471781f2094429bc59f138d03e607c844f045e09441048559217a14dc4cd81a70ba2274a29bc2510ab2373407c8dcf1822277422781f707aa00bc91f832913b226bc47381450e5241844e781290a07062c48a444f84a2259207cc25101f22592102c031003a51a207cc0f9040a08d2130c34d108203fc3e8420584a217544ee826101f208242ac85c303ee00941e681a30392274c29b88430f56140c4c1844f13b21ca410289cf00ea107ca1d80b8889f098491f858f089d140e2ac81a30b86094413081c913a614dc41e88450baa277410481f706e2275443885e1089e432491f86170d86276405691110e524c2c28189ce889f094413081c913a608242ac81a30b8614dc4ea88430f5607d41c3860b253e27642d382cf278a01d41d7437187160e1c2f98fdc84c308240fa8031003a494407c8234841f069c66b40f984a208240fb820f01f2266a107c5d113a6175411881a7041e425207cc2510baa27742e889d30ca208c4104855903ee0e1c07c826113b202b44d7872904ca1a7c4e7837106d21374146959b274217842fe89cb13aa3684877844d22310dc64d783d5005e24540a3861f11ce0a6e094904e84a31c5c3c981f7053609443da859f06e10fa61f48a490e4e28821f4c72d0e4228921b8c9f50e4227e214dc6fb0e2e08240fb83750f2615642fe83e90b1e165c14d872d147628c406f929f13550a6e3c98717041217f41f4859f03ee0dd41b683711442062c14d43718e2e08243c985fd07d2165c2c781f706e2095416385590b860e241c388af1312286450b86430cee078432885130d321ac429989b9107a099442292310ed250bc07a844f2626282a457c7930e2e08242fe83e90b3e07dc1ba836d1f1a0a6e94f81f504b207d41ea801d004a00bc0c78141011a0a6c8d1833a87d307dc1ba825506da0e2c1c387a9233a190c98587670d321ac425d81e10f4e208c460872b07ea135c4df8927141e03fc1f48900904729044e08a210316063c482892b24d6232a3d3c72d0e5e290238bc1f7041209543c9836d10461e9c3d483670bee1c5c30b8509110b2304520872f14411e9e41181f70ab20dd4864820904aa1e4c91f87a70e5a48fc83b888512fe22bc4d14885a47e457c2ac801d005e03bc80a888513f603644614885910a261c457c5f7083e185a442c0d901b622aa411c55903ee0dd486482090f26007401782510f6a48fc3d38721135a457c83b80ef14124a2c46647a792f626ac2e8822f2a3a28c2128c72504a225f23c9c7931b8236fc6084793a18a0dd40fb429b9ce607ec84a4259806200742a281d484130a6c104865d0cf609641eb83c5071600741c4802b079a00bc8e0929f22520a7c17188b31822181c49a8793087e24dc4a080ef060e03648034209853608249d581f70b86156445782590f4e0a6c2ea838b04120e1c2fe8fdd12ee0b2c3928a35147a192c28994110a651e9e2e6829a84b30964457893b0b46271a16ec6670f4d0a6e12c88af03ee0a6c16e47b5948a1c8452042dd84b222bc0fb876b0b3e24fa104c259115e07dc01283cd041224ec49982dd12a6223c39689450bfa3e343d642dd84120b723d6c0a70f8d1e4e33d83d7078a0e2c01583cd0d56181c75a40ad93b202b44f042518e561c942ea8a488413096445781f7041209444c187930b421ea23c9c1f70f26265c33e807318211e4e39285a1132109461048259115e07dc3c982510b421eb2128c025079a19f41288c11014e35723d6c38b070e1eb44f080730bfa433460889d50bc6374a128c5fd04a11eb63d687250baa25da3d6c5d512f909461b482508f27096445781f7004a0f342fe85a10f8e029c14683f514821cbc3928a211f1a29221fac1f711821cac3908f8d14890a360fb89dd13b21c7439489e11f1a273a104c259115e07dc104829a841f277430f86ad04c2266a104c20903ee22bc12c820f078a00742ea80a2841f00941e682350b42208c4b28977051a1cbc392896f12fa3ce48d38961014e1a747ca4209915e0f1400e82090462028a104c20f0412084403985fd0c1602e401283cd070e029c95f8db91a36374c69e95411b790a6e2d185a10ec1096645783d707aa0f141c4829b05b61e4c411825906fe54c415982a906ba0d5c45886b50a7a182c1fa821124b202e21fac23501664caa12cc8af05361e4c411836d07aa0e040178387045e0c940a287ad2136411c44285fd214609142db83f504b2260446e8c370f6922161ac81e7049602bc5ea47ad915e0a6c2fe837906da37544588fad28ba09143d648238b3652b23c9c29b05b622bc018801d0f260dfc1988333142a01cc2fe85cd1822075c6e98d9f23da34f23c9c025079a0d641ae835b014e0e2c1c385fd0baa43344ba897d1046256214dc29b05bb175449842bd80aa36ea14dc8af0ab207dc1c5838712a617f43c9894f0e3a1ca44aa894506ba1c4c38b8f8d0d321ac425d84d7121624dc4a1826501fe221415182bd05ba0b4c2bd88b3126a252c9d9887705360934499488586ba0dfc18283e911a91e4e45789530ab2170c1eb83c50b1e165c16f894b0bbe252428986510a6621044488793110a0dfa3c9c2df060a0c9446a89370d3e1b3c24e87931281231639489ce91831cac3968a1c916f231c39588ba9163) (ReplayFast.packedGroup 6 0x36c4d6432587160e246c083248f5b09e409781f7071600741c4802f13b21e4c3d684ab14061eac4d480f10626036c6c08d7f0fa11eae0fb8279025e27643c984ab140602b41ea838b071200bc13586f1028a26fc18487ab0292231c06a8d810fa31b6c80341498cd209ac1e2838b07120b5c9a082910db651546ca8d81029234f23d5c01d005e1eac07546f18cd21aac19586f08f571e4c1ea802f028a26fc18487ab209e04a43dfc187124d1eb61c486dd015a1bd40fb8279025e27643c9879f0d561e743d5c33512ed1e76501801d005e26a407880db0f391e7e50180ad0dea07dc13c812f13b21e4c00e802f0dde19a44d480f101b61e7419689768f3b0f540178145137e3fb4094818b124d1e4e1ea83c5003a00bc38b8a1d0cfa1a9403993230cce19a425880f1140626a424c877981b6404a095c12b11091cee1c5865f0b2e152a39cc25512891c5e38b8a250e4a287238bc72f0e4e291237bc57313d118463b5861114621cac51646118b36153a2b9c3870b3e156620c83ac8a870e241c3885e8a7b02b4095453392ee24c4392897d27561efa27ec66d0aa50bbe2d289f484f304bc05681f711ce0bbc27e890104f21cb439389051212197435286ee84f313f44808279253e238213cc8f509fa240417780ad07ae0f1400e8389079a00bc1398279115603a429989050dea197422386ef11de0be406c901720263fb423784a30ef220aa299c27309fa2404177812f11ce02b40fb838b07121adc39080fd12120cec88592290d7e198480980d911dd09e627e890105de02b40fb8031003a41dca469467120a197c88585a10d7e075413c90a089fb0bbc09788e7015a07dc395872f0e4a241447a89090dea1ce48d383050cce19a446988ef11c224e4455818f11e90bbe09788e703ee0f541c58389005e13f417789010e5e1c9447a8909095619f48d386a500e623bc0a088d30db64c8c726866911c623841838939031e22aa177c12f11ce13f405681f707160e2433d853311ea1c9c48480730db60bba299c12f11ce13f4a4688ab095623bc017801d01d64a7c47080d9202113f60fb83d5078a00741c4802f120a12dc395890101f320fc94f866101f1113e33384448667063407443259afe1b6a13ac1930969094e018801d0cca1bda097c12f04a302ac7d1420f831a0232097c251015a083c11d8031025e165c00e85a124450946097820f0b3e25a2107c073041e094c0c9837906f6094405681f7071600741c4802f12ee25bc46c87230e5225f44bd867d27261a9439d86db25861bbc0ab866701e1094e10781f704a622c40c9835912ee25bc39182750bee25f213ac7230e5225f413a897a84a722b412983590495094e1078251025e15f405681f712ee25643e38605031206340c980b9121a22d44b7807505a203dc39187290fc225f44bd864724ad09461e2801d0145083e10780ad1f4602ac11d420f83ee064c199801304c1082626e8a42840b0e2c1c38572825f02b409782050c32248c3084205815a49744b4412f815a07dc1ea83c5003a00bc0c4818d03260504102832f066603a425a812f02ae02d430c412f87aa23d4482812f0e3e2422102c0ad041223641e2801d014600bc1ea8141040a055e0ab8cda841300740fb802f01d20cc491f879d0c3108161e2801d005e0f541c484b1096a199c19880f981d21112056c1f70ab202b407c820921fa08146e68dcf18220f541e2801d005e06240c98a15096a050478b911120c213ec0a888f4840b07dc2ac80f9015a083c0c6820507aa007401790c92a6206240c982df05a603a40a0901520c2052c48088f50bee1c8c484420f8ab203e405688b11f510826300820581f215647d48205116202b2102c0f9049e02c430b40f98412081407c85fd015a083c0fb42098412081407c80ad03ee0e2c1c48251064a52b42a19229089d09461288209040a03e405681f704a6113e0c9826184c2113c512871d1441113e3918729149109865208a450e3e2872129c8b107aa00ac27e833e84a30824182820501f217f403980ad03ee0f5c1ea8389065e0c8ca568251041e22c412682b7031a14f434c86b52a5212ec0bd819304a625ec394897684a7247c47a89b90f3e230a107c24f0f8e26544c8872903262622104c20501f217f405681f704120b4c1bf953106ba22c43e388a8841302b410280730412083c128c3d707aa0e24159835d06ae1ad429e420f84a208242e880ad115a17f4129820e84a302b445685fd04c1082610481f504b217f405688ad04a20986a9788b084a3093c3e3898d12fe069c7c042058c1617f403980ad04a208240fa81f707aa0f1401583cd0baa173410294732532367c84e90a30b9642849c3950b102503e62fe8073015a19ec16f80f90baa3044a9888b1041f1f1c4ac40f9815a0b7c10481f5003a00c4039867b01f24c8c8398663022a17f41ea802f04c20dfca98835b06ae22c40a387c7131a25fc107898084c301cc33d80f92646198c33080ad022a0f5c1e285df0c1617f41ea801d079a00bc192823306f20514aa980f117ba06240c984ed1a9a09ec47a40f9815a04541eb83c50bbe0f5407c832500261ad207cc2df07ae0f549308d3506fd02b610482510e2e2764167867303ee113c05680f90ab2170c2ea85d10bfa27744e9828d0e52192448a89cf0f260dc4321930b13aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c45f409583ee02b413c809501fa04ac0a481610516442c0978a490d7e404c22087d0825f02540fb8161025e09e40a4828b02560f54017872113560a6c46580d310be05040b78f5a853702b404a81f701fa0584097873b146204ac4d5814904f200c400e82e5107e281c177907301b6223c0d38ffc825f09e404a816102920a2c095812f015a07dc4ee899b22161afc80980d301b622ec41f89c885230fa44f089dd0e3e273a0b0c1490256025433d8279015a0f541e2838b006200741c4802f0cba058403993230db61aac0a2828d01463dac39d9412851b0a3463e8f0302963bb2146d0071fda053c76e4161812a19740a48279015a0f5c1e283cd0dea1bbc17c8157015622a47ad41498256025400e802f029103f60958095003a00bc07e814981e220fc07440fd825e05840a4899b13ba025413c80ad03ee0e2c1c4828b01fa0cec9148661139212743bc4161812a02b41ea83c50cba1a943f686ef053e3d0a0a4c095015a0f541e2801d005e04ac0a4883f096e03c40b08279003a04ac0178095029220fc07883c507aa12dc4d58a0701b6404c24c8a210d5e217a0a4c149012a04ac00e802f01d20a2c056816182c2442a145c3d5078a0e2425b8661088905860fb86bf1162404a0a4c2790256007401780e9025e0f1446589ab01a60c4c803833b14864b0c744885e82574a7c04ac0ad03ee02540b0812b02c209e40a4828d137e0c24192802f07aa05140fb87930516469c49381291b261fb4148866905350a360b08325051a107c17a826b0cd21fb2146c161012a07dc29e888482c30c94017827907aa05240a28095025e02b40fb838b070e27644d7867304ca10e44ee861f2216081432486b90d7e1ca43b389cf02c2245414683692b3613742f085f713961c543d4862d03c6152c4e986830a2621a48779119108e11344364439825e2764192809500e61fb4332866913a6110c2c2857f114d107e192801d005e1ab407886671b7e1fb2192c09503ee04bc29e823885370e2436e879c852309e41c5801d071200bc3d584ab0db626a40788a0301b63602145c279015a007401786f50f5612ac4d480f11406036c803414984f204bc05681f7003a00bc0a48239051610dc35586f11f1e03c417a8a031352036c189879f064a401a145c1f7025e052411c80ad003a00bc4ec89e10e3a277435586f11f1e266c078844f0dea0cb44b242398e2e38da0a4c12f03ee0e2c1c492291486052411c888513b223144ee423984f202b41ea83c5003a00bc378866701e212c437a832d01464b0c0ab41498d5e468a04ac12f03ee052404a89d913ba1c7439489e1139e1abc8d18279025e052404a89dd03ee276438e89e1015a442c36086b90d7e1ca44e786af0a0605864d7812905e610e43ef4095815a07dc097814900e609e41ea83c5110a10dc33e86af083e18548d18161067602543878711264619bc25b851082c30a6c442409583ee052421b8279110a1abc11c83c5234604bc056841f0c2a17dc14585ef0ece178404a87a70afa0c1419d94550f5a18b434c818b0516078c88582550c221dac43482d5108e0a443cb87db019a058435f89c105e624aa3d6c12f067607dc056841f0c2a17dc2f7876703c619f4885807307aa0f1401283cd26461c5433784bb09ba12dc0538fa50d7e208a11cc1f70292221421b86af234608e40a4812f06761eb211cc27903ee052444284370d5e04bc05682930f0e1eb419e828304711eb613c81f70292221421b86af0537062c3d6872b137e0a6c49347ad93820a6c495478787160e24726828724511abe1ea802f028a08240a044378f6a1cac3928a4885270f541e2838902ae090635784b6829315f413c80ad03ee0f5401787ad088609ac33486f1028a1fb435682410e4a1c5c4e1829302ae052425588cd14120354808429384d619a43f683c5003a028c19a829b031624b2120c26b0cd21fb409780ad03ee0f1400e89e10e46273c3c380a302d60cd449d86f505260b3c24684ab034607244e489d30482193421b4787825e07dc13586690fda278439189cf005e09e41ea80ad0de205141c4838702ae0524255850d0a0e22ec4e4845f05a2193406a89b713951ab605686f104f204bc0fb87870dea0cd4356872512c91e1e13586690fda00bc00e878713c21c8c4e784ab01d6063c4e7478784d619a43f6802f07aa051400e87250e2e270c25580eb0d5a0a6c0c3892c8d5b09ac33487ed066a25f2221c12f03ee0074017844301e2199c35684ab0f0e1c5c33e86a500e64c8a3c3c9cf0e4636fc6e0878713c11ab600e802f01e2193e3338389087d110e13c812f015a0e2417a899b058a193c22786f5060a4ecc43c87c318ca110c4e4444f83ee04bc13c8073089e278439189cf0956272406d8325200e0c3435689ae889f1a9433e83d5078a0e2c1c4802f0db64c8c33389c90962036c8d3900702820c3472689ae85eb07dc1c48725089e09e43f082f50fa222c613c83d5005e22a40a288afa586290a454c15701563e940a68f7085eb09e442f80ad0dea0f54017814505ea0cb4961939312f9217e0ab882b81563d6a3f0c27907aa0f1425887e11056401c1898309135a26642838a4290570f5401787d1234e0504726882b0536266406d89b285370c2414d482b9222036c48c47e187160e2419287d10cfa01cc36d47d19412) (ReplayFast.packedGroup 6 0x4ae4cd801d005e22ec09589c901de125c06c9030825f036c08c80d302520f541e284af025704bc4e341298232036c06980f913920f541e288e7096e12740c788e71392007401788bb01d6188a08cc19301a604b41ea8389079a0e1c08c82b105520d741ad835703ca0de451289c3125a13b43318467135a284c18793908233034c16f837f0232034c0968697002627e208cc12d01a6046494f833e823300bc4be88af0309034e0fb80d30e5204b406d821d13c2273c09486b114864d3c10486430976135c28485ef122a1ea44e5876706a203fc0f1812b0232063c45d41198ce60b4408c8783243a189c918412b870e01d41d78760825307dc069872901b608744e7818b043a034c01783d5028e036c48a89af0d3e239c30f82f302521f743ef87c50f32057c246849d139204ac45d81911336110416280cd28f104ae1a68265025a036c4f081f702561f3a10ec1f701a61ca40c98261002625ba0f4c19311e907062cd85d10382153a07ec35705a60c8c1bf40d3825a036c4ec8a4506ba034c68a897681a726a406983191201034e4d480fd03d2231c2aa80d3120107a606d818d13b106161ae927081fb036c4ec812d148a0d741ea802f0f821f6407e88c7030a249c0a0890117b649c44df40fd821e1f243b280db13b226a40c983d5078a00740178189124e12d40748ce701f904b606d81f70df604b413081e90e3a064c4ec41e983ee04b437d826101b6064c4ee41e587ae0f54159835724f106461c4886e82c30364801412d82c21a5c4fa815d03ee1c7c0968a1702ba1bda096c1610d2e04b40c3c0f913c504b60fb871f02c20b7c33a8389070e279c83a857d0b1e16844f6893f03c24a7c4ce82630582069c09689e52626518c23280f5117a245c6d58355237104b60fb871f13ce194434d8421030e04b40c888bc830f144c33a884f0c5230141318265130a26744d883232a6104b63c5812c82c31bec06d81f7052215cc4e340db83ee0db406d86fb0e420a4421b857313e9036e1b681f701b629240b08a41030e28c40f2857d0afe08143b341e581b629240fb816106da290416581871462192c0f2950103d1079606d8a4903ee0584442836d14820b2c0c38a310ec2150c50884190c9619cc7c6934f125627041a3826501fe1f340fb81e50ed6168c30b41e98bc217dc2f787a90ece078c434418783ee0db40b081870ec107960f081dd0ece0dc43d4418782c207dc44283871a2105860ae816081f300741c4802f01f1058606d81610b3e27d20b0c0db1492058451d923f13ea16944d58a31006200744a981d507a505862c78204825f167c8af40db83ee1cb406d812f03ca05841f486430c5a4aa40c3859f13cd079606d812f03ee1cb40b0898928ee1ce20c3c1e5142e05760ae818683cb146c4a28031003a48fc10281d513460f4c50c41878b3a165c2a8416181b604bc2b988ea82bb174439d414987160e1c4f690cd127d04be0fb872b120104ae09585ef0bee1d9c0f187a88257076c0fb838b070e15ec3b381e303c21ea444f876a81b707dc395836d003a00bc18b80db019a052444284370d5e04bc07492e701d61e1c4df834302ba249c1b484dd274204aa0aec38902520574246843e825f07dc0a48885086e1abc06683170e560e1c0c3892702c20d1c07285bf135204bc50782bf28f226fc07f87c114861e6c0f44161819a0c5c00e802f01e2280c3c3849d137e0d0c094815c829300740178149107e4a7c0784149803a00bc8df412b8ece04ac33b81f7110a10dc1b680cd062e1cac1c58389091a10f491489bf04ca0d0c09780e5118e0b240ae8129124e0fd490d85f7141e1ea407d81e3245904be0668317003a00bc4d480e9057e51e43e087d917b61efa095c67703ee10dc442836d0e560e2421f821d0cde4e8c32189a9141e1ea413182bf28f20d140f187c1246203fc493836920dd036e0fb836d070e036c0b08885025605242ac8760825707dc3958441025604bc4d4412b83ee221421b836d062e1cac1c58389070e098c15f94790f82079445b85bf141e111433c862d0c861ea41a282550ed643343b3812b03c648c20f2c1f70e56221421b8389088a4e8c50780fb03c905260fb83170e5602541ea83c5096e280c24e900d048209e4802814912ed09e67718387203e07dc395809504f240ec30594e7204d09e60d181f7086e0db404a85c30a5e28b4308825526fa190c3d44241803a2854a288f6282c3036c94f828b08820c5c0fb872d06da0e1c0b086330482403481c833b04f2156433d809503ee0e2c1c483e92452197c50b85250a5240ec617900484f30c5c0fb872d13ce26744f189f920ee0afca3c8543117a1f244f2876502590906abd849d0ae6278a0b0c0db051611040b0849d0b3e278a0b0c28b2061052604a822f1ec602c400140db81b64a7c0fb872b06da04bc0a48a0301aa22dc0c7888482930e243378446825f0f541e283890481036e18b81f70e560db404a83d5078a0e2c1c4838701b6123425a84b7051610dc4d48263057e195406988b70b7e283c22286790c5a19ac3218a2d0f520d1412a876b219a1d9c0f1812b24621f5c3e08889109e213429785290d9e21a434f85e1269a26fa095c0ff0f7d036e0fb872d0256110409789a301b627ea097c57313c6036c4ce412b8e5626a406d80fd8882280a056c7bb133e)) (q (ReplayFast.packedGroup 6 0xd1e4cf89c913fe037c4a04343931e252c12a89d486270c1c470830913310c1e189830711c503be07c838701de022c1d740ef8b8603bc320841e863703e412cc387075d069e1c3812a81df03e41c3812b0b8619f43528241003a00bc0778259034e176c02a8d8512d6257406c88b484b3096433e86a5048217540944259805e19f43528241003a03bc17c82590b8615f437d86b707ae0f141c5802b079a0c6c3688c110c0e07dc1a383432162435c800843502b223ba1a1c38706863fec7ff922f06ea0fb4206881310621cca1a1c387008e0d0c84c90a71cde0dd41f6805d081e066c4338813101a204410088310ffe1dbc3988733279601ec27c881a868f19f42e182f90d4a090412c831b0da207dc015838b07ae0f341e28607005e007407786b701660c9480190b9068710d48fa84fb17dd0c967a48efc863701546d142f98d1a03e2168c5d50c310ae632a884d27c61b2a156c38b07120ab415c86d4858f2424480872511cd08f6160823c852b291451a89ad28fe2552131c263144a0be4496426384c6247c25f891a84c7130c2648a0a84c30f541e6810b09cd09061c58389088507ce1a18376834f19943f640ff80e607ca07cc07301fe03e404281a703e71cf421080da834f03e407f8085138e279c4f8872f059607dc39b89f50176069c0f98883248a090448b939f060a0c544c5899c848303e407f8085030602ea0d3c9f113ea271c16589e70e5e278c24b936710ee220490e883713c6279c1c4838709fe12ec22f89e5134a098a05dc9f1138e279c39781f70e6e27d4018801d004a00bc45e80bb13c60a2c47440bb938e279c4f8872f03ee1cdc4fa838b071202ec18a830b133a26c433792288177279c4f889c70e5e07dc39b89f5273a1d7448b8bcf130902164e389e713f21c9c0fb81a713e21d5416582410176279c4fc838704c2278c2df89e5010a098e0c1891684c30b2c3939367110649149d2424193ce27e40d3824104c20c141ea83c500620074012802f11d212c41898309133a25a44d886690baa0a72130c30500620074012802f131623a4189899c848327c416589e713f21c9c05dc8bd0482199c4fc89e70712042c22289e5019a12fc05d4241917a27c44fc89e713c624f4085887713ca487425f953a834f1c9c0fb8031003a0094017874513ea069c18b88e8834f1c9c0fb874513ea069c45092451132218c34d91ab13c64e9c16382c9127e22f42d091f2834f4c0413084bb097e245c0b0c35113c903fe07f801312d103fe07f80f913ce27e43a681f70e4651c44f840ff93ea034c07f873f13e2192438d8161031a22f416888770fb20f54018801d004a00bc0c4891711d205041208e4d136105864fa837d01a503fe4fa80d30e3603e44fc8161127e042c4f281a713da1d444f8883b0c921a1443b92a501fe062448b41a7821627d4069875113f2279c4f284bf13ea1a6c069871b13e20b3c1b881f3130a21dc1a98dfa82c327d44fc80d301f2279c0fa87510292039608589f10c92034c38d89e5097e058444d887b103e07cc342942105a20a543ca899d117a4fbc18d80e513c5058634d80d30e360c9407f86ff130a245c2f0836481ff0d54264925281f303e449f8149034e27c407f871b0ea61d2c3a089c713ea27e4165869b02bb061c192815d130903fe07c893f034e27c40a4867700e607dc06989f502c2064c4f48795138e192c165872513f2469c9d587ed122e261433493a3068e078c4ce89e504c603fc3e641a78e9e51da0c3c0d30e361924490889a82bb0d2434d80d30e360e241c393010e0212ec2f0845f06ca2794264891681f303e44f88187034e27d43a581f702ba1c9412a89f9275626120d3c0f913e227a42c2864b0ce607d41c4838701a61c6c3a9874112e2271c4fc887704aa1a6c42292a5130a4c041b884bb0b4e27b422f8513285e27942268e090ed1061e0b089f501a6192438d87530e82271c4fc82550d360d244c2896906e217444f6835b0b0626744a383152692377443b8e01254a16ac380416180e61d2c33281f70fda27e4392815d8326271a07cc1f500620074017874f01f2057494f818701a627a44ce81d513ea069ca4680ef02c222f2223c5cd0b32152a221c26b0cd2191221cc64b0afe1a1a21bc01d005e23bc0758d52884319743f642dd87120b7220fc6670fd9106690e883887f726a40d38a2c87eb1784352867d07160e2403993ab0bde1914499894b0cca19740f189492776253a1f4ca2d0b0628a21ecc3870c1218341d643d3929e15fc4a443c9871219bc21f435b83920e2c27e42b5854a0ad410d410b87aa0e241e6838708be4c4c08584ec86a30e241c3810b08cd0b461688688869b1e544f643258bc64ef20b4ca4102d228c206dc0db01a62772096c0d3025a292218cc38b0c8e1944324855314590be62608a1285eb0f6491942ef86ce55da14dc0c10bd90a6632d8c6485230b0c94b428b862e0a6213cc3850d4509961f3925884c31c7cac5424186222f6a10ec3e11c0901c6038945a841319741fd41e587fe15c2069c6b701a501ae204936e807f00fc8c0406980d601a20c8c3c926a106160a7917282bf511c263412f870a1ff2095c089075d04a694c8930823307740f0898e81a7036c08c80d3025214dc91f412981b6034c08c8129139e057c097812a82bf0b944e3859f24e9) (ReplayFast.packedGroup 6 0x28c2be8025012a1c6c1c3893f13e220ec167858513da27a41b882050a2a26144fc85e10bfe0d4c06f89f5030e4eb207cc025012a1d4407f80858e9e021206dc46b039502ee12a89d88147028c01280950a160f541c483cd070e09843a1873d01765054a0d40a38146009404a80db0c1e442206dc02521ed028e01280950146036c3a0818b220e245c26489f881b7028c07780252212009404a86092216180c1f78387081e279c40784bd21d204bc88640a381b6028c077c025220d036e012809507120e1c3a5874f0ea6062c22f891b141e284447889cb062e4e72051c389070e028c22f8a0a8147009404a80a32212034e301910c8147178427a8161004a02541ea83c507120e1c22f910504c61af43a187190e6e43144e589b506162842050c0031f9d00ae20e80ee804b00ac012859f01f100961c380f9083a0eb407c841d004a028406d8389070e042c09581290e82117c07c80d3004a028406d871b0a1e062c051812d004a028406d871b0146046447788f10fd6234a08cc0f9070e0ebc1ea802f028202cc08c412d93c22914504890905162332094c0250142036c07c841d02161824001802507aa0f1425781288257042c01280a101b603e420e860907aa00941e284b70006028406d850b025304a47e4410b81f210740d3801d071200bc085843f25ce1102085c0250142036c085850f0ea9042e01280a101b60f541e28741096903de9a1880c805703e417c83d707aa0f1401580b707650286012819301420f541e2801d005e03dc25a8333088103de1ea83c5096a0f22051ca07148224ac465890501ee028a069c41b034d028608583d50e860284069802512f504a60898a07120a12645104113aaf620d4477410b832603e408981a7022600941ea83c5095e0074017838701d60ebc096836d07aa00bc059837d031205046a9843703d2042c9944113804a0f541e284af025a0f5400e802f016a06341be818901d605046a9843711a61c24085c9091066241206fc38b0c490096012841d01f102b61f485850b0228da012c0f9070e318c01280f9003a0e2401780ad1db2199c0d380df0cf6111407482410da64a7a06fc0ad004a3b6418d80af01f2199c06f8113021607dc3698d6d2645042e085823882270e24262844482173b640d3866707ae00741c483cd005e1c6c039810b24ba18542c885fb088a0b64074410b87ae0f141c5802b079a181c37682a705660dfa056c0f9070e04ac01280df015a03e41ea83cd070e0ebc310864f021602bc2738d4d13f623d446180d51ec102b607c801d005e03bc1ec8f09011202b433286690dbe094c973823b0252400c85c91f91dfd02b63a6802501f20f647848089032a000c077807307aa0e2c018801d07120f3401780ad02260ab436a82b325ca06040a2832b065a04a40e78da68227009406f83d5005e03e41ec829d028a03bc00e83870c9e03ac6a98113075d0466310827a822701d445588d5059a23d4484864f021623bc47884bf01f6202c91c8838804b1d2c01280f902260cd416e81a7003a00bc08c80eb181d046601280f90e8e044c0b5866901be0f5c1e682a305420b4405685d50b22000c97088b8822f435c95c8f06822703e406f81130e9615cc0fb897d0e4a25da089c025005e03e40d3801d05ba03ac93b896481df168c41240ad8716111a051c0d52751009607c81a7003a00bc1c38193004a03a405186ab2ae223bc47088e71156196c18382bf052203643e4876504b201d4089811711a6119447840a381f200bc00e80e92ae202b401286ab0d32064c06f874b0ae607dc13680ef0316028a077c0ef13b2266c4d788bb0c9a0c341798223052103be1898a9701de1c944d68939119903be4d489bf0cb609dc11182f28147249c48a87251259009603980f9070e0ebc0c980df01de1d2c0fb82c7004a046407c83d5078a007401583cd005e022404580e9053217542e680a3047a0cdca5281291aa636642e54299805e007407c808901d2064c06f80ef0e9607dc1638f8f058109b65048a030e4a2722012c119004a07dc136838b07120c0c18082b30da9009606f826d01de064c163871b023203e41ea83c5003a0f34a848299014600941af877d064a304437692ef0a210c9600e871b005e3e3c0c780f1058302b4634402584da03bc01283cd014e02e4045853312c90a6651585d505a218542c8945682330f54017841481df19ec32e932281bf03bc1ea83c500e61cdc20f811901be12c437a423d8d3a258206fc11901be4eac33e86a5048203e417c85a30b3204a439b81f7294a01cc1c583890db625bc857802509f613e4860914b1f11046606f867d0d4a090407c82f90b4616640948737294a01cc20f86b707160e2408c86db09e607dc37d83c5003a00bc05180f10d5e0c94209881310621ccc1b68363066d04669d580df0cfa1a9412080f905f2168c2cc87370b2203bc2be801d0dea3ce461e8f09126225744b9896100ea064c08c869d0479037e07782f90afa19f4352824101f200c400e85a30b2216642cf81d5046e0f5405083050d4a19f49d582410df61adc1a1829911c223e447380df11a90a6635b86fb0cfa1a941208073083e0c149d593230c8e0d0c1a38737117217841a8829907ea253c422908929fd0a6608c82c105321f043e1884510f221a43458a2c86a3266c49a825512fd))) (q (q (ReplayFast.packedGroup 6 0x6642d891bb243e53849ab93cd26d6147c29686bb048611b499941f7848a4d520f9c01926c9071e8e68186800300040e341f1800218720f6c00109510426000810883d700048ea41e980024c420f1c00109a90786000956c83b7000499b4061800201820e5c0012541070600086a6837f00049b141a9800245aa0d3c0010891061e00083de830300040df4033800200ca0b5c47b08fa50fca5741698a2e17ea0b0d4fb2719057627c831f25e610420a4c375188504be207880f255e289a096c6b3060104aea2e8815081d04a6215943e823316dc23782ed077209e2089c46f26ad042e2d883ed070a222ca92880f1e4a1fd4247935681b700f406d40ff86164f3207cc51309224e02077c37504bd039602e83ed070a222c433948b101e07d428d875a81bf4884a4540db87da222c3a483ed1116219ca45819b1a9220344088657086a144c3ff876f0a6a4f2ca3a884301f60b349af40d387da222ca45819b1a92203440886570a2607843ff876f0a6a4934a5e9475107a03ec20c40bba6e650e2040c6c90b8e1ec404040ad8c62122a051cf2b06ea4bd204ac1a103ad021613382690ead01e60f5858d218d01ae0bf8e7680bf1654951403f800207b40f88032806300046fb93d90e2900be164821510d5009662e8c5b0b022f6200ec315057100061c380850002167c4284001800202dc00e8001004a02d4788401d804a0e1c8748001003a009473e401d810a106c00e8025012a0f5402e92f90ee61ffc8d0944b073a0fcc22580ef22ea4432000c02521ee02140128387075e00040548fa2800300941c390e9003a0fb40008803073500061f680250002530c788402ba71a2f8c407401d80560074012910b004a182404a402b810a10741c383ad010900760428387003a1074687401d810a10741c383af010a009404a841d005600742e1838700f200bc2d58031048a00fc05185e90df61d54035827100be02cc96d8f0e814700944328813271a02bc7d0406b8d92009404a850f2209017e01280950a1e43e201fc025003a4312018c085083a009404a83d5078a1d4c86290f704e21b2425a9104805f00bc01280d3012900be042841d014600941c383b1015e3ea2015c01d0146009404a802f0056432430190ca8057021420e802f0d6e007405185c3010a009404a871b070e00c401587370e9a017c03c806b081e0dcc1b7880f10264abc96485c70b92096c2d78871108a212c43b889d08721c045224031804a025487e8603220100be35b801d0b86021401285ab083a00ac13890d7005e427411b8973126206a40fd92d51cf602cc787402f804a021420e8dbd005601cc2d5809504a64c8c36990f925b63c3c0558fa0803b028c00e8025012a1b9404283d507160e041c483cd00e610743a586d51b9e36f49728dc30c06372c6e984f501b500760428025012a1c6c00e802b005e00c402f80bb015a028c042802b0346170c01280950e360b2c01f8877108a4a9406f894912a624cc43481db052e0bbc9d6895481bf0784438855f0b5a171442991e729c102ee00e8031005e02140158305004a025438d8a2d129e27644bb887103f20fec4278329248a07cc4df405f8146017c05d894e80bf009404a871b00be02b64e9822b1275017e0f18025012a1c6c12a82cb129210e4a828868806300bc042801d005600c411f87e30bc2021420e81a3004a0e1c9e387c701520eba01fc025012a1c6c0b483190d0d00c600e8031004a021420e90f680631784018402f810a155c051801d0056107401280950e8600bc301803f00bd00c601880ad101d00fe1b6802501be4404018880f10261dd4964938f04ba097c0fd803e81bf0db42f1825d0f6e02b63d7933080bf0c1401280950e3625f41978294807f009478d8e8501521f1a018c025070e4e3420783ed21e500be01280950e860db4042841d0b860f5c1e6838721de184c87e85fb07da08fca30840e803b028c0128095003a42f402f8603048a428a00ec031010a00ac2ab80e5060a028c01283d5003a00bc0e981d5050608b419782850652051407c80df0b5602b401f85e3271a203c95793452a22144c32885391082224407f867d12aa09544f040ff80e6009404a871b07ae0f541c493230d321ad43668741088a044a07cc073004a02541eb83cd0c0617ec3828dcf26450396042802b00e6028c012809507ae0f54018801d005e08fc02f81d303aa0a0c11682850652051405680df0c0617dc6e7927881bf021420e8025070e43cc80c8f1b220231f4a0f40ad8b5600fc1f880ad271900fe042841d00e6009404a83d707aa0e046de900f1e1e416c991803f0d6a1c1c87d40ad80e600941eb83d5101e204c3ba88651cba1bec35a82932646026c69e405f810a107433b8025012a1c6c1c390bd2136366c84e860307da428c207855b0aba203c409880d255e4b2443287ff268a544412e945f1cba194434d83490a7220f495292310e06017c22883988147155c04280ad00560f4a042c025012a042c05187510109028e1c5838701f24334051857d069a03942e680de81cb03e40fa80a307160e1c866834d13e2042c4fc8149004a025438d89f501fe1a6c4ce82c501ca1d4c0ae89c681cb03e40fa89f5021627e40a480e513cd042e1c5838701f243340518025012a1cf41a681c112d103fe01280950cda0714a8c40f981f2) (ReplayFast.packedGroup 6 0xe402280a900ba4c0c1f680511f9e02a4207880f255e3e8c9f4842f0b624b3a01cc0ab017a0174981948f0bc2039405e85070071039605e804526060f9423f83ed096a1adc7e780df881e203c957921e80f702f424680df1eb607e4716405d816602ac02e807b01ca352c7d1407b8b86178411180cf1c7101767e7807b1f0d00e67e580ab1f9e011405580bd08fe0f9406f83ed081e203c9578f61007238cc90f86b70d8204bc25a403987da103c408876f101a1ffc40792af070a017401c8d49279601f46b3844d0226487c8dd84710ca2368206dc0ab048638e205ec0ab1f9202cc07c80bd034602ac9818fab01b6390207cc3ed01f202ac08594f32ab238d207cc0bd034602ac0858119049e068c1f6838501f2103c40792af0fea544c8fa8f950f8e08b4089921f092a2bd208cc5e101f30fb4207880f0fea47d407c8e348217037c7168f5b007a042a07dc0af1f45038623584f5215650e205ec0ab01f6077c8e780fb217102167c091f51eb101ee9cb825080a3037c7b0404581563ddc042805101560fb4022840f101e4abc40683e501be0e1403d85b1243e52ec35b8e891ec9021602880ab008a02cc71780ab01660f941f6840f101e4abc40683850b62487ca5d86b71d1238f2022c0452106011402880b3011e0fb4981808501c202f402e8d4b040600e48a2807d20c61dbc2ff81e110224194229905e817b396495d8e56810b02ac05e9303008a021401c91611ed902f698180450166395c731812b0bfa3992022c045016602f40558e411a963eaa05ec0452606038405e81191a9600e405586951f0104660229303016602ac072ce31292a38d2070c0b32606037c1f680e11a9620aa070ce492576391a022c04526060982022c0ab01c202f405983ed070a03940228e311f023e442db840f101a53040694045808a1a540958e4281cb038405985e101ca38c40678f8081cb02f405980450d2a38e2070c0df01c24c0c0558f6881c302ac042c0b301be0fb4072876f272901ee01c805d0b620fb41c2888b0226203c40688111a92485c239847708ea4abc3ff80850ede19dc289921f279601ec328881c80a3038402880ab1f49014602881232ab2038410040518482038412c825300a228540558f951f5204642fe8fac8483090412cc0ab1eed094e1f6846f070a044c8854251a39e38d2120c123016609040558f86848302f402281990d260902091c0e101be20aa089d523081d03967ac91c71c59038607280e10b8610240018fc881cb0fb435480e10b86037c2048c6881c3038420480e500063f62072c12301c2044c12880ab1ef208c401e8051017a0392089c0e10156077a070c1130246037c1f6930301c21aa47fb40e188de094c02391f5086a02f40a686390fe61fe486f91af0f02477c116906701c250b4252425381be02cc72a412381f641f409180fb04a2094c0558f8884a702f401e805d070a4dd4a8140fb824601d407d425181be40c2120c0ab1c71037e06f8250840302cc0558e34825f143c72240df819a037c246812f03f300f402e83ed1116219c0cd948b101a204410086570ffe1dbc9e593c9280504be05981f9025e037ca2883e51c625154120847f01864bac982424181be0f94097945107da0e147178e410b62222c407880d255e4d5ca5c921f08d238f435b92bc83f301248b080b3272e04bca288e40825f02ac7d18123260602ac1204123815602cc71c40fb81be02ac7d18e3901f61db43fa91f51ec1044e01e886703f6036a07dd1c91f0d037e0558fc903f2037c07d80b3260602ac44588110ede203c1f683851f5638d4101807f021e04bc0898122825f0fb409741f981be03ec05980ab1f024c2471a40fb81be03ec0558fa881bf02cc0fc80df04a6352c20480031c75094e07d80df03f210240018fd681bf037c0fc83ed1a9610240018e4129ba103a06fc1f901f610240018fe51c7e037c2f0826883f303ec055930303f2352c4108e3083f302ac7e64165904239ba07dc0b3015607e407d81650bc217f42be80cf1c8107e605580fb02ca17f47d540fb816607e206fc3ed081e20343ff93cb1a9220443b7880f0fea00f4a3a886701f6080406f4239880608e20fcc0ab02ca07e471c85e10afa099a0fcc0ab1f9107de241818682cb059412980b304b23aaa0b2c25302ca02cc756416584a6098c05585ab07da4e34409886502ca203c957838502c2544c0fb8d5b03f238d4090826c84c7094c2e1840903be000c0578e7e84a7098c129857d081209a4138800304ce4452138c57d04c609a47ed8267a39e099a134c0ab04d109b67c081239ee2048c7ca4269819a09a49c6880f255e16ac6fa8f99271a473c204839500ea0ebc408876f101e1fd41278f87045a534c21794290f8e30ca134c3ed271a20343ff93cb10221dbc40787f51f4a00f41c7839128ea219c32b8a8d01f6080440b426781f2222a08cc1530231098e129826181563f3a12cc0ab1c72094e98180ab0487473c7c34241807a219c0fd8f86819f00f4067423d845e525a07cc38507da203c9ab85b1255e46ec90f86c5092620343ff880f0fea1ebca37942901f108e624185c1030d07de3d792af07da0e140fb9357243e0014249819a846f3864115c5b726d5088e88585fd2211085620480a081a700f4069886682570fb40954205a3364dea0fcc7af255e)) (q (ReplayFast.packedGroup 6 0x3411a87fa84a7043c00690fb1f42043c00682ad1cf643f410c824107fe01b4129905b02a217fc8f59103047e13dca1d8aea84a70034087806d21fa0ffc93f8235847e094a0d5c00d1e5d043e006810f10423cd2087c10f055a003496c8e9e821f00343d19156801b043c77f810f055a39b4087800d055a02e404881e1006e530c1f790ba82470dd427c92f6821f048c08782c2824717f415680b9001a0ab4087809103c209dc75b92d91d01043e09182cf0bfa048c0878ec5055a00340918235021e0f8c0f594f71e82086423483ef0bfe3c7422984f91026203496487631012096c11f82be821f08d41f7812329ee4aec1f7803b0bfe3d4c27c8453033608144078811085e002c3d0876f035601fc13980d9021e03b47724235846a048c006809103c23cfa091c5fd024508d615680b882470b3411a800d055a048c05c81f9012207848764123801a0ab405c94f7024508d615680b9046a0b361f7803b298508d600685fd29ee00ec97c928f0ef6002c96487a523ae06ac13994c3077a08d4376825f04520db4174833a846b003415685fd043202440f0853f21b60f8c0f5847d046a0c045e9830d15b9048e04881e10f4600ec9c7885525221dec3af810f00161e9421781ab04e603640769040801b0ab40068e6d001a42e40068eff001a07e409190a4844332640a8904a8247003401b812307de2002091cf870bfa42f44fe83ff04064b2c036912724fe058c0cc904c801b0ab40918ea7001a088413bc3ef2ad1088609191771f92003413b87fb047e4be43bd877523ae203c179840e82470ab405c800d059a003413b82ad0442048c75487fb047e0bac27d82dd0c063aba179c3bd22d9048e110812309f617f416ec5ff2319048e13b800d02461fec11f956e85a313941d4412384ee003411082d1047e048a168c2ad224e17f40c5816f043253dc848815115d508860068277055a15f4110821905a20b743fd85ff1d610b7616e87fb047e0bae02080990ef61dd48eb880f22da0ef420842dd83fa4b7c11f9127031605bc57581511cc1088613b800d04420b4611f92de844307fc89387fb02c605bc83f819982a211bc42c41238082066497c92b705ba1dea006cf3d05a20b0c7658277055a15f40ff821905d613d405d94390012003440788130f1e12e4964812308d601b41ff912724fe50ec5f281631de2088409b42ef8896132a15fc5ff00da0ffc2dc912728760afc0b181890ba6133c604872118450bae13b8ecb058607fc4108f150ff608fc5e883bd29e10b761de919685a317f47a042c3855a388a13bc27703f244b213bc2cf00820ab40fc82d105ba46d48fc82ef03f64e3c44b8855251e1dec3af85310a42002c02c87a50fca10c424c849703560b0c60a87830f0a1f0c13b8ddf28321da41b782eb06390bbe15682cf05b20b44166804103f64e3c947877b256e002c02b91d7077a0bbc8b8914a85df07e489742dd83f243a215fc4bb080e024480e943b02c605e40c484cf006230242fd8725057d0b660fc8fb285a307e474540bb81764762024c0490a52161a156c0af05590b3e0fc8f20859b52dc9c742c780920b1a165c04b04a10b1ea4c919e855b02cc15642c5a90a114a156c2ad058a22947e68fa325b23e1a162c2ad114a3c44160ceff10423b4215fc5570b110ab62fe81f91d8e3e7c0fc82ad1f050ae6811957922910ab696c9130853b17fc87a429989f244ba14bc1f9223d0a561f78fb68153203c41380a88527010c09a4291845e528a145c1c1248d09e617694d50f2109c61f1847f03d509b6a00809d00824272134c1531ddd099e1d88bf884c702cc797426198fa053c7f741df845e077c0168d6084b305f443941f98bfa07e2129d2df213907e601c915703f200e47e08039015e118c74c41098a2e15dc01f8d610212474a128c093018600ca0fcc25103f202d412940ad838202b4379425380723f02128c1f91d950906a7b82411d3d090e6038c17062e2b9a0fcc0ab03f10906a7b81fd1cd5088e01982018856032a0fcc0b100723cba0fbc1eb03e20e5a07dcf370bfe3cea06fc511032900e695980df25f200e206fc0df01f639f20efc28327c104be6168283024241a2095cb7b168103ee07d80dfa9ce00e203dc6ed045e0a0c19f834106ae0c0a02ec22f23050116386877e807300e42e1805c8073102401c807b008a17f406f40f98876434a06fc0391e823b2c78880af1a96388a069d5391d9501460288ed2815313d43b8407b81f23c62022c04500bb01ec204800300b901460578e28808b01ec01c8f4501be15f402885c3015201140d1803901a63c42054c88b00720fb440988650c1202a200cc0192815042e2de81f681bf014401c8f4100724e2c7a240a99e8e1bf42db94d680a302bc028403f807e31fa022c0a901be0112054c10b261202a2085c0df0072042a091c23f04b5046628786ea819f3e74a4f8fde815300e406f8eff025602a49cb80df0072033c085ce2301be00e40578eca81f3000c76940e5a2fa13d48c240dfa9ce02a206dc4b9295502f69c7877b23ae5172054cfa30152427c90180af1cf902a603d80af008a00e48e78e2280f700e4765405d80723c42028c0391c45011677f8039816602f41f2804501b64c0c01c847f07da1024055807b00a2143c30a4051896212d421786b701be4fa47d54039817a) (q (ReplayFast.packedGroup 6 0x565c1d44247a352144211ac3ff0bde0b420ffc23503fe08d42dc800d00a608642ff80730482075c0ea85d7056a481c05c807307fe01b40f591270be6091c1d4811b01da18f40ca424180a600b40cf9442846b08d40bc80b8846b003408085b900a608642ff8073046a483412081d703aa175c2ea920728ee00340398101046a17fc1ff85c3035a02e40c5809102f600c406cc23301b206bc27c8dfe81b3069406c4241805a50c211ac0530126030c4ef851c846731cc8d98d010e42335210fc681297d012602490e281b3036486b421987fe439432c414d81860532102c20509b23302102c205062a0c3c6574205991e0c2c64d41ffa9b602e20fecef7211643720d7c16521ad049615d811d876e0792067c09100a6277c95f80ce81d303a4103820d288a18ac0338053023903a602994f503aa00b40cf80e9024a4c5a0d6d0e301c206920d5d0e301c306ac0708f4c8357056c0a7908e834b158c5938b1916521fbc58b411d818251ec08e81010219056679d9167205e4544881415582aa3cc40ac8ede82ab056c0aa902682cb37c41348f30829b49f40a04123960a319c57c40efa1263d440cc919281c3054c77d40d9a1b6438c27c812a819f014c4ef82bb262a51ec1d19449076d02ee1db83a2815314ac77481591e99028e3638564810b0214983911b222e406c1f78bea810b3d4478e8f4d093638aa024cc3918c20c54621403b967e510498d4035a9424c542b2400d8bfa003401a82351f0900d600682351f4220847e2400d8bfa00ec006808f010a07840fc85b9014642a41f78049046630f48c180350a36522c84d4049807607e40518f8303f200ec15680a31cd2003404294f70432425c1f3827103d641240968048814700ec006808503f2028c2dc82332306146c61e8035011e0784055829529163e7a051c03b001a023c04281e1055a07e405194c71d224aec73c40a383f200ec006808f010a078411a82951f7207fc95d8fb703f2430c091829c80930bb4133403b8bfa003404285b9011e078401d8049046630f48c180350a3602ac7c583ef29163e02024c2ad046a00ec718800d011e021411a803b03c23e2c1f780bb081d00ee156800d010a023c2dc81e10076012411985ff187a460c01a851b0156028c4108e3481473adc75d82c51d050126006808f010a0ab401d80ab03c238cc71f85ff03fa208474081231d0d00ee0068085011e16e41ff81e101460c1462b82330bfe30f48c180150a3602ac05481ff00923e9c0ff803b26e23ebc3d2881308a501269c4804909e6155c0d2821f075102a601d8fa929160fbc06740a3846a028c0ff800d011e02140f088211f2a17fc7d381231f5d028e0068085046a0ab410c85b9290e023c1f392fd025a3e741db81fb15ce2fe418683091835021611a80a9001a028c2ff8c571f12021490488111e563e4a06ac6e90bbd028e2fe80a9055a08d4718823501523e24054823529ee17fc7bf80a31f2502ee40992c90bfe3dfc7c994f701dd02a600683e7055a07e40b28c570bfe02a40f480bb01aa3a347258e971cb613ec4148e7881ab02ec0068165015217f41f381e90bfe0ab40fc82190762035462b80ab01c207fc5738f5d029a3dca05dc0bb055a3a9c156800d02ca17f405d85ff18ae08d450a803501b239f4294918f09f6391206cce531d763a0c21a84fb296902ee2fe80bb046a3f2205dc03b001a0f9c2dc808f0152100c0c3846903d205942ff823318ae02ec07081ff03563ebc7ad8f7109f60814795814d0016203c40888270f421dbc25084a32a9e1adc06c94af0a3606ba0d5c03b0a52463c27d8fd281c33ea47b391f5241220447958fe681770ab400680a907ce16e40478403030e01b42a685f3224e138413940a9855a07e405480bb1d1a3a3c07085fd1d2103861638e7881770ab42ff80a91d6217f405d8eb3271239fa05dc2ad001a059405485ff011e0f9c97e85fd08d23ac41198c570b7202eca1c880f104e1fd405580e11d06394c1c984350a364d7424f40e1858e38d205dceb727123a02054c00d03f202a405d80d581563ed205dc5fd015200340b285ff0466315c1f381f90b7202ac0d58f9e815300342fe80a901563e947ea95931fad02a600681650bfe023c1f392fd0bfa08cc62b85b9015606aca7b803b0466315c7d78fa91f4e3d6c27d80bb0826002c40788110f421dbcaa780a90d6e52bc28d81ac81533e9c07080d5015106ae01d81ab0a3609020d5c5df0d6e09042948fdf1ece10d4054c0a92871059615682350bfa06ac71981650bfe38fc0fe80a310423a1a0b2ce7f02ca3aca13bc17d0e2213aa139c3b70ac909b62f9854c835717f42ff823504da06ac2948fd703f63f9c0518f9c84db53dc7d28faf01463e52120d18f09ea13ec7f14235815600320d5d4f7100903867d280e11f4d01061b49392801b00348578041001a0a5a020c5fd0081043e93e92fc808306ac006810f1f42043c00682350a7e36ec6de804107c60ab404881eb03c211ec1208c7d201e0edc9b4941710923df4143843d01d90906087800d046a01041568219048209b43bd92c900da003437683ff0bfe440c12d825f047e50ec579872d15d5010600690d7008208d429f810f055a39ec87e905b03fe1ecc3bd92c901de17fc8814235801a08d4797425380da49fa11ac00d021e43e487e82531f42) (ReplayFast.packedGroup 6 0x342ff85d50ba6074492381c1018f005c01481d28153104c86b40499a9a012202fc09300e615b42dc81d10ce2175c93e8aaa800317fc0008067001a013403a80cd07fe068c2dc805f036202a46a980fd011a031c0c9818905a60dfca98835d0bf6091c07940fd80ce01340b381b501160f742b281070065031e0668d530bfe05d4063837516862d1c5a28ae50d8616148bc40c7a10e443c81a863922fd02a6066805f036217fc0008067001a01d41ff81a301520db40c9818905a6495407e837f2a6218c40a193bf05620d74a578461037a0e8c0638d4d01e607fc0b981550826204c964825d03ba06b46828d0119822adc5e18cf7099249aa0d6c3110d86097c8bb4173a1ae436c7838db3218902a6066805f036217fc1ff800102e6059c04591c50bde311c05441a996922d1c38e8b448153438c0548afc82e7033402f81b10bfe0004033800d009a023406381a9032a06bc11981731a9906a62ff800d0b7214440c581a928d6175c94e40c787fe438c08d80a92afa17bc1cf80c716ca53446a640c78a22062c24284f080bf17fc0008067001a03340638d5300be064c0c481ad011642d49208565020e0ab414b818107a2048c6a88b4e852f241c48141ad80be06240c980cd018e354c0068001009a17fc03385b903a202342eb926f00262aac83a812d05862cec14b81ad16ca4372161d0e302364f9cabe82479a9a0e7c275405f819a031c6a98001001a17fc03983ff00ce087c161820d0116081c8e285650be617bc08382c5032a091ca74836b060218b402f82c713b6060462342c7a1c60b1c0c08560858f240c46f831511c90b160c582fb006a03840be90e31aa21e22161cd53001a01342ff81d103aa175c01492fd025a03840bad0d721c655fc209880f0eea026c78340c7800202bc00685ff00e60ffc033821f02ea08340458207238a15942f985ef027a031c98f8357027e4efc52342bf89f613e47ea40eb81d632cc645831119390ab687180a901d504f60b88034818f013406394af2952075a063c09300e60ffc033821f0bae060497e813d018e0daca744175812600342ff807307fe019c10f80cd0ada07442eb92fd03d211046a6927d0a2219c483a81950276081486b90db07de045c7ca4001817217fc156800105a60624a989126800303340d880b901d2003403685c3032a05bc0ba8d5305f60afc04885d7000208040f542bf960a2be458187ef15f50ab605c80e90bfe03341ff8179037306240d5c26d224d05e6048819502f605e40b78d5305f603848718d510f1200c42eb8b008237411488e8f5323f24652075cb57165a0c3c58d40e18ac62c5c594830b163103361ff8073019a04841db81e519b2046c09080d98172060ca6d40cd8bfe03641ff80cd0ba6491c06e81c0819f318462f872b188503362ff80d9247e003413f828900e615b41ff85b9019e019c10f80cd03563074a5781b901c20a1c0ca887306fd0386006827f00e60ffc033821f183a52bc0dc83dd0b72177c03a82890bfe014c2b681a301c206541bf953106ba34e432280c501d600cc21281b51a9a03cc14dcb8d1bfd07fe3fb8c2518410386006827f00e60ffc033821f037202bc03a82890bfe014c2b681a30b72062494a81af05f61ad432280c5006606d46a682730466038407941b981861be20d7c067035d06ae066800d00e6033c1ff8067043e036413f82890ada16e40dc82cb035607fc14384ed01de47da143c2fb02fa05dc13482bb0c8a115c7a541ff80ee08d40ca41ab819e019c006805301b206f404681b90596175c06683ff015e01d42ff923f034616e46a6814d032a34541ae8359248217ec1cf8f9901e637fc0fe81ab03fe097c1888d010b0a33f212fccc3174a132465d41ff97f60c443fb40f395d62dac5b48b6d16ca03cc588414d9a9a0ffc17d8189029a06bc11980e116d62cc41858b40835f0ffc2f79079075105360b190e304e6244c1b48030819b003403980cf07fe019c10f85ff01b248fc13f8289019a15b42dc8193031605340d78c1d0a220a6c07782bb087e1914387826905d2097c62381fe84bf311c87141ff81c2293c57f8ac5205a2c0a0d7c3ff00ce087c00682890bfe01cc029856d0bae1444077843f0c8a05960758027047103be1ff845709020ea42f784f0819f02e4872806d0122003406c827f00e6014c1ff80e901de038c4ef88a3019d03be06c81ff295e49242dc800d21ca01b42ff923f04fe0a2403980530ada0ffc07580bb246a0304062844b03ea302c903933d0c8a48340ca87fb0d6a058c37d81af1aa203bc0b28b0304be1cbc3948b4684bf451c57c40ef9d6203bc6ff84f9035503be58180ef0e522c12077c0ef07de13d406b8f4c835f2c040d78dff08260fbc26841ffa1ca01b4048800d04fe01cc1ff80010182031499e80bb0ff61182074c06d07fe09b4a1d40498466012200ec9a1003a287a06cc00d00a607fc090923b0b72186c9f0802d03ae175c555812d0baa03b414381f501d202bc03385ff07fe170c04591c50aca17cc2f7943d01b20db40c9825f035e06ac97b84fb1f91097e12f829d852e547a12fc25f0f6e1dd404d8f46852f56245be8b78835b4f9459040d9835a0dac0be921b01b10a1e006805303fe048474981d484e7435c871957f046503a600681ff0b720864074426989065432133c3ff0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac042c20d04fa0dec09382e6802b0034000822f0ada16e400a80ad010a177c03986e90db203a4099845709023d2c555821b018d03a62dc800d045e177c36c86e900e615b415386450902043a042c3e7010a03a405c40ad802a003400085cf01b202b40924085802a0034000822f0ada16e404281050bbe01cc37486d9025204ce10c864482530ffc22b848109d22aac273801f0469049609480b8820b0034981800d0002021400a85b9015a049410c800d024609640824129a1ca07da092c00d054e07dc05c412389020d2a08ec2db052102161f38015078e021405c410587fe4c5408284e9046a139a082c45d0249024e91f91ff03a102168de85f70ff501be01e80470086385a00ac00d260600540dc80b880a70b6c07d40158bfe14440298093001a000411785b900de177c03986d9002a043a037c5cd001a4c0c0068001045e014c049806f023a17fc28d80b9010a0a0c19c86b3020a0c0a08ec053021f16e455580d583d602ee04780b881270034000822f0ada16e4049945525fa08642438489015a49f4a1f80d4815b08bc137829f055602b410d929a80df0034000822f00a617fc2dc80bb0bbe01cc37486d90202043c97e8015891618dc21383b70aca00549dc806f227a09f460592c0821f005c01491fb03a6302c9c940bb8b9a014c0068001045e17fc08192fd0a92043c05d8c47247e1a4419c82a10d660c0a087c00d260602e2081c017005212b44eb40538ba6014a080d23f2546074207ec0fd0ad231f4219902681fb045427d84f9033a490c20b4053801a000411783ff0b7201cc2ff85cf020209f4029821901fa17bc1ae8feb021e0e8431d82b508c103f62dc800d000204040298323043209f414285cf00e60f9c1e3822f0ada0ffc07d86b5253a44f43228073031a02e40c4912701fa4cf2029c5ff00020034117810300a5043e1ff913d294d014e2ff851100a5025ea36942a80a70034000822f0bfe040491f85b907fe01cc13e80fb188e173c94e805307ce0f1c2e1833d05d202e40878115012e2c0208ad58f020d043e0b78140820f3bec63e8ff8820b0d84a6d41018b9e0034000822f03a2040416d811d043503ee60582b5043646940f385fa812f025c07d907b205e55148b740979d6204144078775012e44e401e8f1c820b04cc20783ef2086464c8fc8f50812f1dd43c780971e9a3bec8338ee88207290c19e4085810a055cac7819d1df645447fc4101800203c600680a3845e0d02029c00d00020f2c1e38053050608bc051833f06820d5c2e7823d1ac20c0c15a82db033e18d2051c001001a0a0c11786e90bb2358401680a280a70a0c02983ff018644fc9a589df076e04140808cd91e65000600080d9a6060032062d40721c6354406740bb8bee55246fb4001818a003405d804d000215242b680d924aa17442e785cd018202bc0c68d5301e2022c0e7802925fa04b40918f9881e300342b68549009a173c06080670aca023408381b711d103be1ff8067043e01348b4803302524bf206cc0c50176019c006804d000215242b680d9051e0a942e780c101ba037e0ed820125f9036606280bb00ce003402680010a9215b42ff85d10b9e17340608d531b5203bc0e780df0052063c97e80d9025a30d2077c3ff009a17fc6d4856d0a92173c06085cd00ce06dc04591c50aca17bc08380f081bf17342e785d10bfe01cc1ff821f001a15242b685b905ce073c06f8029050e03bc11c943e81e300cc4ed82c6818b03c405d8067001a013400083ff0b7203140e4827f031a07140dd808d04a217fc1bf9531032606241ae85fb073e09dc6a6829b160103ce026850081e3031405d800d00020bc4033804d03760944135827f0b9a173c2ff800d07fe019c10f804d0a9215b42dc812101be0a1c077943f087e059206fc511029a065206cd0e313ae033413940c5800202ec006804d0a92048428040c187fe019c10f809322d203ca05dc00d000215242b685b900e6173c05d821901e6354c06092550bfe0454006856d0a92173c03980f30b9a174405c8193031201b40f581f718b2099c906812321c63544a8f40c1817600042e7800d0a92030414781bb039a0a9405c809100da088c0f540c1817600042e685ff07fe02e406f80e902f1028e02980f1076e4f840f282e1039e008c05140bb8002173c039800d07fe02e403690e503d607dc06c80c50182118405d40d981724394036809100a6076c10b93e101b2090207ec45b02190216042815881e7024c08740cd80ce0ffc2f781a7075102262ea85d30516074202fca470ac900d60f2803480030334006800101be021c02f85d503a20b5c607405f800217fc06680df00ce02242b29077031e0ffc8e285ef0be607940068087043e01d403981a3031a060c09391b108820dac02f8d53025a03cc4398d4c80bf040c2dc805f051e18c47be952108a9037e05c8183035502b62e18055057a350c6c291f91be5000600080cd001a03f42ea8155009a08340458c0f03ae00b40568807031204fc6a98afc815b16e400085d30baa003407e8155009a03341068c0f03ae00a45558067011615941ff85ff01be02b427084d30329037e2ff80010ba60ffc00680fd02aa0834033808b043e081c03981e9027a037a0aac5d30bfe0ffc05c9207012203a40f5819502f605bc0564143a9de02a207ec00107fe) (ReplayFast.packedGroup 6 0x342dc801504ca02e491f805f014a37dc605824906d2503c80e40a5801a02942dc82650172175c0f540a5a47e04040e8862d18161c52042d12b22823cb48a490e302b60fbc06b405f8b72003400a82650172101c04d8093247e00ec2eb81eb00be18c431680850915026e17180fa810b02e40b78019027d018686a8f0523d639d202fc00d0b72005413280b9080e024c91f80010bae07ac951940f00be545ca8d857924fd017e34882e505464a8c00685b9002a099405c8407012648fc11780010076175c0f5867b03f215dc93e85fb014a0654279915f281a03ac82890d1218620a4804403b845e175c0f586b302760bf4605940f18b100d6073802723663342013cce519c61c746704015800217441d885111a9a312a000c5fd0b86000401a81e10122005402a8d64802b16e41ff8035002a019c10f800100761b5c373800d0ada191423c83e303c2009c21684ab025100ee00083e31d1200d600680150b8600d402a80611ac900d61ff801500ce087c006800107c615b42dc803500761b9c36b8607109219140148067009a0f8c0c68193096253ac21292770746022c0ea85db039d00ee2ff8001006a0f8c13a85b90002003423e83ff002a019c10f847b287e00d429f805d275e21742b68849015e02cc0c68193096610bc337915f087a025c7e9829d00760984764403b8136547c6c5828d0ebe52d40688ebc806b0ffc00a8067043e000401a86e7001a15b436b8645007600a40138085009a17342ea81d703a60b5407c8c0e806b000401a803b07b643c201ac03b006a017c0488fd280bf0034113801507fe276c2f7808b238900d601d800d002a00d4014804d01ba075201ac03b010a174400685490d1e00541ff8035038a022c8e285ef13b6438c4bc8963062a256a01ac05f006a438c4bc89630616257a01ac9db0bee00d202fd39b006900ee006801507fe019c10f80af00020f8c2dc856d0c0e2aac23e847b287e17fc06685df1092021429f803b0302022c02f403b88fa019c10f847b287e04b413285c3007602a406082891fa602ec04d8fc081770dd40d4828d0176104c407877528023bc40a58ee0818319c4253843d034a08140608107029e052c77440c1813602ee1308f2e8153438c6a88233012e129c0c78289281900ee23e8067043e11eca1f812d04ca013491f927522be075415182a100763f4c83b915f247e025c1ba80e114ae1f9c770409b89f23f2a04bd0d721b6354405483ef101e045c3ba8f03051a026a042c3ff002a019c10f800d00020f8c2b685b9045e01743768549109255541ff8067068212dc14181c524320ea42f9803592c624bc12a8956802b000400a80bb03c1007661d93eb06fd005601a8015001a0aa415880c10462007431880c6803b007404b403580e6003400a80c10462000401a82b5010a11ec063c461076e505c05c4085801a08c41f18084806b003400a80c1046200741ff8097076e031c98a8035017252c41d240c78c620a941408461281e0e8a04bc00d046200041f1856d012d030600680010b7200741f1856d07fe177c03986070177024405d401d8566007204bc849010b07ac05c4015801a152400083e30ada005415982a91092021200ac00d0a92146c000856d0b86007404b80151091025e00083e3010b0354aaa401d87fe16e415b90e504964fc200ad303064100060068015009a0004117801d299217fc1ff8067043e15b409780970882024c04280a301820ffc388817d018e191422b91f0818f16e436c82f704d10306026822f299230741ff8067043e46c415d817708ba46a41d1808b253902b622091b104f6297c5ad88191641025e2ff8511012d028e14286e90ce1025e2ff8d4d002a0034000822f012e022c6254097801a0054000822f016600742ff81d1047a4a742888d4d012e49dc19194af028a031a04bc00d002a0074000823d009a17fc6a68511045e074c01481d1247e0a14059856d012e0304066827b02562d948c64097801a0074000822f253a0a4400a804d299230741ff8067043e0f1c04b85d3001a005400e8001047a17fc6a68511045e074491f80b3015a17bc05140ad9a9a144491f80b3188e045458040a3819e009408d401d801a00542a485cf000217fc2e180ad0d220074051837901be19041ff8067043e16e40c6812329d22aac0bb80272351037e11783ff00ce087c02685b9204a063409184df155611040c98189004e10b439a84ec81470034059856d0a92013406083ff00ce087c06f85cd038a028a06fc22f0bfe16e481281231556009c014929b088210b4a1f86d90e1a276c08a88d6803b003400085cf0bfe152400a80ad0d220074288800d0b9a08bc2ff80e9038a037c06687cb105d037e006822f0bfe35340db81c5031a1734059833f0ada152402680c10bfe037c0798a1f1436288c479871d022903a6006804d045e02cc2b68549018217fc0c684df1a9a031e13d8b00803b17fc288800d000208bc2e785ff002a35342a480ad0d22068c2e185cd018e07140db8339148608cc06f89cd143e288c34d801c81bf4bf435980ee818f17340068001045e173c2ff80151a9a152405686910ada0134060806712da033411980c705620d0414180de818f17fc97e8469009a02cc2b685490182031c14190351e8e45fc8f0910e818f08bc0e7833900520c0c35992fc815b)) (q (ReplayFast.packedGroup 6 0x64c10b80cb004e03b200fc5b90002012400680450026005401085df045e02bc2018659115a0134107801f0046018c0c38c3b057612040c9931304ed009e21780270181011600980af0092004c0108015080616e40528659003e00342a48541009a00042dc8045075a083a022c403040e01e494080450bf61c4406c404980020eb42e78013001a005401085d7078e41d41f18061080616e40c4819325de0f4412c85ef0e1a42d4024951701461912030c04d227a083a009c021002a000400681f90b7241d41da806503d2037413285df045e481c03080b903d605ec8a584810326004c3c64065801a008400a83c70b9e03542eb817b019a064c8de4027853a009c063875f014d00d6456889524c20b7c31795312ab900862ff8021015e0084046808b0b720054201800d00d2024c2ef8659011a06f411781f9000209947df81e903ea008493480cf019207840c3812d01a2019438880f1006a08fc27980eb028501961068065037d024e00681f9000201a42eb80930151037e6dc8de11a8247e46c140d980921912054cc53188231443958fbe814704bc22080a2811b00c400a800d00d200840fc8001019e02347df80a9019327cc4e2872b13dd02a62dc85df045e07a40268265080607840c38481025a034409081f309b60a24a26408d801a000401080690b72033c00a8403009a19640fc83cb0bae307494e913d01c600fc04685fb0e2246c2053cf1f09f63c8a034c001075a01a4057802080d3003400081f90b9e17447df80a500d216740e289db0f96029a034c5d10b9e0034010800103f23efc03480a5801a15242a08015080600040fc85b9030e08e42408d6280d3013400f8d0d02050126106820729d249a403291b108b20324086402180020ed40348c0b001a16e406e8265002a0364024822f0bae06f401081f103d21df40fa809103c200040fc85b90bee078c8a5805701c20814896913709f6447a010c1f90002003400a80d9012207842dc80dd04ca01a4024822f0bae07a40f88c0b0efa034415a840301f60a9c15180a52296008479940a5837a0292024c01502f60ad460584030b7252bca1a80a900920b542fb84e2815316e42ef94af02f600341328001080607e49dc914b0bee46f427880df085218eca3592cd060202a2034c01501b2037407485d703d2003411781f1060207ac2dc82650122078400081f902f603bc91f806122964fcc078806901a103c6388836a81a303446a98b2d16ae0c2c59e4061847e15e40308c131e4e43bc149906c81df036400a80dd01d2175c0f4800d045e07c418085b904ca00040fc940f014a452a074c00d000207e40e8913d247e452c071c5790bee304c623914c81c339d49478f0481bf05ec71040dd801a005406c809103c200040fc851b0b9e07dc68f8db91bb604446f4803d09f6463a06cc00d0b72036413280b881b3173c0068015080616e405c808f030e196409140d587ce02e2068cf0521a2430c8fc9008802b17fc00a40cfa47e0eb48ff907709b5031e786815b21d5006600c93e0802b0054057800105b1029ea03955f1f2d021615f8d511e3e448c873882d224101de2dc81d7250205a202fd12b22823cb487a9149010a13d423591e1025e408a018c001075900560fc8001001a00541d880d907c616e402f8097017201dc048840703d619f42f7803108f6545c1578c0b06d231640e595810cc6503a04bd1251e4e450c6d990ee80ef16e4006801500020ec406c805f00ba0f8c05c827103d604b40fc809b00ee064c259842f018203ac91f80270532447a03bc5b9001a005400083b101b2017c02e83e30bbe02e413881eb025a101c0fc809b00ee00d4253818b031e029c0de80eb01da025a053d13118262d4433f8579014e0dac03480970fce3c8204dd12b1e5a43d46d9914880ef16e4006805d07c600041d880d9017209c40f5812d080e07e491f809b281e02a4259842f018d017e0068001002a07e405c85490a82146c1f181eb1092350468f92d31b71005600083b5002900ee89284fb2275005601d800d0b72005413280b90312017c066822f00ed03361ae867d080e17dc05384e305b644f202fc03b001a16e400a82650326017c00081f9019a08bc0428d4d004d033601d800d0b72005413281890172017c066920703a244f41698c5906fd03360c681890172101c006800103f216e408e81df01f644f480e8579182603168928f272276450c8779579204100ee006805f0b720054132800103f200ec062822f010a03340de80cf0bde304a067cf272276450c877882d21a9033600685b904ca02e42038091019a503c60585d70061033605c84070122175c2fb803106d2029a062c03b148619f400685b9002a099405c840700be00040fc85df0bde17dc19e80c5019a302c15a82d50436070c38a84e32b1a18ec0c5816f0196038c43f912c819b44f4609927f03fa2bf2062c407277250ec062403b801a16e400a826500be00040fc803b010a144401a40c78182090c063875f1e4e080c70f40c79cf2080c87740c19e0a1d7c861404985aa03ea01dc03b001a16e400a826500be00040fc822f0506311c89591411e5a0ae487a403b801a16e400a8265017200040fc80f1009200ec07580bba1ae3c1486d8db3218502a605c943b014b03ac11f8060809303c402f85110091017e00083b520ea) (ReplayFast.packedGroup 6 0x3e0405e8fac80930004452910b0b623ea48d68f808053012c05980af00923bfc05980af1d9200a416083ab0f7a3b542db8245263a51741128ed30f5e155c3048861238a3b5c74e83fd1d9d00a6000802880a70f3c90785748093012403280768093012c4528001009100ee059803a809702bc0318fc0809330fc44b4019816602bc7d18fc91d9600648fc8f6080333f2400c8eca8053021c769401980ee020402f8121009601dc036861300520a0c10885010a8e0062014c613008600a403e83ab2a1e082c8e283a707fa1a047e58053009100a601c802910fa4292036c07700da3f344438fce80db00e403a857d114a180c695806d0051017e765807700be0206000806480bf048402580770072017c040912d114a0eac01a807d0b2645ec8e283eb07fa3b340219401256e1dec072834f0a5e3e22040c05f0242012c0408067075600d403e82130b2647141d383fd148e4b1a040c0770072433c014802502b61b24040405f810645ec02f8ecc810701dc03a8083010a437a041cfcf01a6056c0414087a72e3b02042d0dd110e3c1a041c6c91d96020602192f101ad01f6025812117d101e630c80010c2d01de0578fc080df02043d883bf2156102a036c0430a7501a601c90e880cb010c8c48fd080c700e47d94061a6b64ff202ec6b700b9017e443917880bb10bc25940538242012c8b2923b02e205b45c8404987de13d49768220808b02748f4825680830f0c1e786bc807f000c71c403b80723b1a01ac21117d1001e10185ab2a9a001c03e402d88d60e0c1f79523287100a601c9132800f001c06d40278406489a012c0391e41008ea0b84cd224d008678a80031d9d007e01e948a802f100403686fd07de13e44068017283a202411f8557224e4f541d4401d87e216d200bc40100da13e41fb86fd10262034a0e88651012155c74e83a9077e0bba00ac0f72871004e0008fd0801b01bc0cd40018bfa17fc00693030b8607e400080150026008c10480250dda005c04881e10b9a175405783b1240e025c6288c4d0b0a2f5a00bc5c303f2000400a8013004a1bb4011800d003e078400b8029003a07842e181f90002005400985db075a259a00fc5c303f2000400a8013004a1b5c0118feb003e026c1d680010b8607e400a80130baa082401385f1008a0082013c5c303f2000400a8013041216e44b38c5118aa07b43918c4a804b0094057800d0b8607e4000801500260094048802d0b9a008c20382090b720ec401a85d50ba6009c0f581f100820ad46058049090200fa016c025015e00042e181f9002a004c01285cd001a008c20380910b72174c0f5885d00a6009e2ea81d106620222012c0230b8607e40008015002600340128403017201342e68027040e175401d833100ee19f4016403b8baa461c85a877f248e01da016c04d0dd21b641988379012a0362013c5cd009a17542e9803a804b170c0fc8001002a004c00680230172007c01285d50116064c02f8027010a312a013c1f9001a00042e180150026008c05c801f004a01340c485d506620de43718327025e075c03b802d079e051c06f8193040e068ca7480f51a9a02b2012c01f001a07e400085c3002a004c01180b9009a026c2ea81d303a2145c19880850042064c0124023801a4c0c01185c303f2000400a8013004e07841d685d512cd009e01380af00020eb42e181f900020054009800d003e008c013804d0baa174c01d922b1f7e174c2ea85b918a231044b3872f0e4a312c0f18c548077100c2dc81d103a619a432c80290342042c0e340278046100c00f85c303f2000400a8013001a16e41d880b90122009c01a85d50ba6042c0c3848100760ad46058041007e01262ea862f219a01166268c510afe313a020c2a7056e086a01fc6452a2e15bc2bc8b912772452a01dc3b1182644f42bc914a806b4494748914d1e4e00ec018c3f90825009e91f92832456197414881d10de617740f84023801a4c0c2e181f90002005400980232456007c0188035013617540fc80010b86005400980910b72101c0f68026806b170c0fc8001002a004c2ea81f9000200c42e1801500261bb4011803f0171009e1f185b9001a170c0fc8001002a004c37680bb0292009c1ba867d0bea17bc4b195170c0d00c62e181f90002005400985d5006a02bc2e181f900020054009809b004648ac2888030806b07e40008023017200d401fc09b01760dd40458c40806b07e4000800d0172007c02f85110b8607e40008015002600342e980232456007c2dc808b007e17d46a68034807f081c026922b0106021c0ca9295008217ec8fd803f021204e40c3403599c2333c39280e6804700349818022804f0dd462287231891008e0068023080e024400f85c303f2000400a80130baa074491f85b9004e022404d81ed015e00c61d88c4b18a21cbc6204027801a101c2e181f90002005400985d503a248fc89e85b900ba08f405783b1018a304c5a88579287649fc07e8c4a8047003400085c303f2005400985d5003e02e41d6804d03a6068460e81d1247e56048984021a24a450c8778f27052a4c8200fc5c303f2000400a85cd0025005602a8dd6802717fc01881f9000200342dc804504ca012400980150042177c11780af080600d445681e9009a3efc00f81b3037a4c7c94090b505624fac2fd85770c7e064c12c818d0106))) (q (q (ReplayFast.packedGroup 6 0x540068f170026170c204800700421fec2a6823f0aae37ba003c46b00260fbc20788110ede001c4064019a212005600a8017815600347d14015801a01a40068fa3001a3c440068015258a567a00ac015002600343fd92f90ef64b2411f825d0eea203cacf841325fe1cb48868603221d0056006953f1e21004e009800d1cf9004e0068013002a4c0c8854015801a442c2048001001a44341f8800d0b6a3c42009c00d221600342048001221a559484f400d801a00540068409000600e47d9800d0026005c20480031fa20ffc00d8013001a10240018017272e006400e8fd107fe007c30185671f960fbc207880f10264abc96488311f0e3f4ca4784f900d61b041ba85c704ba1ccc2d48028803f10240018ecb0812000c01e80352985007600c8017003a141c23c83e524164ed200ec409001a000c76580170032141c01e94c325e201743af40198032003420480031f92005c0068409000600b47e54019801a10240018fc9002600f400684090006005c7e8803900a63ecc00d80191ec210d400e94b4803700f47e683b71ad6149410180572a2a161a00cc00d0812000c00b803d05fe3ddc00c93971f0e004c7e8801f045a52cc3fa880f1e56006a00fc06b0d92054c037801d89f6006e3018fd28033005c0068409000600f47658fc925f2530c3ba92f10ebe203c24b8412802f003410a4013801a10240018e390026003401e83f1033610bc9c6880f255e102400180a1002e006c234801880370f9425b86b72a2100661c185e4802f005c7e4803d07e2066c217938d10221dbc40787f5101a10d47b0808f009e010406182ff229e015caa680332aa2011c1418469033e1be200bc03d07e2066c00b8fc90706058421a8f56802f4e5c01e83f1033610bc9c688110ede203c3d792af0706005c7c48f7929a6458c7cd401782c2544c7b694d31edd004e0068013001a0056204803e8027102400180611d95003600680130049003600c800d002a005ca478013005639b200bc00d002a4c0c1f880130706007c00d801708fe43c4719824507e205747224017848a38bc23980171a9e399a00dc01f001a005420480010b86015400d80131c7900560098ea7003a00540098ea8803f02ac006401d801a02ac009801d1d4e0fc4207880f0fea47d4727401d80260bfc71d83f1081e203c72f83f1070608aa006c00d0033004c00c40178b6e0142006c013003a38549c68013003e00bca4f801d1c4e0f8c1f880171c564ff435e8119085e11f4006809f00f6386a017c013003a3854009801d0812007c02f8e271c3a0f8c9c6880f002e1ebc71586e10a1e52048b18e18803f004c00e8e25003e0054713401f803a004c1c18e25271a203c1f887f523ea385c17f823680370f8c04783fd08f2061c2dd810b0a0e43c417a92e50075004e00d801f0025006e00f801b01561024026401f807a170c1c183f1271a007c0cd880f10264b2443287af28ba195c2db802f08460f02017c7af048a520ca66825b0b0201b200dc01b00c200e420480012269006e017806100361024000805f0092531200dc01b005f0184009c4090025006e030806700c210243fd823f00c600048be91f9236a00f4204800125a64be43af851b0ee610bc0328e0f235e0bfc00d9085217e054423781fb10aa4a4405f80450332016c017406d80da16cc1e085e90bce1a8428991ee80db19d433b85ea80c7018c0308067881200048c280e507de3ae2031c4090ff6000403182ff00c20192031c23f00c501968be91f92065018e204800100c2416489c877302fe462c8424061807a462202fc52707c61014048810b00021fec1b38713049a07bc304854c80a7100c1fe8fbc80a311cc9e7404d80023d12023c38323ba16ac5198f8a8083013c946403b88ae064201ac3ef1f9500a611f94e4804b00e4745401988120004756400f815e3e8c057800f0052013400c807300c6011c01d8025114a00d41d5811f031e0634030867f0b1e162c2b580412361009605980248077014c01d4047801e00a400c80b300ea01e402393fd00be10bc0288ed10a4a01b48f14047803201e42878063001e0e0c01480b300ca011c3de861307c61b84a408ed51d863afc2db916323ae1f5423490f0808f019c059807500020ffc10f80511da23b0c8f185b110a628bc8f38005008e4f3475e82ed02be3afa036c38d10ad0196031800f0075018e007826280bf000402f400f815e010c014804d003201cc7e0800f049e018c0328035075601c408f818f031a018433f858f0b1646c40208053875608440268035031e047c030858b00fa02cca9581d104760f8c2ea8e890966014c25a4065807246247de4063801e3f0400c80790c26010c2829189298601261f791848083010430a83e300910106372804127fa1d542ba870b241d018603391c5074e194c750405f87c61b842878073045e527ca1b86bd067a1c6423e847b295e1d5433d943e801f3f0400c800f00be2294031405f80c201e2007c0011f8200e402180990ef613bc00788a50c063eec7cb94d91f7d003e7e080430032000404c877b23ae01e4a61805f00960ef41f7800f21be3f84114887505da3dea02fc0430132530c3b983bb07de46bc02590df1fc221d43f88f7b02c6053c098404b910e3f32024c22f0dda340a014c029009202bc0598ec4809302bc014804b0092) (ReplayFast.packedGroup 5 0x2c00b8fcf0096005630280128017003c76580110036004c7b0850d07c24be43bd877723ae1dbc904860b1f9a080ca49875f25d23e1c217800b005a4dfc7cc82791eed004605b8012801b16ac00840078036003c7658fd1001a3f2c000c015005600040148e3900023f440008015000e0014010c60b1f99006600791f91d95005601080011f46000400380b51d96005497c877724121dec27791e51f9a000400380190c0a3f446a2860f1fa5008600380b70035006600380010032007605a8eca8033001c05b80190037000471c4019803200047d14019a5f21ddc90480070032509c217821c803300047e440179d9602d4003401580023f3a008ce9525a900060588000801f02d40094007802600060038001001d00260008006800b080c00480052ac50026122820304b6558c3dc800b2561001e009800701560022003c0070b86003e001801e801b00dc1fb846b255a02640088758800f007c011801d001e00540038021001a0fdc021838301324ab43bd847323ae009484693b6801b007c1c1801d0046001c01083f7001e0054006846b2559001e00f8043003a05ec0038527293e009c79c8245026a00ba003c01d003e003c00a817b0086001c00d953d2a8e0062003c01f017a005c02180990ef6475c9db82e9000e14640124007803e010c04c877b23ae470c0cb8545001a06140a88027045e358400391fc805f533c012402d8a1a1bb41178e0b09662234674816a805718040004029816e003a003c00703b1009e00390d6804b001c8384023800e4562010c00722a9007e00390f6803b001c8ad401b800e455a00cc007223d005e00390ae802b001c74c4013800e3f02006c00722a500267978007800e10240074007801a39f40068039002a005c0038f0d21de080cacf91eb251e0fbc7cf823f00ae452c8764007801a004c003803725f21dec3bb91d70ede002400c820310b6567c01891eb23b601fc16492f11abe356c1a2800b00b2016c918872d0fd203fc1bb4019801a002400a8fa88013004c006800725f21ddc3b78773235e1dec277803708020064101885b2b3e00c48f591db00fe0b241dd83bd07de4bc411f83450012016402d85c50e5a449c3fd82530a46058c6e28dc920be216409b87d727a60c5c44989d08033003400c4007802e00347628017002a003478b820300261004003801b003a3c541f7840f10221dbca78823f04a63bb423980270225007600a84090ff615342fc85268037005400985c30812184a003c017002a003478b820308123c4c0038f1507de50e427a880d101253c411f83b70045001e00b800d1e26001c78d8015081209b43fd4007802e)) (q (ReplayFast.packedGroup 2 0x42d58fcb29823ddc794933a801b3e8c00d8fcf001e3b2c97c87772412479400a8fcc800f004c00e80111f463f3c009801b000e4be43bb920923ca18147e6400b80163d8400c8fa280173f247d1800b002e3f3c01180110002006c7e88fcb002614341f080430b564be43b9838307ee1f4c234800c8047) (q (ReplayFast.packedGroup 1 0x2002c0b100030014000802100250016000802b1fa200a4002801a800300a400d80071f9e3e8c0078ecb07063f2400592f90ef61dcc8eb800d1fa2) (ReplayFast.packedGroup 0 0x800500110006002801f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31704 : (runProg 6 (evenMask 217) (s31704,get4 s31704 0) p31704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h22 h24 h36 h38 h44 h56 h72 h78 h80 h85 h98 h108 h120
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7207,(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),Z4604,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1997 101),Z5360,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2888 120),Z6621,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3863,(R (R Z7379 u44 44) u108 108),(R (R Z167 u8 8) u36 36)⟩,⟨Z1348,Z4945,Z1348,Z1348⟩,⟨(R u101 Z2313 101),(R Z5550 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6843 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4180 u78 78),(R Z7746 u98 98),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),(R (R Z5095 u22 22) u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2460 u16 16) u44 44),Z5850,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3233,Z6958,Z3233,Z3233⟩⟩,⟨⟨Z776,Z4376,(R (R Z7823 u44 44) u108 108),Z776⟩,⟨Z1659,Z5196,Z1659,Z1659⟩,⟨Z2651,(R Z6196 u98 98),Z2651,Z2651⟩,⟨Z3417,(R (R Z7085 u7 7) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3721,Z7261,(R u65 Z25 65)⟩,⟨(R u21 Z1057 21),Z4668,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2067 57),Z5400,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2924 57),Z6723,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u72 Z289 72),Z3886,(R Z7525 u98 98),(R u72 Z289 72)⟩,⟨(R u91 Z1379 91),Z4995,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z5618,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3117 57),Z6860,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4230,Z7770,(R u80 Z602 80)⟩,⟨(R Z1526 u22 22),(R Z5120 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2551,Z5998,Z2551,Z2551⟩,⟨Z3268,(R (R Z7002 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),Z4442,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1812,Z5245,Z1812,Z1812⟩,⟨(R u120 Z2691 120),Z6366,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3489,(R (R Z7129 u7 7) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7283,(R u1 Z41 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4724,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z5454 u22 22) u36 36),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),(R Z6745 u7 7),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4094,Z7552,(R u65 Z434 65)⟩,⟨(R u27 Z1396 27),Z5049,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,Z5691,Z2389,Z2389⟩,⟨Z3173,(R Z6887 u7 7),Z3173,Z3173⟩⟩,⟨⟨(R Z666 u78 78),Z4280,Z7786,(R Z666 u78 78)⟩,⟨(R Z1552 u78 78),(R Z5141 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2574,Z6068,Z2574,Z2574⟩,⟨(R u120 Z3298 120),(R (R Z7018 u44 44) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z922,Z4508,Z922,Z922⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5295,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2740 101),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3563,(R (R (R Z7145 u7 7) u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R Z7358 u98 98),(R u65 Z115 65)⟩,⟨Z1254,(R Z4915 u78 78),Z1254,Z1254⟩,⟨(R Z2219 u108 108),(R Z5492 u22 22),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),Z6774,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z484,(R Z4140 u78 78),(R (R Z7716 u44 44) u108 108),Z484⟩,⟨(R u91 Z1428 91),(R Z5075 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,(R Z5771 u36 36),Z2421,Z2421⟩,⟨Z3198,(R (R Z6910 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z697 u16 16),(R Z4324 u22 22),Z7804,(R Z697 u16 16)⟩,⟨(R u91 Z1591 91),(R Z5167 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2618,(R Z6134 u7 7),Z2618,Z2618⟩,⟨Z3323,(R (R (R Z7046 u7 7) u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1933 101),Z5328,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2806,Z6580,Z2806,Z2806⟩,⟨Z3596,(R Z7164 u7 7),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,Z7239,(R u1 Z9 1)⟩,⟨Z1019,Z4620,Z1019,Z1019⟩,⟨Z2011,Z5366,Z2011,Z2011⟩,⟨(R u120 Z2896 120),(R (R Z6637 u44 44) u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u72 Z185 72),Z3873,Z7383,(R u72 Z185 72)⟩,⟨Z1353,Z4977,Z1353,Z1353⟩,⟨(R u101 Z2322 101),Z5579,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3075 u44 44),Z6848,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4188 u78 78),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u91 Z555 91)⟩,⟨Z1503,(R Z5103 u78 78),Z1503,Z1503⟩,⟨(R u80 Z2470 80),Z5860,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3245,Z6986,Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4396,(R (R Z7827 u44 44) u108 108),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5205,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6211,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3437,(R Z7089 u7 7),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,Z7267,(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4676,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2106 121),Z5406,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z6728,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4050 u78 78),Z7534,(R u72 Z380 72)⟩,⟨(R u91 Z1383 91),Z5000,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2358,Z5636,Z2358,Z2358⟩,⟨(R u121 Z3137 121),(R (R Z6864 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z621,Z4246,Z7774,Z621⟩,⟨Z1531,(R Z5125 u78 78),Z1531,Z1531⟩,⟨Z2557,Z6014,Z2557,Z2557⟩,⟨Z3276,Z7006,Z3276,Z3276⟩⟩,⟨⟨Z899,Z4460,Z899,Z899⟩,⟨Z1817,Z5253,Z1817,Z1817⟩,⟨Z2700,Z6382,Z2700,Z2700⟩,⟨Z3512,(R (R Z7133 u7 7) u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,Z7311,(R u1 Z45 1)⟩,⟨Z1194,Z4732,Z1194,Z1194⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5463 u22 22),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R Z6754 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4114,(R Z7693 u98 98),(R u65 Z447 65)⟩,⟨(R u27 Z1400 27),(R Z5060 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z5699,Z2401,Z2401⟩,⟨Z3178,(R Z6893 u7 7),Z3178,Z3178⟩⟩,⟨⟨Z676,Z4292,Z7790,Z676⟩,⟨(R u27 Z1560 27),(R Z5147 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R (R Z6075 u44 44) u108 108),Z2585,Z2585⟩,⟨Z3303,Z7022,Z3303,Z3303⟩⟩,⟨⟨Z927,Z4520,Z927,Z927⟩,⟨(R u101 Z1892 101),Z5304,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6551 u98 98),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3569,(R (R (R Z7152 u7 7) u44 44) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,Z7364,(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4921,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,(R Z5508 u22 22),Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z6797,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4150 u36 36) u78 78),(R (R (R Z7734 u44 44) u98 98) u108 108),(R Z506 u78 78)⟩,⟨Z1447,(R Z5079 u78 78),Z1447,Z1447⟩,⟨Z2430,(R Z5776 u36 36),Z2430,Z2430⟩,⟨Z3202,Z6916,Z3202,Z3202⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4332 u22 22) u36 36),Z7808,(R Z747 u16 16)⟩,⟨(R u91 Z1598 91),(R Z5175 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,(R (R (R Z6142 u7 7) u44 44) u108 108),Z2627,Z2627⟩,⟨Z3341,(R Z7050 u7 7),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z970 91),(R Z4568 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1957 u98 98),Z5338,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R Z2830 u56 56),Z6600,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3614,(R Z7171 u7 7),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R (R (R Z7250 u44 44) u98 98) u108 108),(R u1 Z17 1)⟩,⟨Z1031,Z4644,Z1031,Z1031⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5376 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6674,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3877,Z7388,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1357,Z4984,Z1357,Z1357⟩,⟨Z2333,Z5592,Z2333,Z2333⟩,⟨Z3100,Z6852,Z3100,Z3100⟩⟩,⟨⟨Z579,Z4204,(R Z7755 u98 98),Z579⟩,⟨Z1510,(R Z5108 u78 78),Z1510,Z1510⟩,⟨(R Z2482 u108 108),(R Z5958 u7 7),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3257,(R (R (R Z6994 u44 44) u98 98) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z822 80),Z4412,(R (R Z7831 u44 44) u108 108),(R u80 Z822 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5221 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u120 Z2679 120),Z6251,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3446,(R Z7093 u7 7),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R (R Z7272 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z1140,Z4688,Z1140,Z1140⟩,⟨Z2122,Z5417,Z2122,Z2122⟩,⟨(R u121 Z2933 121),(R Z6734 u7 7),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4056,Z7540,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1388 91),Z5036,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2377 u78 78),(R Z5669 u36 36),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3144 121),Z6869,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4256 u22 22),(R (R Z7778 u44 44) u108 108),(R Z640 u5 5)⟩,⟨Z1539,(R Z5131 u78 78),Z1539,Z1539⟩,⟨Z2561,(R Z6030 u7 7),Z2561,Z2561⟩,⟨(R Z3286 u56 56),Z7010,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R Z908 u22 22),(R Z4476 u36 36),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1867 u98 98),(R Z5275 u36 36),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6510,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3524,(R Z7137 u7 7),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,Z7344,(R u65 Z67 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4907 u78 78),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2188,(R (R Z5470 u22 22) u36 36),Z2188,Z2188⟩,⟨(R u57 Z2951 57),Z6758,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z470,(R Z4123 u78 78),Z7699,Z470⟩,⟨(R u27 Z1404 27),(R Z5065 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2407,(R Z5714 u36 36),Z2407,Z2407⟩,⟨Z3186,(R Z6897 u7 7),Z3186,Z3186⟩⟩,⟨⟨Z680,Z4307,Z7795,Z680⟩,⟨(R u27 Z1570 27),(R (R Z5151 u36 36) u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2591 u98 98),Z6084,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u120 Z3308 120),Z7030,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z931,Z4530,Z931,Z931⟩,⟨(R u101 Z1896 101),(R Z5314 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2792 120),(R Z6562 u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3575,(R (R (R Z7156 u7 7) u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3839,(R (R Z7370 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4927 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2290 37),Z5516,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2998,Z6805,Z2998,Z2998⟩⟩,⟨⟨(R Z510 u78 78),(R Z4160 u78 78),(R Z7738 u98 98),(R Z510 u78 78)⟩,⟨(R u21 Z1467 21),(R Z5085 u78 78),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2434,(R Z5787 u36 36),Z2434,Z2434⟩,⟨Z3206,(R (R Z6925 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z753 80),(R Z4346 u22 22),Z7812,(R u80 Z753 80)⟩,⟨(R u24 Z1615 24),(R Z5180 u78 78),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2639,(R Z6158 u7 7),Z2639,Z2639⟩,⟨Z3359,(R (R Z7058 u7 7) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z982 91),(R Z4580 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),Z5347,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2838 120),(R (R Z6604 u44 44) u108 108),(R u120 Z2838 120),(R u120 Z2838 120)⟩,⟨Z3620,(R (R Z7181 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z7255 u98 98),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),Z4656,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u120 Z2054 120),(R Z5381 u36 36),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 (R Z2911 u88 88) 120),Z6715,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3882,Z7516,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1372 27),Z4989,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2342,Z5599,Z2342,Z2342⟩,⟨Z3105,(R (R Z6856 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4220,(R Z7759 u98 98),(R (R Z590 u16 16) u44 44)⟩,⟨Z1519,(R Z5116 u78 78),Z1519,Z1519⟩,⟨Z2537,(R Z5990 u98 98),Z2537,Z2537⟩,⟨Z3263,(R Z6998 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4424,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1787 u36 36),Z5240,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2685 120),Z6360,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3456,(R (R (R Z7121 u7 7) u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7279,(R u1 Z37 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4702,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2140 u44 44),(R Z5436 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2939 121),(R (R (R Z6741 u7 7) u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4076,(R (R Z7546 u44 44) u108 108),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1392 91),Z5042,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2381 u78 78),Z5675,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3160,Z6877,Z3160,Z3160⟩⟩,⟨⟨Z657,Z4271,Z7782,Z657⟩,⟨Z1548,(R Z5136 u78 78),Z1548,Z1548⟩,⟨Z2565,Z6058,Z2565,Z2565⟩,⟨Z3293,Z7014,Z3293,Z3293⟩⟩,⟨⟨Z914,Z4488,Z914,Z914⟩,⟨(R u37 Z1878 37),Z5289,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2729 101),(R Z6536 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3547,(R Z7141 u7 7),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,Z7351,(R u1 Z90 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R Z4911 u36 36) u78 78),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2209,(R Z5487 u22 22),Z2209,Z2209⟩,⟨(R u57 Z2955 57),(R Z6769 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z475,(R (R Z4132 u22 22) u78 78),(R (R Z7712 u44 44) u108 108),Z475⟩,⟨(R u91 Z1424 91),(R Z5070 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z5737,Z2415,Z2415⟩,⟨Z3193,Z6901,Z3193,Z3193⟩⟩,⟨⟨Z690,(R Z4316 u22 22),(R (R Z7800 u44 44) u108 108),Z690⟩,⟨(R u91 Z1584 91),(R (R Z5156 u36 36) u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,(R Z6114 u7 7),Z2600,Z2600⟩,⟨Z3318,(R Z7039 u7 7),Z3318,Z3318⟩⟩,⟨⟨Z935,Z4544,Z935,Z935⟩,⟨(R u101 Z1901 101),(R Z5320 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,Z6571,Z2796,Z2796⟩,⟨Z3589,(R Z7160 u7 7),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3859,Z7375,(R Z162 u8 8)⟩,⟨Z1331,Z4934,Z1331,Z1331⟩,⟨(R u101 Z2304 101),Z5527,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6839 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4168 u78 78),(R Z7742 u98 98),(R u27 Z520 27)⟩,⟨Z1483,(R (R Z5090 u22 22) u78 78),Z1483,Z1483⟩,⟨Z2443,Z5829,Z2443,Z2443⟩,⟨Z3210,Z6929,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z758 80),(R Z4362 u22 22),(R (R Z7819 u44 44) u108 108),(R u80 Z758 80)⟩,⟨(R u80 Z1635 80),(R Z5190 u78 78),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2645,Z6171,Z2645,Z2645⟩,⟨Z3376,(R Z7062 u7 7),Z3376,Z3376⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4588 u36 36),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1985 101),(R Z5353 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2850,Z6614,Z2850,Z2850⟩,⟨Z3637,Z7187,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7208 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u24 Z1008 24),Z4612,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1998 101),Z5361,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2890 120),Z6622,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u72 Z173 72),Z3864,(R (R Z7380 u44 44) u108 108),(R u72 Z173 72)⟩,⟨Z1350,Z4947,Z1350,Z1350⟩,⟨(R u101 Z2316 101),Z5567,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,(R Z6844 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z548 91),(R Z4182 u78 78),(R Z7747 u98 98),(R u91 Z548 91)⟩,⟨(R Z1499 u85 85),(R (R Z5099 u22 22) u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2463,Z5851,Z2463,Z2463⟩,⟨Z3234,(R Z6982 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4380,(R (R Z7824 u44 44) u108 108),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5201,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2656,Z6200,Z2656,Z2656⟩,⟨Z3432,(R Z7086 u7 7),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,Z7264,(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4670,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u57 Z2070 57),Z5401,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2925 57),(R (R Z6724 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z298 u78 78),Z3890,(R Z7529 u98 98),(R Z298 u78 78)⟩,⟨(R u91 Z1380 91),Z4996,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z5630,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),Z6861,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4236,Z7771,(R u80 Z603 80)⟩,⟨Z1527,(R Z5121 u78 78),Z1527,Z1527⟩,⟨Z2552,(R (R Z6002 u44 44) u108 108),Z2552,Z2552⟩,⟨Z3270,Z7003,Z3270,Z3270⟩⟩,⟨⟨Z883,Z4444,Z883,Z883⟩,⟨Z1813,(R Z5248 u36 36),Z1813,Z1813⟩,⟨(R u120 Z2692 120),Z6370,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3491,(R (R (R (R Z7130 u7 7) u44 44) u98 98) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,Z7286,(R u1 Z42 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4726,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2166 u108 108),(R Z5457 u22 22),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2944 121),(R Z6746 u7 7),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4096,(R Z7688 u98 98),(R u65 Z437 65)⟩,⟨(R u27 Z1397 27),(R Z5057 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,Z5692,Z2392,Z2392⟩,⟨Z3174,(R Z6890 u7 7),Z3174,Z3174⟩⟩,⟨⟨(R Z668 u78 78),Z4284,Z7787,(R Z668 u78 78)⟩,⟨(R u27 Z1554 27),(R Z5142 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,Z6070,Z2578,Z2578⟩,⟨(R u120 Z3299 120),(R (R Z7019 u44 44) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z923,Z4512,Z923,Z923⟩,⟨(R u101 Z1889 101),Z5296,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,(R Z6548 u98 98),Z2753,Z2753⟩,⟨Z3564,(R Z7146 u7 7),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R Z7360 u98 98),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4916 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),(R Z5493 u22 22),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),Z6775,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z495,(R Z4144 u78 78),(R (R Z7717 u44 44) u108 108),Z495⟩,⟨(R u91 Z1429 91),(R Z5076 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2425,(R Z5772 u36 36),Z2425,Z2425⟩,⟨Z3199,Z6911,Z3199,Z3199⟩⟩,⟨⟨Z724,(R Z4326 u22 22),Z7805,Z724⟩,⟨(R u91 Z1592 91),(R Z5170 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2619,(R Z6136 u7 7),Z2619,Z2619⟩,⟨Z3326,(R Z7047 u7 7),Z3326,Z3326⟩⟩,⟨⟨(R u27 Z954 27),(R Z4556 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1939 101),Z5329,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2824,Z6582,Z2824,Z2824⟩,⟨Z3602,(R Z7166 u7 7),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R (R Z7241 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z1025,Z4624,Z1025,Z1025⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5370,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2897 120),(R (R Z6638 u44 44) u108 108),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3874,Z7384,(R u72 Z186 72)⟩,⟨Z1354,Z4979,Z1354,Z1354⟩,⟨Z2325,(R Z5588 u36 36),Z2325,Z2325⟩,⟨(R Z3076 u44 44),(R (R Z6849 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u91 Z557 91),Z4192,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u91 Z557 91)⟩,⟨Z1504,(R (R Z5105 u36 36) u78 78),Z1504,Z1504⟩,⟨(R u80 Z2471 80),Z5866,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3247,Z6988,Z3247,Z3247⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4398,(R (R Z7828 u44 44) u108 108),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5206,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2674 120),Z6214,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3439,(R Z7090 u7 7),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,Z7269,(R u65 Z30 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4682,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2109 121),Z5409,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),Z6730,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4052 u78 78),Z7536,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1384 91),Z5003,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z5644,Z2367,Z2367⟩,⟨(R u121 Z3138 121),(R (R Z6866 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z624,Z4248,Z7775,Z624⟩,⟨Z1533,(R Z5127 u78 78),Z1533,Z1533⟩,⟨Z2558,Z6016,Z2558,Z2558⟩,⟨Z3277,Z7007,Z3277,Z3277⟩⟩,⟨⟨(R Z904 u22 22),Z4464,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1854,Z5255,Z1854,Z1854⟩,⟨(R u37 Z2703 37),Z6386,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3515,(R (R Z7134 u7 7) u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R (R Z7313 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4904 u78 78),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2170,(R (R Z5466 u22 22) u36 36),Z2170,Z2170⟩,⟨(R u57 Z2948 57),Z6755,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z455,Z4116,(R Z7695 u98 98),Z455⟩,⟨(R u27 Z1401 27),(R Z5061 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z5700,Z2403,Z2403⟩,⟨Z3180,(R (R (R Z6894 u7 7) u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z677,Z4296,Z7791,Z677⟩,⟨(R u27 Z1564 27),(R (R Z5148 u36 36) u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2588 u98 98),Z6078,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u120 Z3304 120),Z7023,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z928,Z4524,Z928,Z928⟩,⟨(R u101 Z1893 101),Z5305,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2781 120),(R Z6552 u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3570,(R (R (R Z7153 u7 7) u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,Z7365,(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4923,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z5509,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z6798,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4152 u36 36) u78 78),(R Z7735 u98 98),(R Z507 u78 78)⟩,⟨Z1451,(R Z5081 u78 78),Z1451,Z1451⟩,⟨Z2431,(R Z5778 u36 36),Z2431,Z2431⟩,⟨Z3203,Z6921,Z3203,Z3203⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z4336 u22 22),Z7809,(R (R Z749 u7 7) u16 16)⟩,⟨Z1603,(R Z5176 u78 78),Z1603,Z1603⟩,⟨Z2630,(R (R (R Z6143 u7 7) u44 44) u108 108),Z2630,Z2630⟩,⟨Z3351,(R Z7051 u7 7),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z971 91),(R Z4570 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,Z5339,Z1958,Z1958⟩,⟨(R Z2831 u56 56),(R (R Z6601 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3615,Z7177,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3694,(R Z7251 u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z1035,Z4648,Z1035,Z1035⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5377 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6682,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3879,Z7391,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1358,Z4985,Z1358,Z1358⟩,⟨Z2335,Z5593,Z2335,Z2335⟩,⟨(R Z3101 u108 108),Z6853,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z586 u16 16),Z4210,(R Z7756 u98 98),(R Z586 u16 16)⟩,⟨Z1512,(R Z5110 u78 78),Z1512,Z1512⟩,⟨(R u57 Z2490 57),Z5962,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,(R Z6995 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4414,Z7836,(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1737 u38 38),Z5227,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2680 120),(R Z6254 u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3449,(R Z7094 u7 7),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R Z7276 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1141,Z4690,Z1141,Z1141⟩,⟨Z2126,(R (R Z5421 u22 22) u36 36),Z2126,Z2126⟩,⟨(R u121 Z2934 121),(R Z6737 u7 7),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4060,Z7543,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1389 91),Z5037,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2378 u78 78),(R Z5670 u36 36),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3150 121),Z6870,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4260,(R (R Z7779 u44 44) u108 108),(R Z642 u5 5)⟩,⟨Z1541,(R Z5132 u78 78),Z1541,Z1541⟩,⟨Z2562,Z6034,Z2562,Z2562⟩,⟨(R Z3288 u56 56),Z7011,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z910,Z4480,Z910,Z910⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5276 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2712 37),Z6512,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3525,(R (R (R Z7138 u7 7) u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R (R Z7346 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z4908 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2193 u44 44),(R (R Z5471 u22 22) u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),Z6760,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z471,(R Z4124 u78 78),Z7700,Z471⟩,⟨(R u91 Z1421 91),(R Z5066 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2409,(R Z5716 u36 36),Z2409,Z2409⟩,⟨Z3187,(R Z6898 u7 7),Z3187,Z3187⟩⟩,⟨⟨Z681,Z4308,(R (R Z7797 u44 44) u108 108),Z681⟩,⟨(R u27 Z1571 27),(R (R Z5152 u36 36) u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2592 u98 98),Z6086,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R u120 Z3310 120),Z7033,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z932,Z4532,Z932,Z932⟩,⟨(R u101 Z1897 101),(R Z5315 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2793 120),(R Z6564 u98 98),(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3577,(R (R (R Z7157 u7 7) u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3841,Z7371,Z139⟩,⟨Z1307,Z4930,Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R Z5522 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6829 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4162 u78 78),(R Z7739 u98 98),(R Z511 u78 78)⟩,⟨Z1470,(R Z5086 u78 78),Z1470,Z1470⟩,⟨Z2435,(R Z5788 u36 36),Z2435,Z2435⟩,⟨Z3207,Z6926,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z754 80),(R Z4348 u22 22),Z7815,(R u80 Z754 80)⟩,⟨(R u24 Z1617 24),(R Z5181 u78 78),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2641,(R Z6162 u7 7),Z2641,Z2641⟩,⟨Z3372,(R Z7059 u7 7),Z3372,Z3372⟩⟩,⟨⟨Z985,(R Z4582 u36 36),Z985,Z985⟩,⟨(R u37 Z1969 37),Z5349,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2839 120),Z6606,(R u120 Z2839 120),(R u120 Z2839 120)⟩,⟨Z3632,Z7182,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7256 u98 98),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),Z4662,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u72 Z2055 72),Z5383,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2916 57),Z6717,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3883,(R Z7522 u98 98),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1374 27),(R Z4992 u36 36),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2345,Z5601,Z2345,Z2345⟩,⟨(R u57 Z3106 57),Z6857,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4224,(R Z7762 u98 98),(R u80 Z592 80)⟩,⟨(R Z1521 u22 22),(R (R Z5117 u36 36) u78 78),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2541,(R Z5992 u98 98),Z2541,Z2541⟩,⟨Z3264,(R Z6999 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4428,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1788 u36 36),Z5241,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2686 120),(R Z6361 u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3460,(R Z7122 u7 7),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z7280,(R u1 Z38 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4704,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2150,(R Z5441 u22 22),Z2150,Z2150⟩,⟨(R u121 Z2940 121),(R Z6742 u7 7),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z406,Z4080,(R (R Z7547 u44 44) u108 108),Z406⟩,⟨(R u91 Z1393 91),Z5044,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z5680,Z2382,Z2382⟩,⟨Z3166,Z6880,Z3166,Z3166⟩⟩,⟨⟨Z660,Z4272,Z7783,Z660⟩,⟨(R Z1549 u78 78),(R Z5137 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2567,(R Z6062 u98 98),Z2567,Z2567⟩,⟨Z3294,Z7015,Z3294,Z3294⟩⟩,⟨⟨Z918,Z4490,Z918,Z918⟩,⟨(R u37 Z1879 37),Z5290,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2732 101),(R Z6538 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3548,(R Z7142 u7 7),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R Z7354 u98 98),(R u1 Z91 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z4912 u78 78),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2211,(R Z5488 u22 22),Z2211,Z2211⟩,⟨(R u57 Z2956 57),Z6770,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z478,(R Z4134 u78 78),(R (R Z7713 u44 44) u108 108),Z478⟩,⟨(R u91 Z1425 91),(R Z5071 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,(R Z5754 u36 36),Z2416,Z2416⟩,⟨Z3194,Z6906,Z3194,Z3194⟩⟩,⟨⟨Z691,(R Z4318 u22 22),(R (R Z7801 u44 44) u108 108),Z691⟩,⟨(R u91 Z1585 91),(R Z5158 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,(R (R Z6129 u7 7) u98 98),Z2606,Z2606⟩,⟨Z3319,(R (R Z7043 u7 7) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z936,Z4546,Z936,Z936⟩,⟨(R u101 Z1902 101),(R Z5321 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,Z6572,Z2797,Z2797⟩,⟨Z3591,(R Z7161 u7 7),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3860,Z7376,(R (R Z163 u8 8) u36 36)⟩,⟨Z1332,Z4935,Z1332,Z1332⟩,⟨(R u101 Z2307 101),Z5529,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6840 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4170 u78 78),(R Z7743 u98 98),(R u27 Z522 27)⟩,⟨(R Z1494 u85 85),(R (R Z5091 u22 22) u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2449,Z5840,Z2449,Z2449⟩,⟨Z3211,Z6931,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z759 80),(R Z4364 u22 22),(R (R Z7820 u44 44) u108 108),(R u80 Z759 80)⟩,⟨(R u80 Z1644 80),(R Z5191 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2646,Z6178,Z2646,Z2646⟩,⟨Z3378,(R Z7065 u7 7),Z3378,Z3378⟩⟩,⟨⟨(R u24 Z1001 24),Z4596,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1986 101),Z5356,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2858,Z6617,Z2858,Z2858⟩,⟨Z3639,Z7204,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7209,(R u1 Z6 1)⟩,⟨Z1013,Z4614,Z1013,Z1013⟩,⟨(R u101 Z1999 101),Z5362,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2891 120),Z6623,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3866,(R (R Z7381 u44 44) u108 108),(R u72 Z180 72)⟩,⟨Z1351,Z4949,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z5572,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3073 u44 44),(R Z6846 u98 98),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4184 u78 78),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u91 Z550 91)⟩,⟨Z1500,(R (R Z5100 u22 22) u78 78),Z1500,Z1500⟩,⟨Z2464,Z5852,Z2464,Z2464⟩,⟨Z3239,Z6983,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z809 80),(R Z4384 u36 36),(R (R Z7825 u44 44) u108 108),(R u80 Z809 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5202,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,Z6202,Z2662,Z2662⟩,⟨Z3433,(R Z7087 u7 7),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3724,(R (R Z7265 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4672,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),Z5402,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2926 57),Z6725,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u72 Z334 72),Z3891,(R (R Z7532 u44 44) u108 108),(R u72 Z334 72)⟩,⟨(R u91 Z1381 91),Z4997,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z5633,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3132 121),Z6862,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z605,Z4242,Z7772,Z605⟩,⟨Z1528,(R Z5122 u78 78),Z1528,Z1528⟩,⟨Z2553,Z6006,Z2553,Z2553⟩,⟨Z3271,Z7004,Z3271,Z3271⟩⟩,⟨⟨Z887,Z4446,Z887,Z887⟩,⟨Z1814,Z5251,Z1814,Z1814⟩,⟨Z2693,(R (R Z6374 u44 44) u108 108),Z2693,Z2693⟩,⟨Z3495,(R (R Z7131 u7 7) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,Z7289,(R u1 Z43 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4728,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5461 u22 22),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R Z6747 u7 7),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R (R (R Z7690 u44 44) u98 98) u108 108),(R u65 Z441 65)⟩,⟨(R u27 Z1398 27),(R (R Z5058 u22 22) u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2394,Z5693,Z2394,Z2394⟩,⟨Z3175,(R (R Z6891 u7 7) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R Z669 u78 78),Z4288,Z7788,(R Z669 u78 78)⟩,⟨(R u27 Z1558 27),(R Z5145 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2580,(R (R Z6073 u44 44) u108 108),Z2580,Z2580⟩,⟨(R u120 Z3301 120),(R (R Z7020 u44 44) u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z924,(R Z4514 u36 36),Z924,Z924⟩,⟨(R u101 Z1890 101),Z5298,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6549 u98 98),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3566,(R Z7148 u7 7),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R Z7361 u98 98),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4918 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),(R Z5506 u22 22),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),Z6777,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z501,(R Z4146 u78 78),Z7721,Z501⟩,⟨(R u91 Z1430 91),(R Z5077 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R Z5773 u36 36),Z2427,Z2427⟩,⟨Z3200,Z6913,Z3200,Z3200⟩⟩,⟨⟨Z737,(R Z4328 u22 22),Z7806,Z737⟩,⟨(R u91 Z1596 91),(R Z5172 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2621,(R Z6138 u7 7),Z2621,Z2621⟩,⟨Z3337,(R Z7048 u7 7),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z964 91),(R Z4560 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1940 101),Z5333,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2827 u56 56),Z6586,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3603,(R Z7167 u7 7),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,Z7242,(R u1 Z11 1)⟩,⟨Z1029,Z4632,Z1029,Z1029⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5371,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2899 120),(R (R Z6642 u44 44) u108 108),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z191,Z3875,Z7386,Z191⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨Z2329,Z5589,Z2329,Z2329⟩,⟨(R Z3077 u44 44),Z6850,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z560,(R Z4196 u22 22),(R (R (R Z7752 u44 44) u98 98) u108 108),Z560⟩,⟨Z1506,(R Z5106 u78 78),Z1506,Z1506⟩,⟨(R u80 Z2476 80),Z5899,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3251,(R Z6992 u98 98),Z3251,Z3251⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4400,(R (R Z7829 u44 44) u108 108),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5214 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2677,Z6226,Z2677,Z2677⟩,⟨Z3441,(R Z7091 u7 7),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,Z7270,(R u65 Z31 65)⟩,⟨Z1138,Z4684,Z1138,Z1138⟩,⟨Z2112,Z5415,Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R Z6731 u7 7),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z383 72),Z4054,Z7538,(R u72 Z383 72)⟩,⟨(R u91 Z1385 91),(R Z5020 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2369,Z5650,Z2369,Z2369⟩,⟨(R u121 Z3142 121),(R (R Z6867 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z628,Z4252,(R (R Z7776 u44 44) u108 108),Z628⟩,⟨Z1535,(R (R Z5128 u36 36) u78 78),Z1535,Z1535⟩,⟨Z2559,Z6018,Z2559,Z2559⟩,⟨Z3280,Z7008,Z3280,Z3280⟩⟩,⟨⟨(R Z906 u22 22),Z4468,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5256,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 Z2706 37),Z6394,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3517,(R (R Z7135 u7 7) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,Z7315,(R u65 Z64 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4905 u78 78),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2181,(R (R Z5467 u22 22) u36 36),Z2181,Z2181⟩,⟨(R u57 Z2949 57),Z6756,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z459,Z4120,(R Z7696 u98 98),Z459⟩,⟨(R u27 Z1402 27),(R (R Z5063 u36 36) u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2404,Z5705,Z2404,Z2404⟩,⟨Z3181,(R Z6895 u7 7),Z3181,Z3181⟩⟩,⟨⟨Z678,Z4303,Z7793,Z678⟩,⟨(R u27 Z1565 27),(R (R Z5149 u36 36) u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2589,Z6082,Z2589,Z2589⟩,⟨(R u120 Z3305 120),Z7026,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z929,Z4526,Z929,Z929⟩,⟨(R u101 Z1894 101),Z5310,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2790 120),(R Z6554 u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3572,(R (R (R Z7154 u7 7) u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,Z7366,(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4924,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2281 37),(R Z5511 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R (R Z6799 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4154 u78 78),(R Z7736 u98 98),(R Z508 u78 78)⟩,⟨(R u21 Z1455 21),(R Z5082 u78 78),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2432,(R Z5780 u36 36),Z2432,Z2432⟩,⟨Z3204,(R Z6922 u98 98),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z751 80),(R Z4342 u22 22),Z7810,(R u80 Z751 80)⟩,⟨Z1606,(R Z5177 u78 78),Z1606,Z1606⟩,⟨Z2632,(R (R (R Z6144 u7 7) u44 44) u108 108),Z2632,Z2632⟩,⟨Z3352,(R Z7054 u7 7),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z977 91),(R Z4572 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1959 37),Z5340,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2834 120),(R (R Z6602 u44 44) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3616,(R Z7178 u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R Z7253 u98 98),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),Z4650,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u120 (R u72 Z2047 72) 120),(R Z5379 u36 36),(R u120 (R u72 Z2047 72) 120),(R u120 (R u72 Z2047 72) 120)⟩,⟨(R u120 (R Z2909 u88 88) 120),(R Z6713 u7 7),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z247,Z3880,(R Z7512 u98 98),Z247⟩,⟨(R u27 Z1365 27),Z4986,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2339,Z5595,Z2339,Z2339⟩,⟨(R Z3102 u108 108),Z6854,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4212,(R Z7757 u98 98),(R (R Z588 u16 16) u44 44)⟩,⟨Z1513,(R Z5112 u78 78),Z1513,Z1513⟩,⟨(R u121 Z2516 121),Z5974,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R Z6996 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4416,Z7839,(R u80 (R Z826 u78 78) 80)⟩,⟨Z1765,Z5228,Z1765,Z1765⟩,⟨Z2682,(R Z6256 u98 98),Z2682,Z2682⟩,⟨Z3451,(R (R Z7118 u7 7) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R (R Z7277 u44 44) u108 108),Z35⟩,⟨(R (R Z1142 u85 85) u88 88),Z4692,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2135,(R Z5431 u22 22),Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R (R Z6738 u7 7) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4064 u22 22),Z7544,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1390 91),Z5039,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2379 u78 78),(R Z5671 u36 36),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3155,Z6873,Z3155,Z3155⟩⟩,⟨⟨(R Z643 u5 5),Z4264,(R (R Z7780 u44 44) u108 108),(R Z643 u5 5)⟩,⟨Z1544,(R Z5133 u78 78),Z1544,Z1544⟩,⟨Z2563,Z6038,Z2563,Z2563⟩,⟨Z3291,Z7012,Z3291,Z3291⟩⟩,⟨⟨Z911,Z4484,Z911,Z911⟩,⟨(R Z1869 u108 108),Z5278,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 Z2714 37),Z6526,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3545,(R Z7139 u7 7),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3811,Z7347,(R Z87 u98 98)⟩,⟨(R u24 Z1206 24),(R Z4909 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2195 u44 44),(R (R Z5472 u22 22) u36 36),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2953 57),Z6761,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z472,(R Z4128 u78 78),Z7701,Z472⟩,⟨(R u91 Z1422 91),(R Z5067 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,Z5735,Z2411,Z2411⟩,⟨Z3188,(R Z6899 u7 7),Z3188,Z3188⟩⟩,⟨⟨Z688,Z4312,(R (R Z7798 u44 44) u108 108),Z688⟩,⟨(R u27 Z1572 27),(R (R Z5154 u36 36) u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2593 u98 98),Z6094,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3313,Z7036,Z3313,Z3313⟩⟩,⟨⟨Z933,Z4536,Z933,Z933⟩,⟨(R u101 Z1898 101),(R Z5316 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2794 120),Z6569,(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3578,(R Z7158 u7 7),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7372,Z141⟩,⟨Z1329,Z4931,Z1329,Z1329⟩,⟨(R u37 Z2294 37),Z5523,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6830,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z512,(R Z4164 u78 78),(R Z7740 u98 98),Z512⟩,⟨Z1476,(R (R Z5088 u22 22) u78 78),Z1476,Z1476⟩,⟨Z2437,Z5800,Z2437,Z2437⟩,⟨Z3208,Z6927,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z755 80),(R Z4352 u22 22),Z7816,(R u80 Z755 80)⟩,⟨(R u24 Z1621 24),(R Z5184 u78 78),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2642,(R Z6165 u7 7),Z2642,Z2642⟩,⟨Z3373,(R Z7060 u7 7),Z3373,Z3373⟩⟩,⟨⟨Z989,(R Z4584 u36 36),Z989,Z989⟩,⟨(R u37 Z1970 37),Z5350,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2840 120),Z6609,(R u120 Z2840 120),(R u120 Z2840 120)⟩,⟨Z3633,Z7184,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z7257,(R u65 Z23 65)⟩,⟨(R Z1041 u88 88),Z4664,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u120 (R u72 Z2056 72) 120),Z5388,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u57 Z2917 57),Z6720,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3884,(R Z7523 u98 98),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1377 27),Z4993,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,(R Z5615 u36 36),Z2348,Z2348⟩,⟨(R u57 Z3111 57),Z6858,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z593,Z4226,(R Z7765 u98 98),Z593⟩,⟨(R Z1524 u22 22),(R Z5118 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2547,Z5994,Z2547,Z2547⟩,⟨Z3265,(R Z7000 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4432 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1789 u36 36),Z5242,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,(R Z6362 u98 98),Z2688,Z2688⟩,⟨Z3463,(R Z7124 u7 7),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7281,(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),Z4708,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2162,(R Z5443 u22 22),Z2162,Z2162⟩,⟨(R u121 Z2941 121),(R Z6743 u7 7),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4084 u36 36),(R (R Z7548 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1394,Z5045,Z1394,Z1394⟩,⟨Z2383,Z5688,Z2383,Z2383⟩,⟨Z3167,(R Z6884 u7 7),Z3167,Z3167⟩⟩,⟨⟨Z663,(R Z4274 u36 36),Z7784,Z663⟩,⟨(R Z1550 u78 78),(R (R Z5138 u36 36) u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2568,(R Z6064 u98 98),Z2568,Z2568⟩,⟨(R u120 Z3295 120),(R (R Z7016 u44 44) u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z920,Z4502,Z920,Z920⟩,⟨(R u37 Z1880 37),Z5292,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2734 101),(R Z6540 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3550,(R Z7143 u7 7),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R (R (R Z7355 u44 44) u98 98) u108 108),(R u1 Z92 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4913 u78 78),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2214,(R Z5489 u22 22),Z2214,Z2214⟩,⟨(R u121 Z2973 121),Z6771,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z480,(R Z4136 u78 78),(R (R Z7714 u44 44) u108 108),Z480⟩,⟨(R u91 Z1426 91),(R (R Z5073 u22 22) u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,(R Z5759 u36 36),Z2418,Z2418⟩,⟨Z3195,(R Z6907 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z694 u16 16),(R Z4320 u22 22),(R (R Z7802 u44 44) u108 108),(R Z694 u16 16)⟩,⟨(R u91 Z1586 91),(R Z5162 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,(R (R Z6130 u7 7) u98 98),Z2613,Z2613⟩,⟨Z3321,(R Z7044 u7 7),Z3321,Z3321⟩⟩,⟨⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),(R Z5326 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2799,(R (R Z6574 u44 44) u108 108),Z2799,Z2799⟩,⟨Z3593,(R Z7162 u7 7),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3861,(R (R Z7377 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨Z1344,Z4939,Z1344,Z1344⟩,⟨(R u101 Z2310 101),(R Z5532 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4172 u78 78),(R Z7744 u98 98),(R u27 Z524 27)⟩,⟨(R Z1495 u85 85),(R (R (R Z5092 u22 22) u36 36) u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5841,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3219,Z6951,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z760 80),(R Z4368 u22 22),(R (R Z7821 u44 44) u108 108),(R u80 Z760 80)⟩,⟨(R u80 Z1648 80),(R Z5192 u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2647,Z6190,Z2647,Z2647⟩,⟨Z3380,(R Z7066 u7 7),Z3380,Z3380⟩⟩,⟨⟨(R u24 Z1002 24),Z4598,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1995 101),Z5357,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2886 120),Z6618,(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3641,(R Z7205 u98 98),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z7238 u98 98),(R u1 Z7 1)⟩,⟨Z1018,Z4616,Z1018,Z1018⟩,⟨(R u101 Z2000 101),(R Z5363 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2893 120),Z6626,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u72 Z184 72),Z3868,(R (R Z7382 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z1352,Z4967,Z1352,Z1352⟩,⟨(R u101 Z2320 101),Z5578,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,(R Z6847 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z554 91),(R Z4186 u78 78),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u91 Z554 91)⟩,⟨Z1501,(R Z5102 u78 78),Z1501,Z1501⟩,⟨(R u80 Z2465 80),Z5854,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3240,(R (R Z6985 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨(R u80 Z810 80),Z4388,(R (R Z7826 u44 44) u108 108),(R u80 Z810 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5203,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6206 u44 44) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3434,(R (R (R Z7088 u7 7) u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,Z7266,(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4674,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u121 Z2102 121),Z5403,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2928 57),Z6726,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z352,Z3892,Z7533,Z352⟩,⟨(R u91 Z1382 91),Z4999,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2356,Z5635,Z2356,Z2356⟩,⟨(R u121 Z3136 121),(R (R Z6863 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4244,Z7773,(R u80 Z608 80)⟩,⟨Z1530,(R Z5124 u78 78),Z1530,Z1530⟩,⟨Z2554,Z6010,Z2554,Z2554⟩,⟨Z3274,Z7005,Z3274,Z3274⟩⟩,⟨⟨Z898,Z4452,Z898,Z898⟩,⟨Z1815,Z5252,Z1815,Z1815⟩,⟨Z2697,(R (R Z6376 u44 44) u108 108),Z2697,Z2697⟩,⟨Z3496,(R (R Z7132 u7 7) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R Z7310 u98 98),(R u1 Z44 1)⟩,⟨Z1193,Z4730,Z1193,Z1193⟩,⟨(R Z2168 u98 98),(R Z5462 u22 22),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2946,Z6750,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z443 65),Z4112,(R Z7691 u98 98),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),(R Z5059 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2395,Z5695,Z2395,Z2395⟩,⟨Z3176,(R Z6892 u7 7),Z3176,Z3176⟩⟩,⟨⟨Z670,Z4290,Z7789,Z670⟩,⟨(R u27 Z1559 27),(R Z5146 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2582,(R (R Z6074 u44 44) u108 108),Z2582,Z2582⟩,⟨Z3302,(R (R Z7021 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z926,(R Z4516 u36 36),Z926,Z926⟩,⟨(R u101 Z1891 101),Z5300,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6550 u98 98),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3568,(R Z7151 u7 7),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,Z7362,(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4919 u78 78),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,(R Z5507 u22 22),Z2222,Z2222⟩,⟨(R u121 Z2978 121),Z6795,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z505,(R Z4148 u78 78),(R Z7733 u98 98),Z505⟩,⟨Z1446,(R (R Z5078 u36 36) u78 78),Z1446,Z1446⟩,⟨Z2429,(R Z5774 u36 36),Z2429,Z2429⟩,⟨Z3201,Z6914,Z3201,Z3201⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R (R Z4330 u22 22) u36 36),Z7807,(R (R Z745 u7 7) u16 16)⟩,⟨(R u91 Z1597 91),(R Z5173 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,(R (R (R Z6141 u7 7) u44 44) u108 108),Z2626,Z2626⟩,⟨Z3339,(R Z7049 u7 7),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z967 91),(R Z4564 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1941 101),Z5337,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2829 u56 56),Z6594,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3613,(R Z7169 u7 7),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7249 u98 98),(R u1 Z15 1)⟩,⟨Z1030,Z4640,Z1030,Z1030⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5372,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2902 120),(R (R Z6647 u44 44) u108 108),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3876,Z7387,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1356,Z4983,Z1356,Z1356⟩,⟨Z2330,Z5591,Z2330,Z2330⟩,⟨(R Z3099 u108 108),Z6851,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z565,Z4202,(R (R (R Z7753 u44 44) u98 98) u108 108),Z565⟩,⟨Z1507,(R Z5107 u78 78),Z1507,Z1507⟩,⟨(R u80 Z2477 80),Z5954,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3252,(R Z6993 u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4404,(R (R Z7830 u44 44) u108 108),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5215 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u120 Z2678 120),Z6250,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3443,(R Z7092 u7 7),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7271,(R u65 Z32 65)⟩,⟨Z1139,Z4686,Z1139,Z1139⟩,⟨Z2117,Z5416,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R Z6732 u7 7),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4055,(R (R Z7539 u44 44) u108 108),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1387 91),Z5029,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2376,Z5656,Z2376,Z2376⟩,⟨(R u121 Z3143 121),(R (R Z6868 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4254 u22 22),(R (R Z7777 u44 44) u108 108),(R Z639 u5 5)⟩,⟨Z1537,(R Z5129 u78 78),Z1537,Z1537⟩,⟨Z2560,Z6022,Z2560,Z2560⟩,⟨Z3283,(R (R Z7009 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z907,Z4472,Z907,Z907⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5270 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 Z2708 37),(R (R Z6506 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3519,(R (R Z7136 u7 7) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3792,(R Z7343 u98 98),(R u65 Z66 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z4906 u22 22) u78 78),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2185,(R (R Z5468 u22 22) u36 36),Z2185,Z2185⟩,⟨(R u57 Z2950 57),(R (R Z6757 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z463,(R Z4122 u78 78),(R (R Z7698 u44 44) u108 108),Z463⟩,⟨(R u27 Z1403 27),(R Z5064 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2406,(R Z5710 u36 36),Z2406,Z2406⟩,⟨Z3183,(R Z6896 u7 7),Z3183,Z3183⟩⟩,⟨⟨Z679,Z4304,Z7794,Z679⟩,⟨(R u27 Z1566 27),(R (R Z5150 u36 36) u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2590 u98 98),Z6083,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R u120 Z3307 120),Z7029,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z930,Z4528,Z930,Z930⟩,⟨(R u101 Z1895 101),(R Z5313 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2791 120),(R Z6556 u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3574,(R (R (R Z7155 u7 7) u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,Z7367,(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4925,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),Z5514,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),Z6800,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z509,(R Z4156 u78 78),(R Z7737 u98 98),Z509⟩,⟨(R u21 Z1461 21),(R Z5083 u78 78),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2433,(R Z5782 u36 36),Z2433,Z2433⟩,⟨Z3205,Z6924,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z752 80),(R Z4344 u22 22),Z7811,(R u80 Z752 80)⟩,⟨(R u24 Z1608 24),(R Z5178 u78 78),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2633,(R Z6154 u7 7),Z2633,Z2633⟩,⟨Z3353,(R Z7057 u7 7),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z980 91),(R Z4578 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),Z5341,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2837 120),(R (R Z6603 u44 44) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3619,Z7180,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R Z7254 u98 98),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),Z4652,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u120 (R u72 Z2053 72) 120),(R Z5380 u36 36),(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6714,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3881,Z7513,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1371 27),Z4988,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2341,Z5596,Z2341,Z2341⟩,⟨(R Z3103 u108 108),Z6855,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4216 u36 36),(R Z7758 u98 98),(R Z589 u44 44)⟩,⟨Z1516,(R Z5115 u78 78),Z1516,Z1516⟩,⟨(R u121 Z2529 121),Z5986,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,(R Z6997 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z830,Z4420,Z830,Z830⟩,⟨Z1785,Z5235,Z1785,Z1785⟩,⟨(R u120 Z2684 120),Z6358,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3452,(R Z7119 u7 7),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7278,(R u1 Z36 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4700,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2138 u44 44),(R Z5432 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2937 121),(R Z6739 u7 7),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4072,Z7545,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1391 91),Z5040,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2380 u78 78),Z5674,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3158,Z6874,Z3158,Z3158⟩⟩,⟨⟨(R Z644 u5 5),Z4268,(R (R Z7781 u44 44) u108 108),(R Z644 u5 5)⟩,⟨(R Z1547 u78 78),(R Z5135 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2564,Z6046,Z2564,Z2564⟩,⟨(R u120 Z3292 120),Z7013,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z913,Z4486,Z913,Z913⟩,⟨(R (R Z1870 u98 98) u108 108),Z5285,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6534 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3546,(R Z7140 u7 7),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7349,Z88⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z4910 u78 78),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2207,(R Z5481 u22 22),Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z6765,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z473,(R (R Z4130 u22 22) u78 78),(R (R Z7705 u44 44) u108 108),Z473⟩,⟨(R u91 Z1423 91),(R Z5068 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z5736,Z2414,Z2414⟩,⟨Z3192,(R Z6900 u7 7),Z3192,Z3192⟩⟩,⟨⟨Z689,(R Z4314 u22 22),(R (R Z7799 u44 44) u108 108),Z689⟩,⟨(R u91 Z1580 91),(R (R Z5155 u36 36) u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R Z6102 u7 7),Z2594,Z2594⟩,⟨Z3317,(R Z7037 u7 7),Z3317,Z3317⟩⟩,⟨⟨Z934,Z4542,Z934,Z934⟩,⟨(R u101 Z1899 101),(R (R Z5317 u22 22) u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2795 120),Z6570,(R u120 Z2795 120),(R u120 Z2795 120)⟩,⟨Z3579,(R Z7159 u7 7),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z155,Z3858,Z7374,Z155⟩,⟨Z1330,Z4932,Z1330,Z1330⟩,⟨(R u37 Z2296 37),Z5526,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6832 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4166 u78 78),(R (R (R Z7741 u44 44) u98 98) u108 108),(R u27 Z518 27)⟩,⟨Z1477,(R (R Z5089 u22 22) u78 78),Z1477,Z1477⟩,⟨Z2438,Z5821,Z2438,Z2438⟩,⟨Z3209,Z6928,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z757 80),(R Z4360 u22 22),(R (R Z7818 u44 44) u108 108),(R u80 Z757 80)⟩,⟨(R Z1629 u16 16),(R Z5185 u78 78),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2644,Z6170,Z2644,Z2644⟩,⟨Z3375,(R (R (R Z7061 u7 7) u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z995 24),(R Z4586 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1972 37),Z5352,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2841 120),Z6611,(R u120 Z2841 120),(R u120 Z2841 120)⟩,⟨Z3635,Z7185,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,Z7259,(R u65 Z24 65)⟩,⟨(R u21 Z1053 21),Z4666,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u120 (R u72 Z2057 72) 120),Z5398,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u57 Z2923 57),Z6722,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u72 Z285 72),Z3885,(R (R (R Z7524 u44 44) u98 98) u108 108),(R u72 Z285 72)⟩,⟨(R u91 Z1378 91),Z4994,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),(R Z5616 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),Z6859,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4228,(R (R Z7769 u44 44) u108 108),(R u80 Z596 80)⟩,⟨(R Z1525 u22 22),(R Z5119 u78 78),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2548,Z5996,Z2548,Z2548⟩,⟨Z3267,Z7001,Z3267,Z3267⟩⟩,⟨⟨(R u65 Z859 65),Z4436,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1799,Z5244,Z1799,Z1799⟩,⟨(R u120 Z2690 120),(R Z6364 u98 98),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3465,(R (R Z7128 u7 7) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7282,(R u1 Z40 1)⟩,⟨Z1148,Z4722,Z1148,Z1148⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5452 u22 22),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2942 121),(R Z6744 u7 7),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4088,(R (R Z7550 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R u27 Z1395 27),Z5048,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z5690,Z2388,Z2388⟩,⟨Z3172,(R Z6885 u7 7),Z3172,Z3172⟩⟩,⟨⟨(R Z665 u78 78),(R Z4276 u36 36),Z7785,(R Z665 u78 78)⟩,⟨(R Z1551 u78 78),(R Z5139 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2571,Z6066,Z2571,Z2571⟩,⟨Z3297,(R (R Z7017 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z921,Z4504,Z921,Z921⟩,⟨(R u37 Z1885 37),Z5293,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3551,(R Z7144 u7 7),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R Z7357 u98 98),(R u1 Z103 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z4914 u78 78),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2217 u108 108),(R Z5491 u22 22),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z6772 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z481,(R Z4138 u78 78),(R (R Z7715 u44 44) u108 108),Z481⟩,⟨(R u91 Z1427 91),(R Z5074 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R Z5760 u36 36),Z2420,Z2420⟩,⟨Z3197,Z6909,Z3197,Z3197⟩⟩,⟨⟨(R Z695 u16 16),(R Z4322 u22 22),Z7803,(R Z695 u16 16)⟩,⟨(R u91 Z1590 91),(R Z5166 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2616,(R (R Z6131 u7 7) u98 98),Z2616,Z2616⟩,⟨Z3322,(R Z7045 u7 7),Z3322,Z3322⟩⟩,⟨⟨(R u27 Z944 27),Z4550,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u101 Z1904 101),Z5327,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2804,(R (R Z6575 u44 44) u108 108),Z2804,Z2804⟩,⟨Z3595,(R Z7163 u7 7),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3862,(R (R Z7378 u44 44) u108 108),(R (R Z166 u8 8) u36 36)⟩,⟨Z1347,Z4940,Z1347,Z1347⟩,⟨(R u101 Z2311 101),(R Z5548 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6842 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4178 u78 78),(R Z7745 u98 98),(R u27 Z531 27)⟩,⟨Z1496,(R (R Z5093 u22 22) u78 78),Z1496,Z1496⟩,⟨(R (R Z2458 u16 16) u44 44),Z5844,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3232,(R (R Z6952 u44 44) u108 108),Z3232,Z3232⟩⟩,⟨⟨Z770,Z4372,(R (R Z7822 u44 44) u108 108),Z770⟩,⟨(R Z1654 u88 88),Z5195,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2649,(R Z6194 u98 98),Z2649,Z2649⟩,⟨Z3415,(R Z7084 u7 7),Z3415,Z3415⟩⟩,⟨⟨Z1005,Z4600,Z1005,Z1005⟩,⟨(R u101 Z1996 101),Z5358,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2887 120),Z6619,(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3642,Z7206,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31704 ok31704)
