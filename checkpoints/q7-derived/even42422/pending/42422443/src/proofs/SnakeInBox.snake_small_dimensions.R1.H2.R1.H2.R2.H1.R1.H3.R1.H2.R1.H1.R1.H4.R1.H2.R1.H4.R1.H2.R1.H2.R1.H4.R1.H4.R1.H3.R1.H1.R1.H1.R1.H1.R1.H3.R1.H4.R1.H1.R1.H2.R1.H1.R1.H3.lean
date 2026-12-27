import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s30916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 57349) (lf 57349)) (node (lf 7181131823) (lf 6862963498122637312024) (lf 7181131823) (lf 7181131823)) (node (lf 128106595147913) (lf 16577691740) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255299691) (lf 8560280130087163756576) (lf 8255299691) (lf 8255299691))) (node (node (lf 87970662154376) (lf 3260781) (lf 87970662154376) (lf 87970662154376)) (node (lf 106114751766697) (lf 1080987066475216926) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 6936669400828223897608) (lf 122609976631495) (lf 122609976631495)) (lf 2056419)) (node (node (lf 51129237069837) (lf 837761898996252712) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 1080962878158569516) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 8117459182130410602508) (lf 1826911) (lf 1826911)) (lf 70926889492541)) (node (node (lf 123705863954585) (lf 783718703803252776) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 1080990369439334496) (lf 12953575611) (lf 12953575611)) (node (lf 7315726437) (lf 140750776959046) (lf 7315726437) (lf 7315726437)) (lf 141304358969585))) (node (node (node (lf 1105927) (lf 3309885) (lf 1105927) (lf 1105927)) (node (lf 4094042157) (lf 8264852999531353325596) (lf 4094042157) (lf 4094042157)) (node (lf 1695883) (lf 846775148047990832) (lf 1695883) (lf 1695883)) (node (lf 130307900350637) (lf 8707755012281399296048) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14295670937) (lf 3424633) (lf 14295670937) (lf 14295670937)) (node (lf 417811) (lf 6862999535715749363752) (lf 417811) (lf 417811)) (node (lf 1549304248956272724) (lf 1071931485487497224) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 7852433461)) (node (node (lf 121506572230797) (lf 1008908580441292858) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 8412724198492798189612) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612375) (lf 8707908114877520871436) (lf 140202699612375) (lf 140202699612375)) (lf 141304224653501)) (node (node (lf 15235080355) (lf 1008900884195442732) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241712) (lf 16577003528) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108203214755541699262988326) (lf 129757942218856) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 9482770506747171569856))) (node (node (node (lf 1188972293469052932) (lf 3195211) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 129754184654988) (lf 9150359765465805717532) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449862223) (lf 1153057307581481030) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 8781641074365243818044) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214797335) (lf 3277185) (lf 2214797335) (lf 2214797335)) (node (lf 2023609) (lf 8412580081105698816040) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 120955675049996) (lf 16846151899) (lf 16846151899)) (lf 2089207)) (node (node (lf 52229017165851) (lf 1135030260728823904) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 1080987067951611956) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838175) (lf 103364830920736) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634747998)) (node (node (lf 11745419427) (lf 1026922979286351930) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 12013633548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273498665) (lf 8707655920994969059354) (lf 57731273498665) (lf 57731273498665)) (lf 3244301))) (node (node (node (lf 1269899) (lf 3293533) (lf 1269899) (lf 1269899)) (node (lf 130854635831471) (lf 9298023790048298139676) (lf 130854635831471) (lf 130854635831471)) (node (lf 981902380739747986) (lf 8707493781512778776584) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192074417) (lf 999920069864292432) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738724379) (lf 138548129915004) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120705081) (lf 8412724196293774934056) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 720652911562194956) (lf 123709890978005) (lf 123709890978005)) (lf 8389615675)) (node (node (lf 35736342749213) (lf 774704907478728732) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 1117015866312949856) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490593) (lf 130853695766576) (lf 141302345490593) (lf 141302345490593)) (lf 2105473)) (node (node (lf 57728185999369) (lf 1117015862554853472) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664488512300269574) (lf 12013797408) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 8117360113933724549152) (lf 136904835899561) (lf 136904835899561)) (lf 3326241)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 163834346553388) (lf 9297933715856727310360) (lf 163834346553388) (lf 163834346553388)) (node (lf 745551) (lf 15570231400) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 8560289137286418513952) (lf 16846266603) (lf 16846266603))) (node (node (lf 792721505079361672) (lf 3285391) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607917) (lf 7084324435803647606824) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 8781343808202534502408) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1859763)) (node (node (lf 51131384602653) (lf 1008898684836642856) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 9297996777246626889772) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 8781541968785162420236) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658419772)) (node (node (lf 106113677893777) (lf 1008898685172187176) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325103) (lf 1144046261780856928) (lf 12819325103) (lf 12819325103)) (node (lf 15638241507) (lf 15838576720) (lf 15638241507) (lf 15638241507)) (lf 141304224751857))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 59927477755949) (lf 7084306414808068325404) (lf 59927477755949) (lf 59927477755949)) (node (lf 1810637) (lf 990890336124108848) (lf 1810637) (lf 1810637)) (node (lf 139104396091565) (lf 1044931877553176624) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116560313385106) (lf 3375485) (lf 116560313385106) (lf 116560313385106)) (node (lf 1466515) (lf 1080962877890134056) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 9445723832432693313544) (lf 1794139) (lf 1794139)) (lf 16712114357)) (node (node (lf 14832378013) (lf 1008911878976176192) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 1117024660526923820) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 87971265249306) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664395965)) (node (node (lf 6778429481) (lf 1135001673762045996) (lf 6778429481) (lf 6778429481)) (node (lf 106115691323553) (lf 846751504722788360) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 140753327095916) (lf 131407277777095) (lf 131407277777095)) (lf 3162371))) (node (node (node (lf 92919001325703) (lf 3178833) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 8264925057125391384604) (lf 1433647) (lf 1433647)) (node (lf 130856783569094) (lf 130853897093200) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203907735783) (lf 1044943972181082182) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825410057) (lf 86871083409438) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 9371810772940340330536) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 130851279847436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 113643749955258445950943288)) (node (node (lf 105014166282395) (lf 136355548954691) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399599773) (lf 1080987068354265146) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329633) (lf 122056528871456) (lf 70925010329633) (lf 70925010329633)) (lf 141304358985967)) (node (node (lf 15503515783) (lf 963875883037933632) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 846775145632071692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1621353597059760168) (lf 891797393983979546) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3375385))) (node (node (node (lf 147337511141389) (lf 3244383) (lf 147337511141389) (lf 147337511141389)) (node (lf 26941189365801) (lf 1080981568782778396) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 96766150443016) (lf 14832804051) (lf 14832804051)) (node (lf 141303419314353) (lf 1062971565098647632) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10404369013426501148690) (lf 837755301926486044) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12416622761) (lf 9371954888128416448552) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928845) (lf 7305703363693911605260) (lf 123709890928845) (lf 123709890928845)) (lf 16980599003)) (node (node (lf 53330676293663) (lf 954848892573876252) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 131956832010342) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564941984) (lf 120958896275516) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808577)) (node (node (lf 101716705222793) (lf 1135032460087623780) (lf 101716705222793) (lf 101716705222793)) (node (lf 127007486189767) (lf 12617932860) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789159081) (lf 8781442900588476366880) (lf 132506789159081) (lf 132506789159081)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 131954818351128) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 15838666860) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 8707908125872637149216) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1728659) (lf 3359091) (lf 1728659) (lf 1728659)) (node (lf 132503030800529) (lf 9150359772062875484200) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839167513) (lf 8117360100739585015816) (lf 5839167513) (lf 5839167513)) (lf 8121131109)) (node (node (lf 10805813403) (lf 1116985074618228776) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 1044912086343876620) (lf 123710025195735) (lf 123710025195735)) (lf 141304224768189)) (node (node (lf 123705863905425) (lf 1116985076229275688) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325151) (lf 1117024664419237990) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 127558113624156) (lf 16443580645) (lf 16443580645)) (lf 141304224686273))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 9150341751067296202780) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 990895284127760444) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 8560280138883256778800) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838675991) (lf 3539325) (lf 5838675991) (lf 5838675991)) (node (lf 12685090997) (lf 7084387486198430908456) (lf 12685090997) (lf 12685090997)) (node (lf 6241869851) (lf 8781695088973470040072) (lf 6241869851) (lf 6241869851)) (lf 16443547861)) (node (node (lf 12684861581) (lf 1135012668542779456) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311901) (lf 1080987067548958766) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 10335420442) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124)) (node (node (lf 1315106070263595012) (lf 131953073455150) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 106115557105825) (lf 98415418146824) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526567) (lf 8117288053041151606810) (lf 131407143526567) (lf 131407143526567)) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3293521) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468967) (lf 1080962877084827676) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580942) (lf 1153042462899437660) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 8191345269503022563398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520954929289) (lf 102264246198330) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023591) (lf 7896161319033439420456) (lf 2023591) (lf 2023591)) (node (lf 68725718605853) (lf 6936669403027247153164) (lf 68725718605853) (lf 68725718605853)) (lf 9445854497302812360888)) (node (node (lf 122606218076311) (lf 702645114417414168) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 9150593972437638709312) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 140748226822176) (lf 70925010313297) (lf 70925010313297)) (lf 141304358756543)) (node (node (lf 7046766631) (lf 1116998270368809024) (lf 7046766631) (lf 7046766631)) (node (lf 15369674953) (lf 98415686582284) (lf 15369674953) (lf 15369674953)) (node (lf 136904835916005) (lf 1153006175592775706) (lf 136904835916005) (lf 136904835916005)) (lf 3293467))) (node (node (node (lf 918820095555379338) (lf 3408231) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11215908654132681343016) (lf 9298167905236374257692) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1810645) (lf 120955406614536) (lf 1810645) (lf 1810645)) (node (lf 1153054011731804336) (lf 8560289170271767347292) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 8043618172539944263818) (lf 131951865454620) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526425) (lf 1117024660258488360) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 8707655913298387664908) (lf 139103322218653) (lf 139103322218653)) (lf 17114816699)) (node (node (lf 10625756950164884652056) (lf 1035913685866692636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 1080981572540874836) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 130854501072956) (lf 15504023779) (lf 15504023779)) (lf 70926889394241)) (node (node (lf 828759099802173576) (lf 139654084034686) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023044231) (lf 13289021510) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579047833768) (lf 8781496943784004911136) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309867)))) (node (node (node (node (lf 89070240874630) (lf 3440955) (lf 89070240874630) (lf 89070240874630)) (node (lf 892973) (lf 1080989265095852056) (lf 892973) (lf 892973)) (node (lf 1925325) (lf 16577839214) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590572) (lf 891809488611885104) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12147957907) (lf 3539315) (lf 12147957907) (lf 12147957907)) (node (lf 8855301943827497287824) (lf 8264925063722461151272) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120967253) (lf 8781496930589865377800) (lf 8120967253) (lf 8120967253)) (lf 8389566549)) (node (node (lf 10537361549) (lf 131952939196460) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 1135017068803883052) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 8707854071681992327180) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719085)) (node (node (lf 8265006124671624773784) (lf 810742500590780460) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 1112466082901360648) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273482311) (lf 127558247841886) (lf 57731273482311) (lf 57731273482311)) (lf 141303956119745))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1112519962461585468) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 8781695110963702595632) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 9150422822457658785832) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 96766418878476) (lf 14832853203) (lf 14832853203)) (lf 1040503)) (node (node (lf 8117414157133615939724) (lf 138551888011388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 9297996781644673400884) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 129752707727386) (lf 53332690051153) (lf 53332690051153)) (lf 2089087)) (node (node (lf 11342766243) (lf 1026919680751468596) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 1112516660436992008) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076843046387410583718) (lf 792718202181648410) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293449))) (node (node (node (lf 900812294115631238) (lf 3178845) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131404458762415) (lf 7896071240443822080028) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 76974940848136) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107241) (lf 8781650087062056714310) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349897) (lf 117657408987222) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 8265105207707556298792) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 8559982881516640485388) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056315)) (node (node (lf 999903581619609750) (lf 109961364504600) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100905971885) (lf 1008923977697722454) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510223393) (lf 120958090969136) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106302)) (node (node (lf 7046897705) (lf 16107765904) (lf 7046897705) (lf 7046897705)) (node (lf 15302557896) (lf 10335182874) (lf 15302557896) (lf 15302557896)) (node (lf 136904835915977) (lf 8707863086577828479002) (lf 136904835915977) (lf 136904835915977)) (lf 3178785))) (node (node (node (lf 97316510998665) (lf 3309929) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526761) (lf 1144046257217454108) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376054855) (lf 130851011411976) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 8781695136252470034526) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 131951999082526) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 8560136003903971360780) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2072701)) (node (node (lf 10625756967207516209176) (lf 109961767157790) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 1080989269256601686) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 122059079008326) (lf 15772442787) (lf 15772442787)) (lf 141304359002361)) (node (node (lf 8560118009301034123400) (lf 7084252369413516525592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035945575462789254) (lf 1466448) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315742819) (lf 990879885126402080) (lf 7315742819) (lf 7315742819)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (node (lf 163831125229612) (lf 7822194189957278826520) (lf 163831125229612) (lf 163831125229612)) (node (lf 15638012041) (lf 14899634270) (lf 15638012041) (lf 15638012041)) (node (lf 909419) (lf 8707854082677108604960) (lf 909419) (lf 909419))) (node (node (lf 96766755176584) (lf 3309933) (lf 96766755176584) (lf 96766755176584)) (node (lf 97318390276241) (lf 6420241649148895789096) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976533143) (lf 8117261021547782684680) (lf 122609976533143) (lf 122609976533143)) (lf 2056403)) (node (node (lf 51131384569883) (lf 837761894164414504) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001528627387) (lf 9297969755648862617644) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701911) (lf 8191246158425383026700) (lf 69825498701911) (lf 69825498701911)) (lf 70926889361469)) (node (node (lf 106113677910161) (lf 837761899331797032) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575599) (lf 9150621011627589025888) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 14764703824) (lf 7852597349) (lf 7852597349)) (lf 141304358969569))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 3288702989) (lf 9371657643955939688476) (lf 3288702989) (lf 3288702989)) (node (lf 1925339) (lf 891811144321777712) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 8781541988576371720240) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670941) (lf 3449251) (lf 14295670941) (lf 14295670941)) (node (lf 1482931) (lf 7084360464600666636328) (lf 1482931) (lf 1482931)) (node (lf 1549291054145634328) (lf 8191345235418162102280) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980582645)) (node (node (lf 121508719730843) (lf 131953878720570) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 1080987067414741036) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099679) (lf 8781695091172493295628) (lf 122610245099679) (lf 122610245099679)) (lf 141304224522429)) (node (node (lf 124256760676515) (lf 1026915282704957484) (lf 124256760676515) (lf 124256760676515)) (node (lf 96718788228421268288241696) (lf 1112485874110955528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214782563847118569510) (lf 130857453863016) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 9482770506746634698944))) (node (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877965025420) (lf 9297933718055750565916) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972615) (lf 127555362160720) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538449985582) (lf 8781695117560772362300) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1677910025) (lf 3309953) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 1080969474959999016) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 122055186694156) (lf 14967070875) (lf 14967070875)) (lf 2023655)) (node (node (lf 52231030431771) (lf 1144037459983581280) (lf 52231030431771) (lf 52231030431771)) (node (lf 139101174472891) (lf 8412580091001303466042) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338081) (lf 108862389141536) (lf 6510338081) (lf 6510338081)) (lf 115457138711704186634747966)) (node (node (lf 15503515811) (lf 131953878761530) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 9396215820) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500754985) (lf 8781442897289941483546) (lf 66527500754985) (lf 66527500754985)) (lf 3260685))) (node (node (node (lf 1155085) (lf 3342685) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 1008916278163537948) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 8781280757807751200776) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 1044956066809086032) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404368998033204142098) (lf 139647641542782) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639529) (lf 1080987067146305576) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 8117288045344570212364) (lf 139103322218715) (lf 139103322218715)) (lf 8523833403)) (node (node (lf 53328528793629) (lf 810733704497758236) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697948) (lf 1135030264822464608) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474209) (lf 140749300564016) (lf 141302345474209) (lf 141302345474209)) (lf 70927023841401)) (node (node (lf 97318121824393) (lf 1135030261064368224) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736546106338197510) (lf 16577200160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474212521) (lf 8191147090228696973344) (lf 128108474212521) (lf 128108474212521)) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3359031) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 16577790056) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 8707863089876363362336) (lf 16040943843) (lf 16040943843))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 8264916056523206393896) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 8117288043145546956808) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1728691)) (node (node (lf 51131384569869) (lf 1008898681950724136) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 900825490133614636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 9445624755439914237964) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 114852675792889672658288700)) (node (node (lf 123705863938193) (lf 1026913083681701928) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325087) (lf 9372063005305799114848) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 15972810832) (lf 15906676963) (lf 15906676963)) (lf 141304224751841))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 8264898035527627112476) (lf 59926672416781) (lf 59926672416781)) (node (lf 1941709) (lf 1112510066051481648) (lf 1941709) (lf 1941709)) (node (lf 139104127590573) (lf 1062946276331094064) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116560313417874) (lf 3391869) (lf 116560313417874) (lf 116560313417874)) (node (lf 1482805) (lf 9150395800859894513704) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 8560289124092278980616) (lf 6376104027) (lf 6376104027)) (lf 16980549861)) (node (node (lf 103914654638221) (lf 131954281373760) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 1135039059036438572) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 96767358402586) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053)) (node (node (lf 1315079681447624708) (lf 1144008873016803372) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 141300197744817) (lf 1112492471180820488) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 140753461313646) (lf 131407277777063) (lf 131407277777063)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719399) (lf 1080959578549895196) (lf 3288719399) (lf 3288719399)) (node (lf 184724396580942) (lf 140749501890640) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 1062958370958999622) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330428900450345598984) (lf 92368641548328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564823) (lf 1008916278968844328) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 140746884644876) (lf 1810525) (lf 1810525)) (lf 136905641238713)) (node (node (lf 122606352326811) (lf 138554572365948) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021021) (lf 9150593969139103825978) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321745) (lf 127554087092256) (lf 6510321745) (lf 6510321745)) (lf 141304358985951)) (node (node (lf 8486285992611741450374) (lf 1008911879311720512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 891789696731340812) (lf 581699) (lf 581699)) (node (lf 1621361843598311464) (lf 990876586591518746) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3162395))) (node (node (node (lf 1206988891270258692) (lf 3277151) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35737416622125) (lf 9371909845535072895004) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 103363220307976) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837160) (lf 1071978764487606352) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 102815008792731) (lf 109961632899100) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 1080989266169593896) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 792710505600253964) (lf 139103322218709) (lf 139103322218709)) (lf 16980598971)) (node (node (lf 35736342732825) (lf 963856091828633628) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 136355549610104) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 122058407919676) (lf 140752589668512) (lf 140752589668512)) (lf 70927023611969)) (node (node (lf 128105521225897) (lf 1117019161089736806) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023060679) (lf 12617441340) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 7305757417884556427296) (lf 136904835670185) (lf 136904835670185)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 1117002668952191000) (lf 7315267629) (lf 7315267629)) (node (lf 1486246157188972610) (lf 16577822828) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399517284) (lf 8781695102167609573408) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 9297933724652820332584) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967255) (lf 8560081958509419560968) (lf 8120967255) (lf 8120967255)) (lf 8121131093)) (node (node (lf 88521223397517) (lf 1134999473396146216) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 1008916279237279788) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862875) (lf 1071933684510752780) (lf 140202833862875) (lf 140202833862875)) (lf 139105067180253)) (node (node (lf 123708011454617) (lf 1134999474738790440) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 1135043461646352504) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 129757136912476) (lf 16443613413) (lf 16443613413)) (lf 141304224555201))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 1112510066856788028) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 8707854091473201627184) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520925874) (lf 8264979106917989695528) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376087635) (lf 9445795890026731372552) (lf 6376087635) (lf 6376087635)) (lf 16443547829)) (node (node (lf 14832345229) (lf 1144019867797536832) (lf 14832345229) (lf 14832345229)) (node (lf 33538661785629) (lf 1135039059170656302) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371950412022486253726) (lf 120956614574106) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212)) (node (node (lf 3154452519) (lf 837768496401563700) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 990890333439754248) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143297191) (lf 8560009910810986151962) (lf 131407143297191) (lf 131407143297191)) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449600047) (lf 7084387479601361141788) (lf 7449600047) (lf 7449600047)) (node (lf 184724396580942) (lf 1112516666208354398) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762365821102) (lf 8707854103567829532742) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805780617) (lf 105562781081664) (lf 10805780617) (lf 10805780617)) (node (lf 2023575) (lf 8265096200508301541416) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 7305604284502109274124) (lf 68725987057749) (lf 68725987057749)) (lf 1153058410315284664)) (node (node (lf 855771900802187414) (lf 756688309945958424) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472877) (lf 1117024661869101120) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 103365904662576) (lf 53332555735073) (lf 53332555735073)) (lf 140204578824415)) (node (node (lf 57727112241161) (lf 1135012668878323776) (lf 57727112241161) (lf 57727112241161)) (node (lf 125358554317000) (lf 135799081926668) (lf 125358554317000) (lf 125358554317000)) (node (lf 128108608659657) (lf 8560280126788628873242) (lf 128108608659657) (lf 128108608659657)) (lf 3375389))) (node (node (node (lf 918828891648401546) (lf 3457383) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369121227842879528) (lf 9371954881531346681884) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443482325) (lf 122054918258696) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011597586608) (lf 9445732885811436437596) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 8043618171440365453450) (lf 1134992877333479452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 1135039058768003112) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 8781442889593360089100) (lf 139103053717661) (lf 139103053717661)) (lf 16846250171)) (node (node (lf 87046201075363972919820312) (lf 131951865495580) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523358271) (lf 1117024663211278420) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 140750105870396) (lf 15772459235) (lf 15772459235)) (lf 70926620958785)) (node (node (lf 1044936280432255142) (lf 1135043455203901560) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1035945575865450695) (lf 13288529990) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052578913616040) (lf 891800692518862880) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326251)))) (node (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (node (lf 4094009357) (lf 1117024659184746520) (lf 4094009357) (lf 4094009357)) (node (lf 1679499) (lf 17181335680) (lf 1679499) (lf 1679499)) (node (lf 1639378441399468076) (lf 8117459201921619902512) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14295441555) (lf 3252619) (lf 14295441555) (lf 14295441555)) (node (lf 8855301943827363070096) (lf 1080959579355201576) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510256153) (lf 8117459179931387346952) (lf 6510256153) (lf 6510256153)) (lf 8389566517)) (node (node (lf 12684861595) (lf 1116987273641484332) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504365) (lf 1080980470344876076) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 8781641047976964751372) (lf 140202833862863) (lf 140202833862863)) (lf 141304224719069)) (node (node (lf 8265006124671624773776) (lf 837764098355052588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35737953509409) (lf 9127223304) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029942616135) (lf 129757271130206) (lf 61029942616135) (lf 61029942616135)) (lf 141303419248833))) (node (node (node (lf 1188963496369373188) (lf 3293511) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884109) (lf 900814493943431196) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 135802974240838) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 8781713125362212110384) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 3473791) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 9297996775047603634216) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 103363488743436) (lf 16846135515) (lf 16846135515)) (lf 974951)) (node (node (lf 1302559) (lf 131956428857440) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687724) (lf 8412580087702768582708) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010329693) (lf 130852219371546) (lf 70925010329693) (lf 70925010329693)) (lf 70927023824991)) (node (node (lf 11745435815) (lf 131953476108340) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 1112518859460280328) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266164902) (lf 8117360110635189665818) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326217))) (node (node (node (lf 900812294652502150) (lf 3195229) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 104465417232550) (lf 8265006121918684200988) (lf 104465417232550) (lf 104465417232550)) (node (lf 14698602707) (lf 6493884492663606050824) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 9445732873716808532038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828750302635278472) (lf 123154967126112) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 8412679160297501147176) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 8707556834106585333772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523849851)) (node (node (lf 999903581552459926) (lf 1116976280136253464) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971869) (lf 131955758268502) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010214945) (lf 122057602613296) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099733975230)) (node (node (lf 7046766601) (lf 131955757809750) (lf 7046766601) (lf 7046766601)) (node (lf 15302557900) (lf 12013748250) (lf 15302557900) (lf 15302557900)) (node (lf 136904835915945) (lf 8781650062872800903194) (lf 136904835915945) (lf 136904835915945)) (lf 3211553))) (node (node (node (lf 97317584773261) (lf 3178861) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524526737) (lf 1080956280149180446) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839052823) (lf 140746616209416) (lf 5839052823) (lf 5839052823)) (node (lf 2007251) (lf 9445777922907221852254) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477275) (lf 1116979578335592478) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 6862999537914772619308) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 8707709956493916209164) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889607261)) (node (node (lf 88521357631633) (lf 1008893187614048286) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228243487) (lf 1080990368768245846) (lf 4228243487) (lf 4228243487)) (node (lf 1053968771944571042) (lf 127556637229126) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304359002353)) (node (node (lf 1044936280432255112) (lf 8264843990133075312664) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1035945575865442438) (lf 974928) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255283307) (lf 999887084515360800) (lf 8255283307) (lf 8255283307)) (lf 3211569))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 163834346455084) (lf 1080958478769815576) (lf 163834346455084) (lf 163834346455084)) (node (lf 127556839325832) (lf 15570108467) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 8781641058972081029152) (lf 16040960235) (lf 16040960235))) (node (node (lf 96767761850508) (lf 3342701) (lf 96767761850508) (lf 96767761850508)) (node (lf 132503030833321) (lf 6641602578033813061672) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951430) (lf 8191047997842755108872) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056371)) (node (node (lf 33537319477261) (lf 864783491928686632) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 7084387488397454164012) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690001951) (lf 8560181039900245147660) (lf 53332690001951) (lf 53332690001951)) (lf 68727329366109)) (node (node (lf 123705863954577) (lf 864783497096069160) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575583) (lf 1117024664016584800) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 14898937936) (lf 7852630117) (lf 7852630117)) (lf 141304358904033))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 7315267629) (lf 6641584557038233780252) (lf 7315267629) (lf 7315267629)) (node (lf 1794187) (lf 1112497971423395888) (lf 1794187) (lf 1794187)) (node (lf 139104396091621) (lf 990888681219424304) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 98966516727954) (lf 3187075) (lf 98966516727954) (lf 98966516727954)) (node (lf 1532083) (lf 8264952085320225423400) (lf 1532083) (lf 1532083)) (node (lf 1549304248956272664) (lf 8560280116893024223240) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16712114405)) (node (node (lf 10805813389) (lf 1116994971498381370) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860061) (lf 9150593961442522431532) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612319) (lf 8781713105571002810380) (lf 140202699612319) (lf 140202699612319)) (lf 139104664527069)) (node (node (lf 3557138473) (lf 131952939237420) (lf 3557138473) (lf 3557138473)) (node (lf 96718788228421268019740704) (lf 846751500763291656) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777123) (lf 140753058660456) (lf 131407277777123) (lf 131407277777123)) (lf 9482770504547611443392))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754989961356) (lf 6862972507520915324956) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040714439) (lf 135805256138832) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 990900775847329862) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214797321) (lf 83572548526104) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 9150449844055423057960) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 127552744914956) (lf 14698569883) (lf 14698569883)) (lf 2023639)) (node (node (lf 10551960982613844549654) (lf 1117019160754192486) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 103916399665325) (lf 1080969476167958586) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 10738073632) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711704186634616894)) (node (node (lf 11745419399) (lf 1135009370343440442) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 16577036300) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500738601) (lf 8117414153830718210074) (lf 66527500738601) (lf 66527500738601)) (lf 3293453))) (node (node (node (lf 147336437276676) (lf 3162463) (lf 147336437276676) (lf 147336437276676)) (node (lf 130854635823270) (lf 131954818383900) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241820755) (lf 84671522357256) (lf 6241820755) (lf 6241820755)) (node (lf 132507057856689) (lf 1153042459476590672) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10404369013426501156891) (lf 131951596429336) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639513) (lf 9150593959243499175976) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 8560009903114404757516) (lf 139103053766869) (lf 139103053766869)) (lf 17114833147)) (node (node (lf 35736342749209) (lf 864776900026302492) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 1144037464077221984) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140752589668572) (lf 108864268189756) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841345)) (node (node (lf 128104984289447) (lf 1144037460319125600) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736550504384708614) (lf 12013928496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803273) (lf 8560081971703559094304) (lf 136905372803273) (lf 136905372803273)) (lf 3195173)))) (node (node (node (node (lf 1161964988953313284) (lf 3408183) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 401453) (lf 963880281621315608) (lf 401453) (lf 401453)) (node (lf 745539) (lf 15838576691) (lf 745539) (lf 745539)) (node (lf 16846282987) (lf 8781650066171335786528) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237139) (lf 3342703) (lf 1237139) (lf 1237139)) (node (lf 106114751733905) (lf 8412490009113151242280) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510272597) (lf 8191075019440519381000) (lf 6510272597) (lf 6510272597)) (lf 9224480056518695862450)) (node (node (lf 10478164998020239958042) (lf 131952670761000) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1126003273486450842) (lf 8412580083304722071596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 990868890010124300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768237)) (node (node (lf 123708011454621) (lf 1035920282936459304) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 1080990369707769956) (lf 17114325179) (lf 17114325179)) (node (lf 134706081112293) (lf 17180917840) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751809))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 8412471988117571960860) (lf 4094009357) (lf 4094009357)) (node (lf 1679501) (lf 1112516663121346608) (lf 1679501) (lf 1679501)) (node (lf 9298240007368016167116) (lf 1071953475720052784) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 116560313417880) (lf 3416479) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094107701) (lf 9297969753449839362088) (lf 4094107701) (lf 4094107701)) (node (lf 6241869907) (lf 9445732839631948070920) (lf 6241869907) (lf 6241869907)) (lf 16980549845)) (node (node (lf 121506840682637) (lf 131954280783936) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 1144046258291195948) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 103364428267546) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228)) (node (node (lf 1315106070263595048) (lf 810743600102408238) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 141300197744801) (lf 891811141637423112) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608413863) (lf 6936696432321592819738) (lf 128108608413863) (lf 128108608413863)) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 3244369) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228259887) (lf 6862999529118679597084) (lf 4228259887) (lf 4228259887)) (node (lf 184724396580942) (lf 140754065293392) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017742) (lf 1071965570347958342) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805780631) (lf 94567664803884) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 1026930677478359080) (lf 2023615) (lf 2023615)) (node (lf 68725987057755) (lf 5903651734897633214476) (lf 68725987057755) (lf 68725987057755)) (lf 141303956185273)) (node (node (lf 122606352326807) (lf 139654083993726) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 131954818678848) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 129753110380576) (lf 8657838173) (lf 8657838173)) (lf 141304358887647)) (node (node (lf 1384489) (lf 1026926277821235264) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 891789700019830796) (lf 680003) (lf 680003)) (node (lf 1621361843598295080) (lf 1044919782925271066) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3195163))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622121) (lf 1080987066340999196) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 108860778528776) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587504) (lf 1153043558988234832) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6862900449933387776138) (lf 1008892087766876188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 9150611973642008690728) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 8117360102938608271372) (lf 123709890928797) (lf 123709890928797)) (lf 17114816747)) (node (node (lf 53330676293661) (lf 1008892088102420508) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 138554572865660) (lf 4362592315) (lf 4362592315)) (node (lf 140752589652128) (lf 127555966140476) (lf 140752589652128) (lf 140752589652128)) (lf 70926889590881)) (node (node (lf 128104984289417) (lf 136355549151352) (lf 128104984289417) (lf 128104984289417)) (node (lf 118210990497927) (lf 16577429564) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063144) (lf 8117414157129253093408) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 499757) (lf 1080981568514342936) (lf 499757) (lf 499757)) (node (lf 1695949) (lf 15972810803) (lf 1695949) (lf 1695949)) (node (lf 1639370194860933164) (lf 8781713116566119088160) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161207443) (lf 3424627) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 9371720700947792756776) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272537) (lf 8781442887394336833544) (lf 6510272537) (lf 6510272537)) (lf 8121131061)) (node (node (lf 103914654638235) (lf 837764098019508268) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 131954818514988) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025162959) (lf 1152998479011381260) (lf 123710025162959) (lf 123710025162959)) (lf 139105067180221)) (node (node (lf 123708011454609) (lf 1144006673993547816) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221944865) (lf 1144050660901109880) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099008067021611234) (lf 130856648556636) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956250849))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511117) (lf 6641602571436743295004) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1044938479656304700) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 8560289146082511536176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 516153) (lf 8412553059507934543912) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 84671790792716) (lf 6376087579) (lf 6376087579)) (lf 16443416757)) (node (node (lf 14832607389) (lf 16107765899) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810925) (lf 7084387492795500675124) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 122056126218266) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 6912548903) (lf 864790094165835828) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 1112510063367127048) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266394310) (lf 8707583863400931000346) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227913))) (node (node (node (lf 756688309946753158) (lf 3424599) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11142328850567662002214) (lf 1080966175619760156) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 22549364817) (lf 1071984262045827123) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762097385646) (lf 8781641079862801956934) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416458905) (lf 13422952587) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 1080980470076440616) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 693631313797922828) (lf 68725987057693) (lf 68725987057693)) (lf 1121531563521933496)) (node (node (lf 999887088878043286) (lf 774702708455473176) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139101174472861) (lf 1135039060378615872) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 108863462883376) (lf 70925010313249) (lf 70925010313249)) (lf 140203773386943)) (node (node (lf 3288670217) (lf 1144019868133081152) (lf 3288670217) (lf 3288670217)) (node (lf 14228750536) (lf 990890333708189708) (lf 14228750536) (lf 14228750536)) (node (lf 128108608659625) (lf 8707854079378573721626) (lf 128108608659625) (lf 128108608659625)) (lf 3391773))) (node (node (node (lf 918828892453707914) (lf 3211625) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1369129474381430828) (lf 1117024659453181980) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 2007253) (lf 127552476479496) (lf 2007253) (lf 2007253)) (node (lf 111830139851395718072385586) (lf 8781695135152958406748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 864777999202385950) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416524441) (lf 9298275998224501112872) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 7305757406889440149516) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16846119099)) (node (node (lf 10625756967207516225564) (lf 1116978479159509020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 1144046260975550548) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 13288210502) (lf 15369789603) (lf 15369789603)) (lf 14167680482238421467232)) (node (node (lf 1044931881915957384) (lf 1144050654458658936) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 963883583378350214) (lf 16577511494) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1925227) (lf 8117459193125526880288) (lf 1925227) (lf 1925227)) (lf 3440943)))) (node (node (node (node (lf 73733) (lf 3195197) (lf 73733) (lf 73733)) (node (lf 7315365933) (lf 1144046256949018648) (lf 7315365933) (lf 7315365933)) (node (lf 1794255) (lf 806241100657721370) (lf 1794255) (lf 1794255)) (node (lf 132507057873069) (lf 8191246178216592326704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147990681) (lf 3375481) (lf 12147990681) (lf 12147990681)) (node (lf 434227) (lf 9297942731852075089960) (lf 434227) (lf 434227)) (node (lf 8120868889) (lf 8191246156226359771144) (lf 8120868889) (lf 8120868889)) (lf 7852564565)) (node (node (lf 14832345243) (lf 131953073414190) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504349) (lf 9150539918246993887276) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025097375) (lf 9445723834631716569100) (lf 123710025097375) (lf 123710025097375)) (lf 141304224719037)) (node (node (lf 8265006124671624741008) (lf 864785696119324716) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862534705) (lf 12013600776) (lf 70922862534705) (lf 70922862534705)) (node (lf 57731273252903) (lf 130856782774366) (lf 57731273252903) (lf 57731273252903)) (lf 9482770506747171700960))) (node (node (node (lf 1188972292462395396) (lf 3342663) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103365905588364) (lf 8264916049926136627228) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989319) (lf 1112511167039520838) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 8707755018878469062716) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 9371783751342576058408) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 108861046964236) (lf 14832853147) (lf 14832853147)) (lf 974935)) (node (node (lf 18144022454295) (lf 131956428505155) (lf 18144022454295) (lf 18144022454295)) (node (lf 95509714830349899919622172) (lf 1080969475765305396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051105) (lf 140747824168986) (lf 53332690051105) (lf 53332690051105)) (lf 70927023726687)) (node (node (lf 11342766215) (lf 1135006071808557108) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 1071955126732570632) (lf 141300197630113) (lf 141300197630113)) (node (lf 1908841) (lf 8191147086930162090010) (lf 1908841) (lf 1908841)) (lf 3178765))) (node (node (node (lf 900812294652559497) (lf 3244381) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1071961176731410598) (lf 8412580074508629049372) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 8117197971152999383048) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 8781695123058330501190) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 16107307147) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 1080981569588084776) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 9445426597056309575692) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615723)) (node (node (lf 1318945) (lf 711654512695427100) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 1117010368754810966) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345490653) (lf 127555160834096) (lf 141302345490653) (lf 141302345490653)) (lf 9445881518900173848766)) (node (node (lf 57728186064937) (lf 1117010364996714582) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 16577151002) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 9445777885523826507802) (lf 132506789388489) (lf 132506789388489)) (lf 3244321))) (node (node (node (lf 97317584773257) (lf 3195245) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524493969) (lf 9297915704756752678942) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641470535) (lf 5903651732698609958920) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 8781713150650979549278) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521691) (lf 1134993976845107230) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094124059) (lf 7084360466799689891884) (lf 4094124059) (lf 4094124059)) (node (lf 9298154428528259072156) (lf 8781496932788888633356) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 68727732019293)) (node (node (lf 106113677910173) (lf 1116979578671136798) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 1117024663345496150) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 129755660517446) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 3959808045) (lf 1080949682676662296) (lf 3959808045) (lf 3959808045)) (node (lf 15638012103) (lf 2023504) (lf 15638012103) (lf 15638012103)) (node (lf 893035) (lf 1153009474127659040) (lf 893035) (lf 893035)) (lf 3244337))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 1342130966965370924) (lf 9150359763266782461976) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 647235) (lf 15570722920) (lf 647235) (lf 647235)) (node (lf 15906726115) (lf 9445723845626832846880) (lf 15906726115) (lf 15906726115))) (node (node (lf 96767761850504) (lf 3211631) (lf 96767761850504) (lf 96767761850504)) (node (lf 106114751766673) (lf 6862963506918730334248) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 8559982879317617229832) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1859795)) (node (node (lf 51129505521677) (lf 109962438205480) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 1080966176693501996) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 8707754992490189996044) (lf 69825498701855) (lf 69825498701855)) (lf 68726792364093)) (node (node (lf 88521223381137) (lf 109962438246440) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114341567) (lf 1135039062526099552) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 15570108496) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904001))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 6862945485923151052828) (lf 33538393350157) (lf 33538393350157)) (node (lf 1053962173398220938) (lf 98418102501424) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 132507057823917) (lf 999895880608383024) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 116558702772370) (lf 3219847) (lf 116558702772370) (lf 116558702772370)) (node (lf 1466531) (lf 8412526037910170271784) (lf 1466531) (lf 1466531)) (node (lf 1549304248956256280) (lf 8781641045777941495816) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16712114389)) (node (node (lf 12684894365) (lf 1135009370007896122) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977645) (lf 9150620983040286703660) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 9445795892225754628108) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037)) (node (node (lf 6778363945) (lf 1116987275252531244) (lf 6778363945) (lf 6778363945)) (node (lf 106115691421873) (lf 846775145363636232) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 130857722298476) (lf 128108608643271) (lf 128108608643271)) (lf 9482761497348356702400))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877965025420) (lf 7084333436405832597532) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 129754385449040) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 999907975236288582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825475609) (lf 85771571781660) (lf 3825475609) (lf 3825475609)) (node (lf 1466519) (lf 9298023796645367906344) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 129751768203276) (lf 16846119067) (lf 16846119067)) (lf 8658034793)) (node (node (lf 88521357615255) (lf 136355549110392) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 9298023806540972556346) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 120957017227296) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711701987074490430)) (node (node (lf 15503581351) (lf 954868683783176256) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 1112485874379390988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843598311524) (lf 8781496940485470027802) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3326221))) (node (node (node (lf 147337511018500) (lf 3211615) (lf 147337511018500) (lf 147337511018500)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 7852499029) (lf 87970057289736) (lf 7852499029) (lf 7852499029)) (node (lf 141303419347121) (lf 1044957166320730192) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10404369013426366930962) (lf 1134990678310223896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526453) (lf 9298167911833444024360) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 8707583855704349605900) (lf 121510733455517) (lf 121510733455517)) (lf 16980599019)) (node (node (lf 53328528793625) (lf 109961632940060) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298010295745849426076) (lf 131956697792612) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123709958095008) (lf 12617121852) (lf 123709958095008) (lf 123709958095008)) (lf 70927023808609)) (node (node (lf 128104447402121) (lf 1117018061578109028) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821735768159698950) (lf 16577331248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 8707655924293503942688) (lf 136905372803241) (lf 136905372803241)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 4094042157) (lf 1008916277895102488) (lf 4094042157) (lf 4094042157)) (node (lf 876611) (lf 15839158380) (lf 876611) (lf 876611)) (node (lf 1941613) (lf 9445732852826087604256) (lf 1941613) (lf 1941613))) (node (node (lf 1269907) (lf 3482023) (lf 1269907) (lf 1269907)) (node (lf 132504104607913) (lf 1080958479843557416) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120885333) (lf 792708306576998408) (lf 8120885333) (lf 8120885333)) (lf 8389599349)) (node (node (lf 10478164998020239958028) (lf 131952670171176) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1126004372998078618) (lf 1080969475228434476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 999876089399083020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768221)) (node (node (lf 106113677861009) (lf 131952670801960) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325167) (lf 1117024664285020260) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 122060555403356) (lf 15906709733) (lf 15906709733)) (lf 141304224686305))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 1080956280014962716) (lf 7315365933) (lf 7315365933)) (node (lf 15906611405) (lf 1112518862144634928) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 8191345257408394657840) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136882) (lf 9371756729744811786280) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255152219) (lf 8707908112678497615880) (lf 8255152219) (lf 8255152219)) (lf 16980549813)) (node (node (lf 121508719763613) (lf 1116998270033264704) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 8265006131814288850990) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 108861986488346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196)) (node (node (lf 1315106069726691332) (lf 1026916382216585262) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 106115557171377) (lf 1112497968739041288) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 720660608143589402) (lf 131407143526599) (lf 131407143526599)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 3260753) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485359) (lf 7084360458003596869660) (lf 7449485359) (lf 7449485359)) (node (lf 22549241934) (lf 1071977669606621276) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762366017710) (lf 1153030364848586822) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893321) (lf 98965711314996) (lf 10268893321) (lf 10268893321)) (node (lf 1368215) (lf 131954818482216) (lf 1368215) (lf 1368215)) (node (lf 53332555816989) (lf 6493947545257412608012) (lf 53332555816989) (lf 53332555816989)) (lf 1153058410315284712)) (node (node (lf 122608365609119) (lf 1144050654123114616) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 1080987068756918336) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321697) (lf 130852622024736) (lf 6510321697) (lf 6510321697)) (lf 141304358887615)) (node (node (lf 2751782921) (lf 131954281414720) (lf 2751782921) (lf 2751782921)) (node (lf 811075) (lf 1112497969007476748) (lf 811075) (lf 811075)) (node (lf 132506789404901) (lf 1071941381092147226) (lf 132506789404901) (lf 132506789404901)) (lf 3277083))) (node (node (node (lf 774704907479523466) (lf 3514795) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416605737) (lf 9150593952646429409308) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 9127460872) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731837104) (lf 1153049056546455632) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8043492070650799079562) (lf 1008892084880957468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526441) (lf 1080990365681238056) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218701) (lf 8560081960708442816524) (lf 139103322218701) (lf 139103322218701)) (lf 17114816731)) (node (node (lf 53330676293657) (lf 1026906486611935260) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 139654084493438) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 129754989428796) (lf 6913040483) (lf 6913040483)) (lf 70926889590849)) (node (node (lf 128105521160329) (lf 138554572406908) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 13288128563) (lf 127007083520135) (lf 127007083520135)) (node (lf 8855486620552901755048) (lf 8560136014899087638560) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195179)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 368653) (lf 1080987066072563736) (lf 368653) (lf 368653)) (node (lf 1794253) (lf 15973376110) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517228) (lf 8707709976285125509168) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 6641611585233067819048) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120885273) (lf 8560136001704948105224) (lf 8120885273) (lf 8120885273)) (lf 8389566565)) (node (node (lf 121506840682651) (lf 864785695783780396) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 1117002670294368300) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 8560280119092047478796) (lf 140202833862871) (lf 140202833862871)) (lf 139105067049149)) (node (node (lf 7084274890716363292816) (lf 783720902826508332) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862567473) (lf 1144052859924365436) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 140752253354076) (lf 1892455) (lf 1892455)) (lf 141303956250817))) (node (node (node (lf 891803995751907463) (lf 3227975) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 130304812916909) (lf 6862963500321660567580) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 1071960077420576828) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 8781650074967428808752) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429659287) (lf 3408255) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 1080966176425066536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 87970325725196) (lf 14967087323) (lf 14967087323)) (lf 991351)) (node (node (lf 121508719730829) (lf 16107765827) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 1080966177230372916) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 127553684439066) (lf 6510338141) (lf 6510338141)) (lf 9445872510601273245884)) (node (node (lf 6912598055) (lf 1008905282241953844) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 1044933528968298504) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 7305703371390492999706) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260681))) (node (node (node (lf 900803498022609030) (lf 3227993) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403519221927) (lf 9297996768450533867548) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 1153049059969204328) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 8560289158177139441734) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416393353) (lf 116557897359444) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 9150539916047970631720) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 8117261023746805940236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153058410315186360)) (node (node (lf 999903581619609754) (lf 864774701003046936) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 103915996946589) (lf 1144046259633373248) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838161) (lf 11811815472) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106334)) (node (node (lf 7046832169) (lf 123158725263456) (lf 7046832169) (lf 7046832169)) (node (lf 15302492360) (lf 1071955127001006092) (lf 15302492360) (lf 15302492360)) (node (lf 132506789404841) (lf 9445723842328297963546) (lf 132506789404841) (lf 132506789404841)) (lf 3490079))) (node (node (node (lf 88520417976457) (lf 3228009) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369129474381414440) (lf 1135039057962696732) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 129751499767816) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 8781713149551467921500) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 1008893187278503966) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 9372062974519473537064) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 8117414146134136815628) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9372081034554964132026)) (node (node (lf 10625756967207516225560) (lf 1144000076923781148) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341791) (lf 1080987070233313366) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 120959567364166) (lf 15504007331) (lf 15504007331)) (lf 14167680481138641207360)) (node (node (lf 1044936279962468488) (lf 1144052853481914492) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035941177416278150) (lf 655411) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449976939) (lf 8781541979780278698016) (lf 7449976939) (lf 7449976939)) (lf 3457327)))) (node (node (node (node (lf 106501) (lf 3277117) (lf 106501) (lf 106501)) (node (lf 7315234829) (lf 7895918118056491204636) (lf 7315234829) (lf 7315234829)) (node (lf 1925327) (lf 846775146571595802) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 8560181059691454447664) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14295474329) (lf 3408249) (lf 14295474329) (lf 14295474329)) (node (lf 483379) (lf 9371729708147047514152) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 1044909887320621064) (lf 8120967193) (lf 8120967193)) (lf 7852564533)) (node (node (lf 103914386186381) (lf 864793392365174842) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 1080981569856520236) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 8560289126291302236172) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653533)) (node (node (lf 8265006124671490523280) (lf 109962706681900) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862469153) (lf 9127780360) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118798886) (lf 140752387571806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506747171700928))) (node (node (node (lf 1188972293469052934) (lf 3162443) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 129754989985965) (lf 1080958479038251036) (lf 129754989985965) (lf 129754989985965)) (node (lf 7449731143) (lf 1112516664597741638) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 8781541995173441486908) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1253401) (lf 3211649) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 8265006128515753967656) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 9395896332) (lf 14967070931) (lf 14967070931)) (lf 2040055)) (node (node (lf 34636831121435) (lf 1117015862219309152) (lf 34636831121435) (lf 34636831121435)) (node (lf 95509714830349899516968988) (lf 9298023803242437673012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338129) (lf 96767761055776) (lf 6510338129) (lf 6510338129)) (lf 70927023595583)) (node (node (lf 15503532199) (lf 864793392700719162) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 9395658764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500755045) (lf 8560081968405024210970) (lf 66527500755045) (lf 66527500755045)) (lf 3195149))) (node (node (node (lf 1155211) (lf 3277149) (lf 1155211) (lf 1155211)) (node (lf 130853696299174) (lf 1080969474154692636) (lf 130853696299174) (lf 130853696299174)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363561) (lf 9445795924111591833670) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 32437673631771) (lf 136349106659448) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 9150548923247225389096) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 6936696424625011425292) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389615707)) (node (node (lf 18144022470681) (lf 756690508969213980) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 131956429357152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212065) (lf 129754184122416) (lf 123710025212065) (lf 123710025212065)) (lf 9408965512754617893054)) (node (node (lf 57727649128457) (lf 131956428898400) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736550504854511682) (lf 10737836064) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789388457) (lf 792721500716531744) (lf 132506789388457) (lf 132506789388457)) (lf 3277089))) (node (node (node (lf 792721505079361672) (lf 3244397) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783057) (lf 131954818400286) (lf 106114751783057) (lf 106114751783057)) (node (lf 103367511432038389123694614) (lf 6493947543058389352456) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 9445795942803289505896) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025421) (lf 1144001176099864606) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 8264952087519248678956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 891789697402585100) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889492573)) (node (node (lf 88521357598865) (lf 774711504548495400) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 1080989269927690336) (lf 8523341855) (lf 8523341855)) (node (lf 7315693667) (lf 130855172161606) (lf 7315693667) (lf 7315693667)) (lf 141304359002305)) (node (node (lf 7181131821) (lf 1080956279746527256) (lf 7181131821) (lf 7181131821)) (node (lf 13490512009) (lf 14765416540) (lf 13490512009) (lf 13490512009)) (node (lf 7449960547) (lf 8191345248612301635616) (lf 7449960547) (lf 7449960547)) (lf 3260721))))))
set_option maxRecDepth 524288 in
private def p30916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18402f80851e6e3cb478488e10aba0dc409c834b0f16027c04e831111a2237c46b88cf05c21a4c7408efd9dfa0aba49cc15d11cf017c0428f1c8a3f239c49840b385fe057402f80b30a3e0214470877d1e3101fe470807f127102ce0ae805f010a02ca78cc15d00be021478c856c8bcb0be4753407f80be013c03f44d380c20e1405d8152816702cc46942ff85fe057402f808511b617942698f391189134e799809f09a53cde0ae806102aa3cda79cc05f02ba021403081671e5a0e140a980bb092a2362799c05f02ba021417f86f9084a106c4638f1f89f636ea269c2ff00be057404288db0df2109420d84f511ae134c2ac8e248bcb0bfc02f815d010a236c469877101663c7c0b7816d118a3ccc46342ff82ba017c2f282ff1e5525363b1894c85ff109417f815d1e720f1c1c382cd1ac61be420d805f1e7e03dc6dd84fd08e6021436988df0ec6238a79fc2ff02ba0f142b6805f026a02144634f3985fe358c17982f102ba3ce479a805f010a237c462876311c6145c79dc49711b13ce679d8f2c85ff17940ae805f05fe3caa6ddc06100be3ce466781071b750bfe3cd815d00be021446e40df853e037c17f4f3d853e0bfa79dc5e502ba018402f81550a323cec04288d911a60e143cc815311be02d424b88c49e7705742f2805f0d423cae04288d2902f018415f82bb02a51a860308f2a8bcb057402f85e51ac61d94350851f010a238a350c6a11e5917963b086a10bca0574030805f010a3cb428f81550a02238c35c86db102e0dcc3a288c5116605ac16f88b5118e209409c83110741205e47186db0d7201840ae81550a02017c05a815306d60e2c4688f330e8a0a7c18c88c7116e22b440b82ff1e7303e407e8cec9e67018405a815306d6055428088e31e5e1ae436d874515bf209446ac8b511651a862f2839302ba018402f813b06e223543b080851e3a3c2409c8311013a027c46788d705ae1a841578efd074123562f2815d0ad917960ae805f1e663ce42ae80851ac63c743b2876f11ba238c46f86c115be179446a4f399e663cde79a8f2d82ba017c7964f359ab601840a08d2a9e670574030805f0a3e05542ae80851ac61d944714f3183120f12491c771124618a44934f2f80c202d404e8153119e0e2c1c288d11d02234a796c08511913cae1c283c7057e054a794ce970f7922ee2f588ba9e4f02ec792c45709113c8e02f80849e4321944528848905f20bc41888b0816705740308017001e108478f81550a4e0e440a980b311b605bc4624f1f919205a446d4f1d919205944624809914620224a0c8b51029239e4a0816f11cd3c6e0dd825b057607ca78cc4f11e13231c78488c89e2f017c65b4f15868e3bca63ec10118f93c4e46988df0ed2238a788c5870d19055e0ab82ae9df31afc17b8ef89e1f1afc2f086d09e1b1afc77c49338d061cc2494c38f0ca121d643a892912650abe14e82ae9e171b0437287569e1305844694f0780c2017c65a4ef789e20634030805f1ded252e45a889c9287252c3b7892a8a3f018428f8154926724cc3b989429e0b20a4450c8a311413c0e355873092531d9c3b489289e030184447c2a5111d055e403889e82ab055416581569c030bf449247ad8f5a20ba6e9cdd31a2e03e4700488f87020c1a439c88f10e5224635f86a905da1b423d7c7af112219d277fc5710b713bf64138807915a201a77dc6f10eb5202e3d7880b056d3be635186d09def0d5409c4ef585460aca503c217043233c2130c21f0bfa185a12fc25f05920982501ca070932280a39bc4bd01dd1cce39b86770e6528a65148aa3063a2ac2779c2a50dd60c32778c6c5016e115c2434eef8d7e1a947654eed8d561cd4775c6810b293ba615283069dc31afc7704ee78d5a1cd274ec2b71d3a209256bc6bf15ad3b9636181c30aee16da1e4c3c91b2e152c6c643c98aae15346c143c587920aec1e24ee395922afc3b38ac49dc30bdc35386d49dbf0bd406d82cf03ed3b7615d82c903ed3b6e5a98b930eca2e5276cc1291daf11c427b4071825a01c276ac12510f13b4e04f887980be01c23d5c7ab10f13b4617781f91d9f0b241e04ecd886204cc038494f85e61b5a3fac255056e1fd4451880e927f1afc45d492f80be10b403948bb85ee1b5a43ac94f127e1dac49747f790fa229c43a46478d8a191c213845b0a421bbc24382cb0eb51d1e35c837d0e8e095445d85bb911e1fda0fdc1bf0b7507d60fa82bd03f53b2e17b86d4816702d4059852b1d93109400c4adf85f21b5a56bc2f90da92b465688adf15ca123456b4ad195a22b642478ad295a3124c24c8ad09d8f1a943674ec5803e088c761c06704e63b063df88a70ff53afe45287ec9d7b1f0c75dc88910bd3ae60ed81ae9d6f00740ed803c9d6b1eac3f84eb381a602923f4c86d0fd13ac625f868c8fdf229c3f74eaf8986109a749c01f1d26019a756c1d51d57009c01e4ea98c06093c1024ea78d461b4a752c1ed00b13a8e17a81f29d4322944194e9f8bfa185274ec8b510153a6e3f688a50f793a361c886e51d193a6606882d49d2f22943e54e95910621b43e24e93835e3a463e087e791361f9a747c5810c293a36360851f0efa1d6a745c4470ca93a261c686f106153a1e21683d69d0b2e442e08af09d0706fc2db41eb816e121a0f2c1eb03ca0b52740c2d706260e822cfc56f0b3d) (ReplayFast.packedGroup 6 0xc223e5c7cb114a1f623e9c4b70fa53e7e42987e190461f827cecf95084d3c963628f249f373ba437b4f958c1a182c346415182a23e546be87071aed3e661ca81749f2b3e546ba8f97887235e27cacd751afa10ec25b842902a21be421a870117ea35fc6c0855d1c9b3d943a684f51e4e14a2723cf931c9a11047234f93887610e472c4f918426185a7c7c54d09ad3c4e2b08f129f1b1d542974f8b8e9a194a7c4c6a30e693e1e2af8ed988523b627c2c6eb061105460a88d749f07150c0628178903b229c40e4f8185e20efa7bfc53b09b53dde75f887a9eaf034c02b4f2f88c6137271ec2fd06790cee41187c682a3102c71e8f571afa359430b888310da1f1443d88a50f9610e46bc81511a86052c697833b197a3cbc0818d770abe12dc2188ed89e5f10e46bc814b1a5e04ec2048f2e9ed3034c053433b81fe01a20a8c88310da1f14440888910be207c43e88a70fb62fd421c8d79087635fc09d8435072a3da46bb84b71e9e32f402f8f7701ee03ec6978151011e3de40798d8105f6156c0bbc33b02ee0aac05f80a49eef0e5443e88a70fb604ec7bb4f798e9a12dc21881330aba13dc7bc85289efb22243ef4f339e66185a7bdc7ed114a1fe2799cf3310f5216e453885a9ef311ac2444f778ab205d27abc43b1c7a10e421a840b08123d5c6bf8d7d1af236046b28f650e9a185c6bb88811112217c7b48d430ac214bc2618d2f1eeb040c2a584da9ed310247b44f738d8a12227b8c2fd13893dbe092819a9edb212c7b5c55908a93da62a98f5c9ecf220475d84da840f102c12482fd040d3d9625b874d0aba14ba71ec20f042638f27b1c55108a93d7e2af8f5e9ec3156c22a4f5f886204b425b852f09ee13ec3a986ad0e5d3d7608484da9e7f156c79f4f5b80c23d6604787369eaf102c6be861710fa229c7aac84b1ea13d4e00d8f369ea3155c22a4f4f820a01a27a6c08f098603ba7a5c0691e931f1c411885308a93d1e00d80669e8b11547a1c2771e8320044284f3f9096115279bc40b1df53cb636286c10a65249e36286c10a510f26214892707913c26097819e8d971b2c3464939803600f2493c9270a9610a421b8d768f9f22243e749278ab224e47968927085610ec79b854b1e113cde2148535082e10543a6852f1e7e152c7a080ff1e6d3d066a3814b1a653cfe2a58d689e6f102420a84170a6a1d34297813b0852152c79b8d929e77198c3294f398632081a79bc2331e6b01a43de8f33914a1f2c797c2fd01c93cb6214842d12953c4e3a6852e9297152c6604927927210ac21d8535082e1054031854b1e121d3429785291e261b1405d84810ab210a46a38bff1b22364c1da814f124e0fc42d785b307d60b5479187a10f460bdc17c805b0cc631c46ac808312953c8e388871d0d19249e7898d910832105432b864d0492198c6ac822b124e31c478fc03107fe0fda78ec25b0cad3c660eb8ec49e27106420a865f0b521932784c4291b293bee4cd80669def1c1c119810b1d87185c74a80689d4f22d443043ad875a0eec16a4e81883636ee15482a70031266e74a86169297077c4c349438a9615646ff4939885210e4498c54b1b1d249e00d81df1d8524962d483fd07ed23fe43687f1040923f617e899a91f70404532480190da200247bc85310c6113420484d891eb23cc47a853f0a9639ca47ac8f31cca14dc73648f38a82155c2a68e6091c707bc06b805a91c310a423883d491a706d42cf48cf8aa6115245dce950c2922d643688828a6310b403a452d8a62107429647858dde1b043c285130ead22ce05c848690eb1b041c68efa8eb71b043ad42b3854a0d14159430780c20a941834847924e1dbc49248179286251a40ac2bf0576056a3e9c55f09f51ed6033877f8f8e208c429844e8edb211c20946d780ce1b4e22686a18f8e208c429430787160c1a28fc6bf0da5043640a88b50fa60432269c6bf11750dae01e82ff91361ed20b7c8df0eda236a04ec6bf0dad01fe17f816f11c20dac03f815d06aa02741e2436b86d605bc03f815d0d42134c04ec51f00fe05743bf809d1e6d1a8628f82ff084a106c78f88f28a3f05bc17f88e106d605bc03f815d0f26134e35088c886d705bc03f82ff02ba005479a84d306d6058c6dd88e111b6157427583c5069e02aa269cf3502de01fc17f84d302ba027447083550efe0f12269c16f00fe0bfc77b88e086d7231c0b7c15d1e45027621284210a5e134c294407f85fe0574467809d00fe147a0b6c94b116502ce453887c813b02cc0ae809d102e233c43a805f010a0574030842502aa108429480bb02a60e2c1b5850111b6234c47188d102da05bc35c86e3118e23143a288bd0f5a3cba43ac76111ce21d2467c15d00be021417f88e1119e0274030815d02aa146440b80b311ea358c3c588df1e76231247ac7611e26239e35f8ea6919f02cc471809d02ba018405a81530716234437186b905fe23841b582cd02aa14044678d630e8a15744598dbb116a231c4128f2e919f1d842f28f12813b02cc17f809d119e239c78c893091cf358c17f815d084a10844738f350a6623d479188e291eb05743b48f230d8a3c7446f85e511c1239e0ae88ff11fa1da447d86bf0bca239a467c09d1ac602cc21284210a5e3cd447b88f50ed623fa04ec0b3084a108404e852f1e6d02760ae805f1e5624e43b082ff02ba)) (q (ReplayFast.packedGroup 6 0x219233ac8990ce9210e44a86749083225c33a44139086104a41fc841082520464228412901f20fc20942b790220ada406c80f056d1ea640682b6801b1ea400645e58d7e1792298c05f0a6122ce22e88b29dff0bdc7874eef8d863bfa39bc0610e6d3b1e35f8ec6929f1afc4a74ecb8d7e3b2a0fdc6c303f503b603080ec81e7018407940f580c203d23abc6c10ead0c3e152830e861b0a94186475f8d821d7a3acc6c10eb103be03080ee80eb017c03a406f80be01ba36ac6bf0da91b4635f86d08d9f1afc367475d8d821d722dcc6c30b7116d636185b49d071b0c74145b78d8616da0d1c2a7034501ce02f807283d71b140f544858d8a1212243c6c5090d122e362848a8bc317847774fcd88c613da435c88910d53f2e2d3868c9f931efc3d94fc7888a109a7e2c73d1729371625d8dc49f871b1c4f6414783d2078c0a4814705a93f0620a841d09ed222e436888a9f7f16242c8868c9f7b10141eb4fbb8252034c0cf4f3581a63cd27b3c02d1ecd1efe45387bf1f7308c40334f89880a23827bcc3a904b20a627b7c0771d993d9e01782d49e6b3cd40534f5f8df215f430d4f598b36171a7a7c21f00d501c6214805f00f601c2295c447096e157c2954f4d9096229c3df821f00d13cd600880549e67124401d47bb90461eea766c42900be01c2761c1ed00b93b06355872e9d131c1c26d4e6b804e24e2723c0c50a9e05e26e5c0270fd9371625c868c9b5f391c21e843f1cd53386753861883df07bc16a4cd599c2041466a4ce199c203fc6d747d19d6a1f42409c2b71062204a6d6c7a31f121e923e6c8a70f991f7e7dc87de99ef33dc08181091b5d33de6fc80fb1b95337e17783be90bf3ee442f4cd19b5a337c66880fd19ed36b66d680f9020e37126d6cded020236b271ec7b31867229c3df4c31986230cc16a47f180361fc2419c83300c937461528e889b63126c26e4cd78dde1d6a666c7070c2d296600d81df00ce3b0413b486f95ea2b9c3b38af8903f009c40f430b854a0e2c18548338f7e229c40fc7b30fdb031401d452d8a5a041407d810919ad14b6296810b02063332296cce301fe36c2244c40b08121c1c437440788ae3e521f2c9d513961d9c4e842078aaa136a0b9c2a5061505461ca827481e3054421b8d6702e6054421f843d086e10d45fe8d851b163624078814b029a34c410380f701fe040c65f8d831ef210c42af84b709ee13ec356846b0e5e12243a98528840f10dc21e8d85029634c409d8229081610241038ec31b05081e21b843d1b0a10fc6c5820700be05341148bfd086a102c218812d0abe1f4c37c86171102222440f8f791d9a36340c183971f75081e0a58d31027608a46e88cbe81e3054421f84371b1610f46c28173086a03c407b8207197e017c7998d8302063d34698420781ee03fc0858d311eb6360a078c151086e3624114843f1b1610f46c28173086a102c2048a59197e3ccc6c187070c2e21ec44088a511121fb4419881f10be136c29a80f11a62081c7b783931c7903c602f8113098603c478982fb1b1a0e5c19e4207886e34c41038d8d072e38f2103c43700ee31bc013843f1b1610f46c28435080e1d34789852d084611dc10386570b2e0f92103c2071a613cce7b28f5e94b308a42058a591dee360a52cc43508163d9452c8d8c9d871c1c7994dd188123cd2401c823100529663808ec29127115c34648838afa1732437cf670c2d1fc60ef8eaa8faf1f4443687f1041105ce0a8843702e6359a19fc8930ce905ce0a884371b121f5c0b98151086e102c204822910de0e546c187070212185c4408889103e217c19f833d09ba0aac2318883117f046404780aa910710dc7e1487d85fa3742437cfc102a11f5e0b98151086e102c65f8d831dee36220bbc86f0fad05ce4418fbf0ad6054421b8d8902a2220c7a78fbf04ce0f147e08395096e017c29a8437081608a46c687010c2e21f444088a711121f6c45f881f0eee3d6409d851902e603dc07d8d31011e03cc17d817682e73d6409d8535067a05cc7e2849714b13d6602f8fbd01ee03ec7ac8d309f7b017c7de833c9f8b04847e1c2fd1a613f0621b8d449f7f0544441843d086e15746c24f4f886e099c7a7855d078a32fc6c48d45010a3634082839512ca1c0427889d299ab03ec66a4f4f887a10dc6c2488382a210f421b82670816220c1e28f4f00be10c46c28d891a8a363425b8229072a1c0430b88811112207c7dd80f701f613ec27b8d310d5a023c39786eb01e53eee21e84371b0a12dc21f8d8b17f22ff4218805f086a0cf417d82fd1f7634c27dec2fb05fa34c409080f09f77048453080f309ee109c04b86ad1f293d3e21b840b197e36246a28d8d04561c044cd8f4e9c9b100c470488382a210dc6c48151087e10f421b843511062ff46c28d8b096e1d347b2852901763de2441c40b0452393430b888310da1f140a88437197e3d3c6a24e4d8df2054421f843d086e10d42148bfd1b0a362c25b8e4c9f7322243db4fb7818a00fa7dac1410a8603140b8415182a235927d9c85b10953ec642588ce9f5f21f4453884a9f5b154c7d5c1071e953e9e7a480668f8f1f1c41188531ea101062148fa6807f0104000803e9f53017c7664fa79e4e13d27d2c46f08d23e527d1c47109e93e863e18f7d02f13c9e23784691f3921563628f268fb3228c42a4309854a) (ReplayFast.packedGroup 6 0x40ae223902aa2ab040425884d8a2a71fbc61985fd043e20fc03480e104114546226914f909630cc831514d8222052c7eb514ba0ee452635f85eca0ef18dc31886e720ed40fe2c7903ea28b30cc8a2884b0899451e304860708de11a43465145804e1ef43e08ea105fe00ec24a83e0a2870ef414d5141916a185289fc5fd227612c489ec80f10913b5603d8ed4a273086489c513b8aa6113289cc5fd0b0244de30a81af0fd71fac44251359fb217dc20951339092112a898c01d225f423c460912d8f76214a895c1db042e3a4a894c71f09e9449e41b884ca24b1a8403251239f66137a890c5fd223f185488ecfaf1181446e428844ea233185474a8066a22f006c88ac8c10d42019a889c4b1107d444621b8d64a21f15d42b8801907f20fdc22188b2a21b16b416a510b88860fda884c01100b5441e2618158a20b181432951038d663bd27f1cfe31021440600387eca1ff183c11f50fd880a3a1a87dc6eb02e543e6877908ea1ef11e42864b518d8e2d4287ac3750fe941a621f9068a1e7004405450f18ae21a32877d0250f6543b60ed803ea1d7130425f90c8a1d317f410990de838307040d14413906e104a873c159057e02d483a500d811e403445f50e58bfa20fa871c5710386068a842c403210943863a6864ca1bf203c43d8614a1bb11147ce50db81e6424407750d98862048443c50d78dfe155426f50d585b61b22869c38b01e543464448708a19f01e411c8072a19b04ec0b847df8fbe05c2865c4c7098a43262c585930d19431e0599096a18b11e45ad50c3838615dc0d150c187fe238285fc4711fa2029c05586b301ae3bd285ec57d1d2507be0f381eea00f12c4851853d1d2e401a85dc6ab0b2942e625a90b78882203a85ac0f9096a0504286886710d21f3441b80e3000e0f82859c2111d5142c622e8f72a077118c29e903aa15f0474856c08f01e50c2621380f30de60c22855c09109021182854c21f0c29022e04580ab214f0aac0d850a59e7a19d640d8674a147050425a80e2a143180c1024fd9887e3f6284fd079084d42767ca8eaea13717f410f82091d3601a284cc03505a9425e2fb861488e710bc392847309f942563028eaf80c23aba849c4fd01e642461c588989c7b38f4346508f83b63aaa846c3ff08e2029c05580b505d6036a813c57d204d234e22288d2a11714ec26b508980ee21e2843c6051f8d419e3549066a10b10ac2c783d69d8701f4761508388f241ea840c2ef03e51ad605286b5014d0c2e375830aa0ff1584531507d8ac613ea83dc43f0b360f7a83cc60920ef181c3464fc58d8e3f1283ac0a51fba029a839c6f909ad41c623c83e08edb0cec3b6506f9b8a1a343048426a0db163c7e8506b8856109a834c603107d3e1630284450cb23e12833c2ed0a3d38f6048846092733d1c71e8938a0cb08440335063842e019a830c42b0b16164c1e88dc509fa187c213505f898a1a3282ece3d00cd416e3928dc5084d1fc63f88e3d1e8d41663f78ea8a0af230c02a5055885e414e38f862ca0a3007c0358e9b1d51413e03e904d81a640b2825c07b209308e449750478f7a01aa378c7a70f4a1b943af438d871a1bc43af4f118b1a3c42822c5710b6d1de63bc8730856f21cc15b504388ae121a820c6050cba18c281fc6050cb218c281ec4b101cd40ee25584d89d33036474c501d8956407281cc33b00c940de4358838a06b10ac2c986350d5a0f6a0d3c5cb034e171a819c6ad0e6140c675087b0a05f10ac332858f0c6140b61ff803100ad22b632f88ad0e9a3ff2815c74d0a5140a62168ed4a04f1be430c50258fca06ba811c6ff0c3540862d483f2a03f01dc76a501d8a6e1362757c4471d5d406e2be83d6a0330f5480bc6b10b2940562be846307b5404e37f8616a0233bc41fa500f8afa06ba806c0a70d660bac77a500b901e21ea804d0030409401e42c84d8a00b3d9c02a50038fe61db2800c42d10f13ffe092806e9ffb108c3264ffb820201a27fcc07d077a065a0cec3bd00fa06727fbc33f10e13fd60888fd6853301f40f682989fe711b43464ff1877a198c14c4fef8c2e3fb620884da9b5f04446d74feb898622b27f4c6a50ba215c42ca47ad8f5a19d27f3c74d0f453f9606888c29fc7222c3204fe180620ffc02c4fdf901a22e27eec6b51de93f6e74b84b101ce002c4074fd98b360f8a7ebc08f01dd3f5600d80649fa7034c02a4fd1885211c41ed4fcf8bfa203a7c9c3fd11c13e362228f858b52194206ac22b1e8d033606680d505a93d9622283f49e270924787c5fd040936be04780a6929b1bc41c68308924b157c25b84470a5d234e2d483f69187078c0f482d48c9710a41eb46478c96191a460c437089d22b62238f129157111c7c648a7929a251a452c6bb11a5228e1068a068b3f1aec2cf45a18d7616822d1c6bb0b4511fe35e847e8d931adc36447458d721d123a0c6b90e811d0e35c874287cf0f2c1f343df87960f7a1f1c3cb07c5226e2df8b6a87c30f2c1f04899854a3e1244bcdaf112b10dc7c94843888a2492418c4471ec9206e418881a9047228c421480d914620323f9c8230fe51fae41187ea907f229c41f47e5914e1f9219fc8ad067d222645688aa8fab22b43ea486d90da230a410c86d104121de44488c090cb226c43b48579136215a41bc89b106d203e452880e801b22940064845914a))) (q (q (ReplayFast.packedGroup 6 0x1efe3df884aa5630f2c255843d101d4abe0ed9138a29b130c8a652ad88560f6a955c02720e14aa601387bd1d4241c2953c4d908721ba28d9cc3323654a9608090f4a5470ffc1ea52a1811e03d294fc45709094a7625590b6a5371f143f49299835e4a5e2be8fd08cab088c035464f8caa107c3275295886601d2949c08f01d941c621e9070a5231d7443a838706c9465e36d882f232d1c2e370870a8d3f1a7c1574cd180c2017c296c52d19a10b8e34885c505c61b22354c3790d5122be385927f115d17ae35385eaa51f1a6c157482f905e1c22946c0611dd20c3415d86770da924fe2f3893ea5170b9c944c6af1de94a1e3c682f311cd4a166a082fd1a51339e10c8ce6a50704bc93852818d461b3a93fc809055d498e03092629a4f0864693527d8dc23cf21c7c38f0eb949ee3b292798db61d121c4c389061d49de1c48652a0af05340a79056a4eb245413d88d0a4e71c2c444889ea4e31c8c27d526f8dc61d12354c6e30a0e1d12176c6a905d949b60bd818b0a5d0bb617686d4a4d70bb43548ef4a4d30d6427e52678cce1c843195265803e4542931c3891dd149863958632a4bf02f41f68f24a4bb1b1c4f0525b8ea2053c29752598596121a92bc85b09b5495642588c0a4a71144928c84b1866419287bc4ab21ed493e083806882a308840a8524d844e042c0345065803e4192394c7290d19492e08c8878a493088490f5247872a04247235235872e48d2922c2ff1f6d490e013923911812236320888d0409490617e86031fb548fe21d85510e0645fc7d9cfb309b53b960098ee507ed423e00e908e911b1fcc446523d80620fda91dc5710b6948e6896803ca46f007c8314eab804e3aac8188fd8a46b1c0c19e4f09824e067a3ebc3b11e111036206800b081e48c417e87d6a46704ac11a806ea4630bf408180e6a45f04247cc522d811a033c054522b9d7a01a28ebc53923ad0f2622783c908a948a638385f71335489e1a98732a44b10ec22852238c0a10bc8c58cd7084d48862fe821d05fa204475a90cea43f0e5413b521d821214f42558e88a437084c2fe921988a23ebc30a517988060f5a2cfd1790b3d0f8e01383e2a42f1be4309521583aa00f2909cdc509e9484620590a8a41f02ec243503989b640e44314097812e11828dcd1b900d547fe2ac80c523fd3ca67948064a41b0ebc14a520b8e4218ba894c4b70aba44a287ad1b900d1426687a8208806700cc84c5209885a0f52229c55708a5481e1168068a40b1b4c0325021888a4082178c2f10785480e05b8f72a4030b2c15d80daa3ff00fc8fec2ff109a11528acc97512d2123c4b5403ba2b200ea8fdcebf040547e61f19127089d47de21b8559089947d62a3844ca1e743cc02a51f388520f6a8f8c22d00cd47be116806aa3c304d4056510b89d61ab43964b09886204dc03a4b059ee6442c243409b8136006251cc0530bd2101251bc32d06660c8459a4a35946e2bf451a831314712bf651b8317063a2bf257dc2a3161247845818325146928de51b8afb06522c128f0cb09063e0c745214b09854a0a8c5848afb066e28da8eec2a505464782507d1dd141d47b65098cf0962304bc1b2482b90562c445818313161120ae4158b05063e2bf2415c31906562bea2ddc5bb105547ae0ed8ad0a3d304a423880aaa3cf009c5f851e585460aa405551e3825e1c8c27c51e1825e0ed43918362a3bf075c57551dd8456284a3e7c7cf109d476e32d918c9c2f161c6e24cfb817200625b0c5a50ca12d762d783fa96b31f3c3e1806a9427088c1168e16941f08941108cfa8e371c6c35884f8941b28345ac8a0f0926284a5acc497092a2d82506cb59141a127c5ae4acd8b022b328ecc53f23af10e422950d58d2a43528eac6c30d8219328e9c53f1b35474601983f6a39f109416391cd806e36ea88dc27501e2200488d51cb9ece016a8e4cacf16ce17145b551c78f7a019a8e2c5f70876203a8e1c5f71ded3cee3a68f3aa383212c89d513da27a11428dfc84f08a146f61158616a377040425880e2a3733af426c51b79096113a8dac43909fe46ce42591b089ff12ac21c883e89f313e420b84fea363152c22651af81f208ac03451ad85ea07da4cdc99b00d50a5e1d88296a16b3a6482b43b7887a11e485a43a981a60ea41d883b720ea3d9c0469056a35710cc43c51a981ae0ac4052505780fa415a867c5fd04113b2e01383e08dd33ecc22846378866433a2f5c5eb1d9518be31784190c6d1b9e37386e9084d469e17c80daa34b0df43a151a3880200c446951a18852109a8cfc431025a13da770c5e11dc20f628cec7a50f461a8c7655119803e160488c519b8dc63cf28ccc6db0e85465e3b2919586e60e8a8c9c3710745464621c918f88963c84285518d8c0a18ca7bfc4ab1efd462e25b8447084d462600f8fb8a30f102c30a51858876113a89ac3cb22693a2e3a68e8aa3073f648c0d127118144960839125227545fe2a8844aa2fb17d437c8632a2f7203c43d8616a2f306dc10250d3a1a63f5a8bbc117097a13da8bac42309ed45ce2ae902aa2e311b483c516f826601d28b6c4751fe5455e33282390b1e455a8b5c4b121c945a6261916782323f5a8b2c55922b21fb28b1d1610d4244ea8b0c01b22bf041c032515d886e1564226884d003a0bfc6e5515b9b964566896844ca2af01d41ed84f30c6d) (ReplayFast.packedGroup 6 0x380c0808db4a79b0d1c05553cb88020fd263ecc7d19154f161f0802b0f514c2e9e28faf26150b5612b82d49faf046c7eb53c98d861afc2f8509187660a6a16ac25905a916ee7ad90af21224c821d2c66907490f9617e90ce874b0ecc14a42dd8e720f943b4876b13c10a66279873484ab0ef4334829883670dbc0d982dd04aa16ec1d253c78992109a9e2c70126954f0e4289184a7831d8c28553bf8bee1db29dec5a9204247443268929090e1a0c3ad53bb8dfe4d2a9dcc5170c994ede01883f8a76b1a0c3964bb997722edc16a53b38066120c1fd53b18bee184a43ac87506c54ebe360864ea75b12ac26b53ab8aa24c429d4c41109ad4e9e0948f34a74b034c76153a3a55636129d0c6bf0d821e92469c19f016a066a3a7c669088a16a446991d10e9e0792469c66911a54e7e2be8618a21f042c88748d3888a16a446985f123a200d436682d50e9f09643a7864ea08f0bf407f91fb208d4e7608382078dfe081a9cdc6b90d7618fa799c0271e654c8608e9320a45b121433d8457011a48b40938ef4a733150c13752bb8a7a4aea9cbc2fd23f54e5609a84f8a727019c7b6cc331ed94e461da8115033122661c083431131428e09484f89e5303e479490a2a71f0e7c0bc50a381f2428a9c3c43b270d494692888c0a71b175c336499f8482267a73ec4391cf93ffe11f8ffea717157c25b88aaa713049405253878bee19029c2cea70c3544ce21d9132a70747648939070a703152c809937f9f5e112a9b6c22926d94df6127860320114dee0f78e9900b94de62cd85c8a6ef1c1c08184daa58312d49605375909a47629b9c53f13bd4dc62848b6ea6df0e0c1e0536d8e0e17f430c527fa4fe206297ec3971bf91f2e07d92fd0f963e629b5c7cd21454da62fb843f101d4d9e4008274a6cb08a4383917a870f0e1c3ae46f38de60c329b1c2fd13ed456e21b915aa6c316cc1fd535f81f64bf617e92fc9f6f3edc7b5535d847e45ba7dbc84d05fe07547db4f918bfa3e429adc16b145d4d66105916ea6af03ec0bc5355916a21449a9c54b08a94d4629c8c8ca69f0d64055534d84521c1c9a5c5f70c2d4d2611487071fdf04247f753478ea61bda9a2c431026613f2856c49107bd09d6127820f04e9229608c90ac90e30cfc43888a4a68712c48e24a1994322e3c24b8b78a6831d342ae87a4a67f1fbc787531985520a8c0544e2f8aa638ba8f0c137047d033e2278f4104e501be098806e811b033c04680a68563035c15891e09fbf166c98c47439fbe1d0a99ec24b049a1ea299dc24926654ce608d80f2a66f15f474f426f88f24c7a135c26f04d62a6299ad23b16d13e660a08f98a66717f410c8204a66321444459318a65f212c0598e9ea65b12c4910510d8a8e250a471c40111c644341fb532b88c61282994c56716bd4c6630193189f3303ec7cc5327916a3a7a992c22919993a7e1098e9e8e6f12c439b52698bfa06bc3f586188c87093c321517b8bee45ea849c8bf023210c425e916f24d2424a98ed31d0c351cde07e84d8812702d40498736a6474ac442c921ca64312f427e531f828212d4286531d84ee02cc3fd531b811e046405352a189864a8298cc24f0c814c5e08c9292a62b0e7c13b52eb88624baa857c4bd215d4c4e2aa839902e94c46258810109b54c3e1d88368a61b105c2118632a61710ec2294c85896212ac6424cad8a7215446565309887610dc6fb4e0f8a72154470753078d860fea982c23724c141be217906ea60710bc316842309e94bc620a92f0a60310e497fc4b5101d42de2558603216d4bf625a814101c94bee15482a501e539ce2a3855b1ce5417e263905ea5f3105c21186349e2b151c21c86d28d5f1bac3578f151eb61cc297bc361022a0c3a948c84d23ad02ee36280bb05a945263619148a48310bc395812f0fa53f9603e8fe4a32f1d948cb522982064902887c233245119fe33f910ea11b42344704afd9e164a4251bca3715f94bd621b913aa23308c488c500da01a4bca968c43b22fd401e07e9006a0a3084482848ad888e22b2918c4b12461496e2b0925aa39f0b148e751578866455a93dc43325a10dce1b9927aa46701ec919526f86f249ba5aec44516b9478e2b191e2a34f02dc8d3519b86f2466a7f5c14b1fd522962e088a4a2df10c48b7528b869e4a2a979c42d07b522ce36288b29dff1a9477f52f1883e18ca977c29f13ef180c10449d593ea27543b789f6a4c310bc93052ed80fa0ec414d52eb897a3f1a974ce9b04114b9e2a28450a5cb0e7c13a52e38706098a970c72b02453c86255850c8a1f3c8428752df811e3d5c069811100fa016c05282e903e54b760698daea5b70a8414f903c925324a432645d58ae2175474152d9896e157c27b52d787fa3a1a7adc11d1eb54b561ff83d6a5a712ec86443e3886e0f8a091c4bd024613f2180c115060205240764fe5a5a6015c7f28058a5a700bc0168e9911860172968c23b00e54b3e0988878a59b150c23c843d0a194b2e11586a1a2761a849274ea588063a92964c559258f494422a52c585f642b2961c443084d3cce79983e0a583439442544e389c6109a95fc20b20ed47d621c91f4a57b00843f652bb8956136a922d2450f81424e2188133011e12f48499166a57315f490d52af803a4aba95bc01d03aa490a7cec6a70d9d138623484e11f394ad621d92b3889e)) (q (ReplayFast.packedGroup 6 0x265c4d68627035226ba4ddc24f182d011e1f281630c1e011c1888b43177a1d84390865b0c722eb45f08267054a0a8c04289c3137626c44f786e10d361c2483288a91866235442591a523ea27c43a68c02977b31441f2826705860ae45de4c5197c23cac619884b1e7e233c6284f3f98663cfa024c04900313cae5d6906507c92ef61e38047054a0a8c3959436975b058c5e04b43858a0f9413382c304b52cee215858f0c592c2e2328822808f058c1f28267047a2fa41f2816317c2297413382c305720efc1ca8f2b133a011c0444a5d841a0f9252dc7210c59011e0238b0a93f30ca455049bfa0b2212a14cc5532435058e0b1842d288e0a6415182a902624b3c02180a48533058c15c82c705460aa4098943482cf04c4298416397d229741f28be104ce0b0c15c83bf0d0a19f41ca8163167626fa0b1c29907ca099c043415f82c6059c0af8a5a82c7282c0b189f89677479439a429994ba303ca2483e517c20e5452e826705860ae41df86890d0a19f4345822901e20a648f28735137e01b488393d917b62ffc1e5932c937f0a9415189b5936a26fc18f89d285330b0c15c83bf00be1a1433e82a5054624bc298882b008e0a64a1d4b0d83aa2ef2560c1d5175929761f28be104ce0b0c15c83bf17d20f941ca83e5041e099c16282c305720b1c15282a3158207c495e941703ae07545dc858f139a2cec5868b43063a01b452e5417854a0a8c5448a2900da261295ec2670546021c95e4ac180be099c16282b9054642140f98ac10afa3a1c02392bd930a06a44da4ac1841e301c0eb8ac31512189c5605255a1de00f28f2c47123c947de20884dc90bf0c7c86743e597ca2f8442f8c0f257a49545e0807923ee212c3f7892f046a2fa49ff820b07ca2f6a8fbc6890d1619f4342941723ee4f6292ac6890d1619f434292bd282e4f6492a9419181d505ea0b8c0ea893017ca1e5417806236eca2383ff1d0201845e083d717b615f42fe821f01f2505aa23c05f1b754af6607944717822e7400e805f054e0aa47b5884d05fe4af400c5447973a006c9c9c21f2725510e00d87b4a5f701e47d4485f97c2217c97d94431781511611b8138a63311c498c544381f2007c7b68064a5f7217ca218be0a20f0b0c16382a5055203b488392faa8870a94a2190af17b5510ea218b9d17b62ffc5e08061287a2fc421b9124a8872f6c5ff8bc10856458c21d8439182e4254601485f97c22f9431b82390866017c2988dbb01ee0084a218409087610e45ce8c171806181432e902f231646346038bff0df23adc2a9885f09b5510e31b82390a6203dc08c8bdb288604cc5ff544385720b1c2a9913b0962212c42d84d908c6036c98c4ed380f2100c0f692091da60172831d14520c5503e21583fd281d3ca621790869067006c79480f9000e20caa20c21d27f550fe00d9150a3cb04cc8f2543d806236eaa1dd209010950e60108018808f011c6dd470b8d361c2aa1bc13506c550d606d80a4a86708ec94a5431897a4beaa17c0a705d602aa2c6c58d20dd50b611891891d2b3a5484b5429896250a2a15c0c521d950a6a1287ed284f00148e254258012471295ac01b256945063e291411fa122ee45d806a8fbf1f7c01f533f90f6216430a84d9267315f423183d8860b023c18293389f9b042499f476d896a3ca4220806500161db2736c21f0409146600484fe894712dc23b85191f9a128a732ce650a7a39b2a11c85123615086383821d2695507e00f9114a83b12a48355343a6862122a0dc84b283330cc8c45125803e449270bc58d1c2d505e45d8068a23f17dc88f53e38856163c33283db08da4f8aa0ac42b026a1cac47084711fa24184a09c41d09f950463bb8877109d4c0e38f9302a42f15f490b52d1a5a23ebc9dd52d389724b4a41bc837255503d617d80f4a81f163c1e95363842a4d8aa06d30d09f93aae00e8eaaa817023c99c540983620c7c4fb5407896203f41035135887e44d2755c1db1d5550161e584ab0827104c9554fc9803a3f229d8c6ff27614cfe38384de9f933f246e548878bee10fc320933f110d500e00f914f23b150062ac9218a7ff04648005219843248629fec41507a948662fe858124314fee258840d24414fe607f92069e2b03e478a8064a7ef342c3638b84a6eb20dc841488d8c06223241bc83726e945062be91409643007c3da4aff95fe2a2c0d48b20a7eb11e45bb53f3816e122a985c21d26154fc62ac843b041615f422593ef9f5e425a037c23500dd4fa610c81ae90d311e40a0931f096a03ec43388690f9a20dc9f480e2a7c3085467a5091842a359a1dbc543076d37560838dd4926719ec4994729846e199c84847178e2e1ca2739c5531ce539862aa8e6099074f846a381051ad130e636186c10c9e30e2235c46b0122029a63ecc7d020e03e464153ed96d62da42e18ace81cb0394208820881e7441c07953eb86ae02a29f4c00720e138f621c8d8e84cb0af41324cad8436359a654c2fd27cd099615d8264994732b46518545195111ce217847309fa1c4c71e53e7881608229f2c1ed0cca08dc97653e3846e18bc3939076a7c3041c0858d40a7bf049c1d8819ea7bb1c0c7bf53db828234c29eccbf117ea1a328a2c4372289482e11b920aa7af108c27e53d5887636729d3c07d274d4f4e38184de9bab03e46ea53d1811e4f3e08880a49b6b) (ReplayFast.packedGroup 6 0x1fec3f281aa994b51cc71881d5194951ce0eb81db19211f4617e935f0fa2433a434c43d10d14dae2a184b504df050421e826f206e219c003936aa80b11d49794eeb8cee3baa2bac57503454f1e343868109913fb642d80b31fd93ae600e8eb8971b17f49f4861895df10f4a02457983461a1c3408579278d17162e28aeb0b7e2bba2e2c5c50b862e321f8c8b300320fc405e848a9bbb35cc17e8ddca8e304c4a19546f85920aec0f853e98fe622123f5d3e90fd63a7a84fd0eb213d51b63f98862a8d7040ca34c2fd144d519e00f946584621b5aa31d451220d5186302844720d5508e11687b4a38b3ad4a11513381fa3ed2782c42b25453bf686483d69db747148994b97883a418259cd3ef244900ee013803a8a373e5428d4b35898e13147df433585ae3bf48ca4323866a0c8c59a41578d2a055c86a491d9e0a4352486c919121a09a448e4315862a0cbc1938b3896ab2d5476d8b9716ad517e10c8d6ea8bb00c41ff902d00b23bc42ea93b6a8b724bc09680869d5b00747564e6b885639aa9c5c3ff0062016a975c1d503ae325a5aac73916a9400e2149002a0fb10bc83e470b863e1c2a438c2df10e1482e03092eaa21b05748864e0f8aa6383a806c119201941a61e59068a2cf157c8b34ea9841a3aa248fc077123d24860958920a1a7023c86951e78866479a855c4bf2155446e333920aa163053c9c540b9817242c2623c1b3188d13a6307911a89c313a4270430980c20c22045c003011551663768426a8af153c87a545588da3efa752c42d00be00c403c8ea52599467e21c914fa29e46c20ffc06500d212c4001883f03fe039a0c0c4bd08e23d6c76c81811b5d459e25b919ea05704ec8b34ffd8e9a40ac2238ffc91c700c4471536987964da279dc4471e75514e03494519866212c9a9544f8b364cc44605011a5aa0f6420a9010a89b08443da544b90924612769c42d1da5485600e92148b1b077c8ff45878b0e1632a1dc5af1e553ec66198fb08e9f0ff43a7403b886e00ea805c5f72016425aa1cc6870b2950de11281aea86b24a412d541f8c9a24a466b5419873e35ca8dec5f72379505e1eb857d07aa186423191f6a3a33b1c7ce83daa087474482153d981a6049c0cb53cf8d8e2daa9e6c10b240d284e1188a1296ab3b6c5aa8b978ed22e5a5aac76316a92e5e3b78b968d170b1c3458486a7572c3c5958765165942262199088a12711c48494305898e0c12966d2d507fe00c433f9114a17f37142395037a0e240dc966508d811e4232801c08f023a11c485f8123a006048a83ec71f20f94a9e29c84ab254d42260899088a74f15f4979539da5e614c431584fca0e74bcc316846320e54e3e98684fa8ae70f5c1ea86b10ae6165220fc609083e00c49518e6b08ae0fd24e1c631138618b2961c4c300c24b0a7c3c4b71f0d4e2611d8b08a343451c8d0537d8886476e01883f70baa01627f3c5611fcd43c625f84c10846111c3a6865b23b618c4326871921e14d260598f90a57b017c9048fa59f4a146a916c5532276212c42d80b32691479e11d872123b546062b689d6a2a708ac92787c50f8622d475d901308224e72894c5531e92458288ad2d5202e4a8a883c1011fa942be21d91b0a0b309249cb501b885e44a22bbc1c30aee16e27f6cfed0c31400e09a808f279a42ba79fc471274d294e0928a4c949f08349be4a4d80ee400251bd22d0915036e05b83eb01b642c42dc804b03860062438c165232515be35d856f10e128d651a8a3714a6293418a8a4e94a70c9c18d8a5293a71d8c4e94f2b8c0e15ea735d0c925a9314637f8efa90ab12dc81588551061146e214918a8a27146c2898426984710bc38f91da981f04940434c03820201925f4c555271d1a9e353851e8fe71fcc1044be1a3020f8a5decc331f7200148a943c9977a007c0d98231180e46243da91150f8a30cc5f888b510960ff490883c920352ef60d98bad803e08c488c840b0f692d0e801820895830a8c15480d3279d29762238f8a92730a8c154938892471814217918a92430a94151823514b9247e216811310f1241e2168ed4920301a407b8eb286bf189c4c741b3808e06cc607835f173a42141b38bc1042e2f9460382c50572007c0eb81f3222a2fc4a1e83ff120d0d9e215901e86bf2f9416282c3058e00e41af8bc1288e00dc12d836703aa007410687b30f720bfc3f28801109a09cc22a81af137615f430284451d0e0fbc328865b11d3155c60d435f80722f9416282b9054e0aa4031821701060d7c1b08c0703f2077c465943912710d86215836086bf00e48f382171272445c1af48d1842e507a1afcac1184506ce607804720962f0415382a9003e085c03387c10f8630cc17f8ebb10960d7c5f481b300320d9c01889ac8367007c10b80670f8a3ad4133815d054a01845ed82fd01fe411c48a88e913ee234414182870316240448f8921124606ca1b3cb9d08560b141638021006e3adc60383618b1e0ff41eb435f808e0a94151823707620d9c1b0835f17fe1be4390811518364eac5ed4a5d87620d7a1b3c2a505461cac097836693871c8411e49af9d52093c1f2cf7b04e5058e0ea8e6a808f058c5e0804707ca2f84607822b135e212c6198069235e03dc8838bda935f3dac5f049ad91822fc2023c16307ca099c1518a5d1686011c79587c5100202144dd82731362)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe21b9c7610f2e1e043ca8ac9157e133c1b988a88d5316f43b088191036228445890d5099e0e8e56287910745133e3b087970f2a124c55f854b0e150e8e3b08ac514622bd43cd870b09aa2b921b6c2a315460ed41d140e1808e05740fc82a505460e4c0708aa106da0d8c1d1cc37058a0b0c151824f04ba2a5a1b6c36d0ec21e3c3bd8789154a2abc55582e1074620941b9c8d50a7e49ba070c3930b7a011c0ae81b30ec20b5c1b9836d074620a44128827101222844a088d51112435407086f90ef61e2430b891115ee21ec8cd930124dd03860d9876103f20b1416182b9058e0a941518363186e10ec2678c310e1650c44898a33183e03848bd44cfa51e244c5198af522f61e542678ae686e70e4c2de804702ba07e416282c305720b1c15282a3150e289c3548abb06c60dcc61b8c3108761d621b9c393054a011c0ae85bd0d522aec16b81b30c1e1d842b18ab30ebe1e0455e853f06e62b7c8ca475f8ac60a9415183630d0a0b0c3d0875f0fa610c41234759854a240c26a84d122791aa616b87610ef61e2455e8ab9123a4652344c2a505461a2418b89f88d130a941518a250626289a249c7970f122b1a0bec3110ec20b0c15c82a505461e1c3c8879b077e2be455d8aad15ea2b9c18e90d5146622740be88d50d5229f2144c1f90d0a0b0c3ac866f0c1e06cc6248c27189607e416282c3049e3aa412e8a83153e3afc31487f9153a1d9413841f983f2183c7bf41f9988e2f6c48088e903f2011c5d894470042310c00e81db0b0249520fcc8e9057219f40fc86630da22f6c48086890d0a0b1403d89210e5e07dc2ca84930b020a9415189b91382268c4f489e705120c7c5f889cc89270a8c62b8c350e02264c4de81a913d107e64748c0705720b145ed88e903f22404344867d09261ee45168bb9135a16544c54a2d92022f6c47484930f720ae416281f903be1a2433e85951bc11ee6342867d054a309c02390011d9a04ac0898c290e6a308460e87071ee1124e5f282b9058a07e4344867d054a0a8c4d68595159a511c0108b9d0926160475b8a8d154e2ad43d987b900da02cc4008a2d0c3609dc18e86f907260d8c6b34493a88e4bcc92f8021135a19f415c86d51e6a2b6c5768eb7092647f26f0c58113152fc63b78d7297b724045fc8a53008d24064748de117822fe460381b31202102c88c490192022fc401881b31b7601845ed8fa1977a46da480c04705460aa4460884b186624026f0cbc11bc23dfe0d98bf89bc32fe44748de1173a035400d87c50f6a3cd445a91869bc337845e08c470bfa23a462383c92232310a5dcc2c505860ae4163858117713cd62c08c069d8310e43da4e858bfa44626f0c60f0cba06cc6134dd5a23a3a7a4c6c991131a16fc4c54c1b825640024d6c1d5058a0b0c15c82c703ae2ee2474c9ad0cbe23a45fc8b9d0cc22f9432f8c1b288e00847a881d5003a48e26dac01d03aa1faa474cbf917822e747a38c33109623a422a49ad8cbe19644d691a31b6927164de8313138936d66238bf9008e3dbc60d8bf117fe10dc2fe9380935b468c5fc8bc11b6a30cc42589ac9ba7155c6b14db5808e0a8c15489009b670ff481084190c1a0f541eb84571f7d36c61bd80af101528e62c9909e93c727844f1876313c90f1e6f18a391bc1078e16481e3078d3396261940a99b7085c67380fd0432336a5b4c89b24c1281e1098a06966737546da4a7389aa2cca535c41b084a13f2533cdd314ce33640838db294cf374c07e810119c90dde62d81db19dd037e1bb80de947314f429c8dde82db05b493740f381e62d9a511c4330c59288620a9412943f106c21284f6928714fc4a149759aa6042c0818cce8a5f105420b852e92e335cc6b585451acd25be10d904692d700d4222936092d3105c452496781fa34b24b1c10b020234b2175c2eb2511226e20c93d68b8b10541fb45c18d7e1b043ce40f391362da2076c0f301d9141e2e28e85171d141656785c116d1140e281850514ce142453945058a0e141453545039442287c2818a228dc7006c36b41bd837a3cd2349c6e311aa093c8d24691a6fa51722dac6c71729145600f86d6893312c46d8931087db153437f931087d71bfc7bf4335a7de4612193d1d7109a0bfc75b42f588aa0b8e42682ff21d90a3e8648fd0850b110c0dcc4b70862017c0998fd108e24e7427b93450aba1b9c76040db8d9e3b1c351862c813345840838fa0809b25d404c896f0d220b8c364897312be16f42df896712e206fc02683eb12d6125c4a882f500a607da026c577118e28e42028951009a125c00c80b912d502664b383d112ea02644b190d501b6257c2e189710ae2259c2de8973118e25a48ac8499093a0fac4b6895124064fcc2da867b08b61454322906b0b29036e4ba809912c643542de869512e6231ca3b896922b2126424e896d12a2259c17a8053147207dc0fa8edf07da06e4142828f02ba00644b0896511660c9c28b833512ed02664b989750d26036c2de947705d225d4463896922b212744a8896700a628e404c81f707da3cd60dc801881b7257c4ba88c70d2616f42e1896712e215c41e88969093a25448ac82eb07d6036c79a84048d271b24349896928ef0f444b346ed8dda1d5a2a0c4790a821282891c553224644eaa3ace9500d145d620c9174a1a313c41aa8732913f434444f5473803a) (ReplayFast.packedGroup 6 0x2fc610c926897b700c49e54a5786260cac52b4573883215ca5ebc061097a3ca25eac14d1e492f462a18868979320fc4254bb9890e4b0c7b94bb3838e3bbc326478d8f1a1a225d8cb29165a1d9c5914b6794fa10ac1eb40b780624edc91e80b70bd24ff2282c50516cd2e9e12c8f3a96d3482474384630afa4e1426e4b1d87fa4082586c0b310b6154437f93a92025280e501849b093e2c7257dc2bb057a0ae416082bf21692bde35c86b715ed0e2e2e9923a869713cc77340eb81d60e2c1a543bf85ce0d341df4af99dfe18ba3bfc77f00d10436086927c95eb005405241b78d7606da576c2f30d4d06de0db8db0838f19340e3865295bf007c8f84adb88563bf2566c42b07a92b262bb8018958f181432c864c958b15549e94abd8aa24dfc8114abb8962040c117938509b52ae67548c88956b11e49e08540956312ec37384fc955f197c7f34aad85f60aac1b14aab88724b9a553cb85170e1dbc5a7467f8ac649c2181c30306c5109621492a308d211bc96a803107fe107421284bb07e650f433f868c954b19243d04aa39d8e3e748f94aa1876a3f9a54fc429080645e41ea85890b2211a46e2871709f52a7697c84fa87e71b1436183f2952f4b4c97c4a95a19218b21e9c429097212ec7df83d308de10742118dc50b4e2a362bd801307ed2a2632e918c950f0afc15d8158950b1cac5b44a83a7d6029a091c42908e2048a53ed0eb28c128e625b855d10aa13d2519c5fd04321852518c20f1a8128b62088612944f12ac37f908a944b51bc66f49f9841a22324f4c4330232492c4dd808693cf047c11a8530939b10c403a45238a46483a4e0c30f06c526f625b9282907f216c41f917d09b526ee11c92949373130c07749ad80be10b496649a38cc207b403e8f79005926662fb91189317047425e8f5b21a605624a0c08f21b524e61128d5292431d3c6b9491da28e4152489cdb31f19244622d85210991241610b8ce6920707d45674901806a16cc1fb48e98b362236127888c910f166c127888691ab12ac80e833109ad143621b84790a7e14321f2c3e51d5122c68c2889d90961fbc75448899e8e1f1475a8ea890df152c36b48258a96486240dc5fd043a3332273c3b30f3d010627684e709e6010240cc23922dd2026302865d26091ee600f905d211d138623784e08f371ab48b84797885639ac23692a28f1f10ac95690ab14711e1e38390388f0335443a78d4a8ef7152ca1f475f8a964b1a3acc2111f4d1c2e00d8fa68dc318142b3856d0db7111c32d8f8a89df125c2e544e389de138a354c2e10d2705848c9468985e61b42342d35b13fd18ee0de805a817b02f467d45e988ae2c121a5c34b21f5179e3768f0b0c65135610a89f6899f118c9d341e7925e47848004059847604dc395938e80af11e4208840b0a7e015c435850b0c76476489383de80af213c8ec402d80ae00bc016937a80af015c02c81e71d31124e21d8cc887930ef47f343a3895614e481c43738afa06b21b6c54b26210b0e2a59038854f1d346d642a58df23cba138cbe504c7055c1e48bf882af2fe40ab804683f3100c9d2417d823214c201bc03702fa183c0d98217042a2f44a388d6682fb00dc10c8c46806f2fe41e48047006e055e4838bc081c33b8c43787650ede1dc45c540458b021faa01bcbf9006e07e416282b90366183c337866d0bbe179c2f4804503e101261ae819e808b06cc60b85f70ec2011c2de860f058a0b0c15382a30552294c8bc864b04c6106c7408049008a09045e0899712aa26644d389bb05b2055c77b8c28806f2fe45f280e103f2011c0d9860f0cde19b401b8129008e07e40d9860f0cde03845f2866d006e47740be916f21fe06ca0bec047056a07e40d9860f0cde2f9407082a50546091c1b68a350f222bea01bc047058a0b0c15c82c702fa00dc13880f7024e30c4a298bc884e300dc0be8047056a09c458642b585460aa475942718366011c1b682b50df24d2c442833b04e241945ea436d83aa2e9a15ac2a505460ed41b14271916a214485740378366011c16282c7127209c40698b0d288e00dc1fe8e870afa152c59c417d808e05f415a893901a62c3215ac1b3189e2f5c144c5fd1ded05f6342867d0366183c1888735008e0a94151817d04e22f5414480f728ea091c0d4882b03122662144c6850cfa0c4439a824715f509c649c80d303aa2eca0bec1b302db17dc99288b5278503865f2828903f22fe402381b30c1e19b42de80e102da0c440be8125048d05f615282a3150e2a14189831f1512124c0be416d808e05b4093824f186d05b60d9860f008e0b14161816d025609741208a8282db3b140238125179103862de81b302da17f4070416d854a0a8c3448a290f2e05f40b6831f064a28920b6c2a505462a8419b8a2681c316f43b082a5054603840b68ab11542289c3c387970f221e6c55e8ab915762acc36d869521aa1354939416d81c216f40d980470ec207e41b686a902da0dcc13882b506f2055c562878715ed05b63b086f90f221dec3c48617120a2b24562887b23364354980816c84e303840fc804706da1aa42de81b30c1e1d8415282a306e60e8c86a889d04e22a241b1823e84e31d840fc83b50f0e30dc138823f152909c63498ea91ef609c21d1c76103f22b1448883a315ea0ed43c388a90dc230dc57b88d50d263cf493c82712172)) (q (ReplayFast.packedGroup 6 0x2476333901b1fc60f4448e4fe38856199c99a83d68e2b08dc38a918c9f8314fc36b4fa38aa248127c6c42910aa0f520b6c8d102d93dde4ec865f23013b3e2fe93331eee3a3a708c74d0acd2c5e58b8051134d381e3f780b31f222ef48728f0f219e1344126810c9beb383c7034deba30a2aee425888d8fde42ca40ec24912dd1df6107888c82db05b465b43298bea2d0a0b6c3291f5205b21f1c2fb114905b61948d431a8e0f2c21b892f02da412411a8d4d1a824cb4823416d87c634fc708816d1a7e10b46a183e328e21814842881d1d5e3b3a0b6cd3f065224bc1058d43086e0f8c3be8d4f1f4605b2518ca871a811646237859125e513a647085d308090ca6194807907c70f8c63343299a7e37ac218808706524e246a184371a9a37d455d43299a8613a421b8deb010e10c41948d4d089e212c0598df51f190ca66a0805f124642146a48d4b146214fc0eb84551096214442487e510023a8413b9071072e00046a881ab18461c7c32d832b065201b453b44e9810e353c6a08437041e13a46a68fa3a10a23a46a5472f886e1cba6f5cd3f1bd6021ca388e109e73103c89b4e11885a350c6a38d4d086e37d42a5921a9beb15f42c091791a951df6a388d47085a350c6a78d4d0bee37d4694811f0a62082c127877d040a352c75f917910f64cda6f5cd3f1bd6350c6a38d411c2235320b6cd471a82353c0b68d4c9bef113c7d7934c9bd737ac0438df71a8610cc84a90851d9f351c6a08d491a9612ac29c88c11096214442d87e5100228c430281d71dfe09dc6a8865b189615f40d683290656136a6fbc087210a4c246a18d4f289e352a6f5cdeb103a351c6fb8d42903b34fc6a38d431182212c40e87cd109234a46a08103250a083c918923523f6001c6a882491d9e196c37085970c9e152c4a68b489bef34a421b83cb096235049108d4c9bd737ac69f93091a8634a41e58d47096237dc6a093651a9937de2588df11c2a040c383844f1096152c92b4df587964d0c4604deba61234a40438d3f210a3ce46fb8deb1bea180c127820f1ea712c420690089e730f2c6a384b11a9e180c1278fe30b36352a797ca7d25e5384621b8a8697c343247de4bdfa1ca46da443c6f506191df610988868e5f227422744e9849e17dc8c284e9109602cc3f78f39269515be2be8eb887c7350c8988d4b0efa00746a183e31f4632da1f1c0471ea615bc1f185d38cc23ea47e8916f11c2174c13d93af0e5d0f8e7a9856f0efa350c1f18167846a059a1f1c639086e351c5ef83e31a8115be3be8d430ade4d646a79297223d2d8611a8b088adf1df47a98d431a9e46144258437079640846a343e3a362086400e8027086e0f2c4258849109a43947978ea105fe12b4257858507c615bc01e477d97c2350c00e9063196d1cbe330823522ae10c40998fa91fa22384238827b0b2216242e9864f16c2371427e86e50efa1cba5f0cbe11c2235325b0c4f722ea3f045b08dc49c2320647a94be197c200747a98d4320e644bc7085073885a017c11c90732082351c0238d4b17c6423c53e82ff25223522839cd4b1d56353a823d3ff1a512f866a18f53003a2f8281fc23918ad2f8692181cd17c2165c0238d4d085a08e4332858f25e65014236914a9f1b3e346a050218166439440d84b11a82279c6945019880a48227d3c74d17653e8e8a291889f1b17f410e86149f1712dc8b94f7f810e3ea27bdc39704ed2e5e470847102663f445cb8c349ef308642fe909926653dc62b689de9ea7350c00e924303aa34fa744c10b1d113d0e37f85511ea6114279ac7070c2e12249bf4f2f8bfa02cc3f287ef10bf186442f81b08f371e6c3174f1da52e1faa78ac67b09913bfe7b183971e853bf62be8fbc95774cbc2274a87889e212c059881a93f702044b043e5849e075410683e4822f10a408b84fc90ef023c00c483da55620f43dd9214854321dc3ff400d85420032303c359251105a629a860f0366199c38f858b0b2617042178dc51f45059680c83d682c3181c835415f82be05a40b2816113f5224e3588892856704cc8b784bd01dd05663838aba81df023c45280ef21a6056454380b50d6a0acc05249f38eca1da44f94ee387fe107c9614cd7823a12f404790db21a63d6c7d48431061213ec28e818521cd22be21792e10b751a6e174910283931a6c45741c38386072400c475b99ae51643ad4ecf886e47e2762c1d719612a9655287a69d6707540ed8e3499bf0b5c66f4ea5876a1e9a740c01f1e2924e611789389bc3041411980689b6310ec6b84a4f826235b244fc2c12205203e093926a8d93047ca19468f8956293a170c68f05c2227c36447798dca1a8c3bc44cd899a203a6d6cd6f044247b267dc6bf0d821e7a673c24f1aad337e195928e87530ad41d44c43858e310a52bc32914ad19fe097867e8793198c1e44ccd846e499a4dec55d1379078e15e81e286470cbc1914c89887a4e623c9c79321a1315e215903e8f1b1a8c3c6452388b6148a480c4451201313e02f88a2989710cc8394c49888a4ef220fc419083d311e20b90f098870afc9d94c3784723a9261ac429273921562ae88549863042498943c38476022206fd27f01bd0d06173838106820f0a614d36710a1309e17b88e698430af476740e585fa039260fc4b126d1307636182cd05a21b0478e4c17a3f61f8a603c33b23dd) (ReplayFast.packedGroup 6 0x3026260860d084d30161698a2d899e3f32169c707145a2ae20a9c2d3059a054c796472f84822c8a129ccc3191232d2090c121198a094c090816d22ba393462c44f384322ce2259ce4d18c50a662cb89f88243094c39784f3053218e4218843702da1564226884b10923a844228c351c9a36646048c0508f232241ef8d37024221e42598d5c986b05b42ac8437089a2124422915d053231cc64482b318c92e5e02f8b9689e713cc6d0829902da4e246cc8d6d17a20acc69b44f382da45742798e4d18ed13ce3028659207e163c8428b3b010e4bcc279900097772d840dc451b810e079a14cc43100be462c14c816d086e146a2c8c4032579146e2ac844d109602cc2fa813322de11c47e8889b0416409a14cc05f124636840238c350a6a393428d80270532174c2c8451b888e017c4918bbb0a351646223805f124630bc28dc5910a3611a425b813322de06e4048934f268930d622384b7124e10c402f918b02663c9c8ba4be9991234e2589c60520a521e603c88788e5f094c589872e976b082c5848938962705b4589916f27e23f4258cc55916712c4e0b6915d18f239346d1472f8e5e094a3cdc13308e230d2397c79b176a369c63b8fa900f21cbc6af479b82da45bc11c8bb50f362c4a02ad3f300a92c4e8368c749153418c6b183991aa51e6e3cd90851ab91e6e8388c928f2735747548da2853347f490a4275845e1c1c0848fec84a709d414c8cc502da2fa42a988a904ea0a643cd840318b6094c6648c87197207b43308cb9086e44ec42587ef0aa60864999824919c20c443838109048a2c6451d8b130f260a52670c2190bfa10dc89d884b0fde082417d83cb21ca12a4a058cba990f099c0428f7684a710dc89d884b01ba2f0c5df8553016650843f7821920d227dc8508b39095e12b4129857f0b0a429262dc437079605b489f8cb48f3705b413a82990f352fa613a8299198122a613a8299198d17fe2fe821d149d0a6662d816d17d217fc14c8ce11152321c6ae4ce1886e0f2c4548d371aba12c403c922100de35b214cc42d02da154c21b8047080645e49048ce1053208642fe8a4f19de279c5f38c5c99df3b4c6a942998afa0a62670c4032412118c21691790afa154c21b83cb05323b4c69584b10e6e3f3c42c4c978e0e154c89d884b10b602cc7f74c8780f24ffa62dcbe90bfe368462d8ed31abd316e0b68403241210b48bc80471826118c2a9843708da3efc89d884b10a6216c3f087371a722cd41828c5b1add317623683051f7d316e815922e981703bc2984be98bfe36440b68d9317d23b4c6ac4be9885a45e42be84370ab2486a3d7c437079611443d7884a976b45740b6400d801a3de2527c707085a48241eb870988c615f46708fcc8bff05b42ff915d0e1205b421b8a4f23812ae63838f5c949f1fbc21b83cb043217f487290cf222612a417d88a518c922a62a98437245a114442588491d421fbc11283cb219e0a7c3d786bb0d7a0f7a3d7c7ef016608942fe8e9f1f224ccc87290cf222615fc2c286fd049a12b4852470982da457463b46df8232023c184d0d30611167e14f8208896710dc1e590e509661fbc0598225086e0f2c90d8f910bfa43942cf857f0b0a1b7c7fb463da5e650147f94601872a4d5a13ac2750c0218dc384460184ea180431e816d0f37457462c463d82da154c21b879b080a44ec425885b2412118c39b915d0c791e6e11c843702da19942c78531255a18bc07b8463208d18f64f48c868c0309d430086371981180613a816d0c02457462e46019b2208e40b680470cca45745da858f205e1e6c9564503888e1b9c758427582da09d430085030c7a1c268428cc48c7b18f48ae8c5e8c7b02242a986050cb22cec31e87211ee118f611e8c568a0718f484285030622293ca1945039aba05b46b684372276214c3f0884b10b6154c917813b02da0424219805f0aa6011c3848d37212a403408c93170ace366494f894d0a051c266058bd10e6e36642318a7d255918f602f816d0aa610dc31e84052092482489d84631096213442d82ff28e213640848d531d5a325a31ec05f02da154c30284370cb244ec425885b0b1e315c59d8c4b255a08ec37c84a90956118ca309123021235aa300c5ff210a36422ffc16d22ba31c213ac16d04ea154c31e8ab9210a348c6778151913a1152063c85b079603f425887372226136c23284670bfe18040a887af067e22a4384839f17d205d406080c7092204fc9e24ab984ea10dc8ae913b18b62274631463d82da2ae48428d5d086e44ec42587ef1d52324a0a8c39502a205e431e90ac992742146d14ab982da10dc89d884b0fde2ae48ae8cb11d52324a55cc16d157245746344ab982da10dc89d884b0fde216c810858f255a118c4f485530e6e2ae2562c109158909d613a8d1719da42147db8c5c84eb09d48428e751c6241c644e8f6a84eb51c42ac8275192200748ad42758ab210dc226884b10a221343f7880105fe41c4756839504ea329a614c395185141ce2d28f2aa0e33aa47205063872a5062824c4a90956518471a902119553ac622391d51d62109a823c6f92245408697a912d1d59259e4b384db095212c42138447257634d24b3c10912cd0bae98d82eb117d40269148d2a9a87216c07e84b12226136c36e87af11521c24106931482db05b46a14fe3803e513238ac65d0e29))) (q (q (ReplayFast.packedGroup 6 0x44c03dc07b20011aee2fe82191d1d18867d291668b9301b43138a2e8b4b166c3be42a797360a9a2cec55302d90806106820104e5166609594328a1b01dc0afc92f183608fa0abc1d51b7d031e0ab80c707ba018c8988120818f055c013850d018e01c40af93831ab5057e7c380c682af055c0638fd10afa45bc105912082af14340ab80c71f52057c03c8d5e8a1b031c84992b7079610dc06381570a1a0f740b680c722de082c0998fa900c6048447084711fa215f42cc804f015a075c7b582ab10961f940d645998b7a0f74202450d9ede319463b8f87089e4b04639415f98ee055e063860f0366055c0af85990a1a44c414e4599826626ec6168b968a1b031c30781b308f704cc9c48fa911c211c47e88b97009e227c056429d826626ec5d18b9682bf057c06383dd00c6048430781b322de082c21b88e922de3f443cd8b970c4e188420e91d51831057e0ab80c707ba3dbc7c44157a0da031e21b83dd018e11ec0af81570c6e364c529940102d9055e2d2842d07ba3ef42be80c702ce11ec0af8d6902ae0a746c94157818e059c2d2847b02be35a46388c0107ba10b476a816d1f7a018c0ab805f13d234cc8478eab0f6636543e68a7d26be363a0afc43707ba143431b807900de294c497900127fe05b410580f70aa644ec425884902be48646b7415f908a02cc42d8553086e0f2c0af8d3917d212c4889922905fa366c26d85f51b4e47ec38182491e7636a2286c1670a1a10dc1ee842d1daa05b489d884d05fe212c059885b0b3a057c2cc459da11e31da286c43707ba10b476a816d2276213417f9471137608e407b81190a1a16668478c6a8a1b10dc89d884b109a0bfc42485530796423c63284b1245220fc32e8c7888f7031c03183dd19250a7610e912084df085475c40c7818e09bc23d8d931182212475088510f56200442587e51ab20f742c0822522620a746388a5302d911ee6ac83dd28e235a40eb847b14a605b423ecb2f249111ee1ee85a51ab251c46b48221085a3ef4638857d07c3009c75b87b3066f1f9475c426f8b4a36420afc5531809031e7ae85a5086e0f74063826f14a605b40af85532432357a0afcf5d086e0f742d280c704de294c0b6913b10923a8442887ab1002212c3f281d702be492409882db1ade160414e415f8b4a3d7406385310416400421b83dd04de294c0b6913b1092211475088510f56200442587e510b6154c023842d03ae0a7413b857d0b020e4c74383db280a304c027805108c611b434287370cda34e47ca8eaf1b36159c255815f0a1909be21683dd1f7a15f41378f7685b708941108d6e853b10dc0eb921f0b9206b42e6827704e61aec2ce829d0d2a0b6c157836f100a202c014847b07c109be460884d05fe37544a040c79eba169421b83dd0c1e06cc19b8a5302da154c89d884b1092031c23e811928e2354c42d85530c1e06cc21b826f2012358223ed4711aa61fbc42d826f1ac248a483484d51a5612a4962426fa8e2354c084843308fa18146a981090866017c695896704de1c0c32d8d6288fb4254806903b1ab509be3028be700be12c41378c4b14fa356a063c5a51eba0cdc23e80f7023210dc1ee8a5302da44ec42987e110923a8442888011096154c30781b328e2075c92487cd10b6183c02f8bd917d62fb469680c709621cdc1378d7108c63cbc6b5447d9eba10dc1ee85a5066e294c0b6913b10a220042a9947123564a5410581d7249209dc13988a90492093c6b8865b0dc22d7c0288ae2866f51c4219805f07ba07d47de833702da1ebc07b811908fa10dc89d884d05fe212c42d855307ba423c63f873708c6406223ec4372276212442288510f562004425885b0aa615f430781b30796075c810924926f217245d48c9917562e94640859914fa12c439b8d6b09b61a6498f847d1a850cde2be9471024a4a5410586270c560cdc7bbd13118d10cde460884b109a1f9417f83369eeb0cc45794337a11e075c6358a2f035a0cdc5794f5d8b4a018c1ee812114a6357495b8c749e83075c924435f86be24ba796c5310c4e10145674f27885a017c1ed863d08c6182c26c84a9084d3ac642d80b3180933be6b792311a712f6696d8bd8990f111c7d347af9376021c8d545a580c60f742de812114a6018c1ee85bd0242241c2d28437236233ba2d2cc870f5e213417f8f27109606cc03183dd0b7a0484092843707962504a3885a49283357c7568c768b4b14c4216885b00be08fc30286590b1e2ceca0285030a96312c20884a912823ac2281c4471736140c39885a521c13c9e6388ead1ab11ebe03183dd0b7a048452987ae9d6313fc8898d348f5f018c1ee85bd0242241c3d74d178962345a745c4632019345e3838f74981302cc811901516192e7e38393a926492e6e2238c088f5f018c1ee85bd024233bc68b8c69086e152c5cd8b9f150e1eba68bc43707964adc8d8884b10923a849558d5b229a45ac6954cef9ab24adc63844c18982109a649c9070241321e03183dd0b7a04846438c93024a293463c4c93990e018c1ee85bd02420494526902900f610dc6498c6899c312a47fa4c8780c60f742de8121205201ec6434c9398e247147544c87886e0f2c64392b71ab246c4301884b09fe444c6ad914d1a55321e6b084371d5a0bfc42691b11b292cbe7a08f6a84d309a45974c5b8cc63a2a61ac6e113bd) (ReplayFast.packedGroup 6 0x436192810c8eeb08ac3f780b31f22433c1928e068eab042c6a94745860a45b2366cd6902021e7235ec0d31569190e26194608b57222c7ef45778c0a196c3264541880a02244ec41dd83ba0e6c13b44f78d721af48c844c1a1620ef49d08f8b10624d040a686cd05aa02ec2d58c5a86fb10bc32d8b1284a7196c129433f8a724eb2100c4b126ed07ee8898be91985070625b91a0818f1824260409d8c06190a02bc46708ca0cfa02ac45b090900a677e83e0801b0034898889d04022f6401480550856031c4688bc50cba181421b854b089a212c265860f03660f2c1ee805702da02746618447212a32d425880fd123a23c4a22883e813b0f7421b854b089a21244228ea10996140425584792706159c1ef850b16ee008449d85970e7202e4242864f00321a1c0e04057801a152c46880c707ba01f44ef802b0ac2330c23c938313b6008457d8a36805716f441b8cca80532274100800d00aa10dc2a5844d10923a8442887ab1116212c42d84cb17b223442de80c707960f746648bbf1786166c02b918320f610ac6618021005600a404e816d03f607643019069222618fc32084af196a0df40308877102615dc45e87450ec21b1c2b691d1170507ee215859b178a152c30781b326f2172c2be86c7091e0f6c665846d08ea199c88d90790c5a32ec37c810909bd02762de807d15f613dc665809d0d8e27ac0fd8fd289ef199c2b089de840326f446880c7197200340eb8bd90c0a015421b854b089a214443687ab1002212c46885bd018e0f2c21584f7088e425465a9113041a080413b827304921b6c66591d10d8e172c2cb86570e721d543a98775061e1be44238513169513de5ec842b001a075c02a84370a96113442688571092211475088510f56200446880c7198612ac23c83df0a16165c39c84f70492193c32d8ccb0d8e173480a8540937b031c4688055086e152c226884b0fde33247548cb8923b10ac42d91130e6e17d4231906b21d60f6a460c1272351015602a889d91a22f52129c42f0e3e2c4c2b18252873f155c92e42538b26162c1e8921280ab2f6446880c7073e33045ec842f11a2031c1ee889d0c0a19749828cbb042a015403e816d0ab2094c6618923123224ec143855d12560e6466542538ab211544248845018e2344280900304a5015606388d1001a0f7446e918b19864e0c23c8bc10042276c0e68054913b031c4688bc50c1e06cc00685bd07ba33242cd93751986247466585570d8e115442887ab252e3d6227bc20d04e50e7e00683dd09ee05b42ac845510a2200446880c7197233040eb9249085e32ec395889d199208345e0827719860e7c51c8cca89ef23440638cb9001a075c27b88d1018e3304106842f11a200340638bc11986248c84a90b1248232d47748cbb047a0bf448a44f7937a230442587ef11a213da5eccbd911a2031c6634bd9801a2304519c581109602cc5194bc1886e14fc9c1847908aa00044258849109a1f947508857035e0f7c2be85bf265647ca4fcc59b13f120de06d8fc28f3b35ac8a68d2c89af45346ad43bb8e5610ac33383b3199a2a1467d9146839f11a486487490f3a1e8c1dd86d4824346748a140eb8b26162c85f403d82161dfa01dca9709f9003600688d1018e3312006c8371782007407583dd11a204845ec8f87001a199421580c7086e3304664854b23624254302884b1092213465a8b3b10b63a8417f84b10df23ccc26b400d818e00740138267086e0f2c5e18cc71982152c8d8803b1096212442680c901861fbc17f803d039e00325ecc83707ba23440908bd9018e10dc1e58cc12362180c4258beba2262fa68a68cb497b320dc1ee88d11f0e048241bcbc111a2031c41b8cc297ab031c62c4bc191a2031c66288d1018e316420180eb07ba23449d28120975746a47b34297846e0a5a5d4c179017e472a5d2c5d10df21e7a597c47123c5268e330826704e207b49e489a2956b3e2c418812908d605347b94a118e3e158c85140eb81d626f646880c7197114a6094907c81d7494407544b38e0e47dc77b40eb8a5203ac45884b290ab11e44ed44b3818e348c95b84b28a5303ac42a80c71981015e02b852891fb31648428cc690ab10dc2a5844d10961fbc27bcea909ed14a621b854b089a21241e5929c89ef031c6644371803e453a075c4f701d610dc1ee8d5d003e14a488b83710dae31a46ad85570a96100c6b18f8d1ab114a6105823118ae357a27bd25101d50dc621b8fc081d7031c65c80c7198a0f74075812085b71c6431640eb818e10dc1ee8bc106e2330421480eb1996155c22a884b10922134059884505fe215c7568c59210a100c3258cc707aa15f411284630a52186c30a8cc308222ad2075c0c706e2330421483dd0cbe158c5088cc3096e21547f58831137a28e480d84f7196a091c16d8cbb01d605ec47e4a11818e11e429f8a1118b2100c5af4a11886e3ab48188eca86e3031c5df8bc3086e152c226884d05fe3ab462c90850806331c1128b2f1996197c5af89d9162a15840c8818b030a06541238cc31422299453f8b4d06224e0c05782df0d260dc40158e9c899b17f426682608a53111c25b84690abe249c7df8753124a2f5429446db8c0a1b6a5d1c24116292cbe2a8896788a2212c55e933916192506115877e91d31c3c27d489f895614e47d991d68f5f31dc2c78c748efb)) (q (ReplayFast.packedGroup 6 0x1814014825723aa413c7cb81e900fa098c2158605199a02542b288f511b5095e223844504ae3944a018d0084af1114210843517ea02540f4ccbd1aca007c116886e812b01f432e842b046e1c5414b92ed2082095c0f4857501291f2e52e905910b11ee6425885b067d15e60eb8c5e8a5718142238c47084d123697b930e88cf453469843e781a63f4423881291e7e1a6c05643c183d21a6c7ee92ac812b096416a90c91ece025400c43b788ce2c2a18fc65b0e422a8212ac4b11a6106f60de81f281d73e1c07541d1896204048dc41638ed229e2014c16303a208e412a916f005109560b1903f03a3058c302865d03a24c14014823718ad07464788255005207440068d671b06042c90387bd1d4210ac8429095274631ba12ac1d103ff11c445741d1801a34c40068cbf02c60c7c22381d1001a07fc09c8d6719ee197400f896f0492095218fc1d103fe003465f800d1ace33dc18f4255a20a37441db41ff82c60744014800d03fe32fc223860502c619740068d6701fe32b46c184b1246e007c17e896f0f8a1ef43e182491d6a3a5c7508ebb14ba19449f392311b1a165c003870307ce136c24684dc83ff003465f800d1ace03fc00683cb1b0a360c21e81ff246e007c4b788350f86092475d93dd1b1a09549558c6e876f0bf452a41d183a241b4302842f2316111c0b1865d001a359c1ee8fd108e222f480d8ee901b614aa0e8c00d1ace074466a8cbf001a359c18fccad1a8a361400f8b5926bd07460b1906d04ce09c400683dd17fa03ac7c44163801a355c0e88163063e0edc302843328e200a402f8447084e12fc32c91d517360f748e78f111446501428143b787820c7e0e8831e82c7058c47841d182c6003421783b7212a355c1e0842f197e42540e882b2876f00346ab8605085e058c1db88f100be462c1e0c00d18de3614013c02710790ede2178163001a1814478805f1ede462c9c48d671a8a34c46c285430f95058e1e083b702c60c7c00683dd17fa2fe407543c1876e15e40b1831f00c600341ee92411ace089c11e83c08a5734c43f88e00878342c4302842f1d5e49047748d672316157c61188cd122a21f41cb891703063cc41e0852b143e0afc79243b7801a35143dc8163063e400c0068d85076e34c23dcc7b900c602142bc8163063e10bc00683dd0c0a462c10888cd047a1cac51c8aa311be1fc66c386c71b191ee6842816281d7034c094846b08e23f4424280ea8df7155437d84da82c700340b18d568933040424c435b878a26120b1d0650f820bfc0b1800d18dd07660ec83da863f421401442a1829e22aa0ecc6e722d907468448cbe805300340148d8282eb300c8af8d28818310ac7de858b0c0a111c8ea8bb30ea645b42028acc8163412c4f44029801a361c3078029001a0d6c6b380b1001a1ee463740b18fe219743078029001a0d6c6b3810b016210ac3028adf0f863aec06092ad0c5a118c37c82a0818310ac56f87c31d763df43e28eb50fd208b400f857d035e06c40e681d903a20aac0608d4500fa034c87983d100b903065fd8bf7021618e42a7884706560c7c0bc8175040603041bd87f4908f153c95d931117811ee611687b88b0710ac30290350c6218d432d891c86b702c4138842b0c1e00a4302800d0fe219746668715046e463431887270b162ff4346916d01222b341ad858318dd0d6e6c686cf0d8e0d6c0938f6886b736342a68d450ada041c4f08a6f009e0d6c05447f1816215e2283c7790a0d160e10b87b88af300346ab44a78a6e23521cec599010e49ea058c00d1b0e10ac058860f0052018c1338605001a007c11181d720ca1fc43e28c6f0fd2129c1ce42a5854a18b2253c1af0afa270a1cecd8d01b61b1c5b589ed00a22bc2150d01d0af21372058c00d1b0e196c3078029001a360c5fb8bfb1b1a007c11181d70856153436387f120ca3c641508c6f0f8a1f0440087e90f56215c42382770b9a189c1ce858307b6118c25384a1035602c4157880726792a4608394568af336142588b4a88bf13242bc845f003121de048808f09911dde030887685430e5c381854d0d8e3dec1508776908f1d848e886c7162e2a421f0d4350ca100a60068d89108e003430288f1086600a432e8637047218c42be8d8707c231ba014c8f1108e00a2531c06d145521a63738f150e6100a6219800d07ba361c6ab81d70052407c57d8c6e805300341ee8d87086621a40148c6e90d300346a28d571b0e075ca388d671b0610cc02f86050a9e2d4432d8bd514c6492c698886905fa36145cd8a5d061a3c6c4c14a639a8a360c2a78d67021210cc02f806d17b2159c531805114552f666b38bfd17f242545b38b9b1a620144186946897ab51c46b38bfd17f210cc02f8605252a18c408c8a7d1a6221a46c24b519a8a360c2a78d571ace0e546c38d8d078a15b48e88b50978336145a5d0951a612c4e03090cb084d2bee7de857d003a43e2505d2eb1aa526f65058d6691a323444de8c9e956b02448644a0b91524bf46ef49eb8a9e031450549bd91a2075c647493b88664bcc51186ad123b1b9c3984847908e00344788167212123c60068cbe908f00346c4800d197e51c442348d183aa076c714437783aa0dda45ec2c91dde24a244eccb910db083c65d48479aae083c6b348378a7e31ca0ffc7cd186604040ff4813820e3d32260c5630981) (q (ReplayFast.packedGroup 6 0x1d2428984450c0a19748ea801f0c1e06cc6cc842b212a34dc883810109620cec47b903908c61be495683c90b1629f46d280db114e183c0d981391b311d26015809501021d22289c5131f091d26289865d18691b8629c843924ca00aa2bbc5531e92457a1e0c249042e007c1e080668a27092400f82171e8e0f061e086d6805700ac6604279811215a44c4402b8586025401580830aee09e42de81db03ea263c32d8ccb08fb10ac3638327a3a22642015c5770586181404a842b064e00ac13c847d0f661ec43db82ff196e330c42d8f7d109a154c84a913b1ec632d42048ccb018a03f436d8ccd02f2136c1248cbb065e4e5a015c02b04f30d8466241398ea645b485590c9255900ae1b0842b088a181432e860f0366076c661854b0272332c06d86c700562e144a38af10a2609f4882413983b61114302865d23aa1b6c2b0813904fa09e44848a7c864f0b0c1b08577064e475c2d9c84d05fe331423ed0ed018a32da193c2c306c215dc66291d7109a0bfc42587e50f9a14e4280842b003a197430281db064e43b400380bf0b66333423e8cca8b6732ec9188215196a07de0d582ab27a104e62158605199a32ec10a8361198a111432e91d503ee092413c857d16263ae409c8cb48aef025462c45078e06227a23ec6c701b615945c242798856181466684450cba4754820862d255a09e4386916d0b5e141c2bb41f786c21114302865d23aa19443298ff10b6616bc3a481f7235a0ba48b680a9156a4ab21b6c23724190b0e01482c3197a35dc01490650f863aec302883d1af210ac7578d2f08fa35ec32c8b3b0df20db223ed0651866212c78c8f6304921b6c6c042c3805235dc04a8029197a1b8423e8d55003e181432e8d7b1a5e2cec08084b10df20b0a370c47d0dc200a46aa85bd0052183c0d980c18cba03046bc46e1805235dc014801f23ae212c6198c031a5d11f6a01802908fa007c2158217212a019c7cb91b28a5b3ec483243c18f8a102c47f42a59a221b1c68a4291826a257204ac6e1012907a68d181e882730bf460b4095854a0254a24887c812b231c148809517f2270a04ac2a507fe24048d180950a5a04e41e08915010a249248ac65d14c90f061488d67054a11141ff83f300623d9421592d50b164a8c04a902d271602141e08283051a098c5448a350dd6224a463c605054a11140308031085636ec463906a85230a94148860f036621f602f887d088a0ffc1f98b6690fb1814219805f1f8e18dc8d1803125460ffc22c887d1ec923b60288a8e918f4b541ff83f321950a4614886e1a1820a92148c60f03660a9404a8291118e270c37048c7854a0a4430781b3088a02543028be3196e351c32183ff1386258c09c88eb16cd0a4630781b3054a02544e182908dc3183c0d98559088a00c4302842b25464b541ff92c30b163d941f9852d0272224c5b388c711da02142b686e10e1a09ec54442918c1e06cc48a8cd105211ca639485e10f3d270e15291a3088a00c404a842b25464b541ff858b1eca24041f988930e2a021481689259d463f8248ed0c30eed245e11686d6922b1114018860508564a8c96a83ff20d63d941f98459219622cc0f584870272243615f90748523468c222803108564a8c1ff8f1f1eca240486183f11de2115c9c5890d205a0a44437490d87fe183c0d984450c0a4754321813911d5190e2158b1325a90a9684282a488fb01843218e50854b00a46ba809502da11f415280291aaa35ec2ac81d7041a11544258851186620048329315197a479c6c048f1842e0834674447d805235d404a816d054a00a423e48db842a08346a9447d9aaa35946bd81d708f90a9604a80290c6e236c4788809046e0a9467f8dc91be6391400f81010a9e12c481c86f908562a22152ccbd042e007c03387c318663aec4258d2f1aee476408084b11ec635e41528d8091e300a46ba80290c6e236c04a816d117a32f400f80670f8a3ad46b28d2f05fa15649f386d691b718dc04a802911b6202411b811b011e46a44788cff1be6391410b854f020e28f42b3842b212923c60b68237101219740148605085640d47578ccd0daa159c88688f1042e4fdc68248f1a21a2c8a46dc637005222f46ba809502da00a4302842b20063abc8868f9711ab145465e48bd842e4f8204ac367012922be22f84c908b625aa455c565164920f621c8fe2886b0f246654307847a18ba04ac42b210a025421a83ff006211149518f1f084a3d9448083f317ae11a4794904f10de4904858823d060e096c73582b9006e2f940f9890c860f1c4c302823d231a192437b83071dd2249492c4435812a00a46ba8bf50c1e06cc0754253a3b2396a0e7c37d0cb6094c2b1871f0b26073c5664095a10a025421a83ff120220f406982b903e64e2a43ec90110df3bc4423d38b03e60afc243483d88564b5495183ff00623d942c5844507e6224c22b8901210a034c7ab938b03e60afc174848716ce43ac3a9926d15e910d601484351ae90a96223842b0c0a196c3a68bb3054a4ab221ac0291aee00a404a8cbd0ebe355214bd1b320c9095e0148cbc83d30ffc8168fe112023a8a04ac029012a413c6ba40958052413c6bb807d210a098c32e86050052095c827842b012a425406981e9046e0ec49ef904115124f647468bb283d332f41b8840b222234bc10b8adf05fa4ba204ac2630cba) (ReplayFast.packedGroup 6 0x475411c930d0dce18c435587310a56132422d896b08b212a4825920908be0fbc326873918e231946398c670406050418f42038aa64d4207ac02b137603dc1b0802b00be10cc843860f03661114302865d23aa08e498686e70c621aac398852b0df2080c264845b12d611642be84a92412117c01083ef0ca2092412b80f51a6635a43f18215272d095e2a584db10ba3aec17f884f1d6e475c16142038c0a475430781b3162503d66c8826f1ad100ae015802901ea35d20e7c0291ae906ee3b0856481eb0d840dd80f5005602540e7880911a207d40418809088a181460e8bf9119650520e7c02b012a073c6c381db18dd073e01580f517ae34c46b3822d003e03fc94d806a81eb00ac65f809501ea07d401588d10406095c6378d830106361c6ab82231e8e25fc3e287e91a6204044af835d039e196c21587f1064d073e2158605039d076621581d90c59080e04a802b18de025407a81f50056234412b8d87042e00ac6c18095010625fc2159095003e00ac03387c50fd209e432d86291aae29641c98083132606ac6c28d8d0556080c3b2811510ea265213cc09504b3020c4c7425781ea02540fa80830056234410b823d12fd080e13c853d0a7637f20e7c56f0c5906ee0158cbe81eb00ac07a8cbe81d310ac07440f58056025463782170056361c0ed801f01ea41740a1c03f018a351207ac42b003e019c3e082ff0f7a3a5c3e287e903b63adc01f8d83000e02fc74981ab0afa0aac82082371ace48c49e88d3081d32c4c16d905e81831c0c6188399027603d419e407f83aa263a015c09500fe00a4636807f012a31641b0807f012a00ac0fa80830dc231d2015c01f005601fc30781b3012a197440480c1042e3b0463940c1888a18148ea8923096e144c2f6801524c6164c2c5850f0e264d1a03fc0c100fe095a060c07f0056183c0d980950c0a11140608f850cb216a45638929078203a4302808307c206ec46581d5197103a62d484450c1e06cc56386590c0a24a41e0800f07f611dc00b873917ae09646618439196a12d429f918e818300ac03f842f012a03040fa808306ee232c84384bb09722f1430781b3051d0306060802b00fe025422286050cba4754404826717ae007430781b30c7233140ed81cf19962aac425884d0f9a1f943f782ff1d6e2f0c5df8cbb196a001c0118025096a0bf40748143042a06ac10182ad0fe9073e2808bd706fa164c2c58dc51e52073c04081551e0e23240a08f16818301fc01580950182007430781b30cba202422981db17ae330c65d8cb50a2617b410a82fd0afa092460b81ae88a7202432e8bd70c1e06cc68f8cd919f2248c2f6821505fa498c93a40c183ea020c1bb88cb1246330a03fc02b20da0db403f802b012a00a406081f5010635ec0ed88cb124635e2060c07f0c1e06cc04a8029018101fe1b6836100fd0f06302865923aa10bc21392231c2e0df203fc02b0782025404181f500fe076c4658923042e076c7a38e93186615f4425837d1ea2367a03fc45311960754759807f042e379446692410479114e222842f0c0a109c49184bb0972314c22946cb842e510a229c60f036638d483290c918660df44258f511cf50f061e0836d887200741b643c18c1e06cc32e83c10a2615f430781b30782248c007801704b2202400e912b08a517b62898923002a111430291d5220a19443a985af0b26143a289c923002e0054222860523aa10bc31687250e2650ec287c4b70d1a1204234846084b31114302865d23aa3e142d48259158e310c1fd875303ca0b542408f110bda41cc365445397ae085c7a387c518663ad44258d371ada25bc17e824927ce1b6c2298da4878320246b58adf0f8a1fa4116801d0586076c94c42c386c2366209cc54b0eb100ae04a813918e200aca0182c286db14fc8a8431f8872143c22642c3805604e41618095063e0db42de81db03ea356404192c7131e196c2ab8d9686db0b0c09c836c863f007c302836d0782363c2158eaf0ab234cc2ab8d471b2e0c7c36d881d1ad10f060ed85bd088a181432e91d50c1e06cc6c7842b0782365c06d86c7128e2bc44f68a7d050641021e0c3c10db50db61b08d9082eb0bdc1b641398056025409c81750b7a144c04181f50dc331a483281d71866263c425865b1ea231ea289c13900560b0c04a86e118e610e429c801f088a10ac302865d23aa183c0d985130dae31941058b130c611b86215801f212a31942a585138962040460190390f8a30cc37c8eb510962a24226820b046e32a4635447da29a31920bac095058604e41b08c74827300ac04a813902ea020c00f919f012a16f40fa85130a96076c2de92c71312356c2b0847d1ac5144e0ed8513258e263c2a985510cb63542289c1db003e1b8469f41758056007c8cf813900560b0c2a58175088a181432e91d5003e183c0d9842b0a262b7c60180670f3a082c38a90412192162c5898d3522da42aa289c42b0c0a19748ea81db0c1e06cc3e18c331d76212c7b1844d0812144c105822d1512410437c8b13262234d469e831f1a59144e32e801f0c0a3a4c2be90410c5a08dc37c93112072042c3ce41758a96076c00f87491a9210ac84a81751a520cec08084b111ee40e423186f907b6144c544474983b6007c370d24522bd144e10590bc82731b842a5813900560b0c28992c71ab904e62a582c30056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73e3629306834328145948497163d055e1cb8b4e8287250c4ef40f5936a271418c832b136502566b980f5012a347207ac10b01fe375a074c74d0ac21e9205dcb89170a1da45a740958206337201ac03510560c8c59f831b168d00d61c98315105500ae05d80331ec900a67398df4802700a400981ce805300a43028445005600d460e807fa3ca2e5a01ac26704e2096a014c36100260254637802b28e200d40098095005223440fa80e9005610cc02f9087012a221c0098d6717f2055c07a807e81d300d404a8029002623440fa802b00be10cc84393c7110e11140098d6701d203d60928d8328d634c2074c0130056025414f8bf90c0a3074105801d00be01fc0a1865b0f6607643f2900e80ff021c4de835a806b00a40098bf901d200aa014c02b28e200ac133827100be10cc222823915121b9c32e90870026181407a81a10992116c22c892f2096482419383ef0ace1944326827d0ef247ac6c34013806a41b4009802b006a183c0d98095005201fc5d78b9680ff0254014802b006a004c40c81f51af6076c87e835f010e04b479640138056017c01a89230c1e06cc2198605088a421c25c80130cb201fc8ea858706f901068fa87cf26bd004e015947104f200ac01a80950c1e06cc12d804103ea31d40eb801284f300ac01a80950082183c0d9829c808300aca3880950056183c0d9803504b607d413c81db002700ac02f8433210e181401a920b012a183c0d9825b110e111460e84b90976248c86491f306fa11bc02084e109ca37141478a230b5e3cac0098b5d03d6148c243864703320afc9b7865684f300ac02f8433210e181401a920b012a183c0d9825b110e111460e81f5097212ec49182791ada43248f9837d09c207546cc8d371b4a151417e8ab284f3183c0d98d5d04b7017c2199087088a248c302865d04722a248ea8c2320b616bca0f4035805651c401a407f888a181432c85a9283d00d601a8095005201fc63641c788c6095a03fc035005235dc015860f036601fc07a84330c0a017c2238427097e2e6c01a8029038e19648ea88db1e22288c28187191aca35546c081d51dfd071e0158029012a00d4219807f00be2e6c30781b30c0a111c21384bf17ea2f8207ac4330c0a017c22384271736197411c91d5038d01fe01a802b012a00a46b280f500fe35dc32c802b005218142c78b3b25e61be42318d7904af1ee48eb407f9aee0a7c0fa84331f7a35e429c862704ae01fc6aa42578c56189c1058d5503aa3d147ba85c881eb00a401a8d77005610cc11c8a890df200a401a8d6501ea3b540b640f59f2e04242a980f51af10686015823904dd03d637492ba806b00ac12b803501ea025421990950342017c5cd9087088a183c0d98605183a221c53e8c7100be160c1058605183a07d430781b318d6096c63a81d7038a3bfc32d8c7a82af196c0ab425ba5e6118c6488c7f0206152c17e8f2711ee1fcc75d840b237d095e04a80f50056095c0d081f5006a017c2199087088a221c6358c69044231d40eb81c50cb6328c434856515662a2c5738989064a298a0e2c98f151e2adc0368a2f063a0c5c1928aa915862bcc17386068343017c2199087088a18147c28659038903a615680e881c3021c2b3894313ad00d6015805f0866421c07a8257006a12fc5cd84450c1e06cc04a8605053e082c60e888721920d8431e940503ea16bc13c8f2b0cb618a400981a123a22d7429085110cae092412d82bb07063bd41ae828f01c204946b98d63145209cc52b9472853f10cc94a8c0f00e50a3e04383c51306264c4c289890ee20c646b941c78a560b6a0abc4450c0a475402f8433210e12fc5cd86db0e9a19340e385af04b61a341c187190f3e1a945114035806a196c015843306c2474447a856500be1114843825710d2025407a81f50c1e06cc3028c1d051e0044010829f110e055c8fe8eb682af07d4175815719490a7e9e3843300be1bbc3ad84c922da18f415d867b0c4e3bd449785310152061c043428f888a21a431c83270db21bbc37a8455109a0bfc14781db1d6e43b45598ae915ce2b9457b8023004a0b9414f83790ec61d0a147c28f05d72acc5748ae715ca1d8c6ee4035888a18148ea809501ea00ac1b081f500be10cc8438257278e183c0d981d90b2611148ea93c700be0bac01a83e107de48248b686ef0dce194c12d82bb07061b543cf856511ea0cf2175c445064e1bbc373864d038e194c861825b07e20aec1c18f650daa0f443cf856516aa358c0ea8ad082af055c5058103063d07162d482eb038a0f821aec1d503b6357219ecb551ac607545714327888a22ba18fc1d5194a3acc50585071ac50bae22285a9158e0fec377891085b718c4781930c84af03d412b802b0c1e06cc15642c3925e14c40898086855b017c2199087088a181408c900d04de11d460e862720be0ab42d780131e550ab626284c7098618f443b8b5d03d624345dc426f82324a52074c4450c0a475402f8433210e2c4c49d827901d1095e222860523aa00ac02f8433210e131407a860f036609bc15685af04ad0ab622283e1059e2ee44b5428f83aa3572137c02b088a18148ea805f0866421c07a860f0366288c13c826f20bd09e622285af0af606841f0426f8d5a0baa12bd05f0d661ac445f40f58056025407a89bb0232017c21990870c1e06cc22286050cba) (ReplayFast.packedGroup 6 0xbcc59d842308560c9472a86a7281d05ae0068b2119d1058e83083d114d503d62a28761002603d42b580130a8a03d43b0816303762a8c08b86c100fd058e0098545017603d43b081bb04fe045c1c382c8822f2d540ca831681eb1d845c3818d01ea1d8c4a78b8481b700341b08e22817715143b0801302ea02ec06d858f0a5615ac5c4873d022e058c3174117a0da163c30781b308561d84499816b0a261384146828722922ec483b81170d5a4bca0b5c76112661be42c790850b7a151430781b308561afc35192870bca41dc105823904ca156c67e8d1b18c60e644f540db817615143b0801301b61cf42b5818c81b702ec0ba87610026036c785856b0a8a277c0b582eb0e4a1d84367416b8a8a277c30781b30ec205ac175c513050e0a345918ae3251614820b5c26b12661be435f88910d463c343c6868d16820be45a786eb142e2d241898df102d6390206dc013017615143b0856b0ec2063407a8739055a0bcc1758582817715143b0801301761cf406d852b17120a7683681ba81b702ec39e854501b509fe3b08aa2831b1d845c483871e16063206dc761002609fc06d8f0b13e2064450e81bb05031c9427586cf16ea12745ca40db802609fc2158761065a036c14083870eae0a74377818b08e213f206dc4e51f3a036c4f8818b11350cb600981bb04fd0a064f8819516a909fe3b0838f0a120baa07ac761050102ee0ba8013017616f413f80f5041641b428340f5817616f413f80130ec214ac00681750a8a183c0d9816301ea06ea0b1c9df050e0c5205dc54508561d840098163065a277c17582871e16188c06d80ba865b058c105800d209605d421c8545002606ec1d785151a123d44827884b18c61f9494b8eb885d71d844ef828705030c540c6c4e5154d058e82581750a8a10ac3b080130bce09fc0c6842f0e4a0a0427886cf1f8606143b085e7032a0bac0b18d710a220cb4199834716790a068258280885f004c2a2817520961d842b28281822e2c8a0c6c117164626940ca93aa822f085410b8cfc81eb163c2158b3b084603d45aa8281085e063207ac609084610ac35f926b228e503c08b818d09fa38fc18680f48a571bb47858b3a8a0f1be4006904b0a8a181c132d0850a0e326465384ab02160992283c4390dc509fe0ba84390a8a09fc28381ba84ff10ac3b080130bce05d421c854504fe141e83683ae885f45248a343af802600348258e431a463974827852b196109fe006904b0ec209fc817858f0c1218bc8198731281e1a8c45e8bb084ff003482585451c86348c72e8e750e06413c255810b2072006c65841758a8a1d84009823702ea09fc39e856b071d09fe0ba842b0ec2004c11b85e70a8a09fc2b5842e84ff00340ba842b0ec2004c11b85e70a8a15a449e827f205e17d48da8e5507fa2d7a13fc54513be08dc59187610a460ebc13f8b310b060ab41a185068b071a2478685930c5d148e2a28761062a02ec77c889115c614860d28b4082d705ac44f42eb8ec214842c141758a8a0bac009852308561d8411b85e70aca08dc2c781750c5d0bae009852308561d8411b85e70a8a0bac2b2817587621d840ba80ba8c0f0d84684455b82da0d847094265803e40e20bac8e704ca05d2072c21b01c910be11b872b261a10bc3b084f5055a2bb418a438f8ec2156c5c483931e160e3c5538af90529016602c85c88c0b1bb43ab86ef084d17b60098d4e82af055c6f8409d8e7a027202cc42f00b117261e288a9169d161e08092048b07179c596457b8216227a2b7c68f1ad1156e5c48387169d152655d84508a77004c6c5452b803a245a291c7610e564c14097823707624c3c376906716a914267858b88864307d4468898e859310ac009829d16aa205c041875d0dda1d5c16482bb0c5a1a0c377904503e641ac22483ff271607ac9db42eb885608dc1d8862f0bce18cc2c98b550c121b4444882bb05d50c765c48a810a122dda18dc31b147e2c0418e8b0686370c6c1998321166d0c6e52a831b14a114865948769161d138e289892b09c5144e05d85130ee61dac5ca451381762d5c3b38b528a230cb41908b44881340e42048fa28a1f2d345b5876916dd141e0fe8b4882c729d40b18a5e831b13d40c684fc8a073b2400c8f010ded13963ae8757057619dc36844e193be27b43b389f084f31bcc13c44af895e1bea264c1d51d890b863b782e086471d8419144c78806268a25fc6c51125125e10c8ece822f12f408b4347868e1aba246c4431885117e21b8f9688b7183c50344598bfa39b2229c21917190f4e1fe83d2883f00bc31d43ef87a21a421f0c2190fa10f1e1ff841e8783448c0b643839ad64a9c6b3426b8cf21a04398426984d609a455f437d89e215a21bcc08513bd0dde0b68df281eb062c07a435d99d21d5470d420f841e354c1088cf4841f083c10d8ce886b7020c4ec43258312065427d402980520c8c1928e611bf50cf69ed8d44864f111401881cf12023a6402d42ad970a0ab45c34029805239946fe43258a9214ec6fc43238ab6383c2a28dfe863f0bb43cf4319878e151c717431793da27c43b189ee862b2e245c38765169d0bae1d8848c85b71e9c708879e855b1d8c5c4429d93de27b43b789ce80572404015428f8a6a066213eca5f145e09b45254279929a49dc774425b93aa27cc4e989d083b327d44be850913b9)) (q (ReplayFast.packedGroup 6 0x29418ec1270696359c123817382e600d218bd3ed0153431472440a78152029c6c6880f0316049c0c48eed0f4d0c5606d80d3004e3b841838687090a0894164428f851e4a946c14313a18a3722183c02701b6165433d86a5090a089406982c884d7090448c40db81aa009c06d826b06263dfc2b38df90a6e0c1a189c0db06263ea4135808686270354013826b0ace150c183c1f511a22b8a135c0db004e26b413542e5885a4a8c96a81e907dd0ab61728b5a84d7036c01380d51a8a09ac94f847105590b9e2c091de855b159c2a182e516ed09ae1568fa90ace09ac4ef42ada41201446c382ad062a3514904804f00a24bcc0eb8a8f00da1a140568ac3069a0b9c88142ad9b0e159c6c1853703ae2b8a06dc02701b6022419040db81b6430406d83ff01aa159c5af826b8a8614dc6fc40db804e150406d847104d50a3633d943884d7036c013826b0426344421483d503ae090447689a484d7036c18b91f281b7035406d8567253e0c4c29b826b27ea33fa135d29f062614dc231856704562ddc192847906ed036e06a822501b614dc14640db8ace34346fc82ad0456150c59193f311662a0c123402781aa09ac18e842d004e0ff47439209060e078c06d812d08d22ff46c68bf90ac60f4c4748fbe81b70ff4743857d01b6360c19984ab0a62082c19640db9942089406d432d865a362a199c4ab01ee04ac6b382290e0e2da2183c3fd060e021c86c8155067a25e2183c5671b0614dc04393ff060d009e13580d518de009c6ba432d8882075400e8f3920150c962558a90863b09ac112808302ad0c5e83287c50afa4c9a183c155067a25ea14cc02913bd09ae06a826b060e00c48d184031b16110418b8299276d0c5e9048e8700be22cc7788019083e15d2183c26b14a6100c135920901aa4a7c726830706250c5610582291612359a189c56705590c1e2558e870afa35d41e5843d21d109ae1358cbe85f3100c15b938b05d63bc45ed93b7082a17448bc42eba5460f6420a8fe91e3d0ade01884030bc2176c2e29178852f1754069938a84d70adc8d18297080603546c68937053a10a4212826a853b360c2558d8b053a419215bc0d5052e089415f82b705cb11e46ba42d999fe11e415f8b5a859309040d042bf89160afc51b42bd88f20ade1208b1e855b37e4722854327e90a5e7268225052e37e406a85670a861cba14ec441277d0a5e06a8537044a0a362b3872e81ab03546ad41a580361efc9a940d59b36069406a8d99255e31ca0d2c1a514a6361406a8d9b1b320a0401883ff126a4b3420a8f1f07ea430c1f84281801a2eb468141a59b36361414b81a505024abc6464281850206966a481a50ab20ffc146429781aa3662146cb5f2182159a140c58d18e509fe6f58e5884db3bc41ec40d59ab6361400680d51f2635e2135c67f048e089458a40d59b3603546c281a507fa363c743857d265e4d4a0f1c3fd0b5211148218b1c81ab366c06a81e304cb0ff41ad40d59b0a078c0068d031ca23274a2880d483c736140f191a31b1e330c6ce825d88760a5a0f1c1a51b09071e04381438ace050a0ddc57d044a2ce20dbcfb702d906d68bc91a307de4a8a0d2c00d1af1063e2b3894306f1060e04392ce82eb041c82841578482269207acee507e1037e0578e6681b7425c43d8ebf1d5102ee3e288b51f2102be2c081d7003e1faa02cc059053a02ba02cc0130ec203d4785854517121cf4057858f210a1be405d800d13be036c044836125e605b4231805904ae395206dc0130ec203d478580af017641b4006854517121cf42c786f90026036c1b092f3038e395206dc0130a8a2e2439e80db13be003439d86f901be0d846848e3f0af6395206fc76101be4a1c4738b4f057a0aec17b8ae304da097459841179a12494c71140cb88564b541f78f04815f03d43b080af0196045c315892f0a62062c1be4117a55a13ac2b240cb815e1d842b580af00261d8407a8f0b01961cf44f88191143a0a042b240cb815e0034009876101ea032c08b81bb0e4a13ac3678f051f86397208bc0cb015e004c3b080f5017606ec39286cf1f8607d471c84c9131d032e06580af001a004c3b080f51e1602ec0ca811702ae1c9427586cf23e63c1430f8e231c7e11241cb84e282af1d842b280ae822f02ec04140cb815e1d8407a872b0ac902be009876101ea3c2c05d8545031a277c39e80af0196045c2a2823b28662c8c1aa85228197004c03b81f515c6132471c81db192902be0098545031a1cf44ef876101ea3c2c05d80af0112032c08bc5c9078a055c6f440cb8ec21c9c3678513069e0d4c5a08b23034a2b8c17781e303e502be009854513be1d8407a8f0b015e1c94367851303064a2c18e88b323d102be0098545017603d43b08f0b001a277c0c6873b0e7a045c0ae873f0d7209ac0ba8039182a4a045c285130306063c61092e31502285c2db8b31015e0b945c081b70f92032a0bac76125022e142898183031e30847688a81142e16dc57180af05ca2e042e181b50b46315415b41178ec21c9c36780df86222e142898355069e0d0c0c1818f14da2d045a48a81142e0b6434a80de81eb03d459d80130ec214ac2c780bb0c1e06cc0ba856b022e159435f914725e6226c097830682eb003459d85f50b1e18bc84285450ec2004c49e89df062a0ab45c491b50e7a05d41e183c482eb) (ReplayFast.packedGroup 6 0x71c1ff828e85b300248724257867a009c6b180d51aae095c6ac8563025a10e429f844d109602cc298820b08e20b6212bc0d5004e0cf46ab833f068614e41a383fd1d0e48242be846303c6095c3838d53025614c41058b391ac10d1e9578d5c868705cc634433f865a355a19ec0271972035418a853f0872519a199d41b244909b649e8edb19e506d6816803107fe468c0da841504da0fd20eec0d3024e0ed40ee818500621ddc7eb90c3083a3c7a196c00d1aa90c76a0d91d6806700cc2d683f681b7036c20d831c86431b0c1fc431da5aa0ffc06d8165062f10842b88f1e862b009c6ab42e5801a354c70d835d05c31c1c44f42df933a28944bf42c78b024842132c49514d1072621e8412831f0b1c16291cc81c32ae4753936c81133f8c683402781c20224013815f801a35f2087c00d1ca5038604480d5004e063c07082e500ee43041ff8265265103860c78089004e0354070810f07fa482416f83fd0a7e2d7c2b18da8821f063c0708089004e03547bf853f021e32cc2b181c8821f115442682ff10a21eac23881f5021e072401f8563057a39fa070c18f0112009c06a815f07fa03841fe92091b2614fc23192a723ae03dc425884d2002216c42b8463067e0ff42de8da9126e2d7c8da8185032a1b7453f8b4d094e0b845b584a10f064dc20afc08901aa009c0af85670a7e07260fa810f15c5057e013808901aa063c29f81c903ea043c0af8ae3032206140ca89ff14f62b0c6d0890f0a7e115442887ab057a118c1e88aeb0a7e1154425885b1b2646d412b84a70dba1a5c4178870857b4bcc56a857d093a17320e4c10f1205063e0e490c1031d05460a88d2484cb14e42a38e0283d7175478f41c9831e07248d180270112035441e8d191a4a14e40a841dd8f4a1bc41c881988393063c06d8c4f04d5063e13280890106057e0fa898f021f07540eb8cae8113043c0c78e4d004e03540af810f0112063c9ae8f6f02da47d4428880110961f94059800d09960c44584820b1af60774747858103ae17ec30d81c90359063e044815f01aa009c0878a530ace250c49e800d0bfa46d46bb415f821e43040878089004e0b940af83ff00ee4ca20afc2e500ee250a087c02701aa063c0878089004e03540af816d001a07ac7db8c9a83d705b42a3843925724bcc23185670629057e06a80270112043c006853f1aee10e4228884b0166216c0f5800d02be359421c812b0a62082c95c84ab0872114442587ef01664bcc23184f7062a06440c281950bfa167c15e4315927a2dfc12b861123690c4e00291b485bf021c80084ed26e50b669798f5f09f1043e04482d90a360b647c9808905b2009c06a81f5025a14c41058ecd0996018c21c823f062214fc22888511002043c15d921a821f05740ea8ae3145e09dc0c8818513fe29ec16f8693104e1f5408742d9804e0b640e343078b02364216cc089004e035421c82d907fa3a1c2be853f24350b6601380d503ea14fc2fe843908a2486c4258849057607544878ae3131e4bfc8da90e5030a338469942bb8b0231d20f5d36d099e2e7a0c7c4390a7e0b62044c02701aa07ac15d808902da151c21c82d902da47d4425800d0a8e10e468084ab21ca159c49e408983d60224013808511ba063c21481b501b50aee06a883d004d07ae044802701aa0aec0f582f3801a32f2177c1d70b0250da0f5c22503d509b68ed826c83d70ffc5d140db87fe00c406d4089804e03540f5853f0112050c21c82d9a5723f42157d08d1eb509666d98c4883d7009c06a883d18b200340f58bcd179614fc8ec8225003a07544258851109a3d1442d87e510020bfc1399215007e0dbc0118025017e03240d781ab101615f42c282ab100a3f449e882af1a02080466941eb84ca07d40f58258859314fc92942bd9f223a7c5ef8a870d2e1bf41e783cd125a239447c87ad10e10aee21c844f10960574115877f0f6a00143ba428f8a7e2d7a0f5c1d50af1070e08c905f1815009e0138d88837f4aa47a340f383ea25fa017c4152545009e01780271b0e2344637801d0089029e08580a6805f009c079802e82e701dc17240f387fe00c44d6822504d6036e966841507ea3c7c45981c301b6115c14683d881b707ac423402f81b6294c01740a98d861afc0b98c44814f48ac744402f805e036c01380d5044a029c15f80f304822c7c05484791c9106862b187231d4903ce029805101e617ac42a8e490b0228620b9cb7d0b7e2dea079c22504822c6c5028491163d029e01780db004e0f44069828d090a089406a80a701e605cc7378e4923c611e41238b1e82e702a412391e31c9e11e40eb8adc81e70a3424280a71dd603cc17686a50daa0bcc15d92dd015a049c6b382471dda05ca079c28d090a089406a805d048202a60eb8a8e814f08942f082c880bb392423c8a1516fa12745b8402f81b6009c112805d07b203cc069929f01aa016c884802f014e16e433c868101520bb436a82f327a2029415d831c8153472405440a781aa141405340f381b6034c0138ee101aa01741ec929f01b6118c325822505b2360c25580a901e606fc0f982e905de06849e8824706262054093828e80bb089401380d5060e1a1c33c8571090a0c5402e8ad727da029e15e8e4880bb009c18a83070d0e12142b8867901b6035402e9109062e0bb436a82f30576238477580a727a2))) (q (q (ReplayFast.packedGroup 6 0x1460288d5f012a06440c9817300a2155c05d91a304d6054205dc3ff017634840eb93cf056e2b3a135d2530876369a0c9c19100a2057a0c8cd8900a3143402840eb9e6a12242088fb30895014602890c1032101460288cb901d6014404a87611ba6356437f801f0462462479b86d2832303ac028832c81d7355c028c09500a203ac0c88193044a10a496a857d04d64b348d184930aae486a132c45f243506460758051012a064c1128cc107fe06447aa419381d60bcc02841918166099458640eb80a2025405dc7c720c9017621c8cc280a3034c0758403012a1d8405d83ff00a22a8c0c8812f08e21d84551842923e60a3496c848500ba1b1c50d8b7309222df202ec05d1ccd06461128d67048e1c045028b291656127c24e8b2309d62c6a028c7611cc61b1c15a84d300a103ae1128ba2805b04bc21483d508d2192c2c48a9f1f7e1c5c0c88193060600b205dc0d3012a089426580eb0dfe132c1128761024e02ec1368403054a089413c42a5844a1d8468882a503ae16042e687f720450ad60eb82e71d8e2bc213cc54d0dfe41943e287c3116a3aec81193110b023732136c761162a2db49138359014a02b488484750e5a1b94613850e84cb4ce481140eb8ec2359c380824701d5014602889ec81d71ccc59540bb824e4534047830511ea159435a872d170d02565298094815300346bb4095817602a404a801301d60cb4054809500260994075c42b01d5099605d800d197a02ec04a81ef802600340a6cdeb1afd04562d681ef1d324e2a04ac0bb0152034c04a8d6317ca3e1c08a8ced1c6630ac0068e1b0062110c1ff8f1f271609941fa85d509064b5420b925b11c62eb47184115817602a404a8d63022a034c2b083b5024e06640a7814d27422f9413c832c822b02545f28d630152453406980bb12ea04546788c2f1b8200342588e2108860ffc78f938b04ca17542a583d908c6284c87a4115812a02a405d8d63229a25d42b08be501a6003408a8bc7199e33a413284b10a9609b208ac00d1aa61c1c5f2821f00d21f143e188b51d764d2c08a80310886073c1328d171b85045668b8db6812b02ec05480951f0e04546cb82b507fe332c093914d11f634f215ac00d1b01045608a800d01a6158409383b50332053c0a693a11f0e0ad413c8d76822b034c2b08127076a06640a7814d27420ad48a6811504f300c422183ff2716238c1fa8527233904560068cbd001a34bc080854b14d90256054914d01a602ec08a8d73001a3e1c39980951b2e09e48168d0b067a397a13ccda90e0e29dc0c5854b170d04560548f87022a364c08a80a91f0e330408a80a91f0e4534069822b067e00c422183ff1e3e4e2c1fa81cf09062ffc69982790baa365496a841724b607bc6b480ff060e51d219fc0a90176003408a8f871aed0cf6114831582163bdc205877e822b02ec054856102290a5e2a58a3c822b091c14b8dad02290a5e11281158a962c8a05dc0bb06ce36340548561017601dc08a80bb00ee3ffa05dcd57017632fa075c4431e3e0a5c96a40bb817602a40758d8d096e14a2075cd8d015203ac05d87210ac20ed43d187510e961e9c8a68127210a0bb44e040eb815202ec00980d3229a10ac07584431e3e4e2c2ea92d481d7359c698853b1b0609fc11380ea84ff10fc6ba40bb8176355a0a5c5610296034c9c8427981a6099205dc0bb197d09968d1874d006215841ff938b1eca24048ce8483075904561da82ce817736346c480bb0152045413290c11b0509966c5827f04f2359c1da822b0ac201a43e288b5237a1be43d180d3024e06644fe8a6d0a4e099215bc2b71dc109fe221822b02161c1c03487c50f8622d475d934d229a373c25884dd08c6034c1ff8f1f07b217549c54115822a360c2b084b71db104560d0811504f304042334115822a08ac034827f1b15045608a825f1b16339c52541a19ace042c11581a100d102ee05480bb04f2468c2238d8307fe3c7c21485af02c909e635e8d82817702a46c48279076a3f9c37c822b1fd634c408080bb00d10b3e0698f0884f3359c3838feb0456111c698824304f217f417e87f310c6034c24c8a00834306846c5427f8f7a35d460f8d3083431f1445a934d1b1102a606a8367015103ae301824f1ea502a606a8013022e02a417980a901aa004c075811781a60b3a075cd0f0026344c2208ceb210a344467f90830b5620ea054c0d50026034c1678897015203ac08b816b91e205aa08bc00d015103ae075800d0026034c167827e81d710e400980d3059e14fc228884b111a003408b40a981aa02a47e880d308e2430498c81290b2603ac05682c10d7e31340d08ef4815302a46c241dd803e1952054c0d51b1a360c00980d3059e02a40ee42cf885642141ff92a325aa4e2c018846d0b163a0c1fc8b05055b0b3c43741dd857e35d429b847916ee34c40808a690316276a054c0d30856421400993d105da02a481692d52716077434d40a9857e421496e846d08ea2b040888537095610ac15683d1015211e461d92bf062902a65348b79021602a46b3907914b50c5621592dd08c611d423690f520f2042c6b38721060a2a52147cabb08a9095e6ba89f91b0d035606a80271abd071e715800d1c41035619e8257004e03540e38d571efe4304006828f1c9a387a147c53f087248620e3c31504ae0354013832d0ace) (ReplayFast.packedGroup 6 0x13e027802b002a01dc057802f05e5013e015802f009e225c057832d04aa494a057c01500ee32fc0159085009e00bc0578e191c5638947168e270bee007c11892b1238d02be015802f1aea00ac842804f0796361414e8d88809f0144015865f0aca00bc201801501a6049c15f8a0d127e419c88480a48057005409380d300a202541da804f0ac20664057803107fe110c9c583f5056e149c3d08721005619b2027c0af01b6004c02740af815e005403b82f3002a014404a80df0cda1c84152811500a2037c33680af012a005402781170296064c0068e1b1b6e007c2a58586822f014406f866d009e04540578897001a0dc470d411580a2037c336804f015e014406f81ef0cd9037e00a8051012a004c597802b01be02bc0068e1f175a3882015c031088a073c01540df815e0034009801500a2025403b80df0ac23fac6bb800d0446049c1208d2f02020a5a06fc00d00ee117c04482c9001a0a0472b40af80a2005403b8117015e33fc08a80af002a01dc08b8cff00a202545e980130057111478f85af0c920ffc0188f65076a00dc06d91150ac2120420b852f1e460a840158aa505ee0c9a057cd5700a202bc3368117009e35d2057c1730026045c00a8051012a0ed401b80df0ac21d34223817b015e00c41ff8f6503d23c7c0e785af0902430c88a8f23083614bc3d0801902fe0adc88440af815e392a0bdc4470026045c724817b07fe3c7c2d7841b02c905ee2238051012a1d342b08013022e00541da80371c92311401883ff1eca4b3478f8481082e16bc1508f2306060c9a0b9c013022e140406d8d7482b310fc4fc411784ae355c08b8d8b07ba09fc6c389f91b1501de03b8c1a81bf004c06f8e68822f004c6c380af1b1100e60068d00802b00e400a802fa10a468c01740158072014400a81158cda013e21592d50b16034c9c581a1022d005600a8d530072004c02884451e3e19240f980948073013c726804f0072014404a82b50cd9013e52980151aae064c0068ce906ba083c3bf40398072393401c8051009e025201cc013002a014401c865f1ac604546e98a53002a071c0068e1b1aa6003405d8ce8822b354c2018e251c56153408a891f1d0e36e42be8158822b15347158d53017633aa01cca53002a014404a80131aa6071c01c8feb022a064c0b98ced199e46c438389750a9612c47d94173843e00346a98e1b06ba09e208ac0151aad00e600a81c7022a00540068038822b354c7128e2b1c4e33ac068c5370177087c05d403985ca387200ac03900620ffc0688039002a07ac02880132346111404a8f1f0c92111478f85af23460ffc0b980311eae04542808561141e091c88a81f30a5e32ec366817b1475045601883ff1202468c96f8173141e061c6b78cbb1a5a04546b54187830e01746608cc727f632d20c3c19b1b2634cc6c7811588723e8200ac3ff0062014421484250c96005413692a3005e025423483ef20fa162c0c3805b1d063c7c9db85e908860ab2068c26b005f0ffc02880370cda19bc01e938b01a200bc36185cf022a4b541ec8415082e2f6c92d8ef0805f0ffc0188f1f276e17a401741f387fe00c4069805b056e24048d192df1eae111478f85af02e6036c1239115210207cc2b0852f154a0ba40bd830b146907ae01c81731ace430465f8d83060e362c0f590851b0e339c78c41eb82e632fc1ff81ea860f05cc65f8d8307fe004c0f5cd890216089c03487c50f8622d475d81ea86070adc3d0426d88524a8c23483ff0c9600c401e85cf27164edc0688b04802b10a4951846908de10940188051006e468c22280951e3e073c2b186450b5e192486e868d002a005c38786f70a064a343d0426ba10a10ac96a80d3022e162c02d81a188863a0c78f403d8bae177c78f841525a900e601e8e4d007a0c0c84281a101e2143401c42558a7e24c201cc26d210a00e41358cc1199237dc47e41a1807a06847268d828343359c01e90851b1208a420187070342293448f80f704a9068601e90851b120c0c0d08cbe86070c0c028803d0cbe42140788a531c9a09b48428403007209ac6608ccb11fa152c114896684d700341358d7c8607014401e865f1ace0c0c6c6425584aa2da2181d0851b1208a45298e4d197e360c2a680bb9dee1044053403d80a2025401e866d056a02ea136c00d1ac902ee136803d14a600346bb854b01750ad638f82a58ac60a3e23890a284db359c01e8d8b1b0e35d413f85a4807b294c01e82f304d909e6383854b01d509b601e825794a632fa01ec051002603c404a8257009e00346b2800d042209b401e8e5284db0034135c33d1aed095e028809504ae013e2b180d303023e1c7e8847111c204a438d90a3015a1e4402788151de9095e6c18d670422018c08580690f863aec12b84b31dee1c1c2318411014e126c0098051012a034c1218a030f12282212bc0131b1107ae085936d267212ca0cdc33d249a30cc42591d71b35064e21b8d54832310ec6b0404f8332013c0cd415188724f520a6c24f1b45025633980130ce101160eb804480a30254028842b25aa004c06981172716110c0f54095812a0cb404a8d568177003422a8cbd157635fa04ac19100a2004c04a8f6f001a053465e4095832201440098095001a054405d419180a2421429d827f04ad054603b825f1362093c6bf40bb997a35dc6bf8551051d)) (q (ReplayFast.packedGroup 6 0x4541fe85bd07ba10ec0f0854b2362086442492d1199619a449b8b5f216e158466141e18bee10ec00d821f1f723bec96887c50f7a30cc38286fd116a222c75a884b27364bbc22891d7099a0f3c1e6820513ee208c4208251117221cc93785a10c7d061e221878e8013061c21d860303263314857884b109a0bfc75b8009236a07ea0c3c11506c2061c66341d3818a095208ac11503a610ec0f0816d2276212c059885b001a167465e8c0502ce35920f7d2af1af5078621d800d197a1df49198d2f288235920e9c11500361efc8574115887604540e9816d001a0784857884d05fe50ac6bd41e1801a057c65e858f0cca08e44dd92f30c5e03dc23186f90781074e00681d3209632f20e9c9071a0d045608a827102da074c0af90af109630cc7ea810b001a10148838d2f08563ef4566858b08c611b40f0914d1ad630f43a241e18b2610ac00686390a0211245fa9079254e2c4c0808d2e83a7057c0d08f470416163c332842b001a09c4956846d08ea2fd483b417da55a2b342c7840481c703140b887db0fba1f3417f910101c505ee6b980591ad5052e0a5844507fa0fcc0bd414b8cc2111c1fe8b1d0b520fcc24184811b661934494875303ca3efc2f74117859a0c3a081c1170206052c0be8cc90036152c0e981a51b39074e8a694631a7505f60098cc70036004c2a5817d1b36069621c915082fb006c009914d1a7212c40809107207230cc37c884b07923d8c6d4414b801a052c6648d7f0036152c5d68da307fa05f46ce843928c905f68a68d3b09620404053813f1ae236ac093907e829709c40d2814a82f719841fe874f04b105ce8a68d36814f08cc053414b801a32f45e284450a96052c662866107fa2c742d4874f1b662d7c32685171891052e0a5805d198612ac9a9884b109a0bfc16c8eb682974d4c42580b3229a32d40a581730816103c8b541738b02184a0a5c6f90dfe10d209fc5510dfe102208bc103022e003413f8281027e33246d391610f820bfc062836121da368a09fc0132252331a08bc10304e2045c09f8cc90296353a09fc2710206045c006813f197a05b40a5cfb1220d04fe1388103022e518c222808109962f1465b8553255e33143308b1d0b5236cc0a193b913bd04f61078ab8822f045c66491291a9d045e006813d197a05b4697801b046204fc08b9162827f08c48b087c51d6a041c0068bef17e63594999909b06ea0bec0bd8ce51af104f609e8cb5225234a209ec4cb027a0c4409f801b19063f541198c33029504fe3838cb70aa605ca09ec081043204f409f8f47020e30cc5f1884b255e3d0c3c0413f89962f1465b8553255e3314330874f1ee104f610c8081027e3f543e28c33116a212c7a1817d027a2fb44908d6c82fb0b1ca21413d888a132c2a5817d07fa0fcc09e89d682fb3f54619884b23b21f0c7be8d4b1b32023c08d80c5219a26e209fc4cb178a32dc65d8553023625b49578cc5027b1d3c2b64103885a3b54138817d020609fc00680fd0aa612c4140813d1b4e0d84a388da31ae2031487681db0f661edc3dd885b0fca3df447b84db1c8e118c195832f06e64bca09ec013027a366c8998f9f23ad04f600982791b42059c02f842d1736004c0628d6f1826111407e855301ba04f4793857d003a43b40ed821521dd04f642c885d1d2e0bfc67780032201040e0be81031a9e154c0068d7f027a059c6d18d7107fa17fa081c13f02ce350408181ee827f003409f8167048e359209fc55304e209e409e81671ada08044318ebb109e46c420582fd043a1fca09ec00d01fa154c467824710962134429885b0f9a0bfc42b87e10e6e501c96d8fb5018a391c232803f02e207840e9813f027a0e8441487d9101a11fc35b84a482fb09c40be8297053334ec0098d38852f279c14c8013052e353214cc9e91b4d0a5e21680131ade304c084900d08c611d4236909d254e366a140cd7f002635f213fc5ed1a9909e61fe8e870b124824216805f163a078c5cd84be848f154c4678eb1109505f60be8d290aa6091c3838173843a05ca123c1671a5905f613889e702fa10e412381f3085a2f8c6a78d49201a11b423a909c84db130c36f424782fa10e421b89e7085a09c46d88bed1aca35ac9618db3255e35b20beca8713ce17f4138817d04160074957827901ee400413d828b04fe09b41238d6a84ff30e40b68df1122637ba13cc17d041609b44f38e8b070509b62fe84c32362212c3f783e3041109ae258860326c6085475a840d1021095e914944a84ab0b8c8c24247a362459428c884a841f0bf4a3641f3821207be10e827883d7086421c93fa838f0bec26a41a19866212c857414b9096052a0cdd1891866212c3e288b50b02484489d419388761b2a0c3c43b0ef505ee8b087bd020e006c21c84ab10660e8c1928fcf0d321bf493e83cf079a19d20b9c10901d5052e8d881178e0e3cda08ac43b22c5037e2fe90a881b702542b48298815f1d84050c65f01a901de2218401247a00c448e405187020e14950404f83ae160498e402b8056393400a402f825e12dc3e9855f088e249c38b402d814200b200ac04f005600bc00a807705e6095c027c04f00a200ac017832c80a3355c027c04f005600bc3af80a8809f013c015802f1ae9013e0159085009e01448a68d891b0634c408084b103ba1ef43e193691d76362c1f6865f1b19) (ReplayFast.packedGroup 6 0x87c7dc8efb18661be442583c91ea2365a0e7c02905e609c40a58013198e4abc66240e38a8e050407d80e2831b3a6c9b1417b887639f201dc429046e1cac097803a82c73ee410f914082a7031417a402980520bcc00681931afd00a6014800902a6058c7c981931b46085c0ed92971d25058e0c98d9482a733046648f931f0e07ea0a1c74b0f4503b60408fd108e2078425b8429088607fc80d85930b16054c551907920de1a3400788d711be1c4c0e7848f093a13d409a88d9118a145c9008f9a805300a4179800d06da35e2014c00904e203b40144117885211c47e8921709f903b607681170c1e05ec6648cc30a7e058c040818d199615ac39e89d707fa050a0c6c08103f60ff433489d882c7330c66485f70c1e05440b18f9323b221243358ccb198a1b1c214812323a232d44a492fe82f733246618cbb2616332c0b18cb7252e05a68ec88530fc214fc2fb8b3903ee0ce41978f8282c714fc2fb85631fa20a3c2be86f903ed050e335818c822f3304076c01b02a24aca05ac6c5064100a60b480b5010200a46c98cc71f26054412c8451109630cc7a3820b0036481407b8429024611c412b872307660d9427e84bb061e0e2410740b58052331c00d81510f6a082c12a4029805203b409a872b046e0eec2b580b481db1cac11b83b1162204bc3958181085623842388fd1144229ac0b18ab1022d02d62158247153900a61b08cc1003608dc2158151089e212c6198fd501ee05ec04085671286050c333802915fa365c4f2808f23a20b744f183a7069e226407680a5016a4a4a0bdc2370762080c0e988f502f5080e1c68afd0e420d920bdc3b103a6086a0b4c169198e35bc00d8151284505a610a820303fe006c0a8817b02d2508c4b841698a6a1c7c333816920aa17048a3930282f70544a21820b02a2006c90280f7085605ec238871f0cce5032135d1491f9617ba0bdc20b01ee10ac2388fd10206164c2c58011039e3bcc312817b0a224a2c18d4203842a054400d82030f690856660826b053a020413d82150a7e330a14ec471085604a47e881030b26162c0088091056a073c3898ef30c4a18ac864817b0582440c18d41cf89fa28840e78dc484d709ac660427b87fa19944ec426b88e210ac2dd42598a7e156470542578cd615ac4ef42559b263e4c09784711fa2478c7638afd0cd6369c6cd8da91f8a3682123c42b09f613e420e8a9707a20fca11dc471272900a621580290ad2481453391d1073e365a10dc5651b2a363c6c88d9703b61b1c39e8b8b16ca134c57442158b661152101c21b1ad102c651984548013002463480b100120cb209ec4b1043a04f20fbc21508a907ce216892f259e08fa0c8c6ab07b502c60048271016206440098d5f255e09e46ae4191801202c4216819103e6021c497820b1ac234fc0fb8d5f192e4b3c6a941f78162021c497860f0476354c12c826b1a5507ce0048191016210b46b081f31abe152c8d8884b024a1fbc03a820b167215f495792d70f2507ce05883610b3235746a981f304ae34aa0f9c2c3041600740ed8255230a02fc42587e503ed02c60588cb9225234fa058c0b11972518c69540b18162135c0098cb9063a357a058ccb903221dea004c009016207aa08ac4b1022907ae0068c6c8163002405841619026233a08ac60304360bf42068b42816302c408a8c79120e319c0b0816718d505860f9816083371114216811927fe403436f807508ea108c261828b04f6475432885af038505860098c76822b09c4058811502c2316463c814b18ee319c0cd8c7482c302c408a8c5918ee0c74639854b08aa45344258c651866087c7fd4115802631e2058c11502ce045421d827101620584483854b18ee31ac228884b10b602cc602820282c3045413880b102c2110c216826c82c305846358c7318ca07ac63b4203840234a20b0c77d18d6319c6398c7702120b82058c4cb01622e8415b40b1937603dc11c904b099602c46428c6b247e159c0b08203085a10ec228893d179104561388c59048e0a7408a854b05410456261806102290a762a5829c855b333488d859320f10a7621d801f05390a9600883fa85430ccc63b429d88a2212c6198c0318c9091e21d8c730a96180c189915083a708dc3908667063e0da20b0c66718f504562218ba10229040e956942f220602aa004c0090205045621580c70f1e05848b640098012059c004811504e2241c0e9824708760a742a9913b10962124426885b01660bfc60294291a59091e13881150012074c138843b120e132c51885532276212c42d80b3180a091c14bd2191ad9074e14b81d2853b10ec6a082571a51074e483843b09960a7415282ad06c20adc15081d2856f08e4216805f0886031c3c7847508da41e486486350c62199c81942ad9ade09ac69c42a597ba09ac5f642a18aa610ec226884d10a60bfc3f080c5226600fc0ed8d36853b35041358d28852f241c12cc42d13d20464047900d1a9a35bc2318109254e366c22184c30611074e0e98d9884a34a9c6a4424787fa3a1c2be842d02324ffc04780750506082c1458b392792250c59a8443061108567d78612841f3b7414941e188da42aa004c115001202040f092b503f60ff4265854b13b2275c334856c83c3002408a819303c207ee66281d3196d07861b08cc6801310ec00481e1256a209466241e18012)))) (q (q (q (ReplayFast.packedGroup 6 0x155c06a81450cbe22542274145801a094a050c00904ce008c30788f3014223d2020c00904ce020c011822b0c1e099c02040f181e20692011c0230326030e00682808047030c0118c768187008c061801318f2004c004826704be0d8463a824f03ae0512012c1d7004901fe03f8ca68187008c63880130012152c22a820d137e31e203fc267194a009610689ae804701fc01180250012099c0f38087018604b4298820b0366304c6d083e51b4e04e48e98fd108aa15f419b884a8273017c3104023804a030c00481d51b2630346088da1003a08349a9858d0a96212c428884d1a9a3d143e687e510020bfc75c81ab04e63adc01f82ab05ae092c1268007004602fc9e887a919de201c188869e818701fc012800907fa3a1c2be81b3003a075410681af0fc63afc75482791b4d01fe01280090366099c041807f04ce228c12080f3001e097c4cb824f1b4d01fe0048025198e04e46c940258012004c061802504ce0e740ea825f23fe0514067812d00fe11c43cd81030d8a1b0c20e82a4828b0024133836103ea004c54d89810ce20ad404340cf849e09fa061c00904ce020c012801304be06cc1b081d503ea232c4c789810ce205342c680c3056a2f8ca0a40c3847a25fc10b889c804b00941b0800904ce07d40ea805f0026097c0619001125e0d7c4c78981130e03dc97986710c3a053423181c50a964d4c4c4884b0f2a216c4c684d907d25072061c00904ce021c009802506c207d40ea839d019e05340e2854b26a6212c428884d10b61eac17f803f018605140c5853104163d140bb8463093a220c9794177849e36742538d70828b004c0a8826704be242c0648145041609a40c48530828b2b8c5458f4500da18a4515833115cd03266b5856f1ae1030e01283610886017c21580c7002600240a68267010e07d40ea839d04be07142a5935310a221343d582ff007e030c064814503322b2a0a2c50102ba099c2b0818b030a0654338827d14f62b0c1bd814502ee20b415e8f9d20662bc457986c706621aa20ccc0bf033215f41e885cd093a2b4a0cccae30012099c043815d073a017c031819b15c22a2c7a2806d0c3a18a41c98a2b20d62b9c0cc8697066214948cb8ae8819f00241338087002600941b081f503aa097c0e781eb02a2033c10585310316078a0f5c00904ce07d412f81d5153619c42b081e38a962a620e7c013001207161f28d94804b0024009802507ca3322079c267114609040ea80f28273006c09c40258012004c1118f471866212ca2184550a9600920d2c01b2899058e22381628337082c133829f10d9064e4588008831b08dc10187210cce1ca488d4169887231ca0b1c74d0cbe19320a9c2fd043a4f9a09ec5fd0279009621d8d94801300240128c68801300940b1800902a6004c6af8271001a3554007834682a72f9c0a9807f1abd054e0a98d6082c700940048163197209c40068d55001e35740098bad1abd003e2148843163a0ff400786c507aa3e940f14163804a32e40c98d6081db04bc96c404187fa267a004c02500123562012c025008207aa02cc18d27f10106012800900b231c48498b61050a01c46338c6b18ca01046394059804a09c402c8c59029631d40098bad18ed01661388025001231c40b48059005231640768c6518e63a0463340ed98ee3e4c076405982d23e4c7e88471085206040948f8702c631dc15a91d10b16164c2148c790f5e2e846328c7302a231ec6e286030a7e12d410b86c700b213f489e8629123505a662c8fd10afa31e410f833482c73e1c0948fd108e22e64630803b0b26038e2c581031b8a22cc2394029823a0aba012c009004a00a4071827102c6004c00684e91ca5058e138800d0152174c0f740e380520094004827102c605a40098b611ade01c42228639033606e400e829904fe366c25a80e282d3004c6c9416384e2058c5b08071029611140cd81b902d24abc69b8d6d07c236620b4d2af1a95058e0a592af1b2100a60128009005202a40b1807102da00346be91570ab2031417a8d7a82c700346bf81539fa245bc2be820b066900a6012800902c600a45b08fa902663f447c9916f212626ec7758da104160a2c1418d6f061a076c0e2402982d200a42ac81531b2105a61b08d9282c7058c0b481a516c23f448b790930afa082c19a8d711a7601046ce41a580e23f448b7857d04160cd46a7416982c606941fe8e870afa073c6ca81671b1e05a46b441cf87fa3a1c2be842d02ce3b546f689431c0a08bc59c41638886058c5dd81a59b2a059c6b49185109602cc2fb822f1d1e36420b1c44317760ff40b18d951d0e15f42ac84f282c700a42218bba8053241c6a34025839e003401480130012058c0d2808102da02a46be821f0ab2004c0068d7d003618e47a386d70f8a1f04619843908be3ad417f884b0fda3d440128d811e1e1d342ae874713c906960048029039e058c0548f89001200a40e781630152003400d801304e235f43df800d0cc23d448ec8d81098235e20b1c01304e2058c0d281f71a9a085c2ac870a83ef052c2148bad1a96087c062855900363d1c36b87c10f8630cc21c88571efa212c6cc8f611b4a20c47c5813b094603dc0b841a58026364c00d93931a8d058e00d801303ee058c7c38d9b23a606920b1c1f7003617f40b141f78026364c0fb821f1c7a510a0fbc01b0bfa) (ReplayFast.packedGroup 6 0xf406a800907fe482423180f5144e38da06dc0db001103d6307800907fe3a1c01e857d27620352034c0691b2a01a46a3814d00d204340a28999046239c42a380f4828b00241ff803103da016c0a281578afa50b20a6c06900ff002409c8cc080d3043403480b700fe058405bc00902723322034c069016d04e61ff80791d0e0fbc90440b7821a02dc0a6860f001204e407a85391a9104e610581391209053600481b500f232da05bc10d02a244ec428888b109602cc42d8553016e086407a413980f224ba07ac00900620ffc59c857d07ae105420d8f1f01ea0fd205bc5530c1e002401883ff036a07b403c805b0272082c0a2857d27620b4c693945f074a09249c38597016d051601883ff202104e600481b500f207b430783ff25a22ce4665857d0cd20be42f9410d821a36540868d4f02c2043400480231991043608680f106650436086800900463302086c10d00d3085c07892251096212461980b300d2019c9a584d1284d0436086843b0bee00242218f1f0b2e008c014922510a2222c320803121861ddc2fb843b244a21243078cdb196a07f47ed410d8012008c65b800908863c7c0118029244a212c1ff8b390afa0f64231885b00621cdc8618777196900de01b82670c1e0024086808501b706d433680db02571d8406a410d806e0544133860f00120ffc743857d007a0354191921a807b00241ff92091d0e00c4336803d0b9e016c77893b681373bc402d407f863a3832020d331244900a62a58028806f002401184431e3e099c3078213010a3f849c6815680531564671402387fe00c42218f1f00be3a1c90485d500b6438c04d400980820034636810d0872102c09c80370082008c095802900fe0514095810d0872102c09c80370082008c0048029814200a2004c00900ff3e1c09540098256043421c840b027200dc0208023008e003c0048029a23232aa004c12b021a102c0048037004608ac02084b708aa212c61980b3005201fc034412b830a043402081690256010463880370082062c0048037004608ac7a5412b808231c40048037004608ac0208fab18cd0436006804118da04340a681891f0e04aa0c4c185021905fe04f83d4825704ac086414580821564633410d806e0024011822b08a2212c6198069028a05740bf84cb021905fe0a28189006e11440bf914d0082008c18e8c7282ff002401180370456212c619804118ca3fec0c441458012008c01b822b08a2212c6198069028a132c0868009004600dc02091af005231920a2c03703120024011822b00821a84633410d8fde02cc11585fd177a11641048261049a043209cc041027210ec63c4139801a0104636800904ce04e4011860f030a05140bf414d808220da0a2c1390a6a0512095c535029a04ac0a2c18f01ee05120c7c4b708523b5a0a2c145006d062e080847c82ff155c06a8f930cd905160048941004504e601b80231e92462203fc0f7022e31f201bc037001a01046364037806e01fc0208c5880ff01fc0208c7323b2212c3f7813918f201045ce800f0a7e051209ccea9001101fe02081690012008c6398c710a72486c2be92d7057500de0208c5900fe110c0208023001205fc25b818b031e14d4493805f085a462c30582670c1e079c0fa808722ce04e480b803705ce2eda0c7c07f028a062e0208b9d04f106260208c7082ff01fc0bf8145030b01040c2407f885a017c22180410046062403f84b7025a1f4c21385310df217d41058617116a21448c28c7880ff0104004818b028a152c03f41458082008c15d8144831701041fe8e870afa05140c2c54b18e10516011814500110536020853f0ab232320a2d32f08a904ae020854b0ab2322a078c5590a96351a020c0f10012099c04180410046183c07940f181e200240ea8023003a3c72078c0f1008204ac6b6814d26aa3642095c1450082002401181d5044a00746c88d4b0256152c9a98f4510960e4c05987e50fde06120a6c02310363642078d2af004501761128e8e8083003402080f1029a062c02e8cbd01432c74345800e80bb01040a6800d197a00240788041029a01740c580a108a2213417f8843004248520c5c14d00820bcc7c9804101e205346618cc91982008c2fb80090956475c1898849109a0754a12836a830b3e4486781ab0df22ab20a6c0f1029a117c0c2844f252e0024011801d03aa0894812884a830b0614078814d085a002400682670046183c05480a108aa212c1128c0901aa197c6c04185829a0612078c18b0012099c04180f100460ff4307845b133d05fe2d4800904ce09e41fe82a905460ae4162867d006e011c0f89029024a02942f8817f115a147a0c5c0f1029b0ff421683d70afa05320c4c0090046099c307808704ce07ca078c0f1030b064c0bbc00d1afd05360048db5004503c6020800d197a03c4004802304ce183c02f84b7088e063c28d855f124e04e2078c041001a32f4054842d01e2152c0048023044a0754004800d0046053442580b318123d147c88d8107261be455741459f6e0022078c1b7001101060a28009004608ac00d80671866212c031804102ee12dc2148f6b02da0024011822b0036019c619884b001a183c078867f1ea236020bbc009004608ac00d80671866212c0318041029b00349a98d76828b0024011822b0036019c619884b00c60104133860f08aa)) (q (ReplayFast.packedGroup 6 0x49ac3c58afe808317f4383810904ea18643ed887b00823afc99d8294806b1c1c0848a43152600d42be81a907b2028c58140358e0e04240048263000e09d422987db05f6010401a926b05b502ce65d800900da026c0148cc1000e004c179803107fe3d942228f1f218616bc88a841b07e202f42b982630e0e02cc1ff8031016a3cec5d382d51186035c9c540b780721674399856d170d02ce399856d16c5027e0068cf48137002403e904d0012294c179408d8aae022621b921880ff198c1de874d0ac20482036c007002600240368077a34600da037c6c7199501b6004800d25f632f202ec437052e35ba01ed0c1001100b620183d5005a3b0a003c03d001a002400390c11afd016e1f38008807b003421d8009000e016c3079085036600f402e802b02da11ec036816b0ab21154428880124a634147a08cf480db11c430781b3001211ec3958135047629ac29a9415179e494c612405d80b600f400480070c6e01741f3816d0ab210ec45e88d480bb001c7e885930012400c238803d0c1e06cc84284290e5608dc09a82b1047613f41dd8a85011a1b5425c84b7152e1e146208f730ad630f41668c3f0d8e01f40ad81d880b700f40af805b000e00f40368077007a001c037805c80ef2ed4004802b163205b2036c05b007a10ec003806f0cda01b40448e2080db002401585f71fa215f419a9185109602cc30986f9127204d411d8117096e01b2037ce4d001101b6095856a80b700f46be803d000e0024214805b197a04cc43c405d8b0235ea02dc1571fa100f600490c1000d00de21492d5259a0c5c88a4007806e001c054401580f201ba003c037007a183c0618037007a01740048015000e00348258d65197a042c0d09206800f0174004801500fa0ec40038009059e14d4912400780ee00dc01e805d00da212475088510f56212c3e683cb001200541d8807d0876421402d859b1fb2008400382cf27b23f4c09d81cd23764de42e5857d223615948a6807e80b721244258603216e444c02d407f8d8e34f203bc037007a017403683cb001200541d8904b00fa10ec8428cc5059e14d491293751096330c3018bea80db002400a82370762412c03e860f03662fd465e93d9215e007c425821718661fbc03590a1020209246978147052501a60c6856480bb00f401b805d00d200342ce816d1aaa3594614845480d3167421d800d1aaa494ca388cbc80bb00dc0b6843b224a00dc01e80090c6e0bca02dc1731b3100f601b800d1afe003401b8d7d006e00f40b6800914a6003401b8cbd0a960cca01ec037001a35fc00680371afa003401e8553006e48942fb884b0166016c6aa806900ba35ea034c42d001206ec8bc405b8876003401e80371aaa4b2c65e403d807a00dc0bb404187260eac1dc8ba8807b00dc01e800900f224bc11a843b0aa60034228884b10b602cc6be8c051ac900f601b843b001a449465e4037807a365401b8009210a00f402080251b21010602d803d1ab100de034803d006e364a01ec03d00d200dc13f8009007a02dc065806900b602141ff842b07ae01fc01b804101ee14c4313862b04be34fc0678a731661010601e80b7001201a4782908500b6010423192a71bc60094704403d807a00241ff842b07ae164c2c58f0508c6032c034805b008200c405a808500da054400490850aa6011c228884b10a2216c400873700ee4a9c71b8e791bb6075c36492491ad501de07b81092866070c6e3406d8aa60024782846300820544034805b08a2212c42d87370fde0ffc21583d70196021403b807f00da189c29880f7254e09bc7548dbc80db24f403680f7021250cc0648d5280db137c53686f900da4bc203fc04100d2159a01ec04100d200dc0bd855300b600241ff80db08a202144259209007a216c23180d50e6e1d842b485c900ee107403f80f70a6203bc69c407fa54e29b408f8dd880ef0ffc9048e8700623c7c1fa85d50135010602d8069006e00240118077008239dc68c8e031c6610ec2ac8548808301dc034805b006e010403f8de704ba385203fc069006e016c03b804100fe14b471d407f80b600240118077008210ec45186a08083010403bc00900d2008c02d8085019501060348009004600a42218f1f0b2e016c01b8d2519e210ec020405b80d201dc6a3807f00b60544886926480ff01fc03bc07700b601a404f80c700123c14231804707fe00c405a82510202320c69483050f2d031e04f80b780d200dc6a6409f80ee016c0a8912480ef002409c8069196e016c004813900d200dc02383ff006202d46638f050856118c1eb858b19864a9c07e8109196a1d1465d405b80ee365403b8069006e09fc0348077016e00241ff803108860fd42408f1f008e02d4083809f08562b6c1eb80c70baa016c0bf88ea813f01a401b8da700ef01dc03f843b00d203c49324077887603d4086800907fe00c422183f509023c7c0348037008e02d403b8ee5028a0f1c782842b15b6190c1eb80c71a521754080805b013e23aa0a2c54b003e48143bb8b3280ef0024842854b003e481403b8b32821b03d421d912481eb002409c8069196e01a400481390052110c01b8047087600241ff8031016a1144425885b198e0f1c782864308c61cdc65a406980120ffc018801500fa3d5a01bc10d02a200dc307806906321144425885b0166036c0428d590c1e) (ReplayFast.packedGroup 6 0x31404f820b028a1802011c06302ca01dc01c807f28e2027c0b5908500da08840eb807f072a018c2a782770ff21ff43ff8ea110ca3df43008f9900de008c024843f0b3613bc1ef416ba8e2027c03b8039008e491c3ed81698fde4d8a0b2c02b008e00e41f2807e82c33f34753934c818f028c12f80c682b301fc0318039006a05640ba807682b300d401c802b02b2011a0afc4b501a9056e0588ebd04010566108888882a717f486f414f845209da07ad39f01e9050e21681670305013e1ca8707009d04a60a9944081c70bf4229403b816e3e1c2388fd1025200ec07140c38cd207842218fbf07ae0f6420b847522da496c13585a701860792076c711028503667ce8ec725e5014e02f84312315012e263802a805f19ec9da4017888e12dc2af892704ce09c48588fe500fa10a41d880ed025e1f5c7d2846911a603640258e9900a6005c01782d50b62072a0a4c5fd043e31420a3c0d302223fe433183bd0292023c069807d04ce09c40a3814e82af12145be41518dfe3e3a0a7d00505362304122414d88563b8a0a2c1210fb503c625e808f21a603c209fc22b020e046c09cc24112c104ae24293f308d5048642d8707145a3fb2021c119060a10b403a93ff011e339475783450c1622fc052916d00860b440d18776823f255c4e48491138d02ae2148471023a023c0919321015650bc9444117886204dc85d84fc821f160410c8eb8821b10b48d192cc806310b401840f588321834305916d07b502f65c98947017903be138814a817702ec04f40c78a9e046406394710866027c0848a490ace45a428e80ee81e33e041df80a481df51c41364099818a153c04c40eb880a2562072c707080645e438483d481b7160400e81db17e1035e1d981d2809f089402740d587960722067c11901dd00a603e8028819710f487b40c981fe0392063d47119ad030e165848c812f131404b40c18212030205ec6e70e5900160028f38816f164c23a92ac80d3049c1d8807d002201a416740b588560ab2059c7ab0d8e069a058c23300d5001e058815d000e01b401c805d08f600dc0ac8048800f07d431c8007010e097c05189808163206497d8047018a01045b0809f045e01b40ed8581007e431c3d94007800e2342054c0070fe1028e0038ce6813f001c6b3409b800e2fea046c00717f902260038d3080ff001c6c54077800e3512037c0071b0901b60038d8680c7001c6c1405d800e2fe202dc00717ed01260038d74808f001c6374041800e362201ec0071b1900e60038d56806b001c65f402982520ea47dd4027a61e0bb412d400d80021f94177400984ce09c40084007801a0024003863900520a02004c029001100661db88b88013009c01a8019001200ac964816c804f002400c8007002600d400682f300be10b401e8039080645e4904857d0b120894020845f157a360432f80268083002400c802b001a2fd40238007173645b201cc03d00120064015816d001a00e46bd403d801a35dc2168009003200ac0b6800d0ab2011c0038bf5007a100c8bc92bd0afa099201ec00d016235ea01cca33119d00d600c832c8063100c8bc9455241100a60038009088a3c7c2d791a307fe0064015801303d205942168084803300c401480070026006401a8d4d003e15da01ac009209e006400386390185004603e83b127b2049c069814f0022415a018c0190012001c0098d93001a01dc6be4019809200a400480070026087c01a83ff0062468c2228f65006e413c78f8d911a96007c2fe91890b5e430c083813f0f8a05946d28eb50836081400c80bd0492117401e4035805200d40b6821f1f5a010201ac04109960024014821f009200d400384c700fa0ec46bd801f0bfa00e46d286ff1336040416781730ac900e60048049000e131c2fe8035086e0f2c1d8800900fa152c01c8d9909fe219c87b813b27b100e633183b1079203a401c871d15ad0106004804901520034020403d87fe468c2b980311eca198c52e8486806b00f401a80090052087c7d6904f062a350201ec035007a002400391a31b2201267428028806b003401a80290512359201ac029006a05b40068d651eda3782020ce4d1af500d60048007098e00d41f38d90806b002403e802900c6001c009824500b635dc046801f2272365c0e68663228500a60038013001200a400a8035198d00e603f83b1079215840244035801200d40038029002a098c0a582f2806b00240148015000e004c01a83ff006211147b285731e3e165c2d791150836430c1f88cc5001200a400a80070b021aec24b887f0492219479d806f0b8d00d60048029002a01b44a58034802300445d54029813601b4014800900f224bc0038013186e05b476980391ade043c2ce800900f224bc61b8007002618e41408da1086e01746cd80411b521c0c8bf86c70732504202ec00700262f449ff8d388083001c33180090c720a0421b83cb0026304c03c892f041610b443c80f704c64ffc69c84b105fa01041948c868083017c2168b9b088e18f4793860b0f9500e60048079125e30dc003801300721674020805d1ac90106383800900f224bc105842d10f203dc07540399aee36440788088806b32f40448cc48053001c0098cc7013601b401480070026091400482630166052c20181ed0cc205b401c809f27921c1c05b800d117a00d4020857d0be6))) (q (q (ReplayFast.packedGroup 6 0x501c10384af21ae186479e84ad0d3a15fc33a40298cc20ecc79d8c5b0e9a10641eb8ba5282d009e0088035000a17f42c08231003e009a00ac011006a007c1188005080601b42c085fd002a009e08388ba802b00140088035080601b400a809f0bfa160400f823100c622ec00cc0f9002f048c0444015802200d4201806d0b02007c1188005020a02c43e288b50fd23ad42fe885e802318dc03c8041002a027c00b840300da160400840178c6e010400a809f00f20024008cfa900c61c1c071845301120bec4b4924a801315f4743400580ee01f400c803d000a0104009802500120ec411b93e50e5604bc9208afd004d0026002804107ce0092002c03d000a002403e808d00ba034c9ef80110ac9002604f8063001201b40258000801308bc37f85810c36221419d93cd007d00161f3808d00ba00140148009002d00a6214802c802f01bc307806d006e2a8c054858100922e3c23c828d02ad001630780170302001200bc12f011a01742af8017153e19aa002c08900de12d40378f6f006a3934827806d009216041e5843d0009006603b808d0136016c0148063006614d42b0800100de18e4009804100b2027c9198035028e087c00f80890202413c03580190091016625580a7007f294c01a4033811a00a403180d3077a01f49ef819d033e027c09d8125022200d404493cd0f8a1ef475a8e97019100a62b18028803310f423c853709561ef43e1884525623aec065850b0bf217ec80e83eb09b60dfc00c9198804b004c00040238232033c03a4005843e054a000c0230002059c000807f004610b404f80631daa01dc2a78109000a0104012804700f24ffc0194025804a027a019c13d0111009638385f7085a3b5403b81090a9e00741178a4f02421ecc6e580db00920ff40364005885a3b5403b8637008e03144f48089016e08e404f805d011a00142369079205e01b40ed803f004305a43d94005808e017c02e808d25e605f42c7806d03b61f7c0a0818700dd0006031803500fe000403b854f020e0014010809f0236007c301821700d61f143de8eb513ee0bec672806f0ace23bc94e402180c600d403f802123860102010c005000200d4011807f00c60094842806d085602dc047806100ee041c2a7805d011a4f3400f822d0f8a1ef43e187e91d6a3a8475d80330092166c8418fd920f601bc010847715920164333806908c611b426f90790df218b42be940880d3130c05b805d011a4ab404b907921921d2c38681c70ded00ce02e808d1e0a0534231901d00dd009603b8047003645843e082ff1b9601241b0942b00d900160318035000201dc083854f004601fc0448005004a00cc020806900da007c0634069808217dc03184b100ee041c201801f0462074403584630f8a1ef41ea83d9116a4da420a857d277618640248f1f17b600f437c82eb0b9e0ecc3d384e70a2e159a019c02500fe008c0008089000a018c03b854f006a017404693e300da007c01980490b3601a4231846d03a2455405a8861016600f2034c00100ee02240318035020e0234012805d00464f8c036854f00fe0014019804926d601bc2cd843f079608dc21584b1255a2b341c590eb00b202d4333809108c220fc23b883520f501662b691d101522e0a019c01f1e0a118c10b81d0804b022404f807f00b200d2002c063096200d403b81070a9e0204023801b018a458404c90390f821f0c1c986f905fe3df475d8dcb226605c439b804900de04ec2318025000a010437f803d0066031c036403383c2110c023801b00ba023404583fd0cd20f541ec8231082e10647df874b0dee1e7c2998349234e2552002c1e108860174046842b016a0d843c7856d23a205bc01e400180460234031807f000204448a6806f0a6e1104002804700fa07e482780d3075201b40248197210611e409d883910d63c82002c07f00024534037844100c612ac29b803500ba023400d8069008217dc06a804900e6027c10f803300da16040ed800502a500ce0478301060a0ff4019916d18ba169c1eb841508322a32019c3fd0222023c6d783d5285e033420a803280e7042c3c3406980c600048a6806f0a6e0444047803500460174046842b00d20ec49f182370406085c06b91d1015222aa034c4ab0a6e027c081810b08c6136460388628003018c01a802300fe0224258810100e607e4827806d009201a402091350002031a034c07f004600d4039904f009210fc044805d011a018c0348115013d01ce0318089020212c402e808d008e006c0398041221e027c1d8812702b201b404584630462074403585350a6e15343de806f007a4da4334804901da0ff406141598036031e11885811d2a01aa045d10f013e17dc08084b1046201ac3e287bd116a1fa474b936900920ff41ec857d0c32022c37c903d05f6429c1b14073808e018c044810100ba02342158073024e4f8c11b80c708da02d48e880a9042e2902063c08d00ba4f8c036801b255a15f410b806b1d223ae2039c089004b016404f402382b200e402e808d00c601fc0b280770a9e008c04493ff018e021c0208073060a00c4012806c80e7027c806846302c1008e031816500ee153c01c807f096203f401180410bee01cc0b5809f026214c4051825f0416292c754866d1d7e100c99f416ba69a3a9c55c407380ee03f42a7842d0072021c023814300e6) (ReplayFast.packedGroup 6 0x1554008801300821bfc00a8037006a458400d90390466056c3e287c3095202244108f7d011e030201bc09f073204242aa815d0022004c02086ff0ec2132c01b8089011e04645388a610ad2130c02888a505e20d0405240378022004c09e8040805f01fc0178007006a00dc4cc80408033006c7a380650466006404f403780fe004400380010056018c01785bd0002011c01b80b708e22b5c76f901b03b602a44c84037800201dc02380c500ba02342de88c512b203ac22181c1203602a40ed895b09a6254a017c01100c601b4017807f0022001c01a8063000201dc03680471f2600ce7e48048805f41b402040299b960122012c00100ed008e00e8044803f042c29b87868003000c0238037003e00d400d80010072020c10880670f8a3ad40118041229a02240808129013e049c09c4023806e132c01240018066007c01a80370202000c023801b00ba02342658001002601042fe821f1e9e1f143e188b51d6a3aec1f6803d07921be407a802c803f241c003807f088e008c02085fd006e017c001804700ba02342658039042600fc29a8561007a1bfc8098881085a3aec5cd801f005200bc2318151096200ca017c42d25e60f542ee85e303aa2bca014c02f22163efc979401f885a008c020803d0dfe132c036809501b202a40148b93003e1aac979403f806e008c0208003008e00fc01e86ff0086036c0364043807200fc01e8023008217f401b8213202621fc17f800700fe000c023805d04f23ab4024403f8072008c020800700fe000c023805d011a00fc1da801d03aa0114036865f1fce03a437c871d17e215f400492f30bb2058c2038ffc807f001c03f8feb0112008c0208039042600dc006809e806f3e1c0314033a29a0222018cee703221cd2015c003010100a63b086ff0d8e1b3c05e4027a49e3af495d400d85fa0032011c007002601fa010c3e10111001e01180390006011c00e802900c62d84038809f00ee001c0558f93011201240108dca8047000c1f28046803f251c5c28b930dce442a00ac003008d00462658000801b17f49f4881a800b180c3b64003800a00ac01c8077000600d4042800d00c600042a781070c72004c020822b22a6493c01e87c31efa3aec008801501121cdc98884630dfa008c280874d004e007c4b089770e8222e44508031073601343ca8972806305e44b280bf069a02b200fc0050056000c0428077001a018c2a78035020e000431c80390026010411591530022493c3e18ebb002a022498886fd0046140401e874d004e1cdc2318f7d003e05e405f849d205a00c41a88a830172047a018c99d0f32269a00fc00d00c6001401c8003006a00ac03b8001002601048a9803d010a0054011874d0a02153c044822b249e1f0c75d93110dfa1cdc3e287e90c72026c02d803113561d0445b880700ae337c00f857f036100c60068005000600040098240804f25b44d089e506ae0d443a089b7139622dc4038cde8047022403b80630a9e01bc2b38155028225ea00ac07700c6153c00080130022021401a8039027e0102008c063006a02ec020400d800a00ac0018085006a01dc01c800d013e0e5411381050022022408e896501e22582008c0050056000c0068077006a027c082803903ba43043e28049116a1eac9b5806f000a00e472690c108e23f4403680490afa3a7c0208013203601fc0548f58801b00140158003010a00d403b8123011203e409a803904222584120801320a201fa001c00300c600348018088801b00340018e4d00c50036002802b00ee0044037800300c600e4036800700fe004c020800d006e0122006c4b50282322481b800d10cd0046001806300be023402e84b70022027c9c4801500fe014c30580231f4a045c97940238006018c046805d0b2100560018063026e4e2402080050072084c0158077011a017405180071d523afc54f87f90aba4b9401e40118006018c002802b00ee03ec01c83950622037417e813322de08fc009807f04be028c523888f1489000e26580010026017c0028039021a01242168011013e00ac03b854f011a0174098800301120c1404791a9008600c40378567004601b40de847900aa075c56c40038022027c09884cb0002004c0208005005601dc2a7805f0072023402e80fd002a000c216802700da100c01892091736118c803806e804f12c410985fd0b02075c74f887f110222143f38ebb10061fcc0d684db04ee0bec15586f907260d8a00ac4cb0002004c020800500720054022806c802b132c00080130082001401c8015264e100c0044015800a00ac03b854f10c21cdc2318403241100462658001002601040028039005601dc008804f00d90046002802b00ee132c0008013008200e4112842d0a9e100c072800908220382002c01500824214036801300fe000486080490b3602340088035000a017480184711fa2022491d80f926d601bc80d8ec7015225145c894150c4e027c1168b26802b005401388e100c5009e00a8011006a007c1188005020e01ac3e287c3116a3ad475d8027013e1c1c90e941700de1064014807f005a00f4562820708c610449cf83d8805b3c4c79d4029899618e4000402789960004013806d234601241888011006a08c400f8005020e01ac3e18ebb0f8a3ad445a87bd002a026c02d85fd1e1e4ac4867824900de0dd4014803d0dfe)) (q (ReplayFast.packedGroup 5 0x6c00980410bfa087c7dc87c5116a002403192970c29003e0c08088801b0034036800f006a004c7428040801f003c008c01d013e01dc00480630026010403782b30041003e0048063165e0024031801300e208fc00480630006516c4e6400d802601bc057800d006a0024031805d0022003c02440118012018c00a92ab107221ac038909300ee3224044400d80de002403180a10092004c0208231037e0052004c0150022004c0208009007a003401a802300ee45843e287e9021e01b4012806f003e02ba012c011001200f40098041002a003401a802300ee45843e287e9021e01b432f8eb5266609243a6864f0b5200ca011c00d0006008c00a80010022004c01c8083001200f405780f2804700440098041001a00d410f800100de005400d8067003f004400980410bfa099c00a87c50f7a1fa4958810f009203bc036400d801a007c919801f0002002401e8011002602bc03680390082008c00a401f801a00760018142801b004404f800d007e010c07b801300821c1c004803d0996007401a93cd006e1f1403b802b1d6a009c037802d048a1064306803113510076006801d120e01da00ec04301ee004404f803f0026010400e806f0a7a04843ed80151f6a0464044401d803e0e4c216805f002a0074008809f001a00fc004803d0cc6010c07b801300821c1c26582a70a6a036c09085ff00da1ecc1fe8028803f004404f803f008603dc0098041002a153c0a28e46801b027c004803d000600440098041002a00e4114800d00da02bc0008025010e0e540ea823f05bd003601c80110026010404f8707002a077c0068077072a053c9a487fa801b000403780110026010401c809f0452005400680350036007a006c043013e00440098041022600340444043813e010c03b810900060044009803f008a09144fd4045802a0074008809f008a00fc004803d0cc6010c03b81090026010438384cb00ba017c216853120020a1c2fe80db00da052c024932300de0a9c29a8121103d011604f804300ee042400180110026010401c8087045225848008242808700440098041013e1c1c004803d002a000400e822f008600e4057806d0b02186c43f87e705dd010e01b807b006900de008800100de004c0688040803f004400980410956007c01a4009802a007400880130082011401c8043006e01dc000806f0dfe00542fe8f9110f64ac402481d501b62fc403683fd0011011601b8077000201bc00a80110026010437f805d0bfa036c577806d0296012201bc00302ba00dc0a180438022004c0208015006a006c0a440378ec2004400984cb0e6600da01fc013043a010201bc09f0212) (q (ReplayFast.packedGroup 4 0x140178013008200240318fa9006a0054000807700323f443e2857d116a037a002c0170012018c005800500ba023401d800f0072003403f8007042200d2007c00b000a003403f8007006a002403180151e8e1f144458a1100de00e4006807f0882027401e400b801a01fc02085f7000a00540038035003600240318011013e08cc00b800b007a1c044cd80ff001d002e0048063085200142b1917701120054006807f000e00d400d80ff01621ef474b806f096a11042fb92ff00160bf40734017801211c403140118012018c0028b2f00220014004818100c50046004806308e2003403f801500de01042fb808902be012401e873d0012018c002812f08523f447c98ec700da19ac05485b5128e18147858a20800b00240318005013e005c002809f01ba0042002c00d00fe01bc0038035003e022403b8105002a006c002401f8012018c03b800d00fe001c01a8105005600544c5811d012603144a84011801a01fc003802b00ee00d4037800900c602240aa814101f20a42006c01f006a004400f8035120e00e400a81d5003e00d40048063025a0034036806f1f263f4447080490256178c2ee847915b900360048063003e00d4218800d1daa0042006c00d003e00d400a803903be16f404a802101b202a457840218b7a000c0fa401f802a) (ReplayFast.packedGroup 0 0x18005005e111c000800900c6001c00e81b8800f0014000802b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30916 : (runProg 6 (evenMask 217) (s30916,get4 s30916 0) p30916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1057 21),Z4954,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1854,(R (R Z6148 u7 7) u71 71),Z1854,Z1854⟩,⟨(R u37 Z2714 37),Z7475,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3814,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1238,(R Z5294 u56 56),Z1238,Z1238⟩,⟨Z2207,Z6768,Z2207,Z2207⟩,(R u121 Z2939 121)⟩,⟨⟨Z680,Z4266,Z680,Z680⟩,⟨Z1476,(R Z5439 u56 56),Z1476,Z1476⟩,⟨Z2382,Z7003,Z2382,Z2382⟩,Z3173⟩,⟨⟨Z810,(R Z4785 u8 8),Z810,Z810⟩,⟨(R u91 Z1580 91),(R Z5843 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u18 Z2554 18),(R (R Z7144 u7 7) u71 71),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3295⟩⟩,⟨⟨⟨Z88,Z3603,Z88,Z88⟩,⟨(R u18 Z1106 18),Z5066,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1897 101),Z6450,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2786,Z7657,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z501 74),Z3860,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5340,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6861 u104 104),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z706,Z4486,Z706,Z706⟩,⟨Z1508,Z5488,Z1508,Z1508⟩,⟨Z2420,Z7031,Z2420,Z2420⟩,Z3199⟩,⟨⟨(R u65 Z872 65),(R Z4806 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1628,(R (R Z5960 u7 7) u71 71),Z1628,Z1628⟩,⟨Z2618,(R (R Z7167 u7 7) u71 71),Z2618,Z2618⟩,Z3313⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3663,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5099,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1972 37),Z6600,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z7721,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u44 Z572 44),Z3890,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1382 91),Z5367,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R (R Z6895 u7 7) u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z728,Z4666,Z728,Z728⟩,⟨Z1527,(R Z5634 u56 56),Z1527,Z1527⟩,⟨(R u44 Z2441 44),(R (R Z7071 u7 7) u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3232⟩,⟨⟨(R u91 Z973 91),(R Z4843 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,(R (R Z6030 u7 7) u71 71),Z1654,Z1654⟩,⟨Z2651,Z7340,Z2651,Z2651⟩,Z3375⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3747,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5146,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2112 u97 97),Z6728,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2892,(R Z7803 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z628,(R Z4042 u8 8),Z628,Z628⟩,⟨(R u27 Z1401 27),Z5397,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2356,(R Z6938 u104 104),Z2356,Z2356⟩,(R u57 Z3112 57)⟩,⟨⟨Z780,(R Z4753 u8 8),Z780,Z780⟩,⟨Z1548,(R Z5771 u36 36),Z1548,Z1548⟩,⟨Z2471,(R (R Z7116 u7 7) u71 71),Z2471,Z2471⟩,Z3264⟩,⟨⟨Z1009,(R Z4886 u8 8),Z1009,Z1009⟩,⟨(R Z1787 u36 36),(R (R Z6110 u7 7) u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,Z7428,Z2688,Z2688⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4964,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u37 Z1879 37),(R (R Z6155 u7 7) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),Z7479,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z405 u104 104),Z3823,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1242,Z5316,Z1242,Z1242⟩,⟨(R Z2220 u108 108),Z6777,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z687,Z4286,Z687,Z687⟩,⟨(R Z1495 u85 85),Z5452,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,Z7007,Z2401,Z2401⟩,Z3180⟩,⟨⟨Z817,(R Z4792 u8 8),Z817,Z817⟩,⟨(R u91 Z1590 91),(R Z5849 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2570 98),(R (R (R Z7149 u7 7) u71 71) u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1110,Z5077,Z1110,Z1110⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6470,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2794,(R Z7663 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3873,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5348 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z6873,Z2276,Z2276⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z710 74),Z4526,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1512,(R Z5503 u56 56),Z1512,Z1512⟩,⟨Z2429,(R (R Z7053 u7 7) u71 71),Z2429,Z2429⟩,Z3203⟩,⟨⟨(R u18 Z898 18),(R Z4811 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1640,Z5987,Z1640,Z1640⟩,⟨Z2626,(R (R Z7171 u7 7) u71 71),Z2626,Z2626⟩,Z3317⟩⟩,⟨⟨⟨Z175,Z3689,Z175,Z175⟩,⟨Z1148,Z5108,Z1148,Z1148⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6622 u104 104),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2837,(R Z7772 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u44 Z585 44),(R Z3982 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1387 91),Z5372,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,(R (R Z6899 u7 7) u71 71),Z2325,Z2325⟩,Z3074⟩,⟨⟨Z753,(R Z4711 u56 56),Z753,Z753⟩,⟨Z1534,(R Z5689 u56 56),Z1534,Z1534⟩,⟨Z2445,(R (R Z7077 u7 7) u71 71),Z2445,Z2445⟩,Z3239⟩,⟨⟨(R u91 Z982 91),(R Z4851 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z6058,Z1658,Z1658⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7362 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3432⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3753,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1202,(R Z5168 u56 56),Z1202,Z1202⟩,⟨(R u98 Z2148 98),(R (R Z6736 u7 7) u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2903,(R Z7809 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R Z644 u5 5),Z4142,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1422 91),Z5402,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2366,Z6973,Z2366,Z2366⟩,(R u121 Z3137 121)⟩,⟨⟨Z787,(R Z4759 u8 8),Z787,Z787⟩,⟨Z1552,(R (R Z5779 u36 36) u56 56),Z1552,Z1552⟩,⟨(R Z2485 u104 104),(R (R Z7122 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3271⟩,⟨⟨Z1032,(R Z4892 u8 8),Z1032,Z1032⟩,⟨Z1797,(R (R Z6126 u7 7) u71 71),Z1797,Z1797⟩,⟨Z2692,Z7432,Z2692,Z2692⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1098 21),(R (R Z5017 u36 36) u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1885 37),(R (R Z6159 u7 7) u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,Z7483,Z2758,Z2758⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3833,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1246,Z5324,Z1246,Z1246⟩,⟨(R u44 Z2227 44),Z6823,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z698 74),Z4303,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨Z2409,(R Z7012 u104 104),Z2409,Z2409⟩,Z3188⟩,⟨⟨Z821,(R Z4796 u8 8),Z821,Z821⟩,⟨(R u91 Z1598 91),(R Z5863 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2581 98),(R (R Z7159 u7 7) u71 71),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1114 18),Z5085,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1940 101),Z6510,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2802,Z7674,Z2802,Z2802⟩⟩,⟨⟨(R u27 Z522 27),Z3879,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1345 74),Z5352,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2285 37),Z6879,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z714 74),Z4546,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1516,(R Z5568 u56 56),Z1516,Z1516⟩,⟨Z2433,(R (R (R Z7060 u7 7) u71 71) u104 104),Z2433,Z2433⟩,Z3207⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z4822 u8 8) u56 56),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1646,(R Z5998 u104 104),Z1646,Z1646⟩,⟨Z2633,Z7301,Z2633,Z2633⟩,Z3351⟩⟩,⟨⟨⟨Z186,Z3694,Z186,Z186⟩,⟨(R u21 Z1161 21),(R Z5123 u56 56),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6670,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2855,Z7782,Z2855,Z2855⟩⟩,⟨⟨Z596,(R Z4002 u8 8),Z596,Z596⟩,⟨(R u91 Z1391 91),Z5382,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,Z6921,Z2339,Z2339⟩,Z3100⟩,⟨⟨Z763,(R Z4733 u8 8),Z763,Z763⟩,⟨Z1540,Z5735,Z1540,Z1540⟩,⟨Z2449,(R (R Z7081 u7 7) u71 71),Z2449,Z2449⟩,Z3247⟩,⟨⟨(R u18 Z993 18),(R Z4856 u8 8),(R u18 Z993 18),(R u18 Z993 18)⟩,⟨(R u98 Z1752 98),(R Z6070 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2675,(R Z7376 u104 104),Z2675,Z2675⟩,Z3447⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3786,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1223 u56 56),Z5176,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u98 (R u74 Z2161 74) 98),(R (R Z6742 u7 7) u71 71),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨(R Z2910 u104 104),Z7833,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z668,(R Z4174 u56 56),Z668,Z668⟩,⟨(R u91 Z1426 91),(R Z5412 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,Z6979,Z2371,Z2371⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z799 u8 8),(R Z4763 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),(R Z5792 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R (R Z7126 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3280⟩,⟨⟨(R Z1036 u82 82),(R (R Z4900 u8 8) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1811,(R (R Z6134 u7 7) u71 71),Z1811,Z1811⟩,⟨Z2698,Z7442,Z2698,Z2698⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3593,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R Z5043 u56 56),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1892 101),(R (R Z6164 u7 7) u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2778 u38 38),(R Z7652 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z488 74),Z3841,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1252,Z5333,Z1252,Z1252⟩,⟨(R u44 Z2235 44),Z6837,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z702 74),(R Z4354 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,(R Z5471 u36 36),Z1504,Z1504⟩,⟨Z2415,Z7024,Z2415,Z2415⟩,Z3195⟩,⟨⟨Z826,(R Z4800 u8 8),Z826,Z826⟩,⟨Z1622,Z5956,Z1622,Z1622⟩,⟨Z2597,(R (R Z7163 u7 7) u71 71),Z2597,Z2597⟩,Z3309⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨Z1137,Z5091,Z1137,Z1137⟩,⟨(R u37 Z1960 37),Z6528,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z7683,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z5360,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R (R Z6889 u7 7) u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z721,(R Z4582 u36 36),Z721,Z721⟩,⟨Z1520,Z5596,Z1520,Z1520⟩,⟨Z2437,(R (R Z7065 u7 7) u71 71),Z2437,Z2437⟩,Z3211⟩,⟨⟨(R u91 Z964 91),(R Z4832 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,Z6016,Z1650,Z1650⟩,⟨Z2644,(R Z7335 u104 104),Z2644,Z2644⟩,Z3357⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3742,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1183,Z5140,Z1183,Z1183⟩,⟨(R u121 Z2096 121),(R (R Z6713 u7 7) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2886,Z7789,Z2886,Z2886⟩⟩,⟨⟨Z608,(R Z4018 u8 8),Z608,Z608⟩,⟨(R u27 Z1397 27),Z5390,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),Z6928,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3105⟩,⟨⟨(R Z775 u71 71),(R (R Z4741 u8 8) u36 36),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1544,(R Z5761 u36 36),Z1544,Z1544⟩,⟨(R u44 Z2453 44),(R (R Z7112 u7 7) u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3259⟩,⟨⟨(R u18 Z1004 18),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z6105 u7 7) u71 71),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2681,Z7389,Z2681,Z2681⟩,Z3469⟩⟩,⟨⟨⟨Z391,Z3799,Z391,Z391⟩,⟨Z1228,(R Z5189 u56 56),Z1228,Z1228⟩,⟨(R u44 Z2175 44),(R (R Z6746 u7 7) u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z7844,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z673,(R Z4239 u56 56),Z673,Z673⟩,⟨(R u91 Z1430 91),Z5417,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z6988,Z2378,Z2378⟩,Z3158⟩,⟨⟨(R Z803 u8 8),(R (R Z4774 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),(R Z5824 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),(R (R Z7140 u7 7) u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3291⟩,⟨⟨Z1040,Z4910,Z1040,Z1040⟩,⟨(R Z1815 u97 97),(R (R (R Z6138 u7 7) u71 71) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2706 37),(R Z7462 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4957,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u98 Z1860 98),(R (R Z6150 u7 7) u71 71),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7476,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3816,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1239,Z5313,Z1239,Z1239⟩,⟨Z2214,Z6773,Z2214,Z2214⟩,(R u121 Z2940 121)⟩,⟨⟨Z681,Z4267,Z681,Z681⟩,⟨Z1477,Z5441,Z1477,Z1477⟩,⟨Z2388,Z7004,Z2388,Z2388⟩,Z3174⟩,⟨⟨Z811,(R Z4787 u8 8),Z811,Z811⟩,⟨(R u91 Z1584 91),Z5844,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u18 Z2556 18),(R (R (R Z7146 u7 7) u71 71) u104 104),(R u18 Z2556 18),(R u18 Z2556 18)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z1107 18),Z5072,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1901 101),Z6458,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,Z7658,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z504 74),Z3861,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5341,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6869,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z707,(R Z4498 u56 56),Z707,Z707⟩,⟨Z1509,(R Z5490 u56 56),Z1509,Z1509⟩,⟨Z2421,Z7032,Z2421,Z2421⟩,Z3200⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4807 u8 8),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1629,Z5984,Z1629,Z1629⟩,⟨Z2619,(R (R Z7168 u7 7) u71 71),Z2619,Z2619⟩,Z3314⟩⟩,⟨⟨⟨Z172,Z3665,Z172,Z172⟩,⟨(R Z1145 u85 85),Z5100,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1995 101),(R Z6614 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2830 u56 56),Z7728,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u44 Z574 44),Z3891,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1383 91),(R Z5369 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R (R Z6896 u7 7) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z740,Z4670,Z740,Z740⟩,⟨Z1530,Z5657,Z1530,Z1530⟩,⟨(R u44 Z2442 44),(R (R Z7073 u7 7) u71 71),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3233⟩,⟨⟨(R u91 Z977 91),(R (R Z4845 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,(R (R Z6031 u7 7) u71 71),Z1655,Z1655⟩,⟨Z2656,Z7341,Z2656,Z2656⟩,Z3376⟩⟩,⟨⟨⟨Z247,Z3749,Z247,Z247⟩,⟨(R Z1199 u71 71),(R Z5150 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2117,Z6729,Z2117,Z2117⟩,⟨Z2894,(R Z7804 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z640 u5 5),(R Z4046 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1403 27),(R Z5399 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,Z6940,Z2358,Z2358⟩,(R u57 Z3118 57)⟩,⟨⟨Z781,(R Z4755 u8 8),Z781,Z781⟩,⟨Z1549,(R Z5772 u36 36),Z1549,Z1549⟩,⟨Z2477,(R (R Z7117 u7 7) u71 71),Z2477,Z2477⟩,Z3265⟩,⟨⟨Z1021,(R Z4887 u8 8),Z1021,Z1021⟩,⟨(R Z1788 u36 36),(R (R Z6112 u7 7) u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2689,Z7429,Z2689,Z2689⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨(R u37 Z1880 37),(R (R Z6156 u7 7) u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),Z7480,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z406,Z3824,Z406,Z406⟩,⟨Z1243,Z5320,Z1243,Z1243⟩,⟨(R Z2221 u108 108),Z6787,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z691,Z4287,Z691,Z691⟩,⟨Z1496,(R Z5454 u36 36),Z1496,Z1496⟩,⟨Z2403,Z7008,Z2403,Z2403⟩,Z3181⟩,⟨⟨Z818,(R Z4793 u8 8),Z818,Z818⟩,⟨(R u91 Z1591 91),Z5851,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2573 98),(R (R (R Z7150 u7 7) u71 71) u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,Z5081,Z1111,Z1111⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6472,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2797,(R Z7664 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3874,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1307,Z5349,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z6874,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z711,(R Z4538 u56 56),Z711,Z711⟩,⟨Z1513,(R Z5504 u56 56),Z1513,Z1513⟩,⟨Z2430,(R (R Z7056 u7 7) u71 71),Z2430,Z2430⟩,Z3204⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R Z4812 u8 8),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1641,Z5988,Z1641,Z1641⟩,⟨Z2627,(R (R Z7172 u7 7) u71 71),Z2627,Z2627⟩,Z3326⟩⟩,⟨⟨⟨Z176,Z3690,Z176,Z176⟩,⟨(R u21 Z1149 21),(R Z5111 u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6626 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2840,(R Z7773 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z586 u10 10),(R Z3986 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1388 91),(R Z5375 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,(R (R Z6900 u7 7) u71 71),Z2329,Z2329⟩,Z3093⟩,⟨⟨Z754,(R Z4714 u56 56),Z754,Z754⟩,⟨Z1536,Z5690,Z1536,Z1536⟩,⟨(R u44 Z2446 44),(R (R Z7078 u7 7) u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3240⟩,⟨⟨Z985,(R Z4852 u8 8),Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6065,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7371 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3754,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1203,Z5171,Z1203,Z1203⟩,⟨(R u74 Z2150 74),(R (R Z6737 u7 7) u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z2906 u104 104),(R Z7810 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z647,(R Z4150 u36 36),Z647,Z647⟩,⟨(R u91 Z1423 91),(R Z5404 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,(R Z6974 u104 104),Z2367,Z2367⟩,(R u121 Z3138 121)⟩,⟨⟨Z789,(R Z4760 u8 8),Z789,Z789⟩,⟨Z1553,(R (R Z5783 u36 36) u56 56),Z1553,Z1553⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7123 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3274⟩,⟨⟨Z1033,(R Z4895 u8 8),Z1033,Z1033⟩,⟨Z1799,(R (R Z6127 u7 7) u71 71),Z1799,Z1799⟩,⟨Z2693,Z7435,Z2693,Z2693⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1099 21),(R Z5018 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6160 u7 7) u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7484,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3835,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1248,Z5325,Z1248,Z1248⟩,⟨(R u44 Z2229 44),Z6825,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z699,Z4307,Z699,Z699⟩,⟨Z1501,(R Z5466 u36 36),Z1501,Z1501⟩,⟨Z2411,(R Z7014 u104 104),Z2411,Z2411⟩,Z3192⟩,⟨⟨Z822,(R Z4797 u8 8),Z822,Z822⟩,⟨Z1606,(R Z5869 u56 56),Z1606,Z1606⟩,⟨(R u98 Z2584 98),(R (R Z7160 u7 7) u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1115,Z5086,Z1115,Z1115⟩,⟨(R u101 Z1941 101),Z6512,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2803,Z7675,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z541 91),Z3880,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1355 u82 82),Z5356,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2287 37),Z6882,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z715 74),Z4550,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1517,(R Z5582 u56 56),Z1517,Z1517⟩,⟨Z2434,(R (R Z7062 u7 7) u71 71),Z2434,Z2434⟩,Z3208⟩,⟨⟨(R u27 Z941 27),(R Z4826 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z6006,Z1647,Z1647⟩,⟨Z2639,Z7303,Z2639,Z2639⟩,Z3352⟩⟩,⟨⟨⟨Z187,Z3696,Z187,Z187⟩,⟨(R u21 Z1163 21),Z5127,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6676,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2856,Z7784,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z602 74),(R Z4006 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1392 91),Z5383,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,Z6923,Z2341,Z2341⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z771 u71 71),(R Z4735 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1541,(R Z5747 u56 56),Z1541,Z1541⟩,⟨Z2450,(R (R Z7107 u7 7) u71 71),Z2450,Z2450⟩,Z3251⟩,⟨⟨Z999,(R Z4857 u8 8),Z999,Z999⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6072 u104 104),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2676,Z7384,Z2676,Z2676⟩,Z3451⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3789,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5177,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u74 Z2162 74),(R (R Z6743 u7 7) u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R Z2911 u104 104),Z7836,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨(R u91 Z1427 91),(R Z5413 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z6980,Z2374,Z2374⟩,(R u121 Z3149 121)⟩,⟨⟨Z800,(R (R Z4764 u8 8) u56 56),Z800,Z800⟩,⟨(R u27 Z1560 27),(R Z5811 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),(R (R Z7127 u7 7) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3283⟩,⟨⟨(R Z1037 u82 82),(R Z4901 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1812 u97 97),(R (R Z6135 u7 7) u71 71),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2699,(R Z7453 u104 104),Z2699,Z2699⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1103 21),(R Z5051 u56 56),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1893 101),(R (R Z6166 u7 7) u71 71),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7654,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z489 74),Z3854,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1253,(R Z5336 u56 56),Z1253,Z1253⟩,⟨(R u44 Z2236 44),Z6850,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z703 74),Z4359,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1505,(R Z5477 u56 56),Z1505,Z1505⟩,⟨Z2416,Z7025,Z2416,Z2416⟩,Z3196⟩,⟨⟨Z827,(R Z4801 u8 8),Z827,Z827⟩,⟨Z1623,(R (R Z5957 u7 7) u71 71),Z1623,Z1623⟩,⟨Z2600,(R (R Z7164 u7 7) u71 71),Z2600,Z2600⟩,Z3310⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3649,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1141,(R Z5092 u36 36),Z1141,Z1141⟩,⟨(R u37 Z1961 37),(R Z6572 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2817,Z7685,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z557 91),Z3884,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5361,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R (R Z6890 u7 7) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z724,(R Z4658 u56 56),Z724,Z724⟩,⟨Z1522,Z5602,Z1522,Z1522⟩,⟨Z2438,(R (R Z7066 u7 7) u71 71),Z2438,Z2438⟩,Z3214⟩,⟨⟨(R u91 Z967 91),(R (R Z4834 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,Z6020,Z1651,Z1651⟩,⟨Z2645,Z7337,Z2645,Z2645⟩,Z3359⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3743,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5141,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),Z6719,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,Z7790,Z2887,Z2887⟩⟩,⟨⟨(R Z616 u108 108),(R Z4022 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1398 27),Z5391,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),Z6929,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z776 u71 71),(R Z4748 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1545,(R (R Z5764 u36 36) u56 56),Z1545,Z1545⟩,⟨Z2455,(R (R Z7113 u7 7) u71 71),Z2455,Z2455⟩,Z3260⟩,⟨⟨(R u18 Z1005 18),(R (R Z4879 u8 8) u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R Z6106 u7 7) u71 71),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2682,Z7390,Z2682,Z2682⟩,Z3470⟩⟩,⟨⟨⟨Z393,Z3810,Z393,Z393⟩,⟨Z1230,(R Z5204 u56 56),Z1230,Z1230⟩,⟨(R u44 Z2179 44),(R (R Z6747 u7 7) u71 71),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2933 121),Z7845,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z674,Z4242,Z674,Z674⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨Z2379,Z6989,Z2379,Z2379⟩,Z3161⟩,⟨⟨Z805,(R Z4777 u8 8),Z805,Z805⟩,⟨(R u27 Z1570 27),(R Z5828 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2537 u97 97),(R (R Z7141 u7 7) u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3292⟩,⟨⟨(R Z1041 u82 82),Z4914,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1817 u97 97),(R (R (R Z6139 u7 7) u71 71) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u37 Z2708 37),(R Z7463 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z4962 u56 56),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6153 u7 7) u71 71),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2729 101),Z7477,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3817,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1240,Z5314,Z1240,Z1240⟩,⟨(R Z2217 u108 108),Z6774,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z685,Z4271,Z685,Z685⟩,⟨Z1483,Z5443,Z1483,Z1483⟩,⟨Z2389,Z7005,Z2389,Z2389⟩,Z3175⟩,⟨⟨Z812,(R Z4788 u8 8),Z812,Z812⟩,⟨(R u91 Z1585 91),(R Z5847 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u18 Z2559 18),(R (R (R Z7147 u7 7) u71 71) u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1108 18),Z5075,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1902 101),Z6460,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2790,(R Z7661 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3866,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5345,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6870,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z708 74),Z4502,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1510,Z5491,Z1510,Z1510⟩,⟨Z2424,Z7034,Z2424,Z2424⟩,Z3201⟩,⟨⟨(R u18 Z894 18),(R (R Z4809 u8 8) u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1631,Z5985,Z1631,Z1631⟩,⟨Z2621,(R (R Z7169 u7 7) u71 71),Z2621,Z2621⟩,Z3315⟩⟩,⟨⟨⟨Z173,Z3668,Z173,Z173⟩,⟨(R (R Z1146 u82 82) u85 85),Z5103,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1996 101),(R Z6616 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2833,(R Z7770 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u44 Z583 44),(R Z3974 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1384 91),Z5370,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R (R Z6897 u7 7) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z749 u7 7),Z4698,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1531,(R Z5659 u56 56),Z1531,Z1531⟩,⟨Z2443,(R (R (R Z7074 u7 7) u71 71) u104 104),Z2443,Z2443⟩,Z3234⟩,⟨⟨(R u91 Z979 91),(R Z4847 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,(R (R Z6032 u7 7) u71 71),Z1656,Z1656⟩,⟨Z2662,Z7347,Z2662,Z2662⟩,Z3378⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3750,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z5153 u36 36) u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2118 44),(R (R Z6732 u7 7) u71 71),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2898,(R Z7807 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R Z642 u5 5),(R Z4107 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1404 27),Z5400,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z6942,Z2361,Z2361⟩,(R u121 Z3132 121)⟩,⟨⟨Z783,(R Z4757 u8 8),Z783,Z783⟩,⟨Z1550,(R Z5773 u36 36),Z1550,Z1550⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7119 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3268⟩,⟨⟨Z1022,(R Z4888 u8 8),Z1022,Z1022⟩,⟨(R Z1789 u36 36),(R (R Z6122 u7 7) u71 71),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2690,Z7430,Z2690,Z2690⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3574,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R Z5013 u36 36),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u37 Z1882 37),(R (R Z6157 u7 7) u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2740 101),Z7481,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3825,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1244,Z5321,Z1244,Z1244⟩,⟨(R u44 Z2224 44),Z6788,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z694 u10 10),(R Z4298 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1498 u85 85),Z5458,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,(R Z7010 u104 104),Z2404,Z2404⟩,Z3186⟩,⟨⟨Z819,(R Z4794 u8 8),Z819,Z819⟩,⟨(R u91 Z1592 91),(R Z5853 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2578,(R (R (R Z7151 u7 7) u71 71) u104 104),Z2578,Z2578⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1112 18),Z5082,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6480,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2800,(R Z7665 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3875,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u18 Z1318 18),Z5350,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u37 Z2281 37),Z6877,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z712,(R Z4539 u56 56),Z712,Z712⟩,⟨Z1514,(R Z5505 u56 56),Z1514,Z1514⟩,⟨Z2431,(R (R Z7057 u7 7) u71 71),Z2431,Z2431⟩,Z3205⟩,⟨⟨(R u18 (R Z905 u17 17) 18),(R Z4813 u8 8),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1642,Z5994,Z1642,Z1642⟩,⟨Z2630,Z7296,Z2630,Z2630⟩,Z3339⟩⟩,⟨⟨⟨Z177,Z3691,Z177,Z177⟩,⟨(R u21 Z1150 21),Z5115,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6628 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2853,(R Z7774 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z592 74),(R Z3990 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1389 91),(R Z5376 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2332,Z6917,Z2332,Z2332⟩,Z3096⟩,⟨⟨Z757,(R Z4718 u56 56),Z757,Z757⟩,⟨Z1537,(R (R Z5713 u36 36) u56 56),Z1537,Z1537⟩,⟨(R u44 Z2447 44),(R (R Z7079 u7 7) u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3245⟩,⟨⟨Z989,(R Z4853 u8 8),Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6067,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7373 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3443⟩⟩,⟨⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1206,(R Z5174 u56 56),Z1206,Z1206⟩,⟨(R u98 (R u74 Z2152 74) 98),(R (R Z6739 u7 7) u71 71),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨(R Z2908 u104 104),(R Z7811 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,⟨(R u91 Z1424 91),Z5405,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,Z6976,Z2368,Z2368⟩,(R u121 Z3142 121)⟩,⟨⟨Z793,(R Z4761 u8 8),Z793,Z793⟩,⟨(R u27 Z1554 27),(R (R Z5784 u36 36) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7124 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3276⟩,⟨⟨Z1034,(R (R Z4898 u8 8) u56 56),Z1034,Z1034⟩,⟨Z1800,(R (R Z6128 u7 7) u71 71),Z1800,Z1800⟩,⟨Z2695,Z7438,Z2695,Z2695⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R Z5032 u56 56),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1889 101),(R (R Z6161 u7 7) u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7486,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3837,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1249,Z5326,Z1249,Z1249⟩,⟨(R u44 Z2230 44),Z6827,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z700,Z4322,Z700,Z700⟩,⟨Z1502,(R (R Z5469 u36 36) u56 56),Z1502,Z1502⟩,⟨Z2413,(R Z7015 u104 104),Z2413,Z2413⟩,Z3193⟩,⟨⟨Z823,(R Z4798 u8 8),Z823,Z823⟩,⟨Z1620,(R Z5870 u56 56),Z1620,Z1620⟩,⟨(R Z2589 u82 82),(R (R Z7161 u7 7) u71 71),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1135,Z5089,Z1135,Z1135⟩,⟨Z1958,Z6518,Z1958,Z1958⟩,⟨Z2804,Z7678,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z544 91),Z3881,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),Z5357,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),(R (R Z6885 u7 7) u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z716 74),(R (R Z4574 u36 36) u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1518,Z5587,Z1518,Z1518⟩,⟨Z2435,(R (R Z7063 u7 7) u71 71),Z2435,Z2435⟩,Z3209⟩,⟨⟨(R u27 Z945 27),(R Z4827 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z6008,Z1648,Z1648⟩,⟨Z2641,Z7304,Z2641,Z2641⟩,Z3353⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3719,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1173 u7 7),(R Z5134 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6693,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2857,Z7785,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4010 u8 8) u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1393 91),(R Z5386 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R Z6924 u104 104),Z2345,Z2345⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z772 u71 71),(R Z4736 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1542,(R Z5748 u56 56),Z1542,Z1542⟩,⟨Z2451,(R (R Z7109 u7 7) u71 71),Z2451,Z2451⟩,Z3257⟩,⟨⟨(R u18 Z1001 18),(R Z4858 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6078,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2677,Z7385,Z2677,Z2677⟩,Z3452⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3794,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5187 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R (R Z6744 u7 7) u71 71),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨(R u57 Z2929 57),Z7838,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z670,Z4210,Z670,Z670⟩,⟨(R u91 Z1428 91),Z5415,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6983,Z2376,Z2376⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z801 u8 8),(R Z4765 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),(R Z5813 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2523 121),(R (R (R Z7137 u7 7) u71 71) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z1038 u82 82),(R Z4902 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1813 u97 97),(R (R Z6136 u7 7) u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2700,Z7455,Z2700,Z2700⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3599,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 Z1104 21),(R Z5053 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1895 101),Z6246,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2783,Z7655,Z2783,Z2783⟩⟩,⟨⟨(R u74 Z497 74),Z3858,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5338,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2239 44),Z6851,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z704 74),(R Z4406 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1506,Z5478,Z1506,Z1506⟩,⟨Z2417,Z7026,Z2417,Z2417⟩,Z3197⟩,⟨⟨Z828,(R Z4802 u8 8),Z828,Z828⟩,⟨Z1624,(R (R Z5958 u7 7) u71 71),Z1624,Z1624⟩,⟨Z2604,(R (R Z7165 u7 7) u71 71),Z2604,Z2604⟩,Z3311⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3651,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5095,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1969 37),Z6584,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2819,Z7702,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z558 91),Z3886,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z5362,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),(R (R Z6892 u7 7) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z725,(R Z4659 u56 56),Z725,Z725⟩,⟨Z1524,(R Z5604 u56 56),Z1524,Z1524⟩,⟨Z2439,(R (R Z7067 u7 7) u71 71),Z2439,Z2439⟩,Z3219⟩,⟨⟨(R u91 Z970 91),(R Z4836 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,Z6022,Z1652,Z1652⟩,⟨Z2647,Z7338,Z2647,Z2647⟩,Z3372⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3745,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1196 u85 85),Z5142,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),Z6725,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2889,Z7792,Z2889,Z2889⟩⟩,⟨⟨Z618,(R (R Z4034 u8 8) u56 56),Z618,Z618⟩,⟨(R u27 Z1399 27),(R Z5393 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),Z6931,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨Z777,(R Z4751 u8 8),Z777,Z777⟩,⟨Z1546,(R Z5765 u36 36),Z1546,Z1546⟩,⟨Z2464,(R (R Z7114 u7 7) u71 71),Z2464,Z2464⟩,Z3262⟩,⟨⟨Z1007,(R Z4880 u8 8),Z1007,Z1007⟩,⟨Z1765,(R (R Z6108 u7 7) u71 71),Z1765,Z1765⟩,⟨Z2685,Z7394,Z2685,Z2685⟩,Z3471⟩⟩,⟨⟨⟨Z396,Z3811,Z396,Z396⟩,⟨Z1233,Z5206,Z1233,Z1233⟩,⟨Z2181,Z6764,Z2181,Z2181⟩,⟨(R u121 Z2934 121),Z7846,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z675,Z4246,Z675,Z675⟩,⟨(R u21 Z1455 21),Z5432,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2380,Z6990,Z2380,Z2380⟩,Z3166⟩,⟨⟨Z806,(R Z4781 u8 8),Z806,Z806⟩,⟨(R u27 Z1571 27),(R Z5832 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R (R Z7142 u7 7) u71 71),Z2541,Z2541⟩,Z3293⟩,⟨⟨(R u21 Z1044 21),(R Z4917 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u98 Z1847 98),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7467 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4963,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1878 37),(R (R Z6154 u7 7) u71 71),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2732 101),Z7478,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3820,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1241,Z5315,Z1241,Z1241⟩,⟨(R Z2219 u108 108),Z6775,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z686,(R Z4274 u36 36),Z686,Z686⟩,⟨(R Z1494 u85 85),(R Z5450 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,Z7006,Z2392,Z2392⟩,Z3178⟩,⟨⟨Z814,(R (R Z4789 u8 8) u36 36),Z814,Z814⟩,⟨(R u91 Z1586 91),(R Z5848 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,(R (R (R Z7148 u7 7) u71 71) u104 104),Z2568,Z2568⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,Z5076,Z1109,Z1109⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z6462 u104 104),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2792,(R Z7662 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3868,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5346,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6872,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z709 74),Z4506,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1511,Z5500,Z1511,Z1511⟩,⟨Z2427,Z7035,Z2427,Z2427⟩,Z3202⟩,⟨⟨(R u18 Z896 18),(R Z4810 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1634,Z5986,Z1634,Z1634⟩,⟨Z2623,(R (R Z7170 u7 7) u71 71),Z2623,Z2623⟩,Z3316⟩⟩,⟨⟨⟨Z174,Z3670,Z174,Z174⟩,⟨(R Z1147 u82 82),Z5104,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1998 101),(R Z6618 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2834,(R Z7771 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u44 Z584 44),(R Z3978 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1385 91),Z5371,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R (R Z6898 u7 7) u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u44 Z3069 44)⟩,⟨⟨Z751,(R Z4710 u56 56),Z751,Z751⟩,⟨Z1533,Z5661,Z1533,Z1533⟩,⟨Z2444,(R (R Z7076 u7 7) u71 71),Z2444,Z2444⟩,Z3236⟩,⟨⟨(R u91 Z980 91),(R Z4850 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z6056,Z1657,Z1657⟩,⟨(R (R Z2668 u36 36) u56 56),Z7351,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3380⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3752,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1201,Z5165,Z1201,Z1201⟩,⟨(R u44 Z2129 44),(R (R Z6733 u7 7) u71 71),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2900,(R Z7808 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R Z643 u5 5),Z4114,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1421 91),Z5401,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,Z6943,Z2362,Z2362⟩,(R u121 Z3136 121)⟩,⟨⟨Z784,(R (R Z4758 u8 8) u36 36),Z784,Z784⟩,⟨Z1551,(R (R Z5775 u36 36) u56 56),Z1551,Z1551⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7120 u7 7) u71 71) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3270⟩,⟨⟨Z1025,(R Z4891 u8 8),Z1025,Z1025⟩,⟨Z1791,(R (R Z6124 u7 7) u71 71),Z1791,Z1791⟩,⟨Z2691,Z7431,Z2691,Z2691⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1097 21),(R Z5014 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1883 37),(R (R Z6158 u7 7) u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2753,Z7482,Z2753,Z2753⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3830,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1245,(R Z5323 u56 56),Z1245,Z1245⟩,⟨(R u44 Z2226 44),(R Z6821 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z697 u10 10),(R Z4299 u56 56),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1499 u85 85),(R Z5460 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R Z7011 u104 104),Z2406,Z2406⟩,Z3187⟩,⟨⟨Z820,(R (R Z4795 u8 8) u56 56),Z820,Z820⟩,⟨(R u91 Z1597 91),(R Z5857 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2579 98),(R (R Z7158 u7 7) u71 71),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1113 18),(R Z5084 u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1939 101),Z6484,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2801,Z7673,Z2801,Z2801⟩⟩,⟨⟨(R u27 Z518 27),Z3876,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1330 u10 10),Z5351,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2284 37),Z6878,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z713,Z4542,Z713,Z713⟩,⟨Z1515,Z5535,Z1515,Z1515⟩,⟨Z2432,(R (R Z7059 u7 7) u71 71),Z2432,Z2432⟩,Z3206⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R Z4820 u8 8),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1643,Z5996,Z1643,Z1643⟩,⟨Z2632,(R Z7299 u104 104),Z2632,Z2632⟩,Z3341⟩⟩,⟨⟨⟨Z185,Z3692,Z185,Z185⟩,⟨(R u21 Z1152 21),Z5116,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6666,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2854,(R Z7775 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z593 74),(R Z3998 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1390 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2333,Z6920,Z2333,Z2333⟩,(R Z3099 u108 108)⟩,⟨⟨Z760,Z4726,Z760,Z760⟩,⟨Z1539,(R Z5734 u56 56),Z1539,Z1539⟩,⟨(R u44 Z2448 44),(R (R Z7080 u7 7) u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3246⟩,⟨⟨(R u18 Z992 18),(R (R Z4855 u8 8) u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6068,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2674,(R Z7375 u104 104),Z2674,Z2674⟩,Z3446⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3763,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1212,Z5175,Z1212,Z1212⟩,⟨(R u98 Z2160 98),(R (R (R Z6740 u7 7) u71 71) u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2909 u104 104),(R Z7814 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z666,Z4163,Z666,Z666⟩,⟨(R u91 Z1425 91),(R Z5408 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2369,Z6978,Z2369,Z2369⟩,(R u121 Z3143 121)⟩,⟨⟨Z796,(R Z4762 u8 8),Z796,Z796⟩,⟨(R u27 Z1558 27),(R (R Z5785 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),(R (R Z7125 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3277⟩,⟨⟨Z1035,(R (R Z4899 u8 8) u56 56),Z1035,Z1035⟩,⟨Z1801,(R (R Z6133 u7 7) u71 71),Z1801,Z1801⟩,⟨Z2696,Z7440,Z2696,Z2696⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R Z5038 u56 56),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1891 101),(R (R Z6162 u7 7) u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7640,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3839,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1251,Z5327,Z1251,Z1251⟩,⟨(R u44 Z2233 44),Z6835,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z701,Z4326,Z701,Z701⟩,⟨Z1503,(R Z5470 u36 36),Z1503,Z1503⟩,⟨Z2414,Z7023,Z2414,Z2414⟩,Z3194⟩,⟨⟨Z824,(R Z4799 u8 8),Z824,Z824⟩,⟨Z1621,(R Z5871 u56 56),Z1621,Z1621⟩,⟨Z2594,(R (R Z7162 u7 7) u71 71),Z2594,Z2594⟩,Z3308⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3645,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1136,Z5090,Z1136,Z1136⟩,⟨(R u37 Z1959 37),Z6526,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z7680,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z548 91),Z3882,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R Z5359 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),(R (R Z6886 u7 7) u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z717,(R (R Z4575 u36 36) u56 56),Z717,Z717⟩,⟨Z1519,(R Z5594 u56 56),Z1519,Z1519⟩,⟨(R u44 Z2436 44),(R (R Z7064 u7 7) u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3210⟩,⟨⟨(R u27 Z954 27),(R Z4831 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z6014,Z1649,Z1649⟩,⟨Z2642,Z7334,Z2642,Z2642⟩,Z3355⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3727,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1181,Z5136,Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z6698,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2858,Z7787,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z605 74),(R Z4014 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1395 27),Z5387,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z6926,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z774 u71 71),(R Z4740 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1543,(R Z5749 u56 56),Z1543,Z1543⟩,⟨(R u44 Z2452 44),(R (R (R Z7110 u7 7) u71 71) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3258⟩,⟨⟨(R u18 Z1002 18),(R (R Z4861 u8 8) u36 36),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6094,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2680,Z7387,Z2680,Z2680⟩,Z3465⟩⟩,⟨⟨⟨Z390,Z3795,Z390,Z390⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5188 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2170,(R (R Z6745 u7 7) u71 71),Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z7840,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z4226,Z671,Z671⟩,⟨(R u91 Z1429 91),Z5416,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z6986,Z2377,Z2377⟩,Z3155⟩,⟨⟨(R Z802 u8 8),(R Z4767 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5819 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R (R Z7139 u7 7) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z1039 u82 82),(R Z4903 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1814 u97 97),(R (R (R Z6137 u7 7) u71 71) u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u37 Z2703 37),Z7459,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3602,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u21 Z1105 21),Z5065,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1896 101),Z6250,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,Z7656,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z498 74),Z3859,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5339,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),(R Z6859 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z705,Z4470,Z705,Z705⟩,⟨Z1507,(R Z5484 u56 56),Z1507,Z1507⟩,⟨Z2418,Z7027,Z2418,Z2418⟩,Z3198⟩,⟨⟨Z829,(R (R Z4803 u8 8) u36 36),Z829,Z829⟩,⟨Z1626,(R (R Z5959 u7 7) u71 71),Z1626,Z1626⟩,⟨Z2616,(R (R Z7166 u7 7) u71 71),Z2616,Z2616⟩,Z3312⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3661,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z5098 u56 56),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1970 37),Z6588,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2827 u56 56),Z7703,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z565,Z3888,Z565,Z565⟩,⟨(R u91 Z1381 91),Z5366,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z727,Z4662,Z727,Z727⟩,⟨Z1526,Z5606,Z1526,Z1526⟩,⟨(R u44 Z2440 44),(R (R Z7070 u7 7) u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3221⟩,⟨⟨(R u91 Z971 91),(R Z4838 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,(R (R Z6029 u7 7) u71 71),Z1653,Z1653⟩,⟨Z2649,Z7339,Z2649,Z2649⟩,Z3373⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3746,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5144 u56 56),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2109 121),Z6727,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2890,Z7795,Z2890,Z2890⟩⟩,⟨⟨Z621,(R Z4038 u8 8),Z621,Z621⟩,⟨(R u27 Z1400 27),Z5394,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),Z6935,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z778,(R Z4752 u8 8),Z778,Z778⟩,⟨Z1547,(R (R Z5770 u36 36) u56 56),Z1547,Z1547⟩,⟨Z2465,(R (R Z7115 u7 7) u71 71),Z2465,Z2465⟩,Z3263⟩,⟨⟨Z1008,(R (R Z4885 u8 8) u56 56),Z1008,Z1008⟩,⟨(R Z1786 u36 36),(R (R Z6109 u7 7) u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2686,(R Z7426 u104 104),Z2686,Z2686⟩,Z3472⟩⟩,⟨⟨⟨(R Z400 u71 71),Z3813,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1235,(R (R Z5273 u36 36) u56 56),Z1235,Z1235⟩,⟨Z2196,Z6767,Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z7850,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z679,Z4250,Z679,Z679⟩,⟨Z1470,Z5436,Z1470,Z1470⟩,⟨Z2381,(R Z7001 u104 104),Z2381,Z2381⟩,Z3172⟩,⟨⟨Z808,(R Z4784 u8 8),Z808,Z808⟩,⟨(R u27 Z1572 27),(R Z5839 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u18 Z2548 18),(R (R Z7143 u7 7) u71 71),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3294⟩,⟨⟨(R u21 Z1051 21),(R Z4948 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u98 Z1848 98),(R (R Z6146 u7 7) u71 71),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u37 Z2712 37),Z7474,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30916 ok30916)
