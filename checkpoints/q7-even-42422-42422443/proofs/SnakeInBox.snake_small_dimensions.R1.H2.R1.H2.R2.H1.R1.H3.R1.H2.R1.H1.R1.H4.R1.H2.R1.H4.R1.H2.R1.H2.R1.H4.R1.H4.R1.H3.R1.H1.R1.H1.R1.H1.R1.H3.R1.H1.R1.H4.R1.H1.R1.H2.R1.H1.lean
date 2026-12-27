import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s23024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021520621748288) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 1144040762612105318) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846151899) (lf 120959433146436) (lf 16846151899) (lf 16846151899)) (lf 17114833147)) (node (node (lf 7379454317793297612932) (lf 131954818351128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1548349) (lf 8781713103371979554824) (lf 1548349) (lf 1548349)) (lf 1876069) (lf 141304359002353)) (node (node (lf 8043618172539877081226) (lf 1026943870946803742) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1056833) (lf 107761669537806) (lf 1056833) (lf 1056833)) (lf 128108608659657) (lf 3408249)) (node (node (lf 125905692565667) (lf 1080969475362652206) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302181903) (lf 122059079008326) (lf 5302181903) (lf 5302181903)) (lf 132507192058031) (lf 954870334661230632))) (node (node (node (lf 1138823) (lf 1117009268907638868) (lf 1138823) (lf 1138823)) (node (lf 11363716799950966136868) (lf 1080990369707769956) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 139103053766813) (lf 130856782774366) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672658419804)) (node (node (lf 351297264616030214) (lf 6641602571436743295004) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 68723570810925) (lf 84671790792716) (lf 68723570810925) (lf 68723570810925)) (lf 130307497681093) (lf 141303956119745)) (node (node (lf 121508719730829) (lf 123158725460008) (lf 121508719730829) (lf 121508719730829)) (node (lf 46184119418884) (lf 8560280120191559106574) (lf 46184119418884) (lf 46184119418884)) (lf 9150666052579048063144) (lf 878294296514854936)) (node (node (lf 3154452519) (lf 1008911881727377460) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 90170288537626) (lf 14430134419) (lf 14430134419)) (lf 140753663541484) (lf 954870334929666092))) (node (node (node (lf 4630814725) (lf 136354475368568) (lf 4630814725) (lf 4630814725)) (node (lf 1368215) (lf 130851011411976) (lf 1368215) (lf 1368215)) (node (lf 567505785623003166) (lf 8560280149878373056580) (lf 567505785623003166) (lf 567505785623003166)) (lf 139104664527037)) (node (node (lf 115459056910483) (lf 1080966175619760156) (lf 115459056910483) (lf 115459056910483)) (node (lf 139101174472861) (lf 7305757406889440149516) (lf 139101174472861) (lf 139101174472861)) (lf 9003056068993060733092) (lf 3375413)) (node (node (lf 122606218076303) (lf 6862999537914772619308) (lf 122606218076303) (lf 122606218076303)) (node (lf 7896134315035445444742) (lf 108862657576996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1126030764565946594) (lf 1144021517937393688)) (node (node (lf 7046766601) (lf 1144024268998164538) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 8117450182627737239578) (lf 1761367) (lf 1761367)) (lf 8121131061) (lf 1035935128356700206))) (node (node (node (lf 11208302727) (lf 138554572824700) (lf 11208302727) (lf 11208302727)) (node (lf 16711622837) (lf 140746616209416) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161129118) (lf 8781695136252470034526) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358887647)) (node (node (lf 3825410057) (lf 8486529180390187106332) (lf 3825410057) (lf 3825410057)) (node (lf 4228243487) (lf 120955809267726) (lf 4228243487) (lf 4228243487)) (lf 131407143526599) (lf 3375461)) (node (node (lf 11208532131) (lf 1117002670294368300) (lf 11208532131) (lf 11208532131)) (node (lf 1695939) (lf 107764756545596) (lf 1695939) (lf 1695939)) (lf 139104396091565) (lf 878294296917508126)) (node (node (lf 7315365933) (lf 1135030264285593664) (lf 7315365933) (lf 7315365933)) (node (lf 5839167513) (lf 7305757420083579682852) (lf 5839167513) (lf 5839167513)) (lf 16443416757) (lf 878307492936286266)))) (node (node (node (node (lf 548869) (lf 15034024131) (lf 548869) (lf 548869)) (node (lf 130853629116558) (lf 1144052857240010876) (lf 130853629116558) (lf 130853629116558)) (node (lf 9224371956933029675162) (lf 130855037943876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816747)) (node (node (lf 1155211) (lf 1026943870544150552) (lf 1155211) (lf 1155211)) (node (lf 68723839311931) (lf 7231763265011608305676) (lf 68723839311931) (lf 68723839311931)) (lf 59930430971941) (lf 141304358969537)) (node (node (lf 6241361947) (lf 1080958479843557416) (lf 6241361947) (lf 6241361947)) (node (lf 140750441922748) (lf 130851414065166) (lf 140750441922748) (lf 140750441922748)) (lf 132506789404841) (lf 3375485)) (node (node (lf 125905692598437) (lf 1144024268192858158) (lf 125905692598437) (lf 125905692598437)) (node (lf 14966972615) (lf 122060555403356) (lf 14966972615) (lf 14966972615)) (lf 140203773452463) (lf 1026927928699289640))) (node (node (node (lf 1335435) (lf 123159665205334) (lf 1335435) (lf 1335435)) (node (lf 134702859460773) (lf 9445363544462503018504) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053717661) (lf 130857722298476) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768237)) (node (node (lf 11745222791) (lf 9297933718055750565916) (lf 11745222791) (lf 11745222791)) (node (lf 106115557187757) (lf 90169349013516) (lf 106115557187757) (lf 106115557187757)) (lf 130307766132933) (lf 9482770506746634698944)) (node (node (lf 990895282651873420) (lf 1144024267790204968) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954873085387358340) (lf 1261594) (lf 954873085387358340) (lf 954873085387358340)) (lf 1925227) (lf 837753102903230488)) (node (node (lf 11745435815) (lf 1135017069340753972) (lf 11745435815) (lf 11745435815)) (node (lf 6241820755) (lf 8191093043734633545754) (lf 6241820755) (lf 6241820755)) (lf 1007715) (lf 123158389948460))) (node (node (node (lf 11074117765) (lf 139653010251902) (lf 11074117765) (lf 11074117765)) (node (lf 3825639465) (lf 9445426594857286320136) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 8707908145663846449220) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345131196)) (node (node (lf 5838725143) (lf 1080969474154692636) (lf 5838725143) (lf 5838725143)) (node (lf 139100905906333) (lf 8560172032700990390284) (lf 139100905906333) (lf 139100905906333)) (lf 57731273482311) (lf 3522869)) (node (node (lf 999886538786652302) (lf 7084387488397454164012) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 129753378816036) (lf 128106595147973) (lf 128106595147973)) (lf 68726792478765) (lf 878297595318222876)) (node (node (lf 101716168319113) (lf 1135030263882940474) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839052823) (lf 8781541976481743814682) (lf 5839052823) (lf 5839052823)) (lf 7852564565) (lf 1144021519413788718))) (node (node (node (lf 13355835527) (lf 1144052856904466556) (lf 13355835527) (lf 13355835527)) (node (lf 16711622825) (lf 8560136001704948105224) (lf 16711622825) (lf 16711622825)) (lf 140752589668572) (lf 1153061709118554334)) (node (node (lf 12349284488) (lf 9150620974244193681436) (lf 12349284488) (lf 12349284488)) (node (lf 12953575599) (lf 6051225688587089690638) (lf 12953575599) (lf 12953575599)) (lf 1044962122311188646) (lf 3359079)) (node (node (lf 1351717) (lf 131956429127724) (lf 1351717) (lf 1351717)) (node (lf 1794243) (lf 127555966140476) (lf 1794243) (lf 1794243)) (lf 1135039063399415980) (lf 109964250300446)) (node (node (lf 130303739076749) (lf 123159531028564) (lf 130303739076749) (lf 130303739076749)) (node (lf 8053768216) (lf 8191237164420267802660) (lf 8053768216) (lf 8053768216)) (lf 141303956185273) (lf 1116994971498381370)))) (node (node (node (node (lf 548871) (lf 16107765955) (lf 548871) (lf 548871)) (node (lf 4362461229) (lf 1117015867252473942) (lf 4362461229) (lf 4362461229)) (node (lf 51133331177500) (lf 127556637229126) (lf 51133331177500) (lf 51133331177500)) (lf 16846119099)) (node (node (lf 15394035286020) (lf 1008893188418813980) (lf 15394035286020) (lf 15394035286020)) (node (lf 33539064438813) (lf 103363488743436) (lf 33539064438813) (lf 33539064438813)) (lf 107598678076773038304280644) (lf 141304224751857)) (node (node (lf 4093878285) (lf 1080962877890134056) (lf 4093878285) (lf 4093878285)) (node (lf 581699) (lf 7305793436785970806798) (lf 581699) (lf 581699)) (lf 132506789388457) (lf 3539325)) (node (node (lf 125906229502117) (lf 1135030263077634094) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966972559) (lf 140752253354076) (lf 14966972559) (lf 14966972559)) (lf 9372026984762365821102) (lf 1135014319756378152))) (node (node (node (lf 1597603) (lf 1117010368419266646) (lf 1597603) (lf 1597603)) (node (lf 134152768102564) (lf 1114120) (lf 134152768102564) (lf 134152768102564)) (node (lf 1135028616763703452) (lf 9445615774628938547260) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180221)) (node (node (lf 9597722761) (lf 7084360458003596869660) (lf 9597722761) (lf 9597722761)) (node (lf 139100906021045) (lf 107761535320076) (lf 139100906021045) (lf 139100906021045)) (lf 128108474179749) (lf 3383707)) (node (node (lf 2080595983) (lf 1117015864165466152) (lf 2080595983) (lf 2080595983)) (node (lf 1630279) (lf 122056126218266) (lf 1630279) (lf 1630279)) (lf 7449960547) (lf 954870333587488792)) (node (node (lf 11745419399) (lf 1117015864970772532) (lf 11745419399) (lf 11745419399)) (node (lf 121510330785989) (lf 122056126218266) (lf 121510330785989) (lf 121510330785989)) (lf 2007251) (lf 131954482970668))) (node (node (node (lf 1006706695) (lf 1117018065000661092) (lf 1006706695) (lf 1006706695)) (node (lf 8120705081) (lf 8117306057544056471560) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 9445723866517553774662) (lf 122610245099679) (lf 122610245099679)) (lf 9445872510601273245884)) (node (node (lf 14429659287) (lf 1144024266984898588) (lf 14429659287) (lf 14429659287)) (node (lf 9298023808194401632412) (lf 9445624755439914237964) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13208364209916567371846) (lf 3522871)) (node (node (lf 2080612377) (lf 1008911881190506540) (lf 2080612377) (lf 2080612377)) (node (lf 127556839325892) (lf 1605700) (lf 127556839325892) (lf 127556839325892)) (lf 68177036656684) (lf 954870333855924252)) (node (node (lf 1044928033423917192) (lf 131954818678848) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118211661586583) (lf 103365099356196) (lf 118211661586583) (lf 118211661586583)) (lf 16712114405) (lf 954870335466537012))) (node (node (node (lf 13194743562244) (lf 1080956279746527256) (lf 13194743562244) (lf 13194743562244)) (node (lf 11585104751533025091610) (lf 8117459179931387346952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 17181712604) (lf 2105473)) (node (node (lf 87421711769747) (lf 1008900885134540830) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 6936714440123032567822) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 3457387)) (node (node (lf 55528894308389) (lf 9298276000423524368428) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925259) (lf 108864805060676) (lf 1925259) (lf 1925259)) (lf 69826438324327) (lf 1135014319085289502)) (node (node (lf 129753983254668) (lf 1144031966519083094) (lf 129753983254668) (lf 129753983254668)) (node (lf 6241869851) (lf 8781641061171104284708) (lf 6241869851) (lf 6241869851)) (lf 136905574121656) (lf 963877535526600768)))) (node (node (node (node (lf 1138821) (lf 123159530987604) (lf 1138821) (lf 1138821)) (node (lf 4295344172) (lf 139654084690046) (lf 4295344172) (lf 4295344172)) (node (lf 123709890978005) (lf 127558113624156) (lf 123709890978005) (lf 123709890978005)) (lf 70926889492573)) (node (node (lf 11610988677) (lf 8412471988117571960860) (lf 11610988677) (lf 11610988677)) (node (lf 35738221977629) (lf 127552744914956) (lf 35738221977629) (lf 35738221977629)) (lf 107598678076773038304034852) (lf 141304224686273)) (node (node (lf 10478164998020038606860) (lf 900825489865179176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1859779) (lf 8707745986390446866446) (lf 1859779) (lf 1859779)) (lf 136905372803273) (lf 3441023)) (node (node (lf 8412490009117514285188) (lf 900822192135553076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430150867) (lf 129757942218856) (lf 14430150867) (lf 14430150867)) (lf 141303419363565) (lf 878304193461829676))) (node (node (node (lf 2483101701) (lf 16107962379) (lf 2483101701) (lf 2483101701)) (node (lf 1515687) (lf 120955406614536) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 8560280145480326545468) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719037)) (node (node (lf 1147016) (lf 9297969746852769595420) (lf 1147016) (lf 1147016)) (node (lf 106115557138589) (lf 127552744914956) (lf 106115557138589) (lf 106115557138589)) (lf 134705543946405) (lf 3408169)) (node (node (lf 6375596047) (lf 1080990365681238056) (lf 6375596047) (lf 6375596047)) (node (lf 127008023060679) (lf 140747824168986) (lf 127008023060679) (lf 127008023060679)) (lf 15906726115) (lf 1035935126880305176)) (node (node (lf 1384489) (lf 1117024661063794740) (lf 1384489) (lf 1384489)) (node (lf 134155184283858) (lf 140747824168986) (lf 134155184283858) (lf 134155184283858)) (lf 137455329886418) (lf 878307492130979886))) (node (node (node (lf 4764852231) (lf 1117019164512288870) (lf 4764852231) (lf 4764852231)) (node (lf 4427506839406015479832) (lf 107761266884616) (lf 4427506839406015479832) (lf 4427506839406015479832)) (node (lf 140202699514015) (lf 8560289170271767347292) (lf 140202699514015) (lf 140202699514015)) (lf 14093889002893577404478)) (node (node (lf 14429642887) (lf 131956428996636) (lf 14429642887) (lf 14429642887)) (node (lf 8523358271) (lf 90169483231246) (lf 8523358271) (lf 8523358271)) (lf 128108608643271) (lf 3522875)) (node (node (lf 2013495320) (lf 123158725492780) (lf 2013495320) (lf 2013495320)) (node (lf 127556839309448) (lf 1900648) (lf 127556839309448) (lf 127556839309448)) (lf 132507057873069) (lf 131954482839580)) (node (node (lf 4094009381) (lf 1026943873228505152) (lf 4094009381) (lf 4094009381)) (node (lf 118211594469526) (lf 122056797306916) (lf 118211594469526) (lf 118211594469526)) (lf 16980549845) (lf 131954483036212))) (node (node (node (lf 11342520455) (lf 1008908581313396760) (lf 11342520455) (lf 11342520455)) (node (lf 137451705696443) (lf 8707863076682223829000) (lf 137451705696443) (lf 137451705696443)) (lf 15772475619) (lf 70926889590849)) (node (node (lf 6862900449933387776138) (lf 8486340030305348829214) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 8191093037137563779086) (lf 17114325151) (lf 17114325151)) (lf 57731206381608) (lf 3473779)) (node (node (lf 3689583026114474057732) (lf 1008908582789791790) (lf 3689583026114474057732) (lf 3689583026114474057732)) (node (lf 909391) (lf 129755526299716) (lf 909391) (lf 909391)) (lf 567514583058202670) (lf 878300894658461736)) (node (node (lf 3154436111) (lf 139653010751614) (lf 3154436111) (lf 3154436111)) (node (lf 14832853203) (lf 108864268189756) (lf 14832853203) (lf 14832853203)) (lf 8389615707) (lf 1035935129564659776))))) (node (node (node (node (node (lf 90117) (lf 116561655914580) (lf 90117) (lf 90117)) (node (lf 131404458745999) (lf 136355549610104) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070875) (lf 122058944790596) (lf 14967070875) (lf 14967070875)) (lf 16980599019)) (node (node (lf 106507) (lf 1144024266716463128) (lf 106507) (lf 106507)) (node (lf 35738222026805) (lf 78074720927756) (lf 35738222026805) (lf 35738222026805)) (lf 59930162520133) (lf 141304359002337)) (node (node (lf 1286173) (lf 1035951070201561118) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 108861181181966) (lf 106115624304824) (lf 106115624304824)) (lf 128108608659625) (lf 3449251)) (node (node (lf 125906229436579) (lf 123158725509166) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 127556637229126) (lf 7449862223) (lf 7449862223)) (lf 140203907735759) (lf 963877533915988008))) (node (node (node (lf 1204359) (lf 1135023667417153620) (lf 1204359) (lf 1204359)) (node (lf 1387172460931514421) (lf 1117024664285020260) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 139103322218709) (lf 129757942218856) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658419772)) (node (node (lf 351306060709052422) (lf 6862963500321660567580) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 68723570810909) (lf 6936669403027247153164) (lf 68723570810909) (lf 68723570810909)) (lf 130307497681061) (lf 141303419248833)) (node (node (lf 103364630364300) (lf 1026930677478359080) (lf 103364630364300) (lf 103364630364300)) (node (lf 54980212441092) (lf 8707854072781503954958) (lf 54980212441092) (lf 54980212441092)) (lf 8855486620552901755048) (lf 878296495538143256)) (node (node (lf 6912548903) (lf 8412580087702768582708) (lf 6912548903) (lf 6912548903)) (node (lf 14698569875) (lf 6936714446720102334490) (lf 14698569875) (lf 14698569875)) (lf 140753663541480) (lf 963877534184423468))) (node (node (node (lf 9463472261) (lf 136354475827320) (lf 9463472261) (lf 9463472261)) (node (lf 104465954029718) (lf 6936669400828223897608) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025195735) (lf 8707854102468317904964) (lf 123710025195735) (lf 123710025195735)) (lf 139104664395965)) (node (node (lf 1237015) (lf 9297996768450533867548) (lf 1237015) (lf 1237015)) (node (lf 103915996946589) (lf 8117414146134136815628) (lf 103915996946589) (lf 103915996946589)) (lf 9003074083391570215076) (lf 3391797)) (node (node (lf 122606218043535) (lf 7084360466799689891884) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486430125394151096454) (lf 120957285662756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 878288799225069596)) (node (node (lf 89464347826474012186542088) (lf 1008923976758116410) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6376054867) (lf 8191237158922709663770) (lf 6376054867) (lf 6376054867)) (lf 8389566565) (lf 131954482987054))) (node (node (node (lf 13355786375) (lf 139654084452478) (lf 13355786375) (lf 13355786375)) (node (lf 12953526441) (lf 7231970428395444469768) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918370892693662) (lf 8781713156148537688168) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887615)) (node (node (lf 204809) (lf 1080989265364287516) (lf 204809) (lf 204809)) (node (lf 8523341871) (lf 122055320911886) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 3391845)) (node (node (lf 15235063971) (lf 1144024268058640428) (lf 15235063971) (lf 15235063971)) (node (lf 1794255) (lf 108864268189756) (lf 1794255) (lf 1794255)) (lf 139104127590573) (lf 878296495940796446)) (node (node (lf 7315234829) (lf 1144037463540351040) (lf 7315234829) (lf 7315234829)) (node (lf 8120885273) (lf 8117414159328276348964) (lf 8120885273) (lf 8120885273)) (lf 2039929) (lf 963877535123947578)))) (node (node (node (node (lf 90119) (lf 125357748936804) (lf 90119) (lf 90119)) (node (lf 130854635823246) (lf 1008923978502946900) (lf 130854635823246) (lf 130854635823246)) (node (lf 1810525) (lf 140750642741316) (lf 1810525) (lf 1810525)) (lf 17114816731)) (node (node (lf 1171595) (lf 1035951069798907928) (lf 1171595) (lf 1171595)) (node (lf 33539064504365) (lf 84671790792716) (lf 33539064504365) (lf 33539064504365)) (lf 57731139018789) (lf 141304358904033)) (node (node (lf 33537051025421) (lf 6862972514117985091624) (lf 33537051025421) (lf 33537051025421)) (node (lf 140750441922744) (lf 7231970431693979353102) (lf 140750441922744) (lf 140750441922744)) (lf 136904835915977) (lf 3391869)) (node (node (lf 125906229469349) (lf 1026943872020545582) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040714439) (lf 127558113624156) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017742) (lf 1035935127954047016))) (node (node (node (lf 1597579) (lf 1026938375871692886) (lf 1597579) (lf 1597579)) (node (lf 103366442524836) (lf 78074452492296) (lf 103366442524836) (lf 103366442524836)) (node (lf 1135030266232520916) (lf 7305793462074738245692) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224768221)) (node (node (lf 11745353871) (lf 1008901984511967260) (lf 11745353871) (lf 11745353871)) (node (lf 106115557187741) (lf 7231862344203410636812) (lf 106115557187741) (lf 106115557187741)) (lf 130307766132901) (lf 9482770504547611443392)) (node (node (lf 990895282651873420) (lf 1080980470076440616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026930679425286276) (lf 103364428267546) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449976939) (lf 878304192119652376)) (node (node (lf 15503532199) (lf 1144024268595511348) (lf 15503532199) (lf 15503532199)) (node (lf 5704933445) (lf 107762474844186) (lf 5704933445) (lf 5704933445)) (lf 1666398940121808978) (lf 1026927928967725100))) (node (node (node (lf 13221601413) (lf 139653010710654) (lf 13221601413) (lf 13221601413)) (node (lf 3825639449) (lf 90169080578056) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862863) (lf 8781713136357328388164) (lf 140202833862863) (lf 140202833862863)) (lf 9445872513900345000124)) (node (node (lf 10268893331) (lf 9298023790048298139676) (lf 10268893331) (lf 10268893331)) (node (lf 7084401006900703232156) (lf 9445615748240659480588) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 61029942616135) (lf 3359031)) (node (node (lf 999903581552459926) (lf 1008908582655574060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 130852890460196) (lf 110514274869385) (lf 110514274869385)) (lf 68726792429613) (lf 878300893853155356)) (node (node (lf 128105521160357) (lf 9150620990736868098106) (lf 128105521160357) (lf 128105521160357)) (node (lf 52232641470535) (lf 8191345245313766752282) (lf 52232641470535) (lf 52232641470535)) (lf 7852564533) (lf 878304193998700596))) (node (node (node (lf 13355901063) (lf 5829873772398985314328) (lf 13355901063) (lf 13355901063)) (node (lf 16711622809) (lf 8191237149027105013768) (lf 16711622809) (lf 16711622809)) (lf 15101313244) (lf 1153061709118554302)) (node (node (lf 1269787) (lf 1117024659453181980) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 84671925010446) (lf 12953575583) (lf 12953575583)) (lf 1071984270166769830) (lf 3408231)) (node (node (lf 55528088969251) (lf 1117015864433901612) (lf 55528088969251) (lf 55528088969251)) (node (lf 1925315) (lf 129754989428796) (lf 1925315) (lf 1925315)) (lf 1135037413930598572) (lf 963877533244899358)) (node (node (lf 130304812884109) (lf 1144030867007455316) (lf 130304812884109) (lf 130304812884109)) (node (lf 8053751832) (lf 8707745998485074772004) (lf 8053751832) (lf 8053751832)) (lf 140754200461544) (lf 1116999922454822970)))) (node (node (node (node (lf 548883) (lf 136352865214584) (lf 548883) (lf 548883)) (node (lf 4362461225) (lf 1117018066946818148) (lf 4362461225) (lf 4362461225)) (node (lf 68175962783772) (lf 130855172161606) (lf 68175962783772) (lf 68175962783772)) (lf 9372081034554964132026)) (node (node (lf 24190128308228) (lf 9150296715071022415900) (lf 24190128308228) (lf 24190128308228)) (node (lf 68723570860077) (lf 107761535320076) (lf 68723570860077) (lf 68723570860077)) (lf 107598678076773038304280612) (lf 141304224751841)) (node (node (lf 6241361933) (lf 1008908582387138600) (lf 6241361933) (lf 6241361933)) (node (lf 1614019) (lf 8117450176030667472910) (lf 1614019) (lf 1614019)) (lf 136904835899593) (lf 3359103)) (node (node (lf 125906229436549) (lf 1144037462332391470) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714383) (lf 127558247841886) (lf 16040714383) (lf 16040714383)) (lf 9372026984762097385646) (lf 1144021519011135528))) (node (node (node (lf 7158066364012550996100) (lf 1135024766928781398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134153036538020) (lf 103363220307976) (lf 134153036538020) (lf 134153036538020)) (node (lf 1135030266232471708) (lf 8117459208518689669180) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067049149)) (node (node (lf 9530605704) (lf 900818891990007836) (lf 9530605704) (lf 9530605704)) (node (lf 139100906021037) (lf 108861046964236) (lf 139100906021037) (lf 139100906021037)) (lf 134706081079493) (lf 3391763)) (node (node (lf 6375596059) (lf 1135030262674980904) (lf 6375596059) (lf 6375596059)) (node (lf 459414446226858050) (lf 127553684439066) (lf 459414446226858050) (lf 459414446226858050)) (lf 8255299691) (lf 963877532842246168)) (node (node (lf 15503581351) (lf 1135030263480287284) (lf 15503581351) (lf 15503581351)) (node (lf 134705007206597) (lf 127553684439066) (lf 134705007206597) (lf 134705007206597)) (lf 2056419) (lf 1116999921515298860))) (node (node (node (lf 4764803079) (lf 1135032463510175844) (lf 4764803079) (lf 4764803079)) (node (lf 3825541145) (lf 8707601867903835865096) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 8560289158177139441734) (lf 140202699612319) (lf 140202699612319)) (lf 2089087)) (node (node (lf 10671546515) (lf 1008923974744850460) (lf 10671546515) (lf 10671546515)) (node (lf 9298010295745849426076) (lf 8191345237617185357836) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13208364209916567371814) (lf 3359035)) (node (node (lf 4362330141) (lf 9150449846254446313516) (lf 4362330141) (lf 4362330141)) (node (lf 110514207752328) (lf 1622086) (lf 110514207752328) (lf 110514207752328)) (lf 68177036607532) (lf 963877533110681628)) (node (node (lf 1044936279962468488) (lf 1117002671636545600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122609976533143) (lf 107763145932836) (lf 122609976533143) (lf 122609976533143)) (lf 16712114389) (lf 123158390014004))) (node (node (node (lf 21990836584452) (lf 6862999526919656341528) (lf 21990836584452) (lf 21990836584452)) (node (lf 138001528627387) (lf 9445624753240890982408) (lf 138001528627387) (lf 138001528627387)) (lf 6913040483) (lf 70927023841401)) (node (node (lf 102815008792731) (lf 1080959578684112926) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 7231862345302922264590) (lf 17114325179) (lf 17114325179)) (lf 57731273498665) (lf 3482023)) (node (node (lf 55528894341157) (lf 9372062976718496792620) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398139018) (lf 120959433146436) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 69826438291503) (lf 1144021518340046878)) (node (node (lf 129754989961356) (lf 16107962568) (lf 129754989961356) (lf 129754989961356)) (node (lf 6376087579) (lf 8781650068370359042084) (lf 6376087579) (lf 6376087579)) (lf 140754200363192) (lf 123158188351552)))) (node (node (node (node (lf 1204357) (lf 1026937276360065108) (lf 1204357) (lf 1204357)) (node (lf 4295344168) (lf 1135043460572610680) (lf 4295344168) (lf 4295344168)) (node (lf 139103322218715) (lf 130856648556636) (lf 139103322218715) (lf 139103322218715)) (lf 70926889492541)) (node (node (lf 11611119757) (lf 8486258964412544385052) (lf 11611119757) (lf 11611119757)) (node (lf 68723839311925) (lf 130851279847436) (lf 68723839311925) (lf 68723839311925)) (lf 130307766132963) (lf 141304224555201)) (node (node (lf 103914386186381) (lf 1008911880922071080) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 8781532962685419290638) (lf 1613893) (lf 1613893)) (lf 136905372803241) (lf 3539327)) (node (node (lf 8412526037914533249156) (lf 1008908583192444980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698586323) (lf 130857453863016) (lf 14698586323) (lf 14698586323)) (lf 141303419363561) (lf 878307491996762156))) (node (node (node (lf 4630585349) (lf 16107962507) (lf 4630585349) (lf 4630585349)) (node (lf 1515671) (lf 122054918258696) (lf 1515671) (lf 1515671)) (node (lf 567505785891504206) (lf 8191246189211708604484) (lf 567505785891504206) (lf 567505785891504206)) (lf 141304224653533)) (node (node (lf 1234031379621265427) (lf 7084387479601361141788) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 139101174472885) (lf 129751768203276) (lf 139101174472885) (lf 139101174472885)) (lf 9003074085041039229124) (lf 3457321)) (node (node (lf 52228882915343) (lf 1117024660258488360) (lf 52228882915343) (lf 52228882915343)) (node (lf 118210990497927) (lf 1343524) (lf 118210990497927) (lf 118210990497927)) (lf 16846266603) (lf 131954482806808)) (node (node (lf 2751766537) (lf 1008911882130030650) (lf 2751766537) (lf 2751766537)) (node (lf 134154714497220) (lf 7231970438291049119770) (lf 134154714497220) (lf 134154714497220)) (lf 2007157) (lf 109964250431534))) (node (node (node (lf 4764917767) (lf 1135033563021803622) (lf 4764917767) (lf 4764917767)) (node (lf 12953526453) (lf 108860778528776) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194702) (lf 8781650099156684619868) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14093889002893577273406)) (node (node (lf 7895918115861830975622) (lf 1117015863360159772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341807) (lf 1163278) (lf 4228341807) (lf 4228341807)) (lf 131407277777095) (lf 3547567)) (node (node (lf 4295213084) (lf 1026930677746794540) (lf 4295213084) (lf 4295213084)) (node (lf 876623) (lf 1933420) (lf 876623) (lf 876623)) (lf 139104127639781) (lf 1116999920441557020)) (node (node (lf 3020201997) (lf 1035951072483262528) (lf 3020201997) (lf 3020201997)) (node (lf 122060220711062) (lf 129753378816036) (lf 122060220711062) (lf 122060220711062)) (lf 16980549813) (lf 1116999922052169780))) (node (node (node (lf 11342651529) (lf 9150422813661565763608) (lf 11342651529) (lf 11342651529)) (node (lf 1126004373065261210) (lf 8707908112678497615880) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15504007331) (lf 70926956724288)) (node (node (lf 8043492070650799079562) (lf 9150422816960100646942) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 8560027918612425900046) (lf 1581121) (lf 1581121)) (lf 65977744916520) (lf 3506547)) (node (node (lf 95119098552483) (lf 8486340039101441851438) (lf 95119098552483) (lf 95119098552483)) (node (lf 647183) (lf 130855037943876) (lf 647183) (lf 647183)) (lf 567514582789767214) (lf 878304193193394216)) (node (node (lf 4228243471) (lf 131956697792612) (lf 4228243471) (lf 4228243471)) (node (lf 16846135515) (lf 127555966140476) (lf 16846135515) (lf 16846135515)) (lf 8389615675) (lf 131954483134528))))) (node (node (node (node (node (lf 155653) (lf 117661167542358) (lf 155653) (lf 155653)) (node (lf 104465350049934) (lf 138554572865660) (lf 104465350049934) (lf 104465350049934)) (node (lf 14698569883) (lf 127556503011396) (lf 14698569883) (lf 14698569883)) (lf 16980599003)) (node (node (lf 122891) (lf 1008922874964770840) (lf 122891) (lf 122891)) (node (lf 35738222026797) (lf 6051171644292049518604) (lf 35738222026797) (lf 35738222026797)) (lf 55531981545509) (lf 141304359002305)) (node (node (lf 1946378253) (lf 900814494748737576) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620231151800) (lf 127552879132686) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 136905372803303) (lf 3473785)) (node (node (lf 99517413531813) (lf 131954818531374) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989263) (lf 129755660517446) (lf 6375989263) (lf 6375989263)) (lf 140203907735727) (lf 123156577738792))) (node (node (node (lf 1335431) (lf 1144030866671910996) (lf 1335431) (lf 1335431)) (node (lf 1387172460663054372) (lf 1117024664419237990) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 123709890928797) (lf 130857453863016) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658288700)) (node (node (lf 351306061715726346) (lf 900814493943431196) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 68723570745373) (lf 7305604284502109274124) (lf 68723570745373) (lf 68723570745373)) (lf 125909316706469) (lf 9482770506747171700960)) (node (node (lf 120956816408716) (lf 131954818482216) (lf 120956816408716) (lf 120956816408716)) (node (lf 450406146856468484) (lf 8707908115977032499214) (lf 450406146856468484) (lf 450406146856468484)) (lf 9150634525732254580904) (lf 878297595049787416)) (node (node (lf 6912598055) (lf 9298023803242437673012) (lf 6912598055) (lf 6912598055)) (node (lf 8043744303020015894674) (lf 7231862351899992031258) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140753663525096) (lf 123156845395979))) (node (node (node (lf 11074084997) (lf 138553498624124) (lf 11074084997) (lf 11074084997)) (node (lf 1515577) (lf 8191047997842755108872) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 8560289157077627813956) (lf 140202833862875) (lf 140202833862875)) (lf 139104127525053)) (node (node (lf 2080579607) (lf 900825489059872796) (lf 2080579607) (lf 2080579607)) (node (lf 139100905971885) (lf 8117450174931155845132) (lf 139100905971885) (lf 139100905971885)) (lf 9003074085041038983332) (lf 3424565)) (node (node (lf 122608365592719) (lf 1008905284120641580) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486466154191170060422) (lf 122056797306916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792478821) (lf 878294296783290396)) (node (node (lf 92919941079177) (lf 1035951072080609338) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839151175) (lf 8560172040397571784730) (lf 5839151175) (lf 5839151175)) (lf 8389566549) (lf 1116999921649516590))) (node (node (node (lf 10134610055) (lf 1135043458626453624) (lf 10134610055) (lf 10134610055)) (node (lf 12953526425) (lf 7305757404690416893960) (lf 12953526425) (lf 12953526425)) (lf 9371950412022486253726) (lf 140204578824415)) (node (node (lf 10268885128) (lf 9150611967044938924060) (lf 10268885128) (lf 10268885128)) (node (lf 8523341855) (lf 127552879132686) (lf 8523341855) (lf 8523341855)) (lf 1071984270166999238) (lf 3457381)) (node (node (lf 15235080355) (lf 1026943871886327852) (lf 15235080355) (lf 15235080355)) (node (lf 1925327) (lf 120958896275516) (lf 1925327) (lf 1925327)) (lf 1135039063399416036) (lf 878297595452440606)) (node (node (lf 103915460010125) (lf 1080989267780206656) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120868889) (lf 7305793448880598712356) (lf 8120868889) (lf 8120868889)) (lf 8658034793) (lf 123157785698362)))) (node (node (node (node (lf 155655) (lf 126457260564582) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 1117015867118256212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718556701) (lf 120959567364166) (lf 68725718556701) (lf 68725718556701)) (lf 17114816699)) (node (node (lf 1269899) (lf 1117015863091724312) (lf 1269899) (lf 1269899)) (node (lf 33539064504349) (lf 90169349013516) (lf 33539064504349) (lf 33539064504349)) (lf 64328745918533) (lf 141304358904001)) (node (node (lf 51129237069837) (lf 1008901985317273640) (lf 51129237069837) (lf 51129237069837)) (node (lf 140750441906360) (lf 8117414147233648443406) (lf 140750441906360) (lf 140750441906360)) (lf 136905372803301) (lf 3416479)) (node (node (lf 125905424130181) (lf 131956429144110) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893165199) (lf 129757136912476) (lf 13893165199) (lf 13893165199)) (lf 9372026984762366017710) (lf 131954482937896))) (node (node (node (lf 1335443) (lf 1035945575126450262) (lf 1335443) (lf 1335443)) (node (lf 1098981675520925860) (lf 84671522357256) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1008927827197329564) (lf 8117450201319434911804) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224768189)) (node (node (lf 13892837519) (lf 1080959578549895196) (lf 13892837519) (lf 13892837519)) (node (lf 103916399665325) (lf 8191093036038052151308) (lf 103916399665325) (lf 103916399665325)) (lf 134705812644037) (lf 9482761497348356702400)) (node (node (lf 120958896808076) (lf 1008923975550156840) (lf 120958896808076) (lf 120958896808076)) (node (lf 8412670170696942895236) (lf 107762474844186) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742819) (lf 878307490654584856)) (node (node (lf 11745419427) (lf 1035951071677956148) (lf 11745419427) (lf 11745419427)) (node (lf 6241820741) (lf 108861986488346) (lf 6241820741) (lf 6241820741)) (lf 2056437) (lf 1035935128222482476))) (node (node (node (lf 13221798021) (lf 1035953271707844708) (lf 13221798021) (lf 13221798021)) (node (lf 8120639541) (lf 6936714436824497684488) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 8560280150977884684358) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513899808129212)) (node (node (lf 10671562903) (lf 131954818383900) (lf 10671562903) (lf 10671562903)) (node (lf 9298023808194401697964) (lf 8117459182130410602508) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 57731273252903) (lf 3424567)) (node (node (lf 999903581552459918) (lf 9297996777246626889772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147913) (lf 140748495257636) (lf 128106595147913) (lf 128106595147913)) (lf 68177036656740) (lf 878304192388087836)) (node (node (lf 128104447385737) (lf 9298276008120105762874) (lf 128104447385737) (lf 128104447385737)) (node (lf 52232641372183) (lf 8560280126788628873242) (lf 52232641372183) (lf 52232641372183)) (lf 7852433461) (lf 878307492533633076))) (node (node (node (lf 13356032135) (lf 1008892088638734360) (lf 13356032135) (lf 13356032135)) (node (lf 9150449853405299277976) (lf 8707745983091911983112) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 140752589668572) (lf 1153061709118423230)) (node (node (lf 32437673631771) (lf 6862945487022662680606) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114341567) (lf 7231817309306648477710) (lf 17114341567) (lf 17114341567)) (lf 1071983720075411622) (lf 3457383)) (node (node (lf 29140078370853) (lf 1135030262943416364) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925339) (lf 130854501072956) (lf 1925339) (lf 1925339)) (lf 1135039063399366828) (lf 131954482855966)) (node (node (lf 103365704188044) (lf 123159665246294) (lf 103365704188044) (lf 103365704188044)) (node (lf 1794139) (lf 8781532974780047196196) (lf 1794139) (lf 1794139)) (lf 1153058410180968632) (lf 109964250579008)))) (node (node (node (node (lf 2435123350013267197956) (lf 138551888470140) (lf 2435123350013267197956) (lf 2435123350013267197956)) (node (lf 4362444841) (lf 136355549806712) (lf 4362444841) (lf 4362444841)) (node (lf 558497487125119004) (lf 140750776959046) (lf 558497487125119004) (lf 558497487125119004)) (lf 2072701)) (node (node (lf 24191134965770) (lf 900812294920142876) (lf 24191134965770) (lf 24191134965770)) (node (lf 68723570860061) (lf 108861046964236) (lf 68723570860061) (lf 68723570860061)) (lf 107598382910851810972958756) (lf 141304224751809)) (node (node (lf 6241624093) (lf 8486340035802906968104) (lf 6241624093) (lf 6241624093)) (node (lf 1630403) (lf 8191237152325639897102) (lf 1630403) (lf 1630403)) (lf 136904835899561) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 1135039059170656302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5839167571) (lf 129757271130206) (lf 5839167571) (lf 5839167571)) (lf 9372022478413690945710) (lf 878297596391964716))) (node (node (node (lf 1089541) (lf 1144031966183538774) (lf 1089541) (lf 1089541)) (node (lf 1396149973103722518) (lf 107761266884616) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1826911) (lf 8560181066288524214332) (lf 1826911) (lf 1826911)) (lf 141304224719085)) (node (node (lf 1163404) (lf 1008905283046899740) (lf 1163404) (lf 1163404)) (node (lf 139100906021021) (lf 120955675049996) (lf 139100906021021) (lf 139100906021021)) (lf 134706081079461) (lf 3391773)) (node (node (lf 2080563215) (lf 1144037461929738280) (lf 2080563215) (lf 2080563215)) (node (lf 387352453672615942) (lf 129752707727386) (lf 387352453672615942) (lf 387352453672615942)) (lf 13355992209000642732130) (lf 123158389784600)) (node (node (lf 15503515783) (lf 9150611980239078457396) (lf 15503515783) (lf 15503515783)) (node (lf 1098999269653364932) (lf 129752707727386) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056403) (lf 1135014320024813612))) (node (node (node (lf 1543626759) (lf 1144039662764933220) (lf 1543626759) (lf 1543626759)) (node (lf 8120639529) (lf 8781388844198808289288) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579599) (lf 8781650087062056714310) (lf 140202699579599) (lf 140202699579599)) (lf 70927023726687)) (node (node (lf 14429642899) (lf 1026943870812586012) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 8781650055176219508748) (lf 4362592303) (lf 4362592303)) (lf 13208337187768711561254) (lf 3391803)) (node (node (lf 4362330137) (lf 9298023798844391161900) (lf 4362330137) (lf 4362330137)) (node (lf 1044945627757707400) (lf 1802332) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057873125) (lf 123158389817372)) (node (node (lf 1044936279962452104) (lf 1135017070146060352) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122060220809414) (lf 108862657576996) (lf 122060220809414) (lf 122060220809414)) (lf 16712114357) (lf 1026927929504596020))) (node (node (node (lf 21991843241990) (lf 7896017195049270280216) (lf 21991843241990) (lf 21991843241990)) (node (lf 138001394393243) (lf 8560280116893024223240) (lf 138001394393243) (lf 138001394393243)) (lf 15504023779) (lf 70927023841345)) (node (node (lf 120407194837147) (lf 1008905283181117470) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 7305649321597894688782) (lf 12819226783) (lf 12819226783)) (lf 66527500754985) (lf 3359091)) (node (node (lf 3689583026114474057762) (lf 9372080991117006307372) (lf 3689583026114474057762) (lf 3689583026114474057762)) (node (lf 647239) (lf 122058944790596) (lf 647239) (lf 647239)) (lf 567514583058399310) (lf 878296496611885096)) (node (node (lf 1062952877763625100) (lf 136354475868280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 104576584825608357357961242) (lf 8781713118765142343716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8523849851) (lf 123158390112320)))) (node (node (node (node (lf 1335429) (lf 1035944475614822484) (lf 1335429) (lf 1335429)) (node (lf 4295327784) (lf 1144050659827368056) (lf 4295327784) (lf 4295327784)) (node (lf 139103053766869) (lf 127558247841886) (lf 139103053766869) (lf 139103053766869)) (lf 70926889361469)) (node (node (lf 774704907278172292) (lf 1080956280014962716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 68723839311917) (lf 140746884644876) (lf 68723839311917) (lf 68723839311917)) (lf 128108474425541) (lf 141303956250849)) (node (node (lf 121506572230797) (lf 1080969474959999016) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 8560181040999756775438) (lf 55531042021381) (lf 55531042021381)) (lf 132506789159081) (lf 878287699444989976)) (node (node (lf 8412526040113556504708) (lf 9150422829054728552500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 140753058660456) (lf 14295916691) (lf 14295916691)) (lf 141303419347177) (lf 109962706640940))) (node (node (node (lf 2483134469) (lf 16107962435) (lf 2483134469) (lf 2483134469)) (node (lf 1564839) (lf 127552476479496) (lf 1564839) (lf 1564839)) (node (lf 427891448395448350) (lf 8560181070686570725444) (lf 427891448395448350) (lf 427891448395448350)) (lf 141304224653501)) (node (node (lf 14161207443) (lf 900822190524940316) (lf 14161207443) (lf 14161207443)) (node (lf 106115557073053) (lf 130851279847436) (lf 106115557073053) (lf 106115557073053)) (lf 9003074085041039229092) (lf 3522857)) (node (node (lf 87421577519247) (lf 1135039058768003112) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023044231) (lf 103365099356196) (lf 127008023044231) (lf 127008023044231)) (lf 16040943843) (lf 1116999920173121560)) (node (node (lf 7046766629) (lf 9298023806540972556346) (lf 7046766629) (lf 7046766629)) (node (lf 1098999269653364932) (lf 8560136011600552755226) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389599349) (lf 963877534318641198))) (node (node (node (lf 9597689991) (lf 1144040762276560998) (lf 9597689991) (lf 9597689991)) (node (lf 12416622761) (lf 120955406614536) (lf 12416622761) (lf 12416622761)) (node (lf 8265145767599913156766) (lf 8707908158857985982556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 1135030261869674524) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 103363622961166) (lf 4228341791) (lf 4228341791)) (lf 131407277777063) (lf 3490139)) (node (node (lf 4295213080) (lf 1035937877001551916) (lf 4295213080) (lf 4295213080)) (node (lf 876635) (lf 1949806) (lf 876635) (lf 876635)) (lf 139104396091621) (lf 1135014318951071772)) (node (node (lf 7315234853) (lf 131956429291584) (lf 7315234853) (lf 7315234853)) (node (lf 999917328870719638) (lf 130852890460196) (lf 999917328870719638) (lf 999917328870719638)) (lf 16443547861) (lf 1135014320561684532))) (node (node (node (lf 13490135177) (lf 1008911879848329240) (lf 13490135177) (lf 13490135177)) (node (lf 137451571470490) (lf 8781695088973470040072) (lf 137451571470490) (lf 137451571470490)) (lf 15772442787) (lf 70926822473792)) (node (node (lf 8043618172539944263818) (lf 1008911880250982430) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 532541) (lf 8707601871202370748430) (lf 532541) (lf 532541)) (lf 132506789404901) (lf 3539315)) (node (node (lf 125905424130211) (lf 9150422825756193669166) (lf 125905424130211) (lf 125905424130211)) (node (lf 6375989319) (lf 140750642741316) (lf 6375989319) (lf 6375989319)) (lf 140203907735787) (lf 878307491728326696)) (node (node (lf 7449468943) (lf 1144039663100477540) (lf 7449468943) (lf 7449468943)) (node (lf 14832853147) (lf 130854501072956) (lf 14832853147) (lf 14832853147)) (lf 8523833435) (lf 1116999922857476160))))) (node (node (node (node (node (lf 286725) (lf 15034023947) (lf 286725) (lf 286725)) (node (lf 130854635823270) (lf 139654084493438) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846119067) (lf 129755526299716) (lf 16846119067) (lf 16846119067)) (lf 16980598971)) (node (node (lf 221195) (lf 1008923974476415000) (lf 221195) (lf 221195)) (node (lf 35738222026781) (lf 78074720927756) (lf 35738222026781) (lf 35738222026781)) (lf 59930430971973) (lf 141304358969569)) (node (node (lf 4093878299) (lf 1008900885805629480) (lf 4093878299) (lf 4093878299)) (node (lf 1153027620231151800) (lf 129751902421006) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132506789404873) (lf 3539321)) (node (node (lf 95119098552453) (lf 1117002670428586030) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449731087) (lf 140750776959046) (lf 7449731087) (lf 7449731087)) (lf 132507191861423) (lf 123158389915688))) (node (node (node (lf 1597575) (lf 123159664312331) (lf 1597575) (lf 1597575)) (node (lf 103916265447589) (lf 76974940848136) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 140753058660456) (lf 139103322218653) (lf 139103322218653)) (lf 114852565098911132447113276)) (node (node (lf 10671480967) (lf 1008900885000323100) (lf 10671480967) (lf 10671480967)) (node (lf 106115557187765) (lf 8117261023746805940236) (lf 106115557187765) (lf 106115557187765)) (lf 134706081112293) (lf 9482770506747171700928)) (node (node (lf 120958896808090) (lf 1135017068535447592) (lf 120958896808090) (lf 120958896808090)) (node (lf 125908377215173) (lf 90170288537626) (lf 125908377215173) (lf 125908377215173)) (lf 9150666052578913616040) (lf 878300893584719896)) (node (node (lf 11342766243) (lf 131954818580532) (lf 11342766243) (lf 11342766243)) (node (lf 1744981) (lf 8117306067439661121562) (lf 1744981) (lf 1744981)) (lf 958563) (lf 123156846174252))) (node (node (node (lf 13221568645) (lf 138553499082876) (lf 13221568645) (lf 13221568645)) (node (lf 4362543157) (lf 8559982879317617229832) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 8781650085962545086532) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131228)) (node (node (lf 5838675991) (lf 1008911880116764700) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971869) (lf 8191237151226128269324) (lf 139100905971869) (lf 139100905971869)) (lf 1892455) (lf 3473717)) (node (node (lf 855771350710796430) (lf 9297969755648862617644) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466157489704943750) (lf 127554355527716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 59930565189677) (lf 878296495806578716)) (node (node (lf 128104447402149) (lf 1117015865373425722) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376054855) (lf 8560181047596826542106) (lf 6376054855) (lf 6376054855)) (lf 8389566517) (lf 1135014320159031342))) (node (node (node (lf 11208351879) (lf 1144050657881211000) (lf 11208351879) (lf 11208351879)) (node (lf 16711688377) (lf 8117414143935113560072) (lf 16711688377) (lf 16711688377)) (lf 141302345490653) (lf 140203773386943)) (node (node (lf 12349284502) (lf 1080990364875931676) (lf 12349284502) (lf 12349284502)) (node (lf 12953575611) (lf 129751902421006) (lf 12953575611) (lf 12953575611)) (lf 1071984270166999206) (lf 3539301)) (node (node (lf 124255955353763) (lf 1035951071141085228) (lf 124255955353763) (lf 124255955353763)) (node (lf 1695883) (lf 122058407919676) (lf 1695883) (lf 1695883)) (lf 1080994218402152620) (lf 878307491057238046)) (node (node (lf 130304812884133) (lf 1117024661869101120) (lf 130304812884133) (lf 130304812884133)) (node (lf 5772050456) (lf 8117450188125295378468) (lf 5772050456) (lf 5772050456)) (lf 13872528070710125199416) (lf 123158390063162)))) (node (node (node (node (lf 286727) (lf 16107765899) (lf 286727) (lf 286727)) (node (lf 3154485289) (lf 1026943874704900182) (lf 3154485289) (lf 3154485289)) (node (lf 68175962783828) (lf 122059079008326) (lf 68175962783828) (lf 68175962783828)) (lf 16846250171)) (node (node (lf 1155085) (lf 7822131141761518780444) (lf 1155085) (lf 1155085)) (node (lf 68723570860085) (lf 1146892) (lf 68723570860085) (lf 68723570860085)) (lf 59930162274341) (lf 141304358772929)) (node (node (lf 51131384569883) (lf 9150368779262130241576) (lf 51131384569883) (lf 51131384569883)) (node (lf 565315) (lf 8560136005003482988558) (lf 565315) (lf 565315)) (lf 132506789388489) (lf 3473789)) (node (node (lf 99517413499013) (lf 1117015864568119342) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040845519) (lf 130856648556636) (lf 16040845519) (lf 16040845519)) (lf 8855513644349823500462) (lf 1116999921246863400))) (node (node (node (lf 1597587) (lf 131955758227542) (lf 1597587) (lf 1597587)) (node (lf 134153036562613) (lf 90169080578056) (lf 134153036562613) (lf 134153036562613)) (node (lf 1135030266232520860) (lf 8560172059089269456956) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139105067180253)) (node (node (lf 7600842271574514024582) (lf 6862999529118679597084) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916399665309) (lf 8781388846397831544844) (lf 103916399665309) (lf 103916399665309)) (lf 134705812644005) (lf 3547567)) (node (node (lf 1302559) (lf 131956429094952) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 120956614574106) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8255283307) (lf 109964250251288)) (node (node (lf 15503515811) (lf 131956429193268) (lf 15503515811) (lf 15503515811)) (node (lf 7852433477) (lf 120956614574106) (lf 7852433477) (lf 7852433477)) (lf 2007267) (lf 131952939196460))) (node (node (node (lf 1105927) (lf 131956697751652) (lf 1105927) (lf 1105927)) (node (lf 4362543145) (lf 7231862342004387381256) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612375) (lf 8781641079862801956934) (lf 140202699612375) (lf 140202699612375)) (lf 9335178535360133824700)) (node (node (lf 10268893319) (lf 1135017067730141212) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808194401697948) (lf 8560181039900245147660) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 61029808365639) (lf 3473719)) (node (node (lf 999903581552427150) (lf 900825490133614636) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128106595131529) (lf 1540156) (lf 128106595131529) (lf 128106595131529)) (lf 59930498072620) (lf 878307490923020316)) (node (node (lf 1044936279962468516) (lf 123158725656640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976631495) (lf 8560289133987883630618) (lf 122609976631495) (lf 122609976631495)) (lf 16980582645) (lf 109964250480692))) (node (node (node (lf 1122313) (lf 1008898685708599320) (lf 1122313) (lf 1122313)) (node (lf 1414197357364871227) (lf 8781532959386884407304) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 17181712606) (lf 1153061708313116862)) (node (node (lf 3320549056651515281418) (lf 1008898686111252510) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 12819325103) (lf 8707556835206096961550) (lf 12819325103) (lf 12819325103)) (lf 1908841) (lf 3539303)) (node (node (lf 55528357437477) (lf 1144037462198173740) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794187) (lf 140750105870396) (lf 1794187) (lf 1794187)) (lf 1957999) (lf 1116999920575774750)) (node (node (lf 129754989961380) (lf 131955758268502) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376104027) (lf 8191345250811324891172) (lf 6376104027) (lf 6376104027)) (lf 140754200461496) (lf 954870336271843392)))) (node (node (node (node (lf 1106053) (lf 139651400097918) (lf 1106053) (lf 1106053)) (node (lf 3087368232) (lf 138554573062268) (lf 3087368232) (lf 3087368232)) (node (lf 68175962734620) (lf 122060555403356) (lf 68175962734620) (lf 68175962734620)) (lf 68727732019261)) (node (node (lf 10537246853) (lf 1008898685977034780) (lf 10537246853) (lf 10537246853)) (node (lf 35738221977645) (lf 120955675049996) (lf 35738221977645) (lf 35738221977645)) (lf 107598678058756990325784612) (lf 141304224686305)) (node (node (lf 51131384569869) (lf 1080966176425066536) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 8560172033800502018062) (lf 1728707) (lf 1728707)) (lf 128108474212521) (lf 3408255)) (node (node (lf 8412526040113757855906) (lf 7084387492795500675124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6107603027) (lf 130856782774366) (lf 6107603027) (lf 6107603027)) (lf 132507192107241) (lf 878300894926897196))) (node (node (node (lf 872488965) (lf 126458871177318) (lf 872488965) (lf 872488965)) (node (lf 1564857) (lf 108860778528776) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 8781541995173441486908) (lf 69825364451359) (lf 69825364451359)) (lf 141304224719069)) (node (node (lf 1163400) (lf 1080962877084827676) (lf 1163400) (lf 1163400)) (node (lf 106115557138605) (lf 122055186694156) (lf 106115557138605) (lf 106115557138605)) (lf 130307497435301) (lf 3375401)) (node (node (lf 4228112399) (lf 1080989266169593896) (lf 4228112399) (lf 4228112399)) (node (lf 459410047710543878) (lf 130852219371546) (lf 459410047710543878) (lf 459410047710543878)) (lf 16040960235) (lf 1026927927625547800)) (node (node (lf 8486285992611741450374) (lf 9371972909123995729972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960574963908) (lf 130852219371546) (lf 120960574963908) (lf 120960574963908)) (lf 1859795) (lf 1144021519279570988))) (node (node (node (lf 2617368583) (lf 131956831969382) (lf 2617368583) (lf 2617368583)) (node (lf 8120639513) (lf 103363220307976) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 9445732873716808532038) (lf 140202699579551) (lf 140202699579551)) (lf 70927023726655)) (node (node (lf 14429708439) (lf 1035951070067343388) (lf 14429708439) (lf 14429708439)) (node (lf 4362592287) (lf 84671925010446) (lf 4362592287) (lf 4362592287)) (lf 131407277777123) (lf 3440955)) (node (node (lf 4362313753) (lf 9371810775139363586092) (lf 4362313753) (lf 4362313753)) (node (lf 127556839325832) (lf 1818718) (lf 127556839325832) (lf 127556839325832)) (lf 139104396091627) (lf 1026927927893983260)) (node (node (lf 1417261) (lf 1144024269400817728) (lf 1417261) (lf 1417261)) (node (lf 122060220809366) (lf 120957285662756) (lf 122060220809366) (lf 122060220809366)) (lf 16980549861) (lf 1035935128759353396))) (node (node (node (lf 21991843241988) (lf 900822190256504856) (lf 21991843241988) (lf 21991843241988)) (node (lf 104466222637210) (lf 9445723832432693313544) (lf 104466222637210) (lf 104466222637210)) (lf 15369789603) (lf 70927023808577)) (node (node (lf 120407194820755) (lf 1008908581716049950) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325167) (lf 8117306060842591354894) (lf 17114325167) (lf 17114325167)) (lf 66527500738601) (lf 3391859)) (node (node (lf 3689546995118230487044) (lf 1080962878292787246) (lf 3689546995118230487044) (lf 3689546995118230487044)) (node (lf 778319) (lf 127556503011396) (lf 778319) (lf 778319)) (lf 499957839600140334) (lf 878297596123529256)) (node (node (lf 1433647) (lf 138553499123836) (lf 1433647) (lf 1433647)) (node (lf 14967087323) (lf 107764756545596) (lf 14967087323) (lf 14967087323)) (lf 8389615723) (lf 1026927930309902400)))) (node (node (node (node (lf 1597573) (lf 131955624009812) (lf 1597573) (lf 1597573)) (node (lf 33538930286629) (lf 1144052858850623612) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733455517) (lf 129757271130206) (lf 121510733455517) (lf 121510733455517)) (lf 68726792364093)) (node (node (lf 1171471) (lf 9150341751067296202780) (lf 1171471) (lf 1171471)) (node (lf 33538661785629) (lf 6051225687487578062860) (lf 33538661785629) (lf 33538661785629)) (lf 128108474425509) (lf 141303956250817)) (node (node (lf 121508719730843) (lf 954873083440300072) (lf 121508719730843) (lf 121508719730843)) (node (lf 54981219098690) (lf 9445624756539425865742) (lf 54981219098690) (lf 54981219098690)) (lf 136904835670185) (lf 878288798956634136)) (node (node (lf 8412526040113757855876) (lf 9297996781644673400884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698602707) (lf 130857722298476) (lf 14698602707) (lf 14698602707)) (lf 132507124990184) (lf 109964250415148))) (node (node (node (lf 4630618117) (lf 16107962563) (lf 4630618117) (lf 4630618117)) (node (lf 1564823) (lf 129751499767816) (lf 1564823) (lf 1564823)) (node (lf 567505785891438622) (lf 9445624786226239815748) (lf 567505785891438622) (lf 567505785891438622)) (lf 139104664527069)) (node (node (lf 14161240211) (lf 1008908581581832220) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472877) (lf 7231970430594467725324) (lf 139101174472877) (lf 139101174472877)) (lf 8707908163813707907236) (lf 3440943)) (node (node (lf 105014032031887) (lf 1008901985585709100) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466157489772093634) (lf 107763145932836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16846282987) (lf 1135014318682636312)) (node (node (lf 57727112224777) (lf 1135017069743407162) (lf 57727112224777) (lf 57727112224777)) (node (lf 134155184283844) (lf 7305793443383040573466) (lf 134155184283844) (lf 134155184283844)) (lf 8121131109) (lf 123158389964846))) (node (node (node (lf 10134560903) (lf 136355549569144) (lf 10134560903) (lf 10134560903)) (node (lf 12416622745) (lf 127552476479496) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194654) (lf 9445777921807710224476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985967)) (node (node (lf 1677910025) (lf 1144037461124431900) (lf 1677910025) (lf 1677910025)) (node (lf 8523341883) (lf 107761669537806) (lf 8523341883) (lf 8523341883)) (lf 128108608413863) (lf 3514795)) (node (node (lf 4295196696) (lf 131954818514988) (lf 4295196696) (lf 4295196696)) (node (lf 477431043759554570) (lf 2097280) (lf 477431043759554570) (lf 477431043759554570)) (lf 132507057823917) (lf 1144021518205829148)) (node (node (lf 4094009357) (lf 1117015865776078912) (lf 4094009357) (lf 4094009357)) (node (lf 8120885333) (lf 7231970443788607258660) (lf 8120885333) (lf 8120885333)) (lf 16443547829) (lf 1144021519816441908))) (node (node (node (lf 13490266249) (lf 123158725328920) (lf 13490266249) (lf 13490266249)) (node (lf 137451705688218) (lf 9445777875628221857800) (lf 137451705688218) (lf 137451705688218)) (lf 8634112179769926238370) (lf 141304359002361)) (node (node (lf 8043618171440365453450) (lf 1144024267119116318) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8657575997) (lf 103363622961166) (lf 8657575997) (lf 8657575997)) (lf 136904835916005) (lf 3375481)) (node (node (lf 99517413499043) (lf 1008911881324724270) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731143) (lf 120959567364166) (lf 7449731143) (lf 7449731143)) (lf 140203907735783) (lf 109964250382376)) (node (node (lf 11142328850567594819598) (lf 131956832010342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967070931) (lf 108864805060676) (lf 14967070931) (lf 14967070931)) (lf 8523833403) (lf 1135014321366990912))))))
set_option maxRecDepth 524288 in
private def p23024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba6b8c07d0681344e0498001014533d630682f304f133c60fe8c748def04ec37b870d801a0282385c52b03fa15e2381c4db06851bf603486da8df7016419a43bf8b060efa37cc08319e1198e1c986628def021c67a46f38bc20eea190c30f06410c961878324863f0c3c18f4323861e0c8a199c31106650cde18883368dbf13c450140ef810e03ba052c0850149028604280a0866b0c4419a40918106024204ac08301291b6e1c58d128db31b6c36c46bd8db61af2359c7030d650fd636f83f48a6b1bcc29a46e58de61b92378c70d0ded02ee38680ba8dc71c3438546dd8e1a1b8a36ac70d0da91ad638686b48b571bf42d546cf8df616aa366c6f90b5514d6378853487eb1b741fa42358d9e08d2359c6cd046902ee35980ba98eb0e040428c749a17011c1954d058d3e3412670c3a11a1509a61348ce0997713fc65d4c778d1a31da328c08d0ca103f604680fc81f3023407c40ff811a03fa080c08d02010d1e18a8346867f0c5419f4c69811631a2057c08b015d03ee04680fa874b0c5c1d2409d811202721a2c31506890d0618a834088ff0c6423f432f86260cba196c31306590cae189832a9adf0c4c6b74cd98d223362446c515111932761898c9c9adf01341d984b9065d35b61c583729ac70fec6b14d6b893a12b42dc4d6986260d5c19540618caa15e202fc05f00c2090a6b3c52b0af1067e0298070832f072c121401d833e00740cb4d65827a090a6b1c3f90b711b4611a86db0da132fe131830286530c4c1944aa3997e2a8c0848ac29ac306240e84d5f862e0dca6aec30116dd356e189804d065530c6616861918613566305866c9aaf08dc10346638cc6080c2c8407181c601c2553c111020e04545534d558eea1e6c3cac2130f29354e2d9853f09d216526a8c31707b1353e11c82069a9b0bf410c4d4b873216e26a4c0e302b9351e0e08c7e8def1bdc2d546bf804a06620ffc2350d7e07fa6a2c4810a9d350e07180749a8304cc69fc0e302b134f6013837280ef0bf410e407580ee000403a4d3b847e0c0a69cc3131a7210aa219c3b3076234ba091c123086534e61d983b11a611aa635486a504ce0c0a69bc1a9040d34d617e811501c6057a699c10702b534c61b98d2f8a7e14f42dc4d238116348a0adc2fd02b534b601783729a5719842c84d298c0e09e2693c3190b7134961328302954b04440838aa49a4702bc690c05d0171347e08a84129a3b0c4c02584b1065518e602380808c5b18b431c85b89a37018c1a583429a3308142ca4d178b3e34560e08924806f00dc0494d1389b60d241a14d118c2a15420d3c31518de090c1a18345034e0d9c1c4803307420f5a231c1a3030d117e231836308bd343e1b2836d08b934362c1857d06e5342e06a83d6996f0bcc65b484184be08ba0a6c14d1081342601f80929a0f0bc413b4d0584ce14642f94ccf840a06cc2c54713999e1c4a681c26b18f93406176868d061533fe06680e684e303b41384cfd811a022c11d8237028d1c5638a871299f7022467cc08b016933de13485ec99eb0fcc09d80ee99e708fc1854cf1807e0242677c51f193533b61cc83d88d8b1c0c36246d38e2a1b4a675c511198514262848ce9835613a266dc2e919b5339e54981051659339624d85b899c709a465a4ce18a2a17b266fc5d70aba191a66ec2eb0615336e0d4820499b309a42e7851b0bd9332617b858e98ef098c17683048d931b244204849846a31dc35b46c999922122357c6af0d91335e300866899ab04cc56b4cd38576096c668c5db045d333e38a86fe8d771bcc35d4ccd8c1a09fa665c5d70c95332633b87f2998f07b42b1819a998b096c1174b2b820a2caa422c6c30e01053642286790fe505260a4823f0299330e2eb855d097633062d98646997f2cac0868b64997b176c32546ed8de61bb265dc5d1197208e42f646f58baa09842f646b18d621bd42d54cb988ea13a2361c70d0d8532de306866c8d971ac436582348dd31c5437444eb836616042754cb58b9e17b2659c60d0b710b6e16d85fb04dd32c63068c6c841718043354209841208f410541b782c206da657c399077519461fe80fa8c9b19442d6864c995b181c13e4cab81a232a61cc83d6911b17444464ca78bb2193a262c1af08f6139a25fc5ad0b6a0ee2186c4bf0b5e1312074c3ad15c10396074823b01c90c261868237061132962ee84ba9947254433b896e994308f41824c9f84ce17ca64ec04b06551afe35f87030d990d0e18a8342993709a42f941d583aa08fc33743bf8afa0dcc1cf844f0c160f5c11f866c876f0edc2d883be993316b42da83b483ab0f5c2da866883a3074411c81d4911b09a42f84885910a2232443c26b0be5221644383df1109325e0d98c9588ea139a649c5d10bd5324606b845705f20f5c2da866c807b00f40ed8092991f121c2a74c8d861e123c0208322991714dc1b94c8987fe16e2643c5370acd32160fe80a29907100c1b940938106024a640c041037631fe029807298fb173c2f740a3810a028a63dc265061531e611a86c118ef1c543654c7580b2028a638c2f90c0231c2639c4890a9d31c622686830cd931be0d5824298db0bcc13f4c6b85e6183413d4c69872602ba0c6c17d031a00ca512c1b309d924ee51284f31275319e0d584e683eb026c0fa4c6581a20f5a0c3c47309a505ee0bd81870065) (ReplayFast.packedGroup 6 0x9842f84ee384c217541164dbd870236f2770c5e119893b7e18a83171d113b7611f83d69db70af41844ed9808a089c0e481949daf085c12782189dab07646a64ed382423b1a768c11d0139190e32185b89d9f0ffc22d4ecd844e072c0ca4ecb83b201da763c0491d8d3b261b585949d8f079404e4ec5812200146f14ec382ce00ca2bdc0690af60d742ba4ec180b235ea75fc36b00653af602a813501411afe00b86be804b009426283429d77018c1a1422b84ba08aa75cc11502b53ade0e2816103293ad625a84a30b7115ee1c6843f087604bc1e080af068e07dc263857a865b011c1964eb385ba1b42758c1a31d5f11cc26a4ead872601a427083429c5700ec71583229a5b023420382751a591bee1c086fa9d5712d42518d628a6714ac2998d9a8e331c6432d4ea9895607a46cb4dbd80b236f40514ea7833200740b182290b713a961f8810901dd399e1a78d0a8df7016437d80a10782399a2abc36d0aae10c2751c053066d220607288809d43078c0494e9f81ae0f5a74ec4ab0ad93a6e2ec83b89d3302c45204e97837601da74ac63d0ad910ae1fb846708553a4e08980949b9701b46e54ddb80d6376a71dc11d1c753a4603e80e49d1f22fc463828311693a36025832e83e7026c0f94d6d862a35b2745c069071a0d0219fc38b067d3a2606883d89d0f0d041c4846e9a5b34b407f4e85802e377a6ebc0ff1bae03ea741c02d03353a061c086fa962f108c2ec864695f7113417c866e95e72c5c5798afb090e2bf258bcb170916123c5924b179632122458b4e23816a0c24238894d824202724a4c3d91c460f5a4a3c3d71109250e026832e928325044aa8947050625324a0c94112920a3c4a1494185120a6c4a04bc783c207745e84b1d83c230aa09dcb1d02762f1a37bc36906de033e06780cb00650e161c286f69cff121c1914e7d8b32392273dc1bd037628f273cc49b1ac539de06a80329ceb13841a34e738bc208c243fc9ed10fe0f8c4fa4e7186f60292491c489124526fe151828d137d39be0e081bd14a5381e1b685990ac928462e08e0691cf13d44734a0d807201ce0288072941701ac1a14885910a282c50883e11419282e1f283e3141539b62808cb880bf017c0404e6b924a27ec27b8a029cd314ac1bc835e888304bc1e084409ccf04bc22e4e658e1a03ba731c3ef06ee0d7a6fcc3f1021237e2730c059066d397e0f180949cbb014c19a4e5b834613cc0e14e59832a066428686f4835b00cc0d682428c0b180c302837285c70b8c32c4e5789e2061a72ac017004a0672381c34d00c61c0a729c2b9060d082e34082f70b0a082a728c57f0cdd393e16388409c9b176c4204e4b86f6028a724c5370ad1391e300866c9c8b0fbc2094e4387ee0e3c1b94d69809a35a2720c0531af5343e1b28d0f08b60be43354e3f8a6e159235dc6bb0d8d38f61b685669c770ff42164e398226024271bc3fd01fd370e2b685670c06370a71ac4a91b2d38ce29d8539076638c61d885b89c5f04c40504dd180723742715ce2b066d10ae31d842a9ad312dc6b44e2d87e20d7a715c4f318fd38a618a847708ea00cc1a2834307123382713c467085d38961c48caa9c170c547054e2387120d0a710c25f01cd387e201814e9c3b00ec6c04e1b8a6e164270cc3491a39385e1ab8c9c84f7181c13d4e158072067a709c40107fe37f2708c4771c1f06b40b343258082123c1924e0d80b20e040504dc9869e3722705c38b1a6138260fe80a49ba703fc6e980fa990b0e1c6424e07849a179a702c241040d380e217842d0bb2180c2dc42f38c1a0bcc3354e018dc6188a6ffc407080a37f625084b30b7137ee33084649bf30eb42084df7835e11ec0b34df5891e37c26f9c0d707b537c6295854e897b175c25e4def82261be20a1c143028a090a6f6c3a107b137ae1c883729bd30dcc07f860f04f1379e0c180329bcb05841214de382660fcc077406580ca019c1214d7b86fe35ea6b2c13f1ac937866e283729bbf00940cd4ddd9a5e320a6e6c3151b99376e03682429bb30e1409c80a09baf0bc413c4dd58a6e320e0468c829ba70bc46944dd1837e31fa381c38b0e05373e0f480490139373629b8d6c9b97137c1a24db38baa36ca6e4c4a91a15371e1e3837f09960cca6e2c53b1b8714e42dc4dc1832a066425a822e9b7f18ec2b44dbd866e07dc263858e9b770f1c19a4db99ac616e429d83729b57022c1c985970a6e12ac6d54db786260dca6dac5670ad618ec2d14d778a6e0e2c2cb8d769b6709842f74db1805a06626d7c4b71ab536b6130822e9b57127c6d2455b894212cc1938d630862156c1b94da9880a16e26d3c6eb0dba124a6d2c5651abf18fc3178d631abe16e26d1c6350b71368631d85649b3f0d2c25b8d0a9b3b013425b832e99cb129c6724d9b89261b943664d998cfe192a20ac615082936161c38d849b2f14dc2cb856681b70f4c06d4d9587de10426c9c48b06453646259856b0bb20cba6c7c5d90c9536361ce80c09b1718642a9433f89b60cfa641c38f190536261948d878bba12f26c2c0511909127e0b1849e9b071bc43754d81875a0c8238dc16100651b6636c871a9aff15441ae84128973129425c85b880270fc400980ee9afb0e9c208401380260d7a6bdc4cb066d35e61e386fa9aef136c2c74d7587160d0224fc49f09ae11fa6b9c38d00d2)) (q (ReplayFast.packedGroup 6 0x1204746502d871e16542c786610b4940ae7b480b2a053100c0468709862a1c22813c1eb129940960a08460a0470e9c215502181123c6c219c4332015407e0f5901d8c7a39f280dcf0b1b0e17fa80cc11b1d8d3cb602e8f2c88f706bc23d84e8a02f04c470650158d3e14342f6501384ce174435085ee9ebf19e47af501184421aec0e1500f84960892378c4730de1363645a828b053e22fa29cc53908fd03c606980f11b1938ae02983751c5540366fe8f0aa0170c4c72150099716044c54c4ddf808a377c040444b889611141b95007896e01340cc50058c7639f2801c3a101aa0302800c5d30bdd3ffe034838d068534f604583931a7a31a27fec38f1a553fee29b8e429ff30ee47464ff789520d241954ff5813e02d2690cd2118d1232e254856490fb21f40a888c69177232c14788ba9fe707ac04e4f97813604b2761c069071a0c540458f970686338426f8ec29fe3129c6dc4071801601c27a4c5f11109004e034838d062a022c7cb80251e91004608480128017002c0088e689fdf179433e4fdf822a3f7a7f6c3491ab53fae17c8d729fd3044404a4e79894e39e27f3c141015d3f9630a84169fc7119c1db4fe18c7615b27efc61f082d3f762ed82329fb737147dd48e391c622740b888b69fb31e5c0b887aa9faf03441ed4ad586f20ddc56a4fd5884215aa2abc03f01220c8c19081030aad3f4e29d866a9e73044c79c464388920f5a319c6330c853f4646388dd0cea237a7e7cca312d53f3608981111619280e50189ff09ea249270fce1f01fd1c36098870d1d493f2e19183210aaf12041d385569f9302fc1dd41ad835a06c41214fc782262d927e2c46d12b13f0e08b861d1c893f061b684309f7f187420b4fbd869a0d027ddc6450ad53ee632285569f6f36cc2f785d103353ed6176859099ff09ac67f4fb3884a0eda7d8c0ff017e16e20dbcc7d0bde174c218406780ce06da7d7c6931b653eb620483729f57186c7b5434580c60d127d4cddb07a60d1a7d3c52b0a993e962478487168d3e8e1f7840e9f43045c5c84f9f86ba103a7cec3ad16fd274e33989d29f370ce44424f998bfa360a7cbc06906813e5604780b89e7b100c79e4f699ed23a8601f8ea116b53e4e6b28d729f230c640b180329f1f13dc4714f878bae130a299c3791f0d14c629885329f1b096c1214f8b83b62f6a7c4c5850b1214827c3c52b0aed3c461e0812f1e213e161ec84648997132c27c4545875a0c3c2a283210006398a7c1c1a9039d3e0617483049dd73bac36b4f7f8a560dfc1af4f7d8d460c227bdc3c710093dc6176866e9ed33d447b88f689a2304741fe809d1a2210c27bcc4e3068d3dc67bc8c8d1ee22cea688c1d71a213de67b88a3116923dde0dd8d429ee328c47b88e1c9eeb078403b4f7382c611fa7b8ced316b628c47b88b4f1a930bf46a681f71a913dc601d819f16a5387670e8b549edf166c2384f6d82ae22726a4cd73025e3522713c3f71c4d3dae29585509aff078430f81151afd15161ae831f0a8a103a6d3c6650c25134e2398da709a51bc637886eb08c53da67a880b89ecf00ec0cf4f658dd21b827b1c2c303353d861f1882e9c0b08fc7024f5f853621127aec0411b013d6e11e814a9eb30d440404f578392071412143f3878e0fca7aac215042224327a9c0cd048535360f08d4c9a6704cc6994f5181622a3a7a7c46b13e53d360168194828b05147a5c2031ae53d2667080328ca30fc40848410814f008c08e80a70ca13d1e101814518d13d1604383f11cd1065e0e3819689bb04741fe8430836f13740db43f382660fcc21e4f43823a0ff407e4f41891e07742a74e039c060dca79fc10502262cba6f3c1931bcd36c600d8db0965704445954f3d828231a401181009e770db42b445578ada155c2b54f3982222d9262dc37906ee316a79bc0531c553cd61bc8b5c9b53101c6d44f3386da15aa798c35906853cbe00f803103293cb61c880ae9e57089c00e4f2986ca15aa793c5ad0b661302792c12505953c8e06b82429e4318f472340618706018278fc03f0645004e04380128c47170c3114d1386f6344a422c24d108935e61c08d789ca7096c7294d938082364a78ec0391b25036e03580da9de709347794eb7808a3ada32dc2d90cb539861c08e609d6313cc7584e75871639d2231c4f308c53b8615c8ee09de30aec7784d038d26340a78dc04b065139ce12f8e729c9f176c727449f8a7a127a134c5d104d13c661fe8d6c9e2f18542184f1586020862789c25b06153c461f7843c999333242c54f0f88ea140c6334f0d80960272785c34b1a153c261ba8ea29beb07746fa4f0787fa047c2184f0589560662781c26b0bdd1c261c483728837106c1b946258d621c243124f0183c63422693c3171a4d3bfe0f4856a9dfb174c2f54d3186260ec420c8d309ab712c46ad46d980a636ea2ffc04706960ca22c9c39907a909be16f85ff04de1b6432c458d8b260d942c648459de62114508471b862a01b438d4dbb86fa36ea553c0d101cd2a8e5538aa28c470a742a586229df716fc27b8ef984aa179a667c37106ce022c66782089def171c1114ef58a36326a779c5c104413bc612d822d8bb608b2777c42708e13bb62e785ea9dd71b141114ee985ee19ba32dc6750bea196a773c2ef0b213b966d98c9b03351ace2ea8ee480ab015402b86b29dcb) (q (ReplayFast.packedGroup 6 0x349c25790c4844b068c23186ef1d660314064887508c61bac36181710b960892448c4630dd61b0c47a85cb02e208841468890a1b7096c15b8304a1b3111c83f41b38366090a86bc50f06a143562c581b30b21434e25b8566a1a304545484fe188f613a418c80328b4f14dc2cb858a87e7310c1f98be6893316747f04495892a169c24c50cf83fa30227c5cc131f162aea450c28f1141304e7c58aa892af14ac609495392a6255a866cd271ac6322a865d06b19153f6e0f38fdaa193285450b867913b9431e2ff83b107663c2c031834b008e0dbc1fd8e290b71380e6498efd065d287e023834f1cce0ca424e84ad0762358c319842e943b0ec46b18e0293c7287450f867913c525d66b784b1093e0cbc4b9cd63076234bc6db4971847608dc0a7495392e22554339895292e319dc33a897092af25d44ab867912e541ae1fc836f06c63fc2709ce1320d5431612d82630335416e6e98cac8a030dac18c831706c212bc280905b0b71430e31486351a4d1c660f48ee319ea1c643fe50c18c621904693454d86ba1532207c3ef0c32103a85fc2fd118d42f601d83229f7304847dc50bb847a08dc0e94e9f88a23a7a85cc1a50ae6061a85bc2eb029d42d61f7835ea167100c07d50b1811240c2857c063069a0202856c3591d5942ae1cf844f081142a62fd8270a14f12fc74650a5879e0d1a851c8db0cee237a850c08900860cf284fc95f1ac22492036c06d09c60d0a20fc393083d42762ec8dbf87360ee26adc59d1b7d033e06780e69a730d3c6ad441f884a107c2148d389a630ecc698509b86b23a2a84cc6310b7140be29b846b08e234ae1c785991a550b5e16b8c79205d425e33f8e46a12b099c2f6509384ce1a84800509185da35627e9cffb1fa6112a7b6cf6d10e13d4e17a8f52a05f171c14d82209e07174c7814e77858e32f26d6c2c31f2d25262ea8dac84c31754130823081b3036473b42b58732252213dc2b504f515c66e784b71b3a38cc2148efe86b70e9c8174333878e0d741ad843b0ae20cca798c42507693be621183b49daf01a41c68f30931f246c49986750cf2287238cc67310011c1e2de907b0ce61af43838ef8886f19cc4c740a58ac219cc3ff405586f207f41c38c85014a086476b85f505b2002c21b80550e31423e22b82f901ae19b42da83dca11b0b8406286ca9bc312cc6f0508b889e3562844c327076d421e0f18ab0a10b0c5c189842f0779064e0c981830bbe379c1b88b912107184c693492b9256103449e508185d20c2a0edcab503b62f5a83fc2ed0cd941de176868906153cfe83b8a9295173cfc5458a9691c30114470507d82122cb2545c10915152aa60ee8aa8a0ef044c5b94ebf9ed202d21b8c3711d7d2e461b7836900652a761fe83f901812396021894c91c3071483b410d9722043454e489f86d615aa44dcf291e661182138c2dd04e1226644c889f11c92266470889909e2226a470c4f509ee2382764c3611d9141ee12a81a1038527ee46d88d509ee225a36fc6df13f541e60b185b8985b30b408a8107178130b6616810917753de6036838b1ef141de0b081989f430da42164f8d868a0d041c584c48a4f12ac2934c319f1a30c45b54f8d8c3a186c6214bbd9f1a2ef40848c389f1b04540838bcc93ff1c6c27348e791d6239c44e48d385d6051a22fc45f11a62d9a49dc2ed1f19051e49d81468dbf1b7c4ff4e1f8ce624d2511cfa1153923a60828ba2913f23a4279889e9277387c07c4937926e24ec51148d39122234c21c88de841b06a4055820ca0eb161410350738a7e0dca838c0011bb1415e6648e46870301641c09056a0df17ac64985cf0ac941b61bd8e2ea07304e46544e0188460eda645c08b0726322a508c267036d05e621382c10c9905d62e08a111c021c02003c179000e05d24f0c9e1207229424f0c1bd037629d21f9c48f091231021bec37d07e511de23b8166936726cc14189e09f5b11246f945b78b6e16cc204447d8062059c2db85b308fa3eb2510c44d029524e609c8131179d24de510893709e224e2510c4f709ea288219ecce100660cf406c83da9bc30c4c7098de08e1b0dec386506b8a6e0e3c6db4d4182123502834c0011cfd419e697900a933f080c63442a5873a0e6c07f429f88ba117c200903c85270974121429185220a2c150829f11850a4614888af054a267a148c293052222e24cbc2a10526265a832c285053a0a5c4cf5031808e40c2831c0470696018c0404f199e3241860dd903983822d1a78cca69037a29320e3c6772071019e0e380668e17023478c4387870e1c2a29cc4a30a7140561339014a01f1734807504181ae41026f6c0d51bd937a60468de88ab70c4c2ad41a79bb6069a2bdc3830af5417e3048372a0bb15fc22d505b8cbe162a82cc5dd0771415e2c584c7066d41562588f0aa0a70d3c68e50518382350a7f8c49b1fe13fde0258ff68a73058c2708538a09f0e646e24a0d83762832826c1e90acd412e6648204a093136c6e690478b1633246ac50458206105a821c1d71a1138262db85af077132a61c38e089417282c6545041889232a281fce7f0002392a7c5c1e31f153d8e7b18198a07b161417b866a827704ec6294cc18bae3304261503b83c62de2106c2f5041940e633989e0a06f098c7c0503596f20774555503389023eea818cf0b0696018c714901aa05f) (ReplayFast.packedGroup 6 0x17b44bdc5d10ac924a6494885a92f31ecc3d684f50ee9258e33a87fc925b1df433c878e9253216433c87f8922b1fb440986791029242e431885f0cee1fea481c78d02e21f62480c86110be19e43fd48ff8c02218c33b885e91f7218c33a886091f3144c40848f784c6420247ac5db0335145e10a88110a2e1e32469c369005e1d3c151905b0ffd0a16142879b05161f32142c28505061e5a3b6c01f005e02743ac815102ae1db43fd82a91122234a477c5f90de123b618a831306a1235e4028edf0e5d23461f2893091870f7c1f2873291771d3c3f082950ffd063e1c8808b080241ca0bfc17f031e00ca448c23b19e5222e0318fbc911322ec141829b1185220e04683fd1b9921ee1db83a490f321d46eb487784d2396243ac0bf1d6921ce11c822f1d6d1fa61eb902907b11f9e6c688a68fcb040c55184051ba5094e09688cd0223094c0888115152d1f8e86a8cb90b151dae024804501711d5e34a90948e570ffc75a470588023ad2380d0cf16351aee0ef8b6e8d332a8c4664665847a13a466446439c260caa19fc349067d188e30085cf0cfe19222eac2631a0116a615d869904b63e0222ac16f0a96170c27b8efb0e0a1c0437286e3092616a4311444583ca3c32183c5d109750b5e3e386790f89094e7e390d11585091e20183912049033606880cd08c9070e12981c30d76403a112c66508aa17542e889ab13fa0894135824713ae0b5c494824902e20c1c4438a070a0a28040d190811312039c072844500de1adc72d42d785ae0c1e123866513ad0b5e77a8a06848f17544d585cf141216ec123829b04460894183888705ae24a428d8a0685af1b04374864311fe089418388870b9e28242ea89ab048e17444fe85b102e2281c2828a011d62068c19882d71d1203244f8464399fe0892183c9f90d3a281a112c5d313d616c44418225060e275a112c66504490c1e1f0815513e20c1c47f4225844a275c441864302aa23fa321c5d313d616c41f089f1060f27e406b8642844b17544d588830b9e28241338c9f060e089436386af0dca1c443ab872b19ba23fa395cedb0e551d5e27785d113fa17544d585d313d6173c50485bb12c6152c0b98493092a16a41d686268e57220c4d582250d821b4c46890a913821ca6173830a860f0a0414789c105ce0c1a38fc23919291c26055820484f710a465340f381e60bc413d422b830a08aa222c0c3019a111436546658d3e281a26ac25b056e0c0a222c2e111fd0dfe2e89014849f093c23981a302e2172c11086c10d8e1ba4372846309aa124c109837f1acd095e1fb842e8497376c1a3406580ca02ba112c24b1ded053e63c8ef6815b053c05682ed0d1a31ec46b82bf057a0aa486d830b0476098c1338257011207ac0f285a10b0a15f4112844501fa34346b68d3d062e11bc23886650862349c1d385dd07b20c4c384800106422cfc304871f01da2bb402c8bbe8e3f1dac3b783e30e3d1c26189866b167e182456f837b014203b45d5466b864201045a08b27202e2b62222c4452121089634688d704ae07ac17690db057a02b40a780990b4a16842bf856f01120c2c1338263048a08ec63d866b0a1e1c24394872b0eae0894496886f07c624c23abca1311120f8c507472b92022244477472990ea222a384c57d211634346b68d508cd71a342d0857d0b0a0224176830b04c631ec335908b1a1a34f40138081016d19ae34682ed0616099c63d887e8c131d143a581710ead095e176868d061608e40a780b9016a095c7b882071e59095e2c28d20829f235c15e82a90d1a0bb4185823b19fa053c12b8147216e00bc2298d0c84af053c2c282ed0d1a0c2c67e823b11ae0afc15e82a904ae19b4229844d1e7a343421783130eaa2a2c0f58f6908b341f45b9444b8b9605c480842578b0615f43328d2d0295053e176868d0616099c63d88d7057e0af47b8866b15f6112c22984570b5a421444240ad88b2095c176868d061608ec63d88d7057a0aa438486090e52053c0a580ad1a591ca612b88d70552113433287e708951c26336844d08ae21e41f189c288b30bb434682570616099c46b82a908b219b422689c688b3235c176868d04ae0c2c13382a90fd633f43058d0d0897182430582ed0d1a0c2c67e8f7108b20dca12bc8d7057e0aa414082ed0d1a436c12b844b0bde26743f588fb139a1fa41258ef70d821ca42d9860b0c121f8c4be872b13961c2411c8d008fc71a342c28f711bd60822394d03d0cd625f42bf872b139517be1338d0088ab099c2f7444b8d1a235c15482ed18f6095c43d8d0510ed095e176868d18f6095c335857f207a19b446b82a90502436c185824504c6115439490d919f6112c1f187e28e53266c2e082230d821ca448a88ed12161cae0d2908c8e53170411186c10e5223e44bd81a121191ca62e082230d8223dc0d1908d12f11156395872910f2112e2be844a84af235c15482ed0d1a436c22a824d04ae21ca22ac8d705520bb4346845519f61f94395847108de3f4c33285a08fcb0f8c238846f088e19943f18fd30b411156176868d11ae0aa43f286090b66182c18582390e12098c47b89c50c12182c46b82bf05520a04176868d21b6266c48987e710f227240d18ef707c61b044e1908d12f216147b8845506e5235e346830890eb240c0a888d68e1315fc728870909d91b0e0208320895f)))) (q (q (ReplayFast.packedGroup 6 0x3394103861315f602ba3c1c5970ef60bb46808239040e02b43df820f0f511dee421884b0ce6211a15bc745092a029415b825b113e1c3c185474586120292390c7770f751c3e1b58369062e0bb4173861319c9125616e80a5032606e42b0855d092a3bc44e086e786262f4a1e5c0a50e1e0b74052837f06d60da4017856b06123b6c15481eb01fe28442388a8b0ea90b761b582dd0aca129c1e544918e760f9440f43cb86d615a4052831306c2349c18482bd03d634b4673875885bb1c3c05242ad82e22cfa052c3050ff6064c18283cb0ffa09545af86e7014a0ab401585430ac2157c2cb87ff0fee1e0c2de87670fea1c8438c903d1dd21fe43068447034611cc3f087f105ba1242390c313004e0d843eb87b887970ab418287210a321fb2156c3cb0dce079c182819300562d7c5a390c1055a1f340b887f70abe258c48042ad860a00ac18983cb0dce07ac5648369005e0ab4161874f01fe04145e246e787960c140c981b916be1e6c10787b90ff61b9c860889f0ffe270c3fe867310aa2002378c0b114b11b9e86088f9113d0f2e182819303720c4c1e5879b0b5212545fb86bd83b22f4a24ac031003e3c121e5c3cb092a07b216ec2dd0dca032411a4495860a1bc41e581930056150c0b481910fee125437386bd11761ee43a287fd20f601bc05c474586d61d1437881910aca1bd4282877a917700ac0b48543060a1bc40c887f7092a1b84374836b0e8a15940c987190ff2118c2b785a30ef70c1437881910fee064c01581690a8612543fc86e70d7a06e418983151b661ff429282551cb601bc1a9471986320c542c08a248de30f2c0c981b90062007c663819303722d7c1b58031003e1bc40cd884d0abe41bc48046f183da0f2e18287fb060a064c5af86f107961f32378c55f0fee15840f4831302e21dec5ef43cb860a15843ff855f0fee170c0f4819300562d7c18983151dc61c6405287e10bf61fd445d82f9089a1e0c8478e510ade165c3f887f90de230f41e58c4491771f841b48313005e1d9c080809b11761d3c0768bba93833f640b6816f0fa924563f689150a2624024bec513102923e647c89158a1e143448a48f991f224024b1c36b06320c4c2b4856503ce270242ac5850b452136018801f0956066a0c9c305032616a43be87fb105b14743f6481d8bb23be23ebc0af0eed02963fe8801014a1fea3c1cb5f0ffe1ff4339880115f61fd23bdc7ff013622ec46987190f991dde8678b008e8b1584390c7fb060b0c045af41938b522d7c1b58369062e064c131870f0e420c1417682e70c2633942b2851d0a362732390c02f0b52064c387872105520da415e80ff03d60c4c5588bab04c60c4c01383610616420408282eb0e8602bc0988b008e430dac2b48511113d064e0c9870fa1820c220c9c5a916be1e443c6859703261e3c33987930f0e0bb433784470f06340413283e30e41064e2d4878d0f2200ac2a1836b0a0a1434133878b0ad61e2423985c309221b94387874503260c123a2c26705020af415487450ef617ec313840d20021e0239cc78d04c61fea380c3df0fdd17ce1ef87f08b5300ac272c31316ed064e3c58313004e0d8417482ed05d61ddc3c98ec9015e15cc380402b86320c54277819312fa17cc39c856109ca1f5c01584f7101a33a43bf44e586320c5442c87b309ca33a42c0878f041e1f12015c97d0e7215742b0819309de0dac18c8031003e00ac1b083150fae13dc2d486011abe430465e819d103a15fc272481d8f1601fc0e845a98aba15845af882d0cee2074426878b0b523b242d145a984c600c400f85a9033a3e0a426c319062a13a4860883784723282416c319062a21746748792903b0c6418a87f919d21df23ebc55d16be0c6418a884d09ca13a42bf90c1047208f442a83050cee1fda39cc31509de0c640c9897d0be61ce43eb84e50afe2d7c189835113991f5e189831510b213dc42690d710191ce62f9897d032613bc5af873910b224a442d878b0ce6098c680885c8e730c6418a84e506320c54674857f0f1e1e4433987928be713bc18c83150e7213a411c85f28f5b1e4433a87928e7313bc37a897d03260c4c018801f0fae1ce42b0855d19c6173c86081990f5a1e2c3ab816d12c61fe239cc4ef03262d7c42d873910ba19d464f87f88e73064c2778317062a20dc4438efd0e7220741f0882d140f111c1ea49eb86d60c641b083150cc925f6277819306320c5442b84e9047225f44f54193832613bc1b5906f032627ae42f85e516bd25e63008d26832725e40c984ef13d627c44d54a0186d60d844fec5d504c642042ca49eb9dea25e60c984ef06260c544bc84f306a2202a4bcc4ef06260c541a8877e92c70a5c5ef41938abe131c4f584ef138625e418c83130b46064c26085df12c613d43ed89cb82da2cfa4b1cb5f0bca1e3a0c9c55f098e27ac27789c312f215745af81931d92258c4e5820f05ad258e797825b1a01064e4f5855f1e5e13bc4e1855d16be16144b1825b1f020a9c0c94963939613d4432896310cd064e0158027005e064a4f5c55d16be09a44fe84ef13e227aa4fec4ef16be27344f8c313062a01fc1aa49eb9026205433c85d50fd9273640988150ce6205a16bc2d70f71272e496879093870c641898031003e39644e0c5d1098126ae40584f11025267642f885709ea1e324bec36b196a) (q (ReplayFast.packedGroup 6 0xb0c3e685cb0a3e1ff43a68c9a85870b1c16187ff0a961e6a28fc7f702d20c64018801f062a1f340cd8ef30a121b1c3fc86e509e211cc24b430786262d7c15b83070ffe00ac5bc861b16c112be15b819316be24042578db30e4d12be018801f1dc90c1e13081b7056e0fca0c9c261036e0adc0c9830707e7109c3fa4307856e00ac5af89150ffe0c4c5bc861b063230bc25d85d10bca1ff20c9c1b7056e00ac5af819305921d2c48a85a4832706dc13082b700561e6c090819284c306dc15b802b062600c400f8261060e1ffc32682c705920fcc0ca819d19d61fea1f9c2b7060e1ffc015864d05921e6c16387cd062633043a487f6860f0adc0158b5f06260c1c28f830d0fee12bc1f9451f86262d7c01583070dce30c415b87590a8e1fdc28f877d02e205bc3aa451f8a3e1fb23acc31316be00ac18386e71862185415b8901105a0adc5af802b062618545bc892d0eb224543fb47598a9605c43aac79b05861f32183cb5f00560c4c6188615056e00c400f830712021d5441689151ec51d565af802b0c2a0adc2d28900860f0c4c5af802b18620c643a5874d060e2d7c01583130e9630c4018801f1dea3d8a3a6c031003e143428d8f628e970adc3fd472796be00c400f89150fda147c0cd426186262d7c01584e504c11b9e5f5861917cd177e18b8315140d09860db802b16be0c4c018801f04c2177c32682c705921c9c373819d0bae33ac47f86468dcf00ac32682c90dce11c43d446e786261b9c0ee8b788e4f177c0db802b0c9a0b2401882c704c22d7c189801f032a330439382150062007c0ca87790e921e22393c7b30eea19dc3db87b104161e522efc471108d0b762ef84c284c306dc16e82610e4e1d2c1618ee28e971c9c28a87dd0056151c429879102e21b9a2a3c3190626151a393c02b06320c4c39385d112fa12ea393c031003e36cc0cd851599de2052130c2dd0062007c1308515033a066437a851b10c11456018801f04d236cc0ca426180560c6418982610a2a151e2e884c28a2b0b7442987b50e921f7216ec1b700560c4c018801f0c9a173c16382c90a2a067416e884f0faa1eac66c89cb0f110b7616382c90062007c2e78515033a0c4c18a874b0fa61f643cb8d0316f2336416e85470e4e1de408d89c1174a2f945f3815506ea00423a5c2c7059200c400f85cf0a2a067418987490f6233643ba89c117a51d26189874782e62f4a28ac319062612ec26185151e5d1d160158b5f0626139239cc61916e506de0db84710ea906de15b874f16be0da418c8313062e009c1b0802f0e7206dc3ad86770eaa1d7c3ac820b18e2180405780fb0e8618cc6938c6b0bb61d343a58283177604c458541b78eaa0adc3a787391a061c74211875106d20c5c18a81b704760f641f087528e732d7c1b48313062e1d7421886790eb61ca62e983ba8e43217c431867310c11826018801f0bae23d22d4c2e91f6913965b984af8c322de215bc4af05f60da4189802f06120adc76d82a901fe139418582650eb21ce467381e506261cec59f81bb0de21db2272c36b0626009c1b084e4856f12bc1b58313004e0d8415b830b09cb0ba417682eb0b2216a215bc309003e0adc0188ecd095e00ac304894d09c918267c587b089cb12bc238883e895f2d7c00f84e5095e0c24304809d129a0b043908239046e098c39482070b0a11c43bd472988e21c963d48787041e1efa390c89116be0da418b8361062a3404185877b05d63e14236460991220c2427282b700562d7c1b4831706c20c5476d82bf015a1dec2d0860906160bac7c2846e8c130afc056836b06c208e411b82650c12165428389cc8c13081405586090e4219cc3b8873f02a21d72390c75b0e1f1dbc0a8873c8c131d7c3a081510ee512be272831316be0da40178309095e3b6c15482bf01fe339c3ae875b0ce602b43af44af895e00ac272830916be064c3d986090f6a19cc3db85850b41182618c8313062e1c3a257c02b056e1394184831906260c5c0138361016a02bc175830b095e064c3d986090f6a1c3e16086331e7e1d1a304cb5f0ce61ea43db844d08dd12be1b583690062007c15482bf015a184c25781f089cb099c84082b70a0a1464189802706c241dc1858ec905d602bc39041938626064a24ac2e904090f2e2268cb685bb40ec81a42b7861200ac189802706c20adc15e82c105ba098c18590810b4a182216ec02b05ba12542d283ca892b0c4c5bc43cb8f62213c2a5886085bb0c641898031003e0c3425d822903290ade15b84e50626009c1b082dd0796125418590810c130bac4f585a98fae1f0a24ac319062a08e413184e913390f2e01585a485bb1bd41338cb50e520b4a15bc02b056e16943ac42b780560c4c0178369055203fc27285a519ce3b1c59f8b79061a12244274193a10e2de2052c5d9077500ae2d482dd0b2e00ac104802b092a0f2c16e8597014a2d7c18987770f8e1f1433987c90f7e0bb47b884470f7a0c2c13283e30e4900ae3a2849505ba02940c981b9003e009c01582a905ce0aac44f809d0a1e0c2c1328081017100ae16e8597014a00ac1748d4f210100ae01783690e8a029424a836b05ba165c1e582b716be064c3c1870f0ad60af407f81eb037200ac189802706c202bc57d80b900de339c304875d0eb61d24383875e8e1f0dac1b48317004e0d84387830b0472) (ReplayFast.packedGroup 6 0x1fba076c305018620043fe87f5088e1fc4226831301da3ecc38040ed860a1d9c3fe80cd0f9a09342e382450e9d03361828db30ffa03343f881f50e01033618b80c3060a20046d987f5019a1d3c18a8447211e31943b381510e59033618280c3100203343f787fd0bbe17ca066c313062e10940c940c785da3332061c30516be194c061877b0e42033433987fd03862d7c33985f5018e0b9c3ed85c70062007c184830b05020aa415582630f6602743ad878f032a08840b686af151a1c4408981e30c4d031e5af86730fb617d41b48319005e0c543f582df0612040415e875b01fe031c3c782630a122804840830b10b21f1417585730ede03b45db40c791220a3c2e38249040e1f140d080c706160bac3b782459dd609c2063c23704ca1cf477b86c1211a031c365420784920a3c17487192102216413281a30e7a3bdc36086d30d9609c4063c0c70ede20c4224814a82032d7c33987eb11221f6c14782df0b8e17d418b83150f6604043e282e90e32420442c8239048a098c1328221040e1e3c39e86c10ade068c38a865d0d9610d406383dd106104065af86730f661fac3ed828f05be171c2fa8369063200bc18a82db0dae1b54362871704420c2c175876f02020e542848a0110b215cc32e8133176d0e563d9820f0f1d08861228263044205b43c741c381860c145af80cd0ce61ff40e182b90611070e12d8b5f0ce61d6c185889105d6388438740cd96be030c329877b10ca070c1ca8823019a11661f2873e819b0da41b08e21019a11ba1cac653060a1ffc0e185e11e260dac1b482e7210507d618983170de5070e0618b5f0ca61c840e181f50a3a27320facb5f0186194c0fa41c381862d7c32981c303eb23b44e641c38f22030c43287dd0b8209345af86530e420c4c18a84ef0386214c0b889cd0a0e216c1a9847300de396c35b86b90dd21b7423184930ade150c2d041c381862d7c32987210a1e273206fc23d04720c2a061c031003e0c1c061883f059e207c6d981c30fba173464f901309de037c40a41c3818620fc167881f0b8a0c1c018801f193e404c277881101bf33bc285819b16be2184329836106d6162c2fa87d9109e1e3442b824902e211cc0d180df1dbe20bc1ca86b10d821b84110861b0925037e3ec82490e76403c0e18b4b0d82195c06f86ca81870c1c6828815055a07d41838d0501860b96167880281870c1c18b83151012327c282851b101a1dfc0d18db30f9e09240b88459100a0f6476f8fad01861cbc3b4900f05ca31e222cc171049220242e185f5072a1164357822105023df222cc4730b550c1e18287fb036e1fb2167c313062e1ca2159c5191df90ab615682b2856f083c3dd42b384d214344e142ad8abe0c1a14cc319062a2034284877e84d70f84402425d86260c5c0c9c5e1077900ae5af83130056064c081825d059e0acc2f28b7904d61ce4434426b96be0acc15b81930cea147c015825d16be0b3c15982b711f60c1c42982990fba0c4c018801f04d614547db82ad0f590ade0c9810304ba0acc2f282b700562d7c18984e50ffd0ace1598319062e18cc12e85cf0326040c0158369062600bc324860701fe2d840838b2c82172d84596810b15250b3e14c82b70a9611643ff825d0326040c0158b5f06320c4c18b85e518620b3c65985d30fde10345b9454b84ba173c4bc445984ba064c081802b06d20c4c2a58f030862172c0c9810304ba152c78183690862211c1e584588a97152c0c9810304ba17943a245cb8b962de22f2c36906260c5c39484308b972d7c30c831316e5152e0c9851f82ae1cfa14ccdb304b9098613087f484bb064c08182b716be0a6418287fd0ffe19cc40087f5079632c40c98103056e0c145af82990ffe1ff43fa867310020f2c015831316f2186430d836904ba1d9c226846d0862064c08182b705320c143ff8b5f0ffa19cc400802b06262de430d86190fea0f2c12e876705f2113433685ad095f0c4c18b83ba84bb1f84081836906260c5c0768bbb178212bc167423184ba08c21e5c369005e03fc1e580fa895f1bcc218429996be0a6428f83010bb6064c08182b70056007c3fa84af013a0b14326884108461cb41f287ee895f00bc0c9810306d200ac25780ff0626339a2a3c5d906260c5c1da451f856e0c143e6851f06260edc3f783e507be1cb476f87f08a3f0adc0c9810306260fcc5b0828d11a61f82159c19306262dcc83e802b062619340c9810306d2007c01780ff0566027479f4459862611621f9c319062e18ca14cc193056e0c6418983170ffa0fcc2a387db0532147a2a3c193056e1ff4015831906260c5c25787eb050e147e3198b60895f176c30382b10c910fce42f8193095e181c1f944af805619340c983130062007c3238cdf0bb621443ed83f3056606743a387b287e70c4c5b9810306d200bc07f907c860f0c6418985d10a1a12ea0c9cb5f0602064a164c81910860f941ef87351dbe20a2130c84b0cee210a0fac80b036f0c4c18a851906a1064e15b802b16be0c641898193036e130c18685d7122906de13081b7056e1fdc0fa83f30ffd07d6015831316f20adc2a581f50f350b0e1f2872c83eb064c13081b700560b0c0c981b7005607d2161c12103e1064e0db8031003e064c18382c3095e0b1c164819c858706dc0188193003e0c1c7b18281056e1fdc015831316f2))) (q (ReplayFast.packedGroup 6 0x109c07680ad06320c4c18a807f06a2151c238846b0d2e1a4c21c812d1f2e3cbc07980b10532430c120827b0a4213b4074881e81e703b403f8157084e0c4c23884391f2e3cbc34d831901e606442eb90c30985055e07680c706260c540ba81571c021d443a7871d02aa0f843a18fad0ea5055e0ba8157062603b47008175015a1a5c0db8b5f057e0c0410541578ff6055c39d42bf904a208433b87ee849f1fbc105c2c30ff90646018801f03360a140808b3c81d30dac1b0831501d20e047ce4147828e0a6423541798b9e349a0bac69b02f205d40c8864508e1064634d830882f30afc1844175803e05d2056c01f032202b4165820b02f205d2105c2cb0d061804056820d04160b741e5824e85bb0b2c3418eee84170b2c34181910c022c5c2ef820b103e188c16e4285850a1f8422387ca8597082c41f427b86320c4c7c3420b841603b41b682e70a320b22105c68106320c5c105863308e1093e63682ca841702b43408191003e19342138174815b06441b684ef0c0208340768031003e09ec28e85070a1e066c0f780ad0ca6180410682e70502082c1f9824f06320c5c31983ad16a9093e3e887ef1036093c3c043f38f821e2c10987f884f70644216809b205610b40c884490c0209ec1f9867f0d06112c076442d88920fcc33f868301da0c4c18a842d0bb20d4c225c07d05ad10b634181910c020da418983170c9e0eec216444987e610e618c83170c590fce0c880ed076a01fc21c883f07e611c221cc6010c9218240f7419181da0c4c18a819100fe0d4a1dac0ed062a0c4c1a9419183220ed4300820d020215841ecc903109d0ed6300820d06da21343298615218643045af8b3d05fe19ea1b6c8ed01d90c1e2b085a485cb046c7f942d98f461c8c1f087a085330da418b8361062a3e12135c75f0eb619dc3a742498492112a11ac30b0449083618c8317089106462eb897882eb027475f40ed90122044076877f05320b6440981750ce21a8c34b868b0fda205440b85f5041a1444135823503221eea0bac0ed0efe0b644098b5f004e20540ba87ed0cee205c4bc85d907b10b6634e8ef484d7009c33885bd06320c4c18b87170dc60b9440185dd076a329420585430c41064616c85f5004e19c418b83150cb6064432c420d85b217d412880270ce2178c18b8315101626ac18386ff0dd21c5485c865b0cb21eec0c8c4350ade0f54106880508721da20bac69706320c54284830908e2280432285a081db007c135881302ea064440a869716be0db43f6830908e20afc3228f6901d90db633b8213102e082c3dd419184d6204c4058317062a009c33886a30d163bec3f688170dfe084c37487150f76196c38c8435101a0f547bd8eb082eb0db440a80270ce21a8c34587ed102e084c10a85f50f761e7c38c855f101a064427a87cf053605d46468f5e88c30c4c18b85dd1e610db634b85d70aba0db45af8979102e19dc3f681791d7e3b1c18443d990060b961ef83e511ad09ae18b83150d3a0b9401388151a0631f4397823b07b209aa226c55d0a1e12ea224c5db0b71111e14b8798877b18042e78d98872b0aa42a3824486db0c64189855d09850c1e2df84f10bcd0c16551875085e70c4c18b881c85cf17644bc42e386260c5c21483bc85bb217c1ef882e8323064418c831305b90886110882e85bf214439b83e310550b6e11d824103a50b5e40c873507ca210a122c829048a2062169c69f0d1a0ade15482718e6a09c441442a986d20c5c1b0831507aa0f6406b846084e30f8c421424587c21cd211ac57305c5089618280270ffd030e01380c310d108061b68d0e838707ac7dc41a180c63e320c9c29d132d037e35180de82f31a6c0bc40678402019a0b9c5cf0ead05b61cf8e9e80db0e2c03640278c2a009a08fc23b1f5103b63518e22819b0c447bf402796be03b4013877b107e03341768d01047241d408f85d50e49047e0668b5f01da009c3bd80ad107d009e0138173018f0c54189802b80fa0d4a013c0c3019a031c0c98741034204bc01581510ebe009c174908102da08e47b48204804f009c1b0811e83433b6c0a8875e8327070c06680ad004e031c0978361019a070c0c9811f815e007c71140c78386033406382350796175418481931db6047c0d08224846b031c07680cd0186219c3a0877305d60c2c122823512e109160a0846e818f03b406680c3018e219c3a0877305d622440a5823588920f8c41a416d8186033418582630f2608e418480ed10ce05cc1b583690062007c18b83151ca61f7c76d82ab0f6e0654309816d0ad633947368b4709ea2172063c1c3019a031c17685d51122064c76d8a21044b1d843b1820f0ec9031e06681c3018e3404184825b015a0b4a0e1c17306260c541a981c30e7601f40b941c38386030c43185df1ec108861f1873a840f3da405b41c381da217a0b9c81101da03345af81730baa27320b9c0cd02e61dfc0568193056e1e7a0d0c44d08d9064e680823905da41d20b9c0ed139a2d7a080c9c10f121de40b9877481db033413380c301da41dc43140ed819a030c2f78d050449033618383050fea11bc18287fd0fea03343e6824d01862004223844d0fe21d9c08087e10bf60a3c076410181920c143fe8b5f1202030c4008319062e183465982f3207a15bc2bf82d712520b840d282350dda395c1ef87f70bba) (q (ReplayFast.packedGroup 6 0x106e59f8e1514b10fce0588b2107c701646ec901718b20dcc5e643d98b2e14dc57080591bb236f41c78c16863b120418e8fe50ac90f5608a810914850f2e08483f1010e104c2fb85350d99021e0438e2c877f34cc5d3417f8c8a159200fc01f02fd063e00f818e876b007c20d41ad803e06b206cc01f01b1033e00f80ce872b007c8504381803e322a19ec01f06790dce00f8dd486db007c7fd436b803e3fc21b4c01f1bcd0d8600f8db88633007c3024317803e390a18ac01f1bd10c4e00f8ddc860f007c6414305803e3432179c01f077d063600f818c85cf007c1b9417b803e05ea019c01f00650b8e330846a85bf114c0ba42dd8c8a0b66821855685af0eb418f41ed803e165c645906b03d90b4e23d8594859f12242a942cb85fe254207dc0591c9607dc7068e61025e131c07d80fd0b1a02fc65942c983d212dc13542c58c3a104a161c95f0136233212ec489037a097215fc01f191609841fc83fb1bfa385a13ec61104f90af62ce8da0856f0e8c75a42ad803e35bc1c9808b06560ca4252841f1a622872130c01f0a6e322c2cb839301123fec130906b09ae15946d090570b4d0aa61ab9020853319843f14285828601920f6c1ed1c7909ee17f891c84e30c8c19085c909a509ae74683a71e1a15ac0818fe484c3007c29b83930116432c6d2425d8aa6001c14d821c849f16c4204424985fe0872122c1e91b5e38d41ab4235833200740b185e10b7108c64d189b50cee26da116c5e104610896162822c835706ac2818cb884433624685420d90fa05540a9886c841702342038e0a83eb0e7c1d08dcd13fd07ce2ee8d4a836f0d240dacfff09b23b0a0d7c619035e0e9c7cf8550835f3a3424085528353348c05a4191803e06bc0da803282eb007c6ac905f0cd903b67358cb9140503a653e81bd14a9037e1a58e8a8187259c4b284f3120d007e00f831316a102b60ee81e117bd02963bb8c748057049c092809b0599007e00f83b500fe03b2013c3ad1685007e015801f004e1fea015c02b003e1e32015c01f014a00ac1b68027044a030c1b5856506c202b4076883f0a161a1c2c58f690411031e1ba83368187007c0158027044a030c35340ad803e084c3e1401f86da007c28c80ec803f0c4c18a80ed06a203b40ba80a50056009c112867106d20c5c18a859d003e02b406f80c707aa3afc235843101360b6407482df0322208c3f7882108aa1e020c8c8c307c220c2074c7310e7a0f7c39940df803e0b22056c01f059210d400f802b004e08942ce8f690b3613bc3458467015a0eb4052802b004e089433888230fde206c41088250b8609442f387130cb502b618a8b7f171e33c4570401f81da0e9c0ba86c3003e12ba018cdd91c5e2ea200fc01f014a00c42f0819b167502961b680a50a1e03b2052c36d015a0294061c02b004e089407686ad10be031c2ef8220815b0db40158027044a02943534027815a03a401380ed0186031c16940ad8056030c05683690626037c21783b681bf0dac01580ad035217742b280c301be03a401381910d4a0bb400f8031036e06740f981f51f161ea20fac313003e25341db41f3862a34940798ced04e106de15e81f2835312bc0564191859e02b2074c02b0186211a06fc3691dc210bc12e40c3815a07d401580ed06260c541a8835300de01fc06f87d9005602b484980ed06260c541a8835300de01fc06f80c301d2217c013867106260c541a884ef06a601fc18b8845077617741ec40e9805602b484980ed06260c541a8835300de01fc06f80c3018e0a0415182a101e633b4074802b06d61d6c3d984610136159475f40e986260edc21280e90e39030e1898315018e424c18b88650e7e0f8c41985df07aa3f8c06140df89de1a8c06f85070a1e224418480270186216c429893b05021e440d182490fb9040615e8f96815b06a4056802b036e04040c88026836f031c07641a9805602b4344826705da08d2080c10110c9064634782d682f306a42c74147a0121be454c40ad815a00ac07680c701861a8c350849110bd040622c8822815b02b407640f3847634ea056ce9105520912052c51301d900be03f81d2805700c400f80ed015a00bc01580a516be098441f8cd90a320ab407986f5060e066c08082850b4a430459e40f38c0e05e2052c02f107e03b4189831506a603b4017807d0d2203ca015c02b05820c24861802b05820c2434a802f015a03b4103807d056d00ae0178313062e00ac0528fa081e702b415b402b81da0c4c18a802b005e02b41ca40e987c61d4a017c02f036e03a47d780f3058a176c117820d0c0e064431590c3046e08ec0568f69028d06de0748faf01e6109c6d6419181d23ebc07982c519a22d7c07480ed1f5e03cc056836b06c208e411b825b12160c1c2b085071ed234642d041579a122a42079c0ed015a03a40798157005e031c00f82f319a602741b4890b16be064410686070c5603fc1828aa30e3a0f943ad419181d203cc0768cd3015a055c485843916bd055e017801f19a602742ed8369063200c418b8697036e055c5af826b02ea066411982b101fe18cc54541758a3a27c20abc31906261132079c0e90bb603b406382e31dde1a6c349824f1dde1a6c34b80e901da0c4c18a90c306a20d4c03f8f690062007c07981990a02082428b8d5481e70b1c7ee40e981da0c4c18a835302ae) (ReplayFast.packedGroup 6 0x42d41a9880683473d9c5ba419f807631fc0d1827080a7014c0588a5c80a7014c6dd8b8882b33da462140cd81f62a3c0ac80cd033e08040588a74840303340588d7f062229f45348f452032291a0cfc31100de067c5c58e17090207b45cd8b691e8a406459941ed8c3e1534257419f8a863da40f68c40819b0804258905312860e9c0668a390ca23f7c5169019146503361d385430722022c0cf800316aa194425f8e090a820b9c1f68403019a2cda100c5431ed22dcc0f6c5431ed20c445bd8f451afe2cb40bfd01916c105660bf815916ee07b40d2831c83db05fc0ac8b7700de038c1ab8daf0b3e22020acc17f02b21bc425890531a3a250c51f83a703d2373c0818a39082e185477f8e9d0a76167428e8471003a08042f0904e82b30e4404581ed0962250c1d38159171a194425d8b3482b312c44a183a703d2373c08180e307220dd472e8f0900ea0fac0ac83c1098e06e42f1812f0d7e1484057859d08e20a7a0f6c0e316f201bc1a981e909563c2403a84c70372148c292801d0b3a36ca0d2c4911b5d05fe0588f671461050629b8597070207b473c817e81f72a3c00ac141002a03ec1be813781f606942268137095202c4582834f1e36164c57183c713da11bc2cd89ee89530fcc226c0fb08b228bc36c8b44863b02c453d430184c2372405b40fb834a0c7422684a901f6012c04483170a520e3c1fb86fb1a620cbc0ee8d4481f7021404483170a7a14a41c783f706ea0c441af86fb202e38347408e6108ce04bc1e083c508ca15f42b78bab1816077408e830101f6153c2a8821d0b7623ba254cb47167e027c25480b6889b0c74044836d034a2de404f808906da02dc810834f18450c760448317063a069459d8137009614a40ee844d0a9e0ecc240832e889b022418b852903ba153c2408e8d0762419a18ec08906da069418e844d18922c94810849181620d5a226c08906da3854226849109530d3c810449181120db451f444d963202c4536431d811210d40c341a5834a0c741bec0591bb22d5a18ec11901120db45ad421f811201646ec8186834b069410f8259968e3e94248421f991a113456c41a5843e096418e8f6703490c76020844d063a04741fe8321074e38ec218846f0c762b9a18ec041089a0524571832309020df429b8597063a368423784550612335447e444d84c23da21bec37d15dd0f7e29b8da084b302241b68500843f2d1c10f826115b1087e18d84ec834b144c51e418797b60db45ec416b840e098405b4015802a2d746788b5d02322cec09b84a903ba37c42408e670a2504de70a8507146904666468b3a81773da46468ad8802b145400a8cf1173d005628a801519e202ec5bd844d148102ee03784c2802b14546788141169601646ec801501761674361902318c102ee31d8041092212041908da1074e3f0408e850c802b010402c8085013e102c18880b70086409c22a8e0d018e04c409b813509220c8463a8e81075606941f083df030e057c37586ef0d6a02ec3688119002a087c0b582588a1b38340988b3689cb143c51844d780020cd41e38b4488c702241fb839105cd0c7632281eb204e048401a8fca8283050418e84d71fe9050618e84d715720c7426b8a8308c614641a7851709ca0c7426b851b0a1a0d3c55481f1028211ac55b87a5157a0fbc066414186ea01741c8840302823cb40fb8e05157a37c42998d670902131c329832d056a119228dc34f0a361436554850c8a370c4455e8f4515411466272831d09ae14645428c8d1511146618e84d71ed22ac2231c31d09ae118a28bc31d09ae2ad2286c1f112b23dbc4af44e5863a2aec26bc4e516b6143428a8b3b09ae145c02c8cf11afe07746ec81af1c1a04bc6138c2517f6307408d8403071e19848598ded08c9145e3868bb289af12a42728b5b0a1a145459d84d71cce120402c8cf103ba37642a7852916ba0c1c5ab44d79cce1204386805919e207746ec81af0a9e31d429481f717722edc26b8bb08a2b143c254451381622c12287c0b115b514362728b3b1eba2d42283c0b116011416102858c8a0702c457345019ed22c1a276cafd1ed22faa272c4a909a62e2c5c684e517ae399c240805903ba376460b8df11836153c80b8529060e2eba272cb8d17ae323460044d78b363ff2269c4a901622b82261c09f016d12a62548a308977100c25f8e090a820b9a257c61f1a3d12a670a8b3a8923010419143d9871e0c64223431f896636fa18ec31d063e0f6423184911b922ae2248c31d063e0f645584463951a385451343d987b22d44230cdc916b111366e48b9a87b30f645a38e1514bd0f661ec83f39c2a28c21ecc41b009612a419783a7145e19440718f0900ea0fac26381b90bc614842ce83d91fe6046c59343d9967a2d3408a8fbe863f0c7c6008dc918310c7e5a18e1514710c7622683d908c60c6c18e901f08c211c41db8353075a27a218ec31d1eba2d1a18ec5370b2e36041d6800100820c7c3288dbb063a04545b3837317450f662268a9707b23d9c1f98a7487b33d9c51c80b107b1118602181eb013a02c408d83ad0cd511362268b5508c2118e7ae8a8c88c33d745a58cf108b302c456c444d889a3d747b38a2e889b11346408a3888ab0bf46ae444d9ece2942225c11516d1112647b830b05d63482223c38f08733224173442d9bee00ca052c0a51635))))) (q (q (q (ReplayFast.packedGroup 6 0x39045a54075945e15bc1ba80151cba3c2456c8b49035e0f1c26683810a6e0f3403a8405080e03846fe81ff04d607ac59e4087849a01dc1268087014b023c198800b02360f8c02c8d7b013e0aa45a58d9301490aa602c8d7b1bb200542098d9305520dcc601441380b237640d7801487c7046c02c80151bb20cc4047800b07c6012c0de8ecb169e0b945ad43e380b235ec0d7cb4b16920dcc5a2411b811e0cc4005811b00b2031c2638e4b03ee35ec6ec8b3b191a300c604854309de40b429481dd18e5046e0478331001601646bd811b1836023c198800b00b2376400a8bd703ba31cc2948307182d046e02c8d7b1bb200540d181af02362db45b3830717a22f1c2948c72835f01646bd81af00ee2f720d7cf0d03ae06bc02c8e81078238340978dd9002a01dc5a28b4d071e100c6fd43a99e6e2cfa164cd9318950aa65ed81559b26301a00acb29059200540aa9017075201dc04382a9202e143a154ced306622d3c2778e1709023dd469981e1038228ec6f882a91481021e22c808680ef077403b43c783820f221d4c331011e03ec7698b4f0662023c07d83c71a660cc404780fb009602245ac8b5706b612c41d442c9802a0b24594430d83823dd2164c543202e0b220a7c4ef03a2081c52781bd061900560aa814f002a15c45ad43a988660cba00ac3310752023c8288014829f0ea40a78e2b16a1088e7558380829f053c1d483e304460ea40a783e30401088e1118ae687c7055403783e316b1086e05b81e91b9e0e0475583ca829f0ea4037833102aa023c00a84ef0436053c0378331011e005427783551c56104c81380351a8d104e0e0806f09de07445b08107112a026c35e890487530ea45da8a2d016210542098aea882b0554044836d15ae01646ec8bb0882733c45db43f39776364c5d1414f829e2cb21f8c25115b90f2e29b8fd507010ea680b84e485ab2b646c98ade84472d6c0668ea916b1086e5bc8d931c56294a0aac00716a9021e59d8dd11461001e003821b0a1d001e594824d000e088c1ba831107e2021c2948b5105aa04242098a3116b6351c0e08549000a01d410e815501dd0b566e78d9d096e040c1d384151dfd093604783310015001e111808f0662086c005824d05aa023c198800b044619441d385071d1a120422c800703ba0dd4328810907e2104c2e28311037a132c27c84c907520f2a126c41b049a2c9c70a8a2c849b0dd418883f10212021c3288413074e3a34240824d07e628bc5a48d47038215240028075043a055475243f39c2a001c0ee8a3e849b19441d38e8d0902093472084cb079306f4517424d8ca20e9c746810901120fcc5178b4b1a8e384c0028de304990b560588ad6849b28ec70a8b44818b2cec0ee80c48447088c0478331049a002a12ec537034a0e3c2b582e7058e19041ff9079033909365978e2b147202c480b8ae08447086c11180b11bf22b5a111c08f0662002c1ba8f371bf228b210dc70d1651053e5938d931665031612e814e80b7040c17e815f1d72031452c81c11c823c24070805a80ef1224003405b899a07fa003c375037a01dc27c800709f6087410b84cd0b82093411182d50d821b2c02d83c9066907fe17e8eb904360b840ff42cf866207441aa82cf17be293c17e81c1123224947be8920859f37440de8ecb14c509460de8eca829f122416781bd043a001c27d8251029d0c361aa8a6d061a248a25dc357213d0b5e24382d685330e3c14c44af8b320c22254c10f082106961c781a489330e3c232449788020b9a1adc4991da601240b48571016e2d6c1ad80a71da2075c518831b06ea12a46f88f6b1e12170c5a784cf092e185c72e86e5078a1b32254cb6d05fa1b6410c8b9703ee0e461c88fe686b72d3c1ad810716510d6e17e835a89330f8c248c0b7089b3da45a843e39da612ac0f4849908aa373c081835b82be038c5184053841e25fa005c0fb0016014c547435388aa231a18ec0fb001602e4029cb5500a60c7402c906d1afe0d4a18ecb5500a60d6c18e43c7a0a6144a1adcb5909623a341d386511fbe0d4e5948333a0322d3a18ec0530a860b265a881599ed22b6a029c2c917320b24029815900b21c346ec8bb306e62e4a164cea916b505660ac83e318b907b625f8e76834b100429f82e6833f14dc164405380a62b947548ae680a7014c0cf81a517320e046e78d9d07da040c6be41a59d52414c51f84b11d1a0e9c3288ea91a6a2dac222811b1669067e0d280b10ade05a451e8f09033e2dda0d2cea90401014e0298b231d522c82029c0b100a605641228c5c82b33aa45c6405382b202c4754805314e9068e0f6835b1fbd03366788b5c8017002c5ae8cf115b5014e7b38c40801703ec0668a8f0622014c0d181a5063a3d1419983ef001636ea199cd7f16ce40640588a44863b014c0d18e99034b0c440d28f450db235fc14fcb6720322cc20d2c6d9172d068e02981a306a60a7c18e81a518450c761ba831120a612c423589430b260c7453c83c70666209c85a429f86a6068c029829f034a318a14fd053053e2a021a9c1a300a601bc1a98d6918450d4e18e86d917290c762588943074e373c0818d9516ad0a7e2588943074e373c0818d95172d068e02981a3016228c20d1c20103462d62100cf69180d068e1ba806f062207a46e784ab0206068c72286151d3a3bfc2ce852908da) (q (ReplayFast.packedGroup 6 0x66c23d8936849b25544a78cc3063232f403f801c846701fc4a7415182a23a3210fc3190c95086623e81fb806607e61d180c0833f0dcc336813f133e008c07c4153896e36740a8d09d0ac9053e1c9808b0b0a05d417c81a881930e040c7872a814f08f465c8cc8814314dc6e785991cfa18a480f85671d6a10140934083809a367429b8d91014101de29b81e721a5016e0f38d96800f001c0cf40598726411c1c04007814e01640f1805b0206053c03b804500de05a41ba8113000e344c7068ebd03f607e40a98151043a2d546b78e6101060fac1d3832f090212942a98d631e2d020e27a8255109241ea003c05b014e0414089805903c60dd404980011b760cdc19a83c5000e020c2958b5c8107078c041837506220d7c2a7855108e6170c2fc83f50d9d001e053805903c6024c000814f00b603246dd810500ee01140038219065e0ec45ab80771ade419c189808b15ad0866240854f0a522d5c67c900a829f2d4402c8f01014d016e02c8e5f014d01665ad8077029e37246ce84b700b601642b780a708c235ec000809303ae38cc6da414f80b62d4405380e185ba00fc04981df169d016e02d80c9814e044c5aa405b80b6016423080a71af60004048405b96a21be4053405980b22d6c02d8077014e032425b8d9d01c2053c0638b6c829f053c6b784b71fb503860538077000e14dc0d7853701c208061c080b481c30ff420e8b2b040103265ae8077014e032429b8d9d074e12dc10c8fcd0402185407080c71619086629b8d9d008a0e041cd8218840308042b542199e720ee46c8820183ae0252064c0770192029a0ffd0a3118d032629b84b703ce15ac30a8d9d008a36441d380e115c202861dc839b070101665a88059014214040ff8059014e0b7410080c91a11080605380770956410c6cb40a189de0282064c1df17f9016602c8b50818f077c7f4405983fe03245ad80590143029c01f807702d2028202cc0a705b218ec30a82dd00b2342463a8f1f018e1aec10884f10cf903260ff85010402029c06481df1a11080605382d90c76185416e8d090d7611547f741ff96a2029c6f78b54835f079c7dd419f800e02e20c8c5370b32162a0bfc59908e103360f380cc82b716641ef41559ade01341978f731c61053e1d88d9c826f006c74141358a76125a07dc1911fc101de03b80a681d306bc59340e18226105a066c5991d2903265cc82dd16d103166c08ad2814f001c54740a198ea39840fc8270810f18a43534077807a2cea03ac5e10771016e04f80070169005629b8d2a800f021c02d8007002a047403a8dcf092101d602d8075000e005408e83fd011e0cc403b80fb09de074405085a30c7610c471383a7014e0b3c17280351a8e29bc6e38a6a814f0dd46c984d70641028619884ef06aa0f1c492407780b601d4047833101f613bc0a781d106aa345a02dc075000e005408e83311e1a075c02d80b100ee373c05084ef1c2e167c2408189014a0d5c68a8a3e814b37c45ae40a1800e005408e80771b9e0cc402d80b11e1a075c03a835b1c2e12045cc8df1184901de003805b002a02c408e8f0d0096023c19880fb09de385c0509027096608cc03b40a180ea0cc4047800700b603ec27780150162385c08e8f0d03ae167c0508e6f097502861988007002a016c0588075011e03ec2778e170902047478681d71be2028425d405b80b62b6a03ac075010f01bc02d84e480eb001c00a811d010e373c03a844d00ea016c56f8f671455021e03a805b000e0cc404380b105aa04da043c07500b6001c00a83fd06ea0cc40528381026e053c6e8808680eb016c287805b000e005403a837307fa0e040628ae280eb001c00a811d1e1a075c1fe8089016e029c1c982e700ea3b4c6b780c91ade0ff4044839305ce14f4294804b12e63442064cb6b05fa0e4c10c81f718d204fc18a80bf1a5d01d6003801507fa022408e80b707260b9c29e8f0d00b60cc409b81ef09de385c6c38074818b1b6451540a580b628ac70a8ad8814313bc0e080e880b7033402d801506e60df203bc1d70096409c2778e1706ae157c2b1909f0586269c50281c1037a0a8c526405b800e01646ec8015023a016c76983fd06ea0284740812f078203f467a80cd09322d5a02dc331011e03ec02d807719e202941648bf4814b055410f800680ef001c261805b0662023c07d8015008601646788dd9185213bc08e809d011207bc60f8317086614f41978075897a3c1a02dc331011e03ec02c80c7099a383409a8c7505c20312005cfc91ba5001e5aa807500b6023c19880070162002c56d8d791d822d6c5ae837316ad01d603b8075011e0cc4005800705ae35fc0bf405b80ee01d404783750662029418e8007098602dc02d8f3709c9016e024820105ca373c02d8b60814b01dc2a1849080ef023c1988077014a002c03a850f1d822d6c0cf8b5c814b01dc03a824d000e40642618a311c8202945b5819f16d902961ba8e411d463974266811502b60bf40e080c902be03840ff4077834601d4199800680eb02942698075014a093415483a9008602c46c98015037a01dc7658b1905ca2c2a1d4c2a91b26374451a42a988b20dd4043c3a9145d01d603a8087049a029415485030162005402582e507e10aa603a8087049a00546e88a3f00960b9408dc1bd1d9628ca03ac0a5049a021c22c80751496) (ReplayFast.packedGroup 6 0x1a416180a303b6024402880891b9a01a416180a30b3200340e8816483b73b5c2c08d7308a2426a051c00d012202246e6805100d20b0c29b81db031e094413d80a3185a3c745de41db8112373403482c305ba076c04c8e3c85870e2c26d85a7068e182c855427b8ace332c79d40a383a2028a128c091011237341c5800d0a6e19840c884e1066e18d42b285d10d4a110c84d41db80d202246e6838b0a6e0b741f882c282e3157c74684690772178404d889711aa05c445a41138612044a028c00d00a2165c0e88599012202246e6840302cb11b418490610227115448d4051812203dc0448dcd080a101c00680510226120467281d102ca175c2ee90bd20c230041ac8927081a247a0b2c165012202246e681131b5211d40448dcd08060e2c29b840505aa09041eb8f7882cb003404880891b9a101c202811319ca074424080f700a205942eb85dd217a41844958b7282cb024400680891b9a101c202811319ca03dc8568da88227024407b8051071614dc0448dcd0806159471e81d7022605946d486352092076c8308b6104922df20edd0bd0916283457241138a6e02442b2810301123734201838b001a00b431a825108da074408981bf125d044e18481bb0896317c13d8c3881ef0e2c29b8089059e3732028c38b0a6e02440448dcd080a101c201800d01ee159c79d848119ca175c30a8da9215a42f402840f781220224006811301ee3584051c09b0145044e0898091071614dc0448dcd080600342b281651b5218d42ed904903a2026c47141658716138423f816505a9044e04880891b9a100c1c5800d0a6e026c0898563005a18d42ed81db04a335dc26d82031ab2169a0edc1d111c500b61c584070c9636a433184e108fe34a42c7802d015603e2089c0910112026c29b800d0aca03dc6b080a3a0c22272028c53704e236a423a858f03ee044c1bd80510145044e5898e451629041601c832281ef129c24d80ef9b523732075c9330cea24d2074c3591249031e22b834681270f0421d4091801a02e2018c35708d22482006c00d016203ac006853701ee03a401883a9151a00fc04880c7012623a2018c0eb01ee00340748a8d1bde00c2074c08b01d20ea46e6836d218e2aac5d28be9020a3b12074c393011603a40778be681d3022c0ed8393022603a45e9411384a2044c0778ba51d8a2fa2128caab153e17fc0748109074e365455641db872614dc20b8bd281ef001c5a080eb801a02c401e80ea81df14dc6db90c7063d03ae07584150e06364c54c40eb801a105407580ef011637348638a9281df022c18f8ac481d7102c045831f156103a602384328063076c684400d87ea1c0c05a80890086003401880e91106409c1b68b051b262be45748d3315e103a6018800d07ea1c0c0748b471eba2c82074c00d0062364c56c4031801a0fd405a808900861c0c0748883204e0db40a48031168e24e4020836d064612040ad8455061203aa018c3f501d2220c05a808906da0524021902706f600346c9803100020c8c240815b08aa0c24075813102722ea2075c46f11f903a600683f50e0603a45a380411b022e2a074c00d07ea02d4021870300c615bc07580ef086a364c5a18d930a861c3407440ef863602246c980ef03d610fa077c0ef17de0efc5f140ef8e1a0fcc1998ba881d700346c980eb0a8615bc07480b506e60b941fa8537011235b4021838b00c611ac07b400d87ea02d400683e315bd00361fa8537016a02246b680430e06106c441902706da431c0068bc5185e31140838384801b14dc0448d6d218e010c813888306f60fb412881311c5e0034077810717ed106e05a83f50e060f8c2168c4108361c345e2441b8e060e2c29b80eb05ca0dcc20d8333185d10b61fa80b507c610b41728b730e1a2cb221fc5371ada0e2c16e856b06320c42216c3f5016a0f8c29b80891ada0fb42168c2d06f609440988e6484a32e941288bba885b02d41b983f507c610b45f38be906662f7a216c0b507ea14dc0448d6d00860e2c031842c887b0dec09c843c885b0dcc23580f704a22d9a07bc37b07da022429b81391ce210fc0fb86531c3616642ca8455061223f407b842c87c7022402183e308670d2c32143e38a6e02246b6870300c617fc1a5839b07c635d2049c03f01260c8c0eb90328837311420b8bce863f0e2c29b85ff1e160c7c6db441784e23c2a20ac00708290b9602182e4882b00f4559441397aa07645fc43f5800e2d4a1a9c30908de0d4a1f8c5990a6e35b41c582dd0aca18a4188c31108120e7c7bc43eb997216321f1c06d039f32ac83181cf04760f5a164c5371b6e384c1ff82c9065d0f7e0f38f2a879b0c6465e43c786c6374c2b243c58c6210221d4c3fd07010df632f86a486eb06946728d96811f023c05a41419b5605021adc38107f6056c25184b521990cde0d28446866b36dc465909d1b39087e29b8d910ace15ac2cc821e866704e475c41538a6e054c1c0433183ce0c2209fc13d027e23846b28f571e550c762c284531e590b7679382dc862b0ae41748eb704090c4e7078b908623102423e83a300650b8603b8d8f1b390b762db84090b62130216cc6831c8d0b56825858e814f029c6ac42cf880a09c474682c99d361592161c565049f0c64127864a849b166404481e9049a25441c7846c855316642af8fc484e302346ff82e684ab))) (q (ReplayFast.packedGroup 6 0x237446d88df13f61c1c45541c7871615fc6488346837f262410889d6837b0e2c1e783ff068e15fc23241b1830e2dba0d6c4011b4d067e1c5857f21160d1a0c9c0db08d1031e1c5857f018d061e4f181c7143619d44ef4087810e368c353417982f226cc4e4417982f20a6c14789ba82f3266c14489a082e34354102859082d71ab432f8da282cb333c2c8411b85b6046c0e9415185f20bd42c8411b98de05e208ac29111522284451410f9432285433b89dc821322747c788ea820b07fc5b740e98a6e00a419b40978716162c19c8464812321ac44783e5112501ce1ac83408073288c01c402d805a25040c989a5051626f2028c0510df22df2028cacb217a28a201cc8cf114a0a74462402d85f641944a040159e46376c6ba400d8072001c0168091002a0144006807302d62f9201cc00d005a001c51b8007005a00540488051001a00e4039c01501220c040284039807209840dd816b00e62c42028c007005a2d040d8800d000e024400a802d00a2364c15f8bfe80a3001c0168c10806b001c607402d8122022400a836d071637341fc802d00a20dac0ad402d8122005429b802d012e07ac4a68fbb006a012c2408323167d025e0168091002a150c04b85370e162f446998ba0812f02240c3402d801a024400a802d01d207ac4a6804b012d03a6006802d023628f2016c091002a00b429b81eb1f7612044a6804b01d23c745a840e9820a2dda016c1b1012202246e6801507f20fec074804b1bfa0cbc0ad841f013a075c0dd802c81d303a408481bf1e3a00b40ec8bf6821303a40dd802d03b22fea074c015001a07442cc8109037e03a2084cc0502b6120485e40998c8215aa00ac015167500b622a821c802b00340038099146e0264048801503d600b4084838f000e14dc0878c0d01120b9c1ff8de104d5043e5c18f1d16e1028e32085b88133003405b800d0122005401680a3013207ac084853701120e3c17383ff034a3b5c26384e10b7219047998481147a06f427c4099802a00b4051809103d60264084c53701120e3c17383ff06e9028e048853701120e3c17383ff034a07ac0258d911bfa3fe204cc09917163c7460040998072003404c80a3037e01cc56f80391b01028e01c8ae51cf601ca04cc00d01220054016853701120e3c17383ff034a07ac0348ed709c216e432085690b0235cc22881ac805b0034003802d146e00340168a39001a024400a901f0112373402881d1005a07ac29b809900963c346c8810308da03942f58a3b1b2a28f40de88d110dd026680f80891b9a014404bca3d1b262962016c3f50122005480f8089001a373402881d1005a11b404b90511715025e80f80891b9a01441f681eb0a6e06ec7868103009636444908e910bd621bc4688410805b024400a901f011237340168051871614dc2cb84db208d00b65a88d9316b1005600a800d000e296c00a800708263a5c5b14015813202440168051001a00541b980a3011237341f6838b04fa384c52e80890096087c0eb8e8d074e074452b8097037a045412485990952292204bc4a9148d00560068091005a0dcc04c80a300a2025c1b980891b9a0fb452e81090b320052084c1d9021206f41248a608213291c53f810f05890266006809101123734016837300d20b0c0e883ff034a01441c585370132012c70986431d1a087c08485b902a2076c2e985e101ca16641a3830904da0862084c1d702ca02246e6837300d20b0c1c5853709c239d422784430b1606442b082b30612026c52f81bd113204244c78a76821309240848a4881330034048802d011237341b9806905860ffc0d285371dae37dc0b883591d1611441e98d730b0209ec04c82c882e316641284165811237341b9806905860fb45338a6907aa364c5318e131afa3a3208ac909122e026c44e828d050e0a54488891d127a096c11240a3811237341c585371aee165c051402d805a06c2089ccf51dce09e204bca631b2629a2016c09100d201440448dcd0716003401682c303a2025c02581650b5a182c18c846b022603dc4f08f19061217ac08a89e30c3a071c50d4115837a29fa089c46b022603de29b85990cc61aa204bc0910112373403482c30716003416e835900da3a2c7ff847d073e05b419e84091ae616b404c85811b8500b604880891b9a0e2c0068537080a11ac01681d1012e012c07b82710b32087c0b8811313c2045478c402d811237342028407071614dc6bb859709b633941018e3d0aca169c13c809b005a067a04bc46b080a02240e8835900da3ab47458fff1242059c3f4833d13c23c640798097022a42fa016c0891b9a026c2cc85370ac618d401642c981822e420edc38b06760ce42279003062616520d8c00d016d00561c58537011237341ff81a5002a19842c590d509c208142dc82e90c6a25ec35340eb81d6246a028c00d00a202da0d6c3591ae9028e26d82c303620b52028c00d012202246e6805100d20b0c0e8838b0a6e028c02581db028a384c1ff8e8d05920ee407285990bc2174c184826d04320d1c08f844f200606b42ca4219828a0e2c27185810509076e04880a3009601a402880891b9a05940ed90a70abe049c78641db812202246e6805100d2012c0b2838b0632182c2d682c30a6e43542b2847d043208ec37b80d91d160c9c2358f4882cb0e2c18840a3801a02440448dcd00a2) (q (ReplayFast.packedGroup 6 0x3732063c3d3017a21ea04cc9dd12d20854497408d8ada00863209098802f003401c808d019a11c400b800d0072079c29c8537011a159c2b586410c6216e41c583cf07fe11746b6845b0042031a046c017001a032405b407387fe1c12035c26307bd014609282d080331bd464d801c802f003401c81e7203a11a40358017001a00e40f3901d050214dc2b780b90112373c02480b71b9a040c15582c11122424477f8e490362120425b837f02fa0064002893504de244a00cc1d9000b00641918005007628b46f18a3a803328d40e08b76802f003401c81e7203a11a4035800d0072079c29b80190ad618c400b85371ada0e0404480b28033003401c806b003212dc02880730c62051c204407380d60064028836f001a00e40f380b700d201cc2da83a306d202341664073807200340f3806b0032014405b806906de12dc1c584090c220b341b4900300e50236074827e80a3003401c81e7203a12dc240806b0a6e35b4044805080d7003401c81e70a7214dc0468dcd080a101c6d48eb501310066006803903ce407429b81050ad6190431881150032373400bc409073e0e6c6ce83591aea005c72a806b0d7e089c85d81a68033006401486c9033242ec7234105801a00e425b81050c62157441d8eb51b9a051e1cf909b016d0416006803903ce407472481471b9a12d405b8105030e1bd42f682cd046e184413f4147803200a443b814c822b1bd467b801c821b0b6c1eb40e985e23d2a028c05101ab043459c40a19432285c33a89dc8073003401c8dcf01420dcc09340a18072003406a8dcf011237340f48539071614dc0508127061211b40778407096a09ec77f809100fe3aec2c080e881eb16140bf40d5801a035425a80391b9e14e407a41058b0a3fac6ac40f581de049a06ac0390112373400681e91b9e0e2c29b8eff0ace185418c85990122192c65e90bb193616ec72a8d29033e0352074c17f12b1035629b85670b320c24006810302d2001c2a1856f016e049c07a83071ae611b42c080e901aa04145af8231052e2762082c0d5020a045423984f109263d942684115938a0a2c4d64105938e0a2c4d840e996ce39145b24039837e12bc01c409780c6011401982b71b9900e60df8537071616a4692800d007212d466280b900c6011425b8539025a0c240798303016a08640e48267032a0204844809704ee03a4235814b1ae604143428f9b0b1504160968111022a1a942c488e7028e30ba04bc00d016a12d429c81051b5221e404b837c83f30da40fc8dcc810f02fc43a865f010d06fe0068039096a14e409681bf01de08120dfc111025a233405a812d022200e40df81fb001906fe00680b5011604b40888039096a14e429b81bf07b211ac46c41bf817200e405a800d025a044425a81bf0be208ec10c8f3b012e236210cc045096a14e40c080ef036108360318045010235d40be80d91ead08162cc800d154602d40fdc0c906a506fe35682e30d4d06c6045806903f60e0200dc01b1e99046e85d8263023503be04680ee82a3018c1c5857f05e60d1a048c561079a007200ac06d002900e6006809102a202e403d80390ac2393400e419383d606c20a8c091017201f412941058b32003429c8150812304b404840d5929625141418950812314dc01c80d50ac2003404880b9008a0724668819d005235b403f838b1d761664082824f043202d2082c0d50716003404880b9039201fc75d8581038a3e4c05a40d5812200e40df8ce3017202d4031807f1aea0e2c75d800d039233440e28537011608946378f230612044469483d301aa064c723817b0fce04120e3c8c911820a0c45b41bf812200e40068539017201fc34c8151871606fa048c0390716003404885990ac2007465e8319003200a40cc4091807202447768091001a00e405c80451b3e018c04083b7071614dc0a88cbd0c02162c19c84711109054600680b9008a00e40a88091071614dc09b819b005205846b6824f061202d413682250286036c1214091801a02e46cf8063008a020401c81511546071c4a48cd1046e08ec66986350a7218a42dc83b7016a022c1028e3d1b620e9404b820d079e052c04842058a6e007c1d18d6c838f003405c838b0a6e00e431a85390c5216e40228151195a2a8c6cf819b005205846b68337073e071c1de81730d2617c42c88237040a02ac108ce8f08bd071e1db846b1109054629c838b011a06fc1e6808d071614dc09b8dd30e360c6408980f902a20b7c3848590837f14dc31a86291b52044c7d84039825a00e20bfc9cf0422260a09ed003006500e671f8599061204f44a48e3f0b320e2c05c817f045601fc75d85810afe00e44a981c713aa274c0df41c7842206fc33b8986807300e45b7417f827a252471f859901720e2c128817f038e04440d485851fa1071e0e381111fa109465b78b9d144611c44fd4203840626fc4cc8295135104f600680b91c7e16641c58309022202d4128813d039201fc75d85810afe08640d4846d1a0e07ac7e88b6e827b04442cc800d1b3e00740eb838108e209f409e4251822216641b98352844b0e2c0a88f4a827b237445a88bf051e02540ab8abe812f14dc235902f0cc202ac04b40fd81fa03fc09e8f57026d080e46788bd051e22ca0f5c889115e22e414488b083b7264421b899283b324cc70f8930838f018c0e341d3912e) (ReplayFast.packedGroup 6 0x5340c38d630609035e29b8c930ad500b60028015001a001c29b802d0112373c0f48eff016211b47248481096e03ac06d837f06120c5406b81db022e0764107896d12de19cc4b5411780fe031a075cc3f18ae2c7c838832281b700b400685371dfe12dc236801519260d444fb89cf0cf227d2016c015001a001c29b802d022e079c05a846d0612036c6ce8565029e3bf40c3803881b7045c00280b5005a001c00a81d7001a079c07780db08da047c17f89dd01d6053c0c340eb8dea03ac65b8178823f30ac5608def186503ae17f80eb03720922075c6f5008a066c23d846901d6276c27989d8822f00b429b856a820b14dc0ce8cdb05a503fe0828bf8805b003425180150a6e03fc016855f016a022c1c9866502e900b607f8cb7001a12d425b84a3090200140228015000e14dc01680b50726017423680e9029e1994864830b18f607247ac410b892a1632082c1df156503fe00a800d096e0d4400a800d096e001c649846d018e03a66288ad11bde30fa01ccad10d7600e205ec3a10179001600280e9017103be5688d09187d03a610d800c81b72b3c6268c531f8630d202ccac11a1230aa01ccc5115a22dbc08b809480632b0401b8a64800b003429b8051001a02e423681e91c92373c0818089000e005424084b700b200e41aa84b50946031c2c1830502ea36a485d80050061035e8488304818f27e44fb867313e9016653990bd187d00e600a800d096e0d5425a909504d200e423682a9124208544e74039801a14dc01c81e90ad100e600a8cbb0a6e0164059402d8dea425401682cd007102f606c83dc805b1bd484a802c80732b0478f8c2a802b003400a80390716136c2d386010b2e14dc66484ab0a7202f408f8661032e14846d985cf1d0a42942dc40bd8b2e0e2c29b84db1992169c2558d770a72391c16c90970d0a3e240b581cb032e0f441254039802a165c29b800d004312ac2b24015802a008467d836c8043008400a800d00720d6c80280a383d202d201cc00d002a14e429b80a30611008667d80bd071600840068d9f002a220c29c85371abe35b41fd83f91ac63ad40ad8eff0ad609f4237803903ae031c2378178818f055c55f810b012902f600680150a7214dc051c1af1da6025e25a8d630401023644890bb04c631bc4fe4021802a003429c838b0a6e008467d8d5e8043003400a85370042014677f80b8807317840914021801a14e425a8d6300a1005e2d48170802b003429c838b0a6e00e40f3801700c6025c066801508e20084035830b05da0bac2d480bd113606f40514021801a0334238838b0a72008433380bd011a16e41e78ece811b079c1148641059a0bc444d4021801a033423880210392079c470838b1b3e14e412183d3023e023432086310b720ffc063408d9e6641742b64021801a01140f388e107be36c40cc802900320e2c03180b5028a050c12180db07a635c200cc1e704ba373a00ac537001a00e404b8019011a01ac066846d002e01bc1c590810042005417581a8811b373c1608efe804301ac06681e702d214dc00e8db10dea334c15382b91dfe3ccc2b680ff1a022a2c0e940198072025c00b80d70032018c1c5807f1d7635d4010839f00a337341c080ee804300340f38539011a1604010800d03ce0e2c29b8eff016a06a409f80e900a10066006803901ae025c11b823f0032033400b8d9f02a20edc0824151801a079c0228199005208fc29b83d7073e35b206bc039012e005c06b8015801a079c1c580631eae072429c853700fe3aec6ba801507a202342c081a90112406477f83c51b99035e006803903ce005c04b88e10716018c1ef824301ae03446b840d7801a005c6cf80970072079c1db88e107be090c00c80cd08da221404b800d0072079c00e8019019a11b400b8045071614e429b80d707a2023475386311dfe3ccc0d48585030e184c5ce82af04ea2a2c4fd4019801a00e40f38097019a006205ec5370c6209cc0d64097812e003429b80c900e603bc6b64097801a005c01c81e7203a0e2c29b8097017a07240be88f706160bb417585951e9602d40e281c900c60e540178340817b003401c81e7203a12d404b9095002e01146cf838b0a6e02f411f823705da0ba42ca8063076e039c04083390209051e0a38b1502622f0a0a3c13902662bb205ec00d0072079c00b901d096a025c84a846d1b3e22441858ed904ca00a46e680bd1d6a04961cf81158736221205ec5b51932251a04bc00d0072079c00b80bd031605f408a812519f6025a092c63104e60b3208ac00d02fa0e2c29b81150c6215747908165012d045600681e702fa062c1668cfb024903be04480b4817b003401c81e7203a11b405e855d013102f6006803903ce005c80e8539096a03bc64980bd047e051c2368063022a05440fc82cc82a30e2c006803903ce40746e680171c92054411f8c93008a14e429b82ef04e6165475a81f50736041623680e7110902f60068539096a03bc0a381e70716018c29b81050c6215747908eb521aa164412180bd04fe05fc66783691e4905fe29b80b102e104160068539096a0114077814703ce407423680631b3e041408a818303f203641db80cf1109051e031804503ce0e2c11b8ed9044e00a413681051b9a18c4204839f1ae104966e68611012d04563d387f3042a1e12082c1e7032a0b34014827f0c22)))) (q (q (ReplayFast.packedGroup 6 0x39aa028c55d00a1014e02982bb0baa0412029c561206e31dc6a98cbd020900a6014819a807314dc25184b5066d007e0b08dc0803300e4029808906da0034024801f1b9e0dcc00c812680a700e4002800d00a60164045818f06da0b842b0808280b3014c00680391b3a36bc026801f002a001402c8d6906da108c41d856100fe01ca02cc00d00a600e41c780151b5e013400f800500b21584039807f001a025c02940598a6e0b842d986010cca05c2029c039000e005400280530c8a0db407f83510f3a1584407405380720e3c00f8007002a001400685370172011405a808b00ba014c7a38c11014e030c0c7838107fe07140e4807f00b20a142dc84eb1ee5030e0e281c900ba3d1c029808b008a0e3c7ab8143050a01fc36f847b19d2162406c85af0b66119432581e71c79029e1c780a70ac2024400e8db106e60b1c07d8a8b1131029e49b825508f606640f383cc80e70e3c29b801d0332176c0148163026a10e202cc5610b5e190428480ff12b62584278895c80a732d467185cf07be063c3254039802a003401c805900a636bc03f824480a7003402c801f0a6e41340f48dcf0112001c00a80050072338c02983cb0842109c05b830501923052029c00d00b2373c0818007002a001401c8ce30c2a11b403980a706aa42ec7238052814f003402c803900fe001c00a80050c2a373c0818537003e4134039846d03d2338c06480f512b101ce62b8e4518a1016600680590072005403940979b5e00541ab40739b5e01fc6b44059800e0054002803919c614dc04b805901160e4c1da8c1500e615840614073800e0054002864501fe022c29b8393076a035202cc097000e00540028645007201cc0eb856100b202cc0eb80a701dd01ce0038015012e0014322803900e602ca06ac007002a001432282cb00b1029e17f807f13a1025e23680b5014e00e40038015000a305404b800519c6032603f80528187025c08740a7800e00540028c150072338c85d8e4708d20d54029407381fe03bc02c82ff0465014e4fa89cf0cee27e201cc01f002a0014006853700e6158400e80a71b3a401c23d8053007207b46e740538c5e055201cc00d000e005400280730ac2029c8038029003e013400e86f500a6087c07f80390b0611a47e74053801a00140398561014e401c0148d9d003e007437a85db0a6e0b1c158846907720e6c15283051b6e161c02988a712d6328c06a40a7801a007c00280730ac2007405380891b9e0b1c061839307960242061c007001a0054002801f00e6158405380491b621afc04480fb1b9e14dc05b80c91da21084213814905ce161c02980c3027623c2064c00d003e00140398561003a029c6e7861501120b1c23680910b0e014c1268907042624fa029cf5500a6246a05ecc531c8a3132053c00d003e001c00a800500e6158435f8db10a6e02d404583930702053c05c80451f22029c6af8090814f007437a85db035e0b1c074846d03fe36a454540979c8e0be417b8d2080e714dc006801f209a01cc00f8007002a0014006853700ee30546ce8efd0bb2013404b841d0852108c46c883b1b6e026466882371c8e043a04cd04d026e09541e38aa51869025e32584690c02043a03dcc4d1f46314a039c073003e00540068007190e075c0f380ef00b2045c17f89e513ce13dc48e40739dda001200fc537001a128c25a801f066e022c04b401f802a00142ae800d0ed60144039809919c605f405a80891b9e01e403f807b031a007c05e842710fd026600a80050aba01440068563014e02d46e784270131029e236809880e70054002855d016e014629b83930702029c3f1401f88da27ca002c015001a001c29b8005071e007c02885990cc216a43f190d50b163bfc0ad80cd0ada11ec27481d70b6609e465f84d5033604b40228357040600c2028c01f001a14dc0398050818f01747a38075861201ac1854051866215aa00fc005071e005429b801f0b3219843f18564803f0014006853700a201cc77f80c901b6022c02e836d1e8e11c400f8c9b06e615ac0c7838104fe079c0c2831d02522a8c0c9401f800a036c045836d00a201747a3800d019214dc0398eff008a005400383730ad6063c1c0827f03ce0ffc18e80c71b3a3bf403a801e818f11c41a880e901d6031a06dc00d0a6e01cc77f80b4803f007c07d8aa3025607ac44c8c3480eb01d409b40c98a6e1594039c005001a032400280b5001a0e3c29b8072812f02d429b8089066d0146006853700a2003400280c9001a14dc04b8eff0165025e0068005071e14dc0598073811201cc17340058a6e00142cc80970ac9028e0eb8f970222042408b4097801a036c0228097000a166400a8537094612d40c080a301160e4c02e835b070200cc09187e2827f08f417682e907d5028e00680a3012d048e3058da90746102206dc0db012d047e7358117959e342461e40db801a07a405c40d784760f6c43d40979cfa0012016c0ff12bd001600a8007182a00b4006800503d214dc77f8ed3096a128c184846f1c92035c06d4005805a00340028045012e079c05a83810446045c6ce8e03083214dc2b28015000e0c240a781871829045e04b81d7005a003405a81e70612001c00a80ef07520e0413e805905fe11bc4ee8179029e1bd40c340eb8dea0d4464d88871bbd025e016800d0a6e15ac251809681b7) (q (ReplayFast.packedGroup 6 0x1c54a405b816a02e4045805b017202d482a834b008e018403a4019800e006403b803d168101de05a81e3003201dc05c805b805a40c200cc3f5016a02e482a834b03c6011c04580df1ffe016c19e82ad08d6006203dce8b1e2235ca03cc063073a0e640d08032803325a400c8181065901de0f887ae80db152472240198696018c4b4883b016a037c00c8cab07323384036906302f6073a03ac34b1e9d01ce05b8fed06923b0a035c34f00d6418c2ff8cab068a13fc733406b911a399a033c5c70b7a26e2032ce73045a0202030c2ad00b5017e25c80630bba35d4105805d80c632ac801818d20c5016e05a80198696011c04580df071a00647ff4059808e088202ac34909b60e2c505833e80a70d2464e8f1b1d16127425f81f280a33814032404d9a9a2d9a01cc1fd0a6500de1c6834900d20d0c26c8fed00963b0a018c0551ed500b61a7804720aa06d2014c1e31d25008676a8b668033009419e400d8ce2285c00680190ce6327c50a400d8ce228647b88cd70019006633880a1001b00348644017800a2d7200ac38d00d219541bb80150af607dc2638d7308820d1a00ac38d00d20e0c32a857b098e01841a3835d012500363378669046e16b42f64005800e0054002800d0956165c00c80211d52033407f83930a6e022c0168335002e2dc2010c021000a006429b802d001a3aa4014830908aa11c418381291546231a014c00500520032010c0050032165c29b8393001a127c25580210b5200dc06680310c6a18a434d86950b72349409283808063001400680191d5212ac01b80cd0b2e14dc1c980210b5200b474e8e07060603cc65f84d504ce3a1423580f719ea3e2405780b90296040407e4021800a006400a8597072600b4006849f0956008401b86350c5203342dc803100ba07342358039077a3e2429380af00fa37cc08a83808073001400c80150b2e14dc1c9802d001a00c40e68037095611ac02280210c6a127c31485b9019a044c33180671d52064470d86ab0bd2142c02f81b31ea63f5c0658841025a1f941084037800a0064016800d1d5200a4096811106a5008600680050a6e165c0104031800a003475480b8805b09840a040298956016a00fc5431825006e0028db4803300340028ea90169005e6848a94800b003400280190b3218ec00f8153001a007c29b80190b3212dc6ce83a7000e0054002863b009a006c3428615002e0e3c016802900f500b6006801f007214dc00c800d003e166425b802c803f003400c8599006e00c4003801506a20064002801b02e618f431d85990c2a003429b85630ed60a6409f8cbf003e30f46268c53075a3e8a01bc019002a001400d86850c7a166400685370726198c3f1858b08f600dc02290c5060500de00a8019000e001400d86850a6e16641c987e302e60d5402c8b82805305cc66982548037001400c863b0b32003401b8153001a00dc00380150032166429b8393000a18f400d80290c52044c82680ff0c760d444af818516c604b408881c6807301fc6d740298036001400c863b0b32003401480370072054c00680190b3214dc0038015000a18f482680ff0c76045c022893708f6028c0cc4039800a00640068599006e18ec0a98007002a001400c863d0a6e00342cc801b209a03fc0148355023d00de00680190b32006c018c537209a02d2016d04d016500a600d8015000a006431e8599001a14dc33f8029008a00b41c9858b08f625240cd402d801a006c0148045002a001400c867f0b3218d435985f1033608e411b847b0a0900a60038015000a006433f86930a6e00342cc801b209a18f431d861501660e4c33190d50b16386c07f8d2908f613a40188949026e066c026838106aa00a4123812b154622f44598283118900a62db80ab01f2040c0148a71006e2b32014ce451701006e00a8005003218f431d800d005202246e7801b035600b402880b700f200e40c640519b9e02242cc85370726163c01c80a9031900e62518599010e049a016c88d0037003400a80190b3200143b58563096e18f400d802d06a2007a016c00d0052001c00a80050032166431d85370532373c08186150179006e00a853700321664002867f0fc60d8c00686291d6a0a642b184b70c6a18f431d89490036035c2f84029802a003425b8351000e005400280190b3218f42b1802c8033001400680190052373c16083088053006400a8005001a14dc01c8d9d009a12dc014808b07260e0418c841d05c2363c04185610576067423d89fc8053003401c8daf096e013400c800500d60144322836d19a602340144051801a0e3c25b804d0032005400280510ac201cc03a88e100a501ae00680391b5e12dc0268d9d000e0054002801902e614dc035862f0c8a10a483f8cd3011a00742b08077002d023641b802f84c600ba03bc0ff04aa026404a8ace80d700540068039096e006400280510ac201d447083090ac236bc25b806b057600bc00e4075896e0134669801d033a098c16d90bb1bc9014617080770b66180441b84e9021500e600280390c8a0c2400c401f81da08e400f40398032003405a808b00a200e4063800d000e005400280b50116014401c8019072605cc29b835518220164046808280a3003400a8005003202d41c9808b00a201d40418263089101d61c985370b5201d2041c561003a0aec04840598236) (ReplayFast.packedGroup 6 0x11b46f8803d03ba3e9c30a800d20a62fbc81c8af68097005402580b480a319c4004404b8022150c001834b193a3c6c24083a70076002460d803d9b1618640eb90451e1900ee001834b1e363274031859f014a13f431c8cab0689005600180b10022005456a802918b50056001834b0162004401d81e300060d2c00880b10076150c749804b182e005401e800917ae41542cf404b8022000c1a58047016200ec01e804b20aa004a01dcab51ffe131c55e852b0aee01ec55b40119e6a000c01d83891a36131c031805103c62ad455e852b007215dc54381f71e5a0e44097801115410146001803b016a01447498b5480a3000c01d83891a36131c031834b156a2af42958df10aee12040fb832d07220e9c3288aa080972abc7498bf080770d2c031838906820f3c64e90591e3500de7d58030800728c4828800316b100ae7ff8095192e0e42001c0b9016e033400183930112012c036897500a6001c00186fd00da12c44a183a7006a2dfc02980070056150c207805b0011000e01b8051006e000c03b8069006f000c02a83f4800700ec0298037005601ac2958c010006300a01bc053006e01b42588943074e001c015895700a601846068c0f00070fbc001807080c3001c62a8c4f00c2350480c8bc880db014c01b807280a702e405b808100a60fd403680779da600ec03b802a80db00ec036808187ea014c05b80559fda031a029c05307ea3864066405387ea014c02a806880a7014c040803b01a600ec58d8a0d17d902061fa802b0a86012c1a4832b095a12741948089071212fc1dc854107360b9a029c053019901ae01d8b7a80d300ec036405380a60fd2030c02b189e3f7c61b405b8b362e1a028c03b00b500ae1fa8a31005602da017cb0503fa3092015c0cd00d200ac01786db00d500be066802b00c2033405c802f0056031c83081d10b3e0142017c0cd005600bc030cfed00d500be05c802f019901460718080805f014c030402b80d20e340668005005602e40258ff7005e15c425b8d9d03d2429c70480a9068e0e640868234805f00140258ff7002601a41c6808b015601441a38ce1005e38cc1d88db707ae05b470280ae805f012c034808b00660e34746802f0ab602cc23b4051809601a41c6808b1bee00cc06a8e8d1c6601446db40d580963fdc009838d0116156c64b8c950167047405940ab9fee0744830846b01ca038c43740a9898a319c273819b033208e42f081e7045d00be1978e11006500ae066800500d20e3404581350172012c7fb80d50ae236746d78dcf03d202ac16d90bb015235cc1c880f104fe3e4438d8c67005e0a4c1a3802b079e3a6a055cd9d096e0e34045813500d202aa06ac0cd01723fdc03040d39b0a2c0203dc1f700f5033601d8b5081933b4480140c7818e012c0db403b8076081a05ecc8500020c82024c1fd207e0214003830f190a39a4299800100ae0c8c1908387091a120c75783971f3100ee51890bd0902387401d8321074e01240e180b88093387406680d31b9e07a40248ed100760c841d38b4f165202f45ab842b01c60322069cb3b03763b2c5a740cd9f2a2a3a065c53106be15e42bb85fd08e6366a061c38901850326081812108aa057a063c463009601a40458349193a3c6c7ff8e8b093a0ec46fb81f307a600cc301860f00460302028ca9d047608fc0698050818732bc1a040239e3604747a182571c4e38dc82080231d0d02f609981071a7d02ce6b982411eb502ae8038235098a4292054d0bb1a6d01561a48c9d093a3c6c044833f00aa06940f940a78696018c1a282b50bfd02962888f0a8147001c5bf40a18b4a00142d14099807a2f4a04bc1fd183502561a080250279024e11e8c948123011c6e4834b0bfe3c2c03184b307720e6403c83670681023612081ce810f0d9c23a8d1a810707845fb40779a922d82005c11d07fa38ec005842e801300245ad820700ee056203ecc8d15e901de5ab8007207237640008e7f16b22d4c3818b5c80eb0734857400b8c6e002a036cf7717a5019e05887031635017e8348dd880bb0d344458ebb1bee0e5202dc00716e100265a8805b0012001c5c2405b8012016c036834b016201743818209160e019c614405d8696342c2ff85dd00c6012c0448075216238a4769805f023a026c02e8873068a35d4273405f8112012c2ff834b00f2342c0318f0d0302062402f803320c63384067871f068901d6044804b0bfe0d2c03c90591a1501b602d804b00da002451f806ba0a22e62033c1fd1309002600483f480330bf40ae4009801200640258b5700c60d2c0588f0b0bfe120403a80771a721c0c035806500ce2f1c052406788160a044a681d71be2154c2a78b0900ce0d74297852d087a0f0c31240778bfe0ec404480b120623b4c785848100be2d7481c8df103c22bfa02fc5ff1e160d2c02f407580ea0022039c0071eee2f52030d0611a85002603083f48007000c0048e6280c30064025806100db0d2464e849d00e50186030806d0032018403b804b03a201f4040c0e510e101f603e81d7129a2f1a03ec0dd1212087404d8f6c80ef02dc00c8061006e0744235892f00db41841e48a5e80c300640368ed31fda01845ac830d146101b600c8b5708d601b47f68c1920a22972036c83d10723fb473181a300c207942228969020601b2030ca5720a22fea00cc01900b6))) (q (ReplayFast.packedGroup 6 0x214190800d190a0c8c1d783ab0a52015c242835f0aee15e42fe8d831d5d00360208d81195204c40069029165d00360208d810145002e0098009004e02f2004c09f011e2cec0048ff5001e000c021902703fa40e4010400996760024007809f000a000c1fb800b1fea02240219027001a018c1c4834d0412222c1738343079e37146fb863f006603242ac809b1c4e0c2422a81fd1301003600780030086409c00380148017364c007809f000a000c55c8043204e003410481fd001500366c9800700790026008809f001e001400480030032009400f800d0046010c81382090eee00a4184845508de25fa014c00300ba0d941b18009001e00143bb8209008602241a680630b3a18ec6ad82bd094e126c04d8431005232bc1dd8dcb017e059c0194029828e0524479400d8006018c1a6800f013e001400483f7071208243bb888b06860f4c1e784d91bee00340448043204e0b9c1b080330c7e032406084dd0ab204740328977132a22b41518bf6803f007c04f800f000a002400180230086409c3bb8ed517ed008e0049039158d007e012809f001e001400482090eee0034005c00f0006010c813800b01420c2422a89808017003c001806307120fdc04482e70086409c002800908ce002c4c680950aaa156403f898b127e05bc486401980122cfa007cb5b001e3a84009401180120262007c00f0052143c001400f8006008c00780110052027c0038019003e00ac09c8e71005a1c0c04b8545006100b600380250a8a303200fd039182e35fc386829e8033003c00880030052010c0118ed3003e00ac09c83f50e0601d45fe80dd003100ae0038003181e1c0c610401f8052003c769801103fa40e4026400f801e000c0148023000e00ac00f8f6916061c0c584401f800e00240018067003d00ae014800f005e3da46fa8ad8801f008c01581391bb2003c0008e71207200dc01a81dd005900d60038034806f00ac01181391ce2001c04f8030806b000c5ee870317a900c600480030eee1c0c5ff402d891e3d040bb832506ba084c21e83e102b900ae0088023000600b40158011006900b6001800917d207740038c3b0e06311c0fe8f15006100ae3818c8d00922fca014cebf0019008e008801316ae3da45ac805f15b50046015802900060044016804307ea0e2444583c1023201d406e8022805b00ac75f8029800600a400180b5004a018c1c48703069a0d0c263802d005f00242838002805b002401c8c088057004c00882d716b100460088b54805302c40064025800e00a2011c3ad07cd00460088a8f0026008c0448317000623940eb8ed30a52323c1fa870304b1008e0098089062e14a400183f50e0600946478b58803f02c4588401380122d42008c01316ba000c021801102d23b4c00f8f6900460e240128049005613bc03a834d1116037475d83c1098e14ac1bc800300de14cc57f8f6b1eea15d438383e8805737c42438b0f005e3532012c1e1169d008e00f8f69000e0124581401f80223b4c00480030162007c58587771a99007e008801f071200240fe802b1da6020a00fc00700223b4c0048b1d00490046001808907ee002400f88e50242075c058802d0046018c1c482e700223aec1a08479079e18cc2a084310b5a030a008c003069a0042011c0030162008a016c00700121ddc0148389160200ae00480030072131c75d834d1be2085c2798c04805300245ff401f803e3da40118389017607f481f8c8d00062d1c1a68ebb098e00e2011c007009201f200fc0090006008c00f838901620d3475d84c700722b7a00fc0070012007c012cc2b000e002400180b1006e2c42011c00301620024056802315e637c2011c1fd001237c410b853309e635346174013953600347b48049150d00467d28df0801b2a4c004c009001a00145ad400d801a00a4009400d80060fd4004800d000a00445aa401380063d44006401186961c0c02382ad0095003600183f50012003405a838b1a361384031834b1aea1c0c0238089193a3c6c0f98079034a32ac76e820c801b0024001838b1a361384381834b000a0162004cb5d000e00245a980031b920034023834b00c6431c2ff8f0b1b3e004c1d884a1201a02d4011801120c63c3c1a2808d014d00461a58047004a004455380d10472139c053401180c60d141a08c9506ce0042004c00916a5007e0ee81e117c10026001800d008e0d2c03190c70bfe3c2c1d983b1003e34e425c859f002602d47698023001219c418485eb08de043c0ea866f01260d12011c08907120c6404a82e70c1e008a009c08b071a00ac009401f800600342ff8f0b009600b405a801f07620d2c0318d6b008e01940288b6b03de0274214842500a600ec4b489af0542285a028c003001a17fc785804b005a02d41d88d6b093a04843198a1f00a600ec028846e80a7022486380630696011c1c48d1b06820b9c6fb860f06e2008c801402d9e16431c031834b008e022c1c680df1ffe00b417383d31bee3c3c26f837120c6400c0738d570721007e00680031e16120400f8053178e37c2029c00311ca075c6f8401f80063c2c240801f1be100960128e250341012e7859031010e406a006c00d07e9005600a8bf8807b30d400ac1fd1da900360068b5b0122000a008c239019d003600a80b5002a012c008854300060d2c64e8f1b007612041d380090ce2) (q (ReplayFast.packedGroup 3 0x2d52001c01300020384007400180023d44001400195b6003c0028b5d0006002400081cd001e12ac0228ff51b9e07a400e83f500ea097c72780e71e52034444540018026001c64280011b022d52003c00700260c3c004816906f60214007854303fa02f464283af075600040658322800f004c0038003001201141bd809f001e00147fa808903d23b4410481fd190a32a4027800102620c8c5d6848100360d9429480950aee01fc27884f3003a1acc48740098012005c0074009813e023c004800f0006004c006800b008207f481c8ca91daa04c45b380c505ca36045e5400d8026002400581fd1b260104187800706f6) (ReplayFast.packedGroup 0 0x26000401f80031c72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23024 : (runProg 6 (evenMask 217) (s23024,get4 s23024 0) p23024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u40 := (R (R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85) u104 104)
  have u48 := (R u44 (R u40 (R u16 Z2453 16) 40) 44)
  have u168 := (R (R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u48 48) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u199 := (R u168 Z3692 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u192 := (R Z3890 u200 200)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3353 u197 197)
  have u134 := (R Z3373 u195 195)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3472 u200 200)
  have u146 := (R Z3489 u195 195)
  have u152 := (R Z3550 u202 202)
  have u156 := (R Z3583 u197 197)
  have u162 := (R Z3633 u195 195)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u172 := (R Z3727 u197 197)
  have u174 := (R Z3743 u195 195)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s23024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4552,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,(R Z5782 u36 36),Z1193,Z1193⟩,⟨(R u101 Z2316 101),(R (R Z7591 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z191,(R (R Z5017 u36 36) u56 56),Z191,Z191⟩,⟨Z1500,Z6881,Z1500,Z1500⟩,Z2541,Z3292⟩,⟨⟨Z670,(R Z5292 u48 48),Z670,Z670⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z7097 u21 21) u85 85),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,Z2676,Z3859⟩,⟨⟨Z916,(R Z5538 u56 56),Z916,Z916⟩,⟨(R u37 Z1971 37),(R (R Z7260 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2839,Z4280⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4612,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1329 u25 25),(R Z5853 u56 56),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2365,(R (R Z7625 u21 21) u85 85),Z2365,Z2365⟩,Z3179⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z5089,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1518,(R (R Z6919 u21 21) u85 85),Z1518,Z1518⟩,Z2573,Z3309⟩,⟨⟨Z717,(R (R Z5375 u36 36) u48 48),Z717,Z717⟩,⟨(R (R (R Z1734 u36 36) u38 38) u162 162),Z7159,(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R (R Z1734 u36 36) u38 38) u162 162)⟩,Z2695,Z4060⟩,⟨⟨(R u27 Z941 27),(R Z5601 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2909 u88 88) u104 104),Z4336⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4662 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1390 91),(R (R Z6762 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2407 u48 48) u175 175),Z7755,(R (R Z2407 u48 48) u175 175),(R (R Z2407 u48 48) u175 175)⟩,Z3202⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5134 u56 56),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1542,Z6983,Z1542,Z1542⟩,Z2591,Z3563⟩,⟨⟨Z765,Z5431,Z765,Z765⟩,⟨Z1813,(R (R Z7206 u10 10) u74 74),Z1813,Z1813⟩,(R Z2748 u85 85),Z4120⟩,⟨⟨(R u24 Z1008 24),(R Z5671 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2170,Z7356,Z2170,Z2170⟩,(R u57 Z2950 57),Z4404⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4716 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1424 91),(R (R Z6817 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2432,Z7844,Z2432,Z2432⟩,Z3245⟩,⟨⟨(R u16 Z582 16),Z5178,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1570 27),(R (R Z7047 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2632,Z3775⟩,⟨⟨(R u65 Z859 65),(R Z5470 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1894 101),(R (R Z7238 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2794,Z4192⟩,⟨⟨(R u24 Z1110 24),(R Z5736 u48 48),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 Z2227 44),Z7513,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2982 121),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4564 u36 36) u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5788 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2325,(R (R Z7595 u21 21) u85 85),Z2325,Z2325⟩,(R u121 Z3142 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5036 u48 48),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1504,Z6891,Z1504,Z1504⟩,Z2554,Z3297⟩,⟨⟨(R u16 Z675 16),(R Z5323 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7105 u21 21) u85 85),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2680,Z3873⟩,⟨⟨Z922,(R Z5550 u36 36),Z922,Z922⟩,⟨(R u101 Z1995 101),(R (R Z7278 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2850,Z4292⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4624 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1351,Z6730,Z1351,Z1351⟩,⟨Z2374,(R (R Z7630 u21 21) u85 85),Z2374,Z2374⟩,Z3186⟩,⟨⟨(R u72 Z332 72),Z5100,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1528,(R (R Z6946 u21 21) u85 85),Z1528,Z1528⟩,Z2579,Z3314⟩,⟨⟨(R Z721 u80 80),(R Z5381 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2700,Z4074⟩,⟨⟨(R u91 Z967 91),(R Z5615 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2118 44),Z7315,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 Z2923 57),(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4670 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1396 27),Z6778,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,Z7763,Z2415,Z2415⟩,Z3206⟩,⟨⟨(R u27 Z531 27),(R Z5144 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1546,Z6997,Z1546,Z1546⟩,Z2597,Z3570⟩,⟨⟨(R Z772 u80 80),Z5443,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1847,(R (R Z7212 u10 10) u74 74),Z1847,Z1847⟩,Z2762,Z4136⟩,⟨⟨Z1029,(R Z5691 u48 48),Z1029,Z1029⟩,⟨(R u44 Z2179 44),Z7368,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2954 57),Z4420⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4732,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1429 91),Z6835,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2482 u104 104) u108 108),(R Z3258 u123 123)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z5184,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1584 91),Z7054,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2644 u123 123),Z3784⟩,⟨⟨Z883,(R (R Z5490 u48 48) u56 56),Z883,Z883⟩,⟨(R u101 Z1898 101),(R (R Z7244 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2803 u102 102),(R Z4216 u36 36)⟩,⟨⟨Z1140,(R (R Z5754 u36 36) u48 48),Z1140,Z1140⟩,⟨(R (R (R u44 (R Z2248 u36 36) 44) u48 48) u172 172),Z7526,(R (R (R u44 (R Z2248 u36 36) 44) u48 48) u172 172),(R (R (R u44 (R Z2248 u36 36) 44) u48 48) u172 172)⟩,Z3096,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4576 u36 36) u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1203 24),(R Z5820 u48 48),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R Z2351 u38 38) u48 48) u174 174),(R (R Z7601 u21 21) u85 85),(R (R (R Z2351 u38 38) u48 48) u174 174),(R (R (R Z2351 u38 38) u48 48) u174 174)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z269 u8 8) u38 38) u134 134),(R Z5066 u48 48),(R (R (R Z269 u8 8) u38 38) u134 134),(R (R (R Z269 u8 8) u38 38) u134 134)⟩,⟨Z1508,(R (R Z6906 u10 10) u74 74),Z1508,Z1508⟩,Z2562,Z3301⟩,⟨⟨(R u16 Z685 16),(R Z5348 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7128,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2686,Z3879⟩,⟨⟨Z927,(R Z5570 u48 48),Z927,Z927⟩,⟨(R u101 Z1999 101),(R (R Z7282 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2856,Z4308⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4640,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2380 u102 102),Z7696,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3193⟩,⟨⟨(R u72 Z380 72),Z5116,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1533,(R (R Z6961 u21 21) u85 85),Z1533,Z1533⟩,Z2583,Z3341⟩,⟨⟨(R u16 Z726 16),(R Z5400 u48 48),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1765,(R (R Z7183 u10 10) u74 74),Z1765,Z1765⟩,(R u37 Z2712 37),Z4088⟩,⟨⟨(R u91 Z979 91),(R Z5635 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2148,(R (R Z7327 u21 21) u85 85),Z2148,Z2148⟩,(R u121 Z2933 121),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1401 27),Z6800,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,Z7786,Z2421,Z2421⟩,Z3210⟩,⟨⟨(R u91 Z548 91),(R Z5156 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1550,Z7008,Z1550,Z1550⟩,(R Z2615 u59 59),Z3579⟩,⟨⟨(R u16 Z778 16),(R Z5457 u48 48),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),Z4156⟩,⟨⟨(R Z1038 u88 88),(R (R Z5713 u36 36) u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2211,(R (R Z7490 u21 21) u85 85),Z2211,Z2211⟩,(R u121 Z2974 121),Z4436⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R Z4948 u56 56),(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,⟨(R Z1470 u25 25),Z6850,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3264⟩,⟨⟨Z645,(R Z5215 u48 48),Z645,Z645⟩,⟨(R u91 Z1591 91),Z7084,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2649,Z3806⟩,⟨⟨Z898,Z5506,Z898,Z898⟩,⟨(R u101 Z1903 101),(R (R Z7248 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2817,Z4248⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z5767 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),Z7555,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3102 u108 108) u123 123),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4596 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R (R Z5849 u48 48) u56 56),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152)⟩,⟨Z2356,(R (R Z7619 u21 21) u85 85),Z2356,Z2356⟩,Z3172⟩,⟨⟨(R u72 Z285 72),Z5082,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1512,(R (R Z6913 u10 10) u74 74),Z1512,Z1512⟩,Z2567,Z3305⟩,⟨⟨(R Z696 u10 10),(R Z5363 u36 36),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7134,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2690,Z3883⟩,⟨⟨Z932,(R Z5588 u36 36),Z932,Z932⟩,⟨(R u121 Z2093 121),(R (R Z7287 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2887,Z4324⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4657 u48 48) u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1380 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z7719,Z2401,Z2401⟩,Z3197⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z5125,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1538,(R (R Z6967 u21 21) u85 85),Z1538,Z1538⟩,Z2587,Z3509⟩,⟨⟨(R u16 Z733 16),(R Z5408 u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1799,(R (R Z7187 u10 10) u74 74),Z1799,Z1799⟩,(R u101 Z2732 101),Z4104⟩,⟨⟨Z989,(R Z5647 u56 56),Z989,Z989⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7331 u21 21) u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4380⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4700,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1420 u156 156),(R (R Z6808 u21 21) u85 85),(R Z1420 u156 156),(R Z1420 u156 156)⟩,⟨Z2428,Z7833,Z2428,Z2428⟩,(R Z3233 u59 59)⟩,⟨⟨(R u91 Z558 91),(R (R Z5174 u48 48) u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1560 27),(R (R Z7039 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2623,Z3596⟩,⟨⟨(R (R (R u16 (R Z799 u8 8) 16) u48 48) u144 144),(R (R Z5466 u36 36) u48 48),(R (R (R u16 (R Z799 u8 8) 16) u48 48) u144 144),(R (R (R u16 (R Z799 u8 8) 16) u48 48) u144 144)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2783,(R Z4176 u56 56)⟩,⟨⟨(R u24 Z1106 24),(R Z5732 u48 48),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7496 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2978 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4995 u48 48),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6875,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u121 Z2525 121),Z3277⟩,⟨⟨Z665,Z5253,Z665,Z665⟩,⟨(R u91 Z1598 91),Z7090,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2670 u36 36) u56 56) u180 180),Z3839⟩,⟨⟨(R Z909 u146 146),(R Z5525 u48 48),(R Z909 u146 146),(R Z909 u146 146)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7254 u10 10) u74 74),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R (R Z2830 u56 56) u183 183),Z4264⟩,⟨⟨(R u24 Z1154 24),(R (R Z5773 u36 36) u48 48),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2307 101),(R (R Z7579 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3111 57),Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4556 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1194,(R (R Z5783 u36 36) u56 56),Z1194,Z1194⟩,⟨(R u101 Z2317 101),(R (R Z7592 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5020 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1501,(R (R Z6884 u10 10) u74 74),Z1501,Z1501⟩,Z2547,Z3293⟩,⟨⟨Z671,(R Z5293 u48 48),Z671,Z671⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7098 u21 21) u85 85),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2677,Z3861⟩,⟨⟨Z918,(R (R Z5544 u36 36) u48 48),Z918,Z918⟩,⟨(R u37 Z1972 37),(R (R Z7261 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2840,Z4284⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z5857 u56 56),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2367,(R (R Z7627 u21 21) u85 85),Z2367,Z2367⟩,Z3180⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z5090,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1519,Z6921,Z1519,Z1519⟩,Z2574,Z3310⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z5376 u36 36),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u162 162),Z7160,(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R (R Z1735 u36 36) u38 38) u162 162)⟩,Z2696,Z4064⟩,⟨⟨(R u27 Z945 27),Z5602,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2109 121),Z7309,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z2910 u88 88) u104 104),Z4340⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4664 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6768,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2409,Z7756,Z2409,Z2409⟩,Z3203⟩,⟨⟨Z512,Z5136,Z512,Z512⟩,⟨Z1543,Z6986,Z1543,Z1543⟩,Z2592,Z3564⟩,⟨⟨Z768,Z5432,Z768,Z768⟩,⟨Z1814,(R (R Z7209 u10 10) u74 74),Z1814,Z1814⟩,Z2753,Z4124⟩,⟨⟨Z1013,(R Z5680 u48 48),Z1013,Z1013⟩,⟨(R u44 Z2171 44),Z7357,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u57 Z2951 57),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4720 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1425 91),Z6829,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2433,Z7849,Z2433,Z2433⟩,Z3246⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z5179 u56 56),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u27 Z1571 27),(R (R Z7048 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2639,Z3776⟩,⟨⟨(R u65 Z866 65),(R Z5472 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1895 101),(R (R Z7239 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2797,Z4196⟩,⟨⟨(R u24 Z1111 24),(R Z5737 u48 48),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2233 44),Z7516,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3052,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4568 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5789 u48 48),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2329,(R (R Z7596 u21 21) u85 85),Z2329,Z2329⟩,(R u121 Z3143 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5037 u48 48),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1505,(R (R Z6901 u10 10) u74 74),Z1505,Z1505⟩,Z2557,Z3298⟩,⟨⟨Z679,Z5328,Z679,Z679⟩,⟨(R (R Z1657 u80 80) u88 88),Z7118,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2681,Z3874⟩,⟨⟨Z924,(R Z5566 u48 48),Z924,Z924⟩,⟨(R u101 Z1996 101),(R (R Z7279 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2853,Z4296⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6731 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2376 u102 102),Z7688,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3187⟩,⟨⟨(R u72 Z334 72),(R Z5108 u48 48),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1529,Z6949,Z1529,Z1529⟩,Z2580,Z3315⟩,⟨⟨(R Z722 u74 74),(R Z5386 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1761 u102 102),(R (R Z7177 u10 10) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u37 Z2703 37),Z4076⟩,⟨⟨(R u91 Z971 91),(R Z5616 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2119 44),(R (R Z7322 u21 21) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4348⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4672 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1397 27),(R (R Z6793 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2416,Z7766,Z2416,Z2416⟩,Z3207⟩,⟨⟨(R u91 Z541 91),Z5146,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1547,Z7000,Z1547,Z1547⟩,Z2600,Z3572⟩,⟨⟨(R Z773 u80 80),(R Z5447 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1848,(R (R Z7213 u10 10) u74 74),Z1848,Z1848⟩,Z2771,Z4140⟩,⟨⟨Z1030,Z5699,Z1030,Z1030⟩,⟨Z2181,Z7383,Z2181,Z2181⟩,(R u57 Z2955 57),Z4424⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4904,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1430 91),Z6843,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z3259 u123 123)⟩,⟨⟨Z618,(R Z5187 u56 56),Z618,Z618⟩,⟨(R u91 Z1585 91),(R (R Z7055 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2645 u123 123),Z3786⟩,⟨⟨Z887,(R Z5491 u48 48),Z887,Z887⟩,⟨(R u101 Z1899 101),(R (R Z7245 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2804 u102 102),Z4224⟩,⟨⟨Z1141,(R Z5760 u36 36),Z1141,Z1141⟩,⟨(R (R (R u44 (R Z2249 u36 36) 44) u48 48) u172 172),Z7528,(R (R (R u44 (R Z2249 u36 36) 44) u48 48) u172 172),(R (R (R u44 (R Z2249 u36 36) 44) u48 48) u172 172)⟩,(R (R Z3099 u108 108) u123 123),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4580 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1206 24),(R Z5840 u48 48),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R (R Z2353 u38 38) u48 48) u174 174),(R (R Z7603 u21 21) u85 85),(R (R (R Z2353 u38 38) u48 48) u174 174),(R (R (R Z2353 u38 38) u48 48) u174 174)⟩,Z3155⟩,⟨⟨(R (R (R Z270 u8 8) u38 38) u134 134),Z5070,(R (R (R Z270 u8 8) u38 38) u134 134),(R (R (R Z270 u8 8) u38 38) u134 134)⟩,⟨Z1509,(R (R Z6907 u10 10) u74 74),Z1509,Z1509⟩,Z2563,Z3302⟩,⟨⟨(R u16 Z686 16),(R Z5356 u48 48),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7131,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2687,Z3880⟩,⟨⟨Z929,(R Z5571 u48 48),Z929,Z929⟩,⟨(R u101 Z2000 101),(R (R Z7283 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2857,Z4312⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6753 u10 10) u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2381 u102 102),Z7699,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3194⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5117 u36 36),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1535,(R (R Z6962 u21 21) u85 85),Z1535,Z1535⟩,Z2584,Z3403⟩,⟨⟨(R u16 Z728 16),(R Z5401 u48 48),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1786 u36 36) u163 163),(R (R Z7184 u10 10) u74 74),(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,(R u37 Z2714 37),Z4092⟩,⟨⟨(R u91 Z980 91),(R Z5636 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2160,(R (R Z7328 u21 21) u85 85),Z2160,Z2160⟩,(R u121 Z2939 121),Z4360⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1402 27),Z6803,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,Z7787,Z2424,Z2424⟩,Z3211⟩,⟨⟨(R u91 Z550 91),(R Z5165 u48 48),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1551,Z7022,Z1551,Z1551⟩,(R Z2616 u59 59),Z3589⟩,⟨⟨(R u16 Z780 16),Z5461,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),Z4160⟩,⟨⟨(R Z1040 u88 88),(R Z5714 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2214,(R (R Z7491 u21 21) u85 85),Z2214,Z2214⟩,(R u121 Z2975 121),(R Z4444 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),Z4979,(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,⟨Z1477,Z6855,Z1477,Z1477⟩,(R u57 Z2490 57),Z3265⟩,⟨⟨Z647,(R Z5231 u56 56),Z647,Z647⟩,⟨(R u91 Z1592 91),Z7085,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2651,Z3830⟩,⟨⟨Z901,Z5507,Z901,Z901⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7251 u10 10) u74 74),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2824,Z4252⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R (R (R Z5770 u36 36) u48 48) u56 56),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),Z7559,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3103 u108 108) u123 123),(R Z4526 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4600,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u24 (R Z1226 u8 8) 24) u56 56) u152 152),(R Z5850 u48 48),(R (R (R u24 (R Z1226 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1226 u8 8) 24) u56 56) u152 152)⟩,⟨Z2358,(R (R Z7621 u21 21) u85 85),Z2358,Z2358⟩,Z3173⟩,⟨⟨(R u72 Z287 72),Z5083,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1513,(R (R Z6915 u10 10) u74 74),Z1513,Z1513⟩,Z2568,Z3306⟩,⟨⟨Z705,(R Z5366 u48 48),Z705,Z705⟩,⟨Z1712,Z7135,Z1712,Z1712⟩,Z2691,Z3886⟩,⟨⟨Z933,(R Z5591 u48 48),Z933,Z933⟩,⟨(R u121 Z2096 121),(R (R Z7288 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2890,Z4328⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4658 u48 48) u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1381 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2403 u48 48) u175 175),Z7736,(R (R Z2403 u48 48) u175 175),(R (R Z2403 u48 48) u175 175)⟩,Z3198⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z5127,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1539,(R (R Z6968 u21 21) u85 85),Z1539,Z1539⟩,Z2588,Z3512⟩,⟨⟨Z739,(R Z5412 u56 56),Z739,Z739⟩,⟨Z1800,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z1800,Z1800⟩,(R u101 Z2734 101),(R Z4108 u56 56)⟩,⟨⟨(R u24 Z1001 24),(R Z5656 u48 48),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7343,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z2946,(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4704,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1421 91),(R (R Z6809 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2429,Z7835,Z2429,Z2429⟩,(R Z3234 u59 59)⟩,⟨⟨Z560,(R Z5175 u48 48),Z560,Z560⟩,⟨(R u27 Z1564 27),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2626,Z3620⟩,⟨⟨(R (R (R u16 (R Z801 u8 8) 16) u48 48) u144 144),(R Z5467 u36 36),(R (R (R u16 (R Z801 u8 8) 16) u48 48) u144 144),(R (R (R u16 (R Z801 u8 8) 16) u48 48) u144 144)⟩,⟨(R u37 Z1880 37),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2784,Z4180⟩,⟨⟨(R u24 Z1107 24),(R Z5733 u48 48),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7498 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2979 121),Z4460⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4999,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1496 u89 89),Z6878,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u121 Z2529 121),(R (R (R Z3288 u48 48) u56 56) u192 192)⟩,⟨⟨Z666,Z5255,Z666,Z666⟩,⟨Z1606,Z7091,Z1606,Z1606⟩,(R (R (R Z2673 u36 36) u56 56) u180 180),Z3840⟩,⟨⟨Z910,Z5527,Z910,Z910⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7255 u10 10) u74 74),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R (R Z2831 u56 56) u183 183),Z4268⟩,⟨⟨(R u24 Z1156 24),(R (R Z5775 u36 36) u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u101 Z2310 101),(R (R Z7584 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3112 57),(R Z4540 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4560 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z5784 u36 36) u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),(R (R Z7593 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5022 u48 48),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1502,Z6887,Z1502,Z1502⟩,Z2551,Z3294⟩,⟨⟨(R u16 Z673 16),(R Z5317 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1654 u88 88),(R (R Z7103 u21 21) u85 85),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2678,Z3862⟩,⟨⟨Z920,(R (R Z5547 u36 36) u56 56),Z920,Z920⟩,⟨(R u37 Z1973 37),(R (R Z7262 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2841,(R Z4286 u48 48)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1331 u10 10) u25 25),(R Z5863 u56 56),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2368,(R (R Z7628 u21 21) u85 85),Z2368,Z2368⟩,Z3181⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R Z5092 u36 36),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1520,Z6923,Z1520,Z1520⟩,Z2577,Z3311⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z5378 u36 36) u56 56),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R (R Z1737 u38 38) u162 162),Z7167,(R (R Z1737 u38 38) u162 162),(R (R Z1737 u38 38) u162 162)⟩,Z2697,Z4068⟩,⟨⟨(R u27 Z954 27),Z5606,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2112,Z7310,Z2112,Z2112⟩,(R (R Z2911 u88 88) u104 104),(R Z4341 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4666 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1394,Z6774,Z1394,Z1394⟩,⟨Z2411,Z7759,Z2411,Z2411⟩,Z3204⟩,⟨⟨(R u27 Z518 27),(R Z5138 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1544,Z6995,Z1544,Z1544⟩,Z2593,Z3566⟩,⟨⟨Z770,(R Z5436 u48 48),Z770,Z770⟩,⟨Z1815,(R (R Z7210 u10 10) u74 74),Z1815,Z1815⟩,Z2758,Z4128⟩,⟨⟨Z1018,(R Z5688 u48 48),Z1018,Z1018⟩,⟨(R u44 Z2172 44),Z7358,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2952 57),Z4412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1426 91),Z6830,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2434,Z3251⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z5180,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1572 27),(R (R Z7049 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2641 u123 123),Z3780⟩,⟨⟨(R u65 Z872 65),(R Z5488 u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1896 101),(R (R Z7242 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2800 u102 102),Z4200⟩,⟨⟨Z1138,(R Z5739 u56 56),Z1138,Z1138⟩,⟨(R u44 Z2239 44),Z7522,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u44 Z3069 44),(R Z4486 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4572 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1199 u88 88),(R Z5799 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2348,(R (R Z7599 u21 21) u85 85),Z2348,Z2348⟩,(R u121 Z3144 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5039 u48 48),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1506,(R (R Z6903 u10 10) u74 74),Z1506,Z1506⟩,Z2558,Z3299⟩,⟨⟨Z680,(R Z5333 u48 48),Z680,Z680⟩,⟨(R (R Z1658 u80 80) u88 88),Z7122,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2684,Z3875⟩,⟨⟨Z925,(R (R Z5568 u48 48) u56 56),Z925,Z925⟩,⟨(R u101 Z1997 101),(R (R Z7280 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2854,(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1355 u89 89),(R (R Z6748 u10 10) u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2377 u102 102),Z7691,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3188⟩,⟨⟨(R u72 Z335 72),(R Z5111 u56 56),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1531,Z6954,Z1531,Z1531⟩,Z2581,Z3316⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z5390 u48 48),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1762,(R (R Z7178 u10 10) u74 74),Z1762,Z1762⟩,(R u37 Z2706 37),Z4080⟩,⟨⟨(R u91 Z973 91),(R Z5633 u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2128 44),(R (R Z7323 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2931 121),Z4352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4676,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1398 27),Z6795,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,Z7783,Z2418,Z2418⟩,Z3208⟩,⟨⟨(R u91 Z544 91),(R (R Z5153 u36 36) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1548,Z7003,Z1548,Z1548⟩,Z2604,Z3575⟩,⟨⟨(R Z774 u80 80),Z5452,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1854,(R (R Z7214 u10 10) u74 74),Z1854,Z1854⟩,(R (R (R Z2774 u38 38) u56 56) u182 182),Z4144⟩,⟨⟨Z1031,Z5705,Z1031,Z1031⟩,⟨Z2188,Z7384,Z2188,Z2188⟩,(R u57 Z2956 57),Z4428⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4914 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1446,Z6845,Z1446,Z1446⟩,(R (R Z2485 u80 80) u104 104),(R Z3260 u123 123)⟩,⟨⟨Z621,Z5196,Z621,Z621⟩,⟨(R u91 Z1586 91),Z7058,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2646 u123 123),Z3789⟩,⟨⟨Z894,(R Z5492 u48 48),Z894,Z894⟩,⟨(R u101 Z1901 101),(R (R Z7246 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2805 u102 102),(R Z4240 u56 56)⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z5761 u36 36) u48 48),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2276,Z7529,Z2276,Z2276⟩,(R Z3100 u123 123),(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u129 129),(R Z4584 u36 36),(R (R u1 Z18 1) u129 129),(R (R u1 Z18 1) u129 129)⟩,⟨(R u24 Z1212 24),(R (R Z5847 u48 48) u56 56),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2354 u38 38) u174 174),(R (R Z7604 u21 21) u85 85),(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,Z3158⟩,⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),(R Z5078 u36 36),(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨Z1510,(R (R Z6908 u10 10) u74 74),Z1510,Z1510⟩,Z2564,Z3303⟩,⟨⟨(R u16 Z687 16),Z5358,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7132,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2688,Z3881⟩,⟨⟨Z930,(R Z5582 u56 56),Z930,Z930⟩,⟨(R u57 Z2067 57),(R (R Z7284 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2858,Z4316⟩⟩,⟨⟨⟨Z35,Z4648,Z35,Z35⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6754 u10 10) u74 74),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2382,Z7701,Z2382,Z2382⟩,Z3195⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z5120 u48 48),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1536,(R (R Z6965 u21 21) u85 85),Z1536,Z1536⟩,Z2585,Z3452⟩,⟨⟨(R u16 Z729 16),(R Z5402 u48 48),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1787 u36 36) u163 163),(R (R Z7185 u10 10) u74 74),(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,(R Z2722 u21 21),(R Z4096 u48 48)⟩,⟨⟨(R u91 Z982 91),Z5640,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2164 u108 108),(R (R Z7329 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2940 121),Z4364⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4692,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1403 27),Z6804,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2425,Z7789,Z2425,Z2425⟩,Z3219⟩,⟨⟨(R u91 Z554 91),(R Z5172 u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1558 27),Z7029,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2618 u59 59),Z3591⟩,⟨⟨(R u16 Z783 16),Z5462,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1867 u104 104),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2780,(R Z4164 u48 48)⟩,⟨⟨(R Z1041 u88 88),(R Z5715 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7492 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2976 121),Z4448⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),Z4983,(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨Z1483,Z6870,Z1483,Z1483⟩,(R u121 Z2516 121),Z3268⟩,⟨⟨Z648,(R Z5240 u48 48),Z648,Z648⟩,⟨(R u91 Z1596 91),Z7086,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2656,Z3833⟩,⟨⟨(R Z905 u146 146),Z5508,(R Z905 u146 146),(R Z905 u146 146)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7252 u10 10) u74 74),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R (R Z2827 u56 56) u183 183),Z4256⟩,⟨⟨(R Z1147 u88 88),(R (R Z5771 u36 36) u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2299,Z7564,Z2299,Z2299⟩,(R u57 Z3106 57),(R Z4528 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4604,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),(R Z5851 u48 48),(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152)⟩,⟨Z2361,(R (R Z7623 u21 21) u85 85),Z2361,Z2361⟩,Z3174⟩,⟨⟨(R Z298 u102 102),(R Z5084 u56 56),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1515,(R (R Z6916 u10 10) u74 74),Z1515,Z1515⟩,Z2570,Z3307⟩,⟨⟨Z706,(R Z5369 u56 56),Z706,Z706⟩,⟨Z1732,Z7141,Z1732,Z1732⟩,Z2692,Z4052⟩,⟨⟨Z934,Z5595,Z934,Z934⟩,⟨(R u121 Z2100 121),(R (R Z7289 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2896,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4659 u48 48) u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1387 91),(R (R Z6760 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2404 u48 48) u175 175),Z7737,(R (R Z2404 u48 48) u175 175),(R (R Z2404 u48 48) u175 175)⟩,Z3199⟩,⟨⟨(R u65 Z447 65),(R Z5128 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1540,(R (R Z6969 u21 21) u85 85),Z1540,Z1540⟩,Z2589,Z3515⟩,⟨⟨Z761,(R Z5413 u56 56),Z761,Z761⟩,⟨Z1811,(R (R Z7204 u10 10) u74 74),Z1811,Z1811⟩,(R u101 Z2738 101),Z4112⟩,⟨⟨(R u24 Z1002 24),Z5661,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2168 u74 74),Z7349,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z2947 57),Z4392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1422 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2430,Z7837,Z2430,Z2430⟩,(R Z3237 u59 59)⟩,⟨⟨Z565,(R Z5176 u48 48),Z565,Z565⟩,⟨(R u27 Z1565 27),(R (R Z7042 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2627,Z3739⟩,⟨⟨(R (R (R u16 (R Z802 u8 8) 16) u48 48) u144 144),(R Z5468 u36 36),(R (R (R u16 (R Z802 u8 8) 16) u48 48) u144 144),(R (R (R u16 (R Z802 u8 8) 16) u48 48) u144 144)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2790,Z4184⟩,⟨⟨(R u24 Z1108 24),(R (R Z5734 u48 48) u56 56),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2222 u123 123),(R (R Z7499 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2980 121),Z4464⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5005 u48 48),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1498 u85 85) u89 89),Z6879,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u121 Z2532 121),(R (R (R Z3290 u48 48) u56 56) u192 192)⟩,⟨⟨Z668,(R Z5261 u48 48),Z668,Z668⟩,⟨(R u24 (R u16 Z1620 16) 24),Z7092,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,Z2674,Z3841⟩,⟨⟨Z913,Z5529,Z913,Z913⟩,⟨(R u37 Z1969 37),(R (R Z7256 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2834,Z4272⟩,⟨⟨(R u24 Z1158 24),(R Z5778 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2311 101),(R (R Z7586 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3117 57),Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4561 u36 36) u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z5785 u36 36) u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),(R (R Z7594 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5029 u48 48),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1503,(R (R Z6888 u21 21) u85 85),Z1503,Z1503⟩,Z2553,Z3296⟩,⟨⟨(R u16 Z674 16),(R Z5320 u48 48),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1655 u80 80),(R (R Z7104 u21 21) u85 85),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2679,Z3864⟩,⟨⟨Z921,(R Z5548 u36 36),Z921,Z921⟩,⟨(R u37 Z1974 37),(R (R Z7264 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2842,(R Z4288 u48 48)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4621 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1344,(R (R Z6718 u21 21) u85 85),Z1344,Z1344⟩,⟨Z2371,(R (R Z7629 u21 21) u85 85),Z2371,Z2371⟩,Z3183⟩,⟨⟨(R u72 Z331 72),(R Z5095 u48 48),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1527,Z6926,Z1527,Z1527⟩,Z2578,Z3312⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5380 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1752,(R (R Z7174 u10 10) u74 74),Z1752,Z1752⟩,Z2699,Z4072⟩,⟨⟨(R u91 Z964 91),(R (R Z5613 u36 36) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2117,Z7314,Z2117,Z2117⟩,(R u57 Z2916 57),(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4668 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1395 27),Z6775,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,Z7761,Z2414,Z2414⟩,Z3205⟩,⟨⟨(R u27 Z522 27),(R Z5141 u48 48),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1545,Z6996,Z1545,Z1545⟩,Z2594,Z3568⟩,⟨⟨(R Z771 u80 80),Z5441,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1817,(R (R Z7211 u10 10) u74 74),Z1817,Z1817⟩,Z2760,Z4132⟩,⟨⟨Z1019,(R Z5690 u48 48),Z1019,Z1019⟩,⟨(R u44 Z2175 44),Z7366,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2953 57),Z4416⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4728,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1427 91),Z6833,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2464,Z3257⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z5183 u56 56),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1580 91),(R (R Z7050 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2642 u123 123),Z3783⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z5489 u48 48),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 Z1897 101),(R (R Z7243 u10 10) u74 74),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2802 u102 102),Z4212⟩,⟨⟨Z1139,(R Z5747 u56 56),Z1139,Z1139⟩,⟨(R (R (R u44 (R Z2245 u36 36) 44) u48 48) u172 172),Z7525,(R (R (R u44 (R Z2245 u36 36) 44) u48 48) u172 172),(R (R (R u44 (R Z2245 u36 36) 44) u48 48) u172 172)⟩,(R Z3074 u59 59),(R Z4488 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4574 u36 36) u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1202 24),(R Z5817 u48 48),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R (R Z2350 u38 38) u48 48) u174 174),(R (R Z7600 u21 21) u85 85),(R (R (R Z2350 u38 38) u48 48) u174 174),(R (R (R Z2350 u38 38) u48 48) u174 174)⟩,(R u121 Z3149 121)⟩,⟨⟨Z247,Z5064,Z247,Z247⟩,⟨Z1507,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1507,Z1507⟩,Z2560,Z3300⟩,⟨⟨Z681,Z5337,Z681,Z681⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7124,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2685,Z3877⟩,⟨⟨Z926,(R Z5569 u48 48),Z926,Z926⟩,⟨(R u101 Z1998 101),(R (R Z7281 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2855,Z4304⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4636 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6750 u10 10) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2379 u102 102),Z7693,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3192⟩,⟨⟨Z352,Z5115,Z352,Z352⟩,⟨Z1532,Z6957,Z1532,Z1532⟩,Z2582,Z3339⟩,⟨⟨Z724,(R (R Z5399 u48 48) u56 56),Z724,Z724⟩,⟨(R Z1763 u102 102),(R (R Z7182 u10 10) u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u37 Z2708 37),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z977 91),(R (R Z5634 u48 48) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2131 44),(R (R Z7326 u21 21) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2932 121),(R Z4354 u56 56)⟩⟩,⟨⟨⟨Z88,(R Z4680 u56 56),Z88,Z88⟩,⟨(R u27 Z1399 27),Z6796,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2420,Z7785,Z2420,Z2420⟩,Z3209⟩,⟨⟨(R u91 Z546 91),(R Z5155 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1549,Z7005,Z1549,Z1549⟩,Z2606,Z3577⟩,⟨⟨(R Z775 u80 80),(R Z5454 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1860,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z1860,Z1860⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z4148⟩,⟨⟨(R Z1037 u88 88),(R (R Z5710 u36 36) u48 48),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2207,Z7388,Z2207,Z2207⟩,(R u121 Z2973 121),(R Z4432 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z4945 u48 48),Z141,Z141⟩,⟨(R (R Z1469 u21 21) u25 25),Z6846,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z3262 u123 123)⟩,⟨⟨(R Z640 u141 141),(R Z5201 u48 48),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1590 91),Z7065,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2647,Z3792⟩,⟨⟨Z896,(R Z5493 u48 48),Z896,Z896⟩,⟨(R u101 Z1902 101),(R (R Z7247 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2806,Z4244⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R (R Z5764 u36 36) u56 56),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),Z7552,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3101 u108 108) u123 123),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4588 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R (R Z5848 u48 48) u56 56),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152)⟩,⟨(R (R (R Z2355 u38 38) u48 48) u174 174),(R (R Z7618 u21 21) u85 85),(R (R (R Z2355 u38 38) u48 48) u174 174),(R (R (R Z2355 u38 38) u48 48) u174 174)⟩,Z3167⟩,⟨⟨(R u72 Z284 72),(R Z5081 u48 48),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1511,(R (R Z6911 u10 10) u74 74),Z1511,Z1511⟩,Z2565,Z3304⟩,⟨⟨Z691,(R Z5359 u56 56),Z691,Z691⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7133,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2689,Z3882⟩,⟨⟨Z931,Z5587,Z931,Z931⟩,⟨(R u57 Z2070 57),(R (R Z7285 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2886,Z4320⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4656 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1379 91),(R (R Z6755 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,Z7703,Z2398,Z2398⟩,Z3196⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z5123 u56 56),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1537,(R (R Z6966 u21 21) u85 85),Z1537,Z1537⟩,Z2586,Z3508⟩,⟨⟨(R u16 Z732 16),(R Z5404 u56 56),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1788 u36 36) u163 163),(R (R Z7186 u10 10) u74 74),(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,(R u101 Z2729 101),Z4100⟩,⟨⟨Z985,Z5642,Z985,Z985⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7330 u21 21) u85 85),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2942 121),Z4368⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4696 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1404 27),(R (R Z6807 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z7790,Z2427,Z2427⟩,Z3220⟩,⟨⟨(R u91 Z557 91),(R Z5173 u48 48),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1559 27),(R (R Z7037 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2621,Z3593⟩,⟨⟨(R u16 Z789 16),Z5463,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2781,Z4168⟩,⟨⟨Z1095,(R Z5716 u36 36),Z1095,Z1095⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7495 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2977 121),Z4452⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),(R Z4992 u36 36),(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,⟨(R (R Z1494 u85 85) u89 89),Z6873,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u121 Z2523 121),Z3271⟩,⟨⟨Z657,(R Z5251 u48 48),Z657,Z657⟩,⟨(R u91 Z1597 91),Z7089,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2662,Z3835⟩,⟨⟨(R Z906 u146 146),(R Z5517 u56 56),(R Z906 u146 146),(R Z906 u146 146)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7253 u10 10) u74 74),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R (R Z2829 u56 56) u183 183),Z4260⟩,⟨⟨Z1148,(R (R Z5772 u36 36) u48 48),Z1148,Z1148⟩,⟨(R u101 Z2304 101),(R (R Z7578 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3110 57),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4608 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1318,(R Z5852 u48 48),Z1318,Z1318⟩,⟨Z2362,(R (R Z7624 u21 21) u85 85),Z2362,Z2362⟩,Z3178⟩,⟨⟨Z300,Z5085,Z300,Z300⟩,⟨Z1517,Z6918,Z1517,Z1517⟩,Z2571,Z3308⟩,⟨⟨Z707,(R Z5373 u36 36),Z707,Z707⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),Z7144,(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,Z2693,Z4056⟩,⟨⟨Z935,Z5596,Z935,Z935⟩,⟨(R u121 Z2102 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2908 u88 88) u104 104),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4660 u48 48) u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1388 91),(R (R Z6761 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2406 u48 48) u175 175),Z7740,(R (R Z2406 u48 48) u175 175),(R (R Z2406 u48 48) u175 175)⟩,Z3201⟩,⟨⟨(R u65 Z450 65),(R Z5131 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1541,Z6982,Z1541,Z1541⟩,Z2590,Z3539⟩,⟨⟨Z764,(R Z5424 u48 48),Z764,Z764⟩,⟨Z1812,(R (R Z7205 u10 10) u74 74),Z1812,Z1812⟩,(R u101 Z2740 101),Z4116⟩,⟨⟨Z1005,(R Z5670 u36 36),Z1005,Z1005⟩,⟨(R (R Z2169 u74 74) u108 108),Z7353,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u57 Z2948 57),(R Z4396 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4712 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1423 91),(R (R Z6814 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2431,Z7839,Z2431,Z2431⟩,Z3239⟩,⟨⟨(R u44 Z574 44),(R Z5177 u48 48),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1566 27),(R (R Z7043 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2630,Z3763⟩,⟨⟨(R (R (R u16 (R Z803 u8 8) 16) u48 48) u144 144),(R (R Z5469 u36 36) u56 56),(R (R (R u16 (R Z803 u8 8) 16) u48 48) u144 144),(R (R (R u16 (R Z803 u8 8) 16) u48 48) u144 144)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u165 165),(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),(R (R (R u37 Z1888 37) u38 38) u165 165),(R (R (R u37 Z1888 37) u38 38) u165 165)⟩,Z2792,Z4188⟩,⟨⟨(R u24 Z1109 24),(R Z5735 u48 48),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2226 44),Z7512,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2981 121),Z4468⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5014 u36 36) u48 48),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6880,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2537,Z3291⟩,⟨⟨Z669,(R Z5276 u36 36),Z669,Z669⟩,⟨(R u24 Z1621 24),(R (R Z7096 u21 21) u85 85),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2675,Z3858⟩,⟨⟨Z914,(R Z5535 u48 48),Z914,Z914⟩,⟨(R u37 Z1970 37),(R (R Z7259 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2837,(R Z4276 u36 36)⟩,⟨⟨(R Z1174 u21 21),(R (R Z5779 u36 36) u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2313 101),(R (R Z7588 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3118 57),Z4548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23024 ok23024)
