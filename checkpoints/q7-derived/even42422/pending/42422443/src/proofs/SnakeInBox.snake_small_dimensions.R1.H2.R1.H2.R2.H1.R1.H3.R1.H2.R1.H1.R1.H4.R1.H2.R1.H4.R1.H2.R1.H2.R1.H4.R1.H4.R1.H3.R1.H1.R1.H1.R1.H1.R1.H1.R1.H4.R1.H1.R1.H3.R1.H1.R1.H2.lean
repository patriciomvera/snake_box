import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s10898 : Store4 := (node (node (node (node (node (lf 155655) (lf 15436677319) (lf 3326217) (lf 155655)) (node (lf 88521357582479) (lf 9298167940976811344028) (lf 13423018008) (lf 88521357582479)) (node (lf 131404458762415) (lf 7449976939) (lf 1117002669220626460) (lf 131404458762415)) (node (lf 35738221977629) (lf 140754200363192) (lf 1802332) (lf 35738221977629))) (node (node (lf 221203) (lf 5302181903) (lf 3522871) (lf 221203)) (node (lf 106113677910173) (lf 1144037465621446814) (lf 123156577386536) (lf 106113677910173)) (node (lf 12886352040) (lf 130307833233612) (lf 954873084245606452) (lf 12886352040)) (node (lf 1135011022429913244) (lf 141304224768237) (lf 8560081971703559094304) (lf 1135011022429913244))) (node (node (lf 10404369013426366930962) (lf 16376365269) (lf 3178833) (lf 10404369013426366930962)) (node (lf 811043) (lf 6913040483) (lf 139650862661696) (lf 811043)) (node (lf 3825541145) (lf 1056877) (lf 9298276029010826690656) (lf 3825541145)) (node (lf 70922862567457) (lf 1153061709118554302) (lf 70922862567457) (lf 70922862567457))) (node (node (lf 6241624093) (lf 16846135515) (lf 3285391) (lf 6241624093)) (node (lf 12416589993) (lf 13208364209916567371814) (lf 837755296490553372) (lf 12416589993)) (node (lf 104466222637210) (lf 7852564565) (lf 120957017227296) (lf 104466222637210)) (node (lf 141300197695665) (lf 8657838145) (lf 141300197695665) (lf 141300197695665)))) (node (node (node (lf 188423) (lf 745551) (lf 3326223) (lf 188423)) (node (lf 122608365609119) (lf 53332690034719) (lf 102265050841116) (lf 122608365609119)) (node (lf 1071961176664227982) (lf 909419) (lf 1008916278968844328) (lf 1071961176664227982)) (node (lf 68723839311901) (lf 16980599019) (lf 1949806) (lf 68723839311901))) (node (node (lf 2080579607) (lf 5839167571) (lf 3522881) (lf 2080579607)) (node (lf 123708011454623) (lf 8657838175) (lf 12080021548) (lf 123708011454623)) (node (lf 1396149973103722518) (lf 7449927727) (lf 954873085050912832) (lf 1396149973103722518)) (node (lf 4228243487) (lf 141304224653501) (lf 140749300564016) (lf 4228243487))) (node (node (lf 119859250954395) (lf 118211661586583) (lf 3342673) (lf 119859250954395)) (node (lf 15302295720) (lf 128658297356515) (lf 16644636792) (lf 15302295720)) (node (lf 16711622837) (lf 1056817) (lf 1163278) (lf 16711622837)) (node (lf 96718788228420168508112928) (lf 8658083965) (lf 96718788228420168508112928) (lf 96718788228420168508112928))) (node (node (lf 990895282853224602) (lf 14967070875) (lf 3539315) (lf 990895282853224602)) (node (lf 1044936280432255142) (lf 131407143297191) (lf 1134992876326191132) (lf 1044936280432255142)) (node (lf 137451705688218) (lf 16980549861) (lf 1441840) (lf 137451705688218)) (node (lf 9445602264933595545776) (lf 141304358969537) (lf 9445602264933595545776) (lf 9445602264933595545776)))) (node (node (node (lf 17716936710) (lf 1925339) (lf 3178785) (lf 17716936710)) (node (lf 122606218076303) (lf 105785658228184424395685918) (lf 125354795368476) (lf 122606218076303)) (node (lf 3288703017) (lf 16846266603) (lf 864793387331960876) (lf 3288703017)) (node (lf 68723570745373) (lf 17114816731) (lf 127558247841886) (lf 68723570745373))) (node (node (lf 14429708439) (lf 119861130461395) (lf 3227973) (lf 14429708439)) (node (lf 123708011454617) (lf 12987084341976450695200) (lf 105565196386356) (lf 123708011454617)) (node (lf 1564839) (lf 131407344877742) (lf 9298276011418640646208) (lf 1564839)) (node (lf 12819325103) (lf 2089087) (lf 129755660517446) (lf 12819325103))) (node (node (lf 33537319477275) (lf 6376104027) (lf 3342685) (lf 33537319477275)) (node (lf 15503532199) (lf 7852630117) (lf 138553498501216) (lf 15503532199)) (node (lf 12416524441) (lf 2056437) (lf 103364428267546) (lf 12416524441)) (node (lf 141300197744801) (lf 8658083937) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 52229017165851) (lf 68725987057749) (lf 3449251) (lf 52229017165851)) (node (lf 1433647) (lf 57731273498665) (lf 9297969746852769595420) (lf 1433647)) (node (lf 35738222026781) (lf 16443416757) (lf 1540156) (lf 35738222026781)) (node (lf 2654292) (lf 1157564759124410560) (lf 2654292) (lf 2654292)))) (node (node (node (lf 1294479) (lf 778319) (lf 3195179) (lf 1294479)) (node (lf 53328528793625) (lf 140202699579551) (lf 13423067166) (lf 53328528793625)) (node (lf 105564995961000) (lf 139104127639781) (lf 963886874261880876) (lf 105564995961000)) (node (lf 139100905971869) (lf 2072701) (lf 140753058660456) (lf 139100905971869))) (node (node (lf 10738671766) (lf 761941) (lf 3227975) (lf 10738671766)) (node (lf 1008911880453079196) (lf 140752589668572) (lf 105565599039546) (lf 1008911880453079196)) (node (lf 1515577) (lf 909417) (lf 1144030867007455316) (lf 1515577)) (node (lf 17114325167) (lf 141304358887647) (lf 17114325167) (lf 17114325167))) (node (node (lf 51131384569883) (lf 8255168603) (lf 3457381) (lf 51131384569883)) (node (lf 10920940896786848227366) (lf 134706081112293) (lf 900818891721572376) (lf 10920940896786848227366)) (node (lf 4228358203) (lf 137455329886418) (lf 127553684439066) (lf 4228358203)) (node (lf 106115557105825) (lf 8658067553) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 88521357615255) (lf 12839492372788973043740) (lf 3539325) (lf 88521357615255)) (node (lf 7449468943) (lf 8121032745) (lf 900825489059872796) (lf 7449468943)) (node (lf 68723570860085) (lf 140754200461544) (lf 122059079008326) (lf 68723570860085)) (node (lf 1468220762757849094) (lf 3195139) (lf 1468220762757849094) (lf 1468220762757849094))))) (node (node (node (node (lf 286727) (lf 15436792007) (lf 3162383) (lf 286727)) (node (lf 122606352326807) (lf 9298154428528259072156) (lf 92369446043676) (lf 122606352326807)) (node (lf 131403519221903) (lf 893035) (lf 1144024266984898588) (lf 131403519221903)) (node (lf 68723839311925) (lf 8523849851) (lf 1818718) (lf 68723839311925))) (node (node (lf 5704458259) (lf 7449862223) (lf 3350935) (lf 5704458259)) (node (lf 123705863954589) (lf 1843297) (lf 125355600674856) (lf 123705863954589)) (node (lf 1387172460931514421) (lf 138554371817676) (lf 1008916279774150708) (lf 1387172460931514421)) (node (lf 1135012671898681500) (lf 139105067180221) (lf 129753110380576) (lf 1135012671898681500))) (node (node (lf 102815008792731) (lf 1761367) (lf 3211601) (lf 102815008792731)) (node (lf 15369412777) (lf 7181475939) (lf 14228717652) (lf 15369412777)) (node (lf 12953526453) (lf 892977) (lf 9372063005305799114848) (lf 12953526453)) (node (lf 70922862469153) (lf 1153061709118423230) (lf 70922862469153) (lf 70922862469153))) (node (node (lf 103914654638235) (lf 14832853147) (lf 3482023) (lf 103914654638235)) (node (lf 15637815465) (lf 131407277777095) (lf 864776894657429532) (lf 15637815465)) (node (lf 137451705696443) (lf 16980582645) (lf 127554087092256) (lf 137451705696443)) (node (lf 141300197695649) (lf 141304359002361) (lf 141300197695649) (lf 141300197695649)))) (node (node (node (lf 319495) (lf 181426532859982) (lf 3326229) (lf 319495)) (node (lf 87421577519247) (lf 53332690001951) (lf 105563585773596) (lf 87421577519247)) (node (lf 1450033) (lf 1007723) (lf 837768490630152236) (lf 1450033)) (node (lf 33538661785629) (lf 16980599003) (lf 2097280) (lf 33538661785629))) (node (node (lf 5838725143) (lf 14430150867) (lf 3547567) (lf 5838725143)) (node (lf 106113677893785) (lf 6510338081) (lf 12885426220) (lf 106113677893785)) (node (lf 1564857) (lf 131407411994799) (lf 9150593972437638709312) (lf 1564857)) (node (lf 8523341855) (lf 139104664527069) (lf 8560280138883256778800) (lf 8523341855))) (node (node (lf 119859250970779) (lf 122609976533143) (lf 3424599) (lf 119859250970779)) (node (lf 6912548903) (lf 1876069) (lf 16913072252) (lf 6912548903)) (node (lf 12953526441) (lf 1007733) (lf 122055320911886) (lf 12953526441)) (node (lf 106115691421857) (lf 70927023841377) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 120958896808090) (lf 14698569883) (lf 3252619) (lf 120958896808090)) (node (lf 7181131821) (lf 1071984270166999206) (lf 6862999529118679597084) (lf 7181131821)) (node (lf 1548349) (lf 16980549845) (lf 120958090969136) (lf 1548349)) (node (lf 9445602264933595480224) (lf 141304224751841) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 17717067782) (lf 15705260236) (lf 3326241) (lf 17717067782)) (node (lf 122608365592731) (lf 140202833862875) (lf 136349911810076) (lf 122608365592731)) (node (lf 4362477613) (lf 16846282987) (lf 1135009369000722476) (lf 4362477613)) (node (lf 106115557187741) (lf 17114816699) (lf 130856782774366) (lf 106115557187741))) (node (node (lf 117658348617879) (lf 1744981) (lf 3260741) (lf 117658348617879)) (node (lf 864779649745649816) (lf 141302345490653) (lf 13423247412) (lf 864779649745649816)) (node (lf 1564823) (lf 139654017663150) (lf 9372062987713613070400) (lf 1564823)) (node (lf 12819325087) (lf 14093889002893577273406) (lf 122060555403356) (lf 12819325087))) (node (node (lf 51129505521691) (lf 8255152219) (lf 3162463) (lf 51129505521691)) (node (lf 15503581351) (lf 13134604257418583777378) (lf 136354743648356) (lf 15503581351)) (node (lf 16711622825) (lf 2007251) (lf 108861986488346) (lf 16711622825)) (node (lf 106115557171377) (lf 8658083905) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 52229017165839) (lf 12839492374438441861204) (lf 3187075) (lf 52229017165839)) (node (lf 3288719375) (lf 8121032805) (lf 7084387479601361141788) (lf 3288719375)) (node (lf 68723839311931) (lf 13872528070710125199416) (lf 120958896275516) (lf 68723839311931)) (node (lf 2654308) (lf 1157564759124213952) (lf 2654308) (lf 2654308)))) (node (node (node (lf 1425551) (lf 909391) (lf 3391797) (lf 1425551)) (node (lf 53330676293663) (lf 1144037465621479638) (lf 11274649640) (lf 53330676293663)) (node (lf 11879694504) (lf 139104127590605) (lf 7084387492795500675124) (lf 11879694504)) (node (lf 864795044787683484) (lf 114852675792889672658419772) (lf 130857722298476) (lf 864795044787683484))) (node (node (lf 12349284502) (lf 14765695186) (lf 3162443) (lf 12349284502)) (node (lf 1008911880453079192) (lf 123709958095008) (lf 13423296570) (lf 1008911880453079192)) (node (lf 4362543157) (lf 1056879) (lf 1117015866312949856) (lf 4362543157)) (node (lf 17114325151) (lf 141304358887615) (lf 17114325151) (lf 17114325151))) (node (node (lf 4093911069) (lf 6376087579) (lf 3408231) (lf 4093911069)) (node (lf 11879653543) (lf 15906709733) (lf 900812294920142876) (lf 11879653543)) (node (lf 105016045559963) (lf 8121131109) (lf 140747824168986) (lf 105016045559963)) (node (lf 141300197728433) (lf 8658067521) (lf 141300197728433) (lf 141300197728433))) (node (node (lf 88521357615247) (lf 139103322218709) (lf 3359103) (lf 88521357615247)) (node (lf 97318524477583) (lf 128108608659657) (lf 9298023790048298139676) (lf 97318524477583)) (node (lf 33539064438813) (lf 1153058410180968632) (lf 127556637229126) (lf 33539064438813)) (node (lf 1468229558850871302) (lf 3547567) (lf 1468229558850871302) (lf 1468229558850871302))))) (node (node (node (node (lf 141839281831942) (lf 1646790) (lf 3211535) (lf 141839281831942)) (node (lf 105014166282383) (lf 9298167940976408625308) (lf 10469343260) (lf 105014166282383)) (node (lf 131403384938639) (lf 7449960547) (lf 900818892124225566) (lf 131403384938639)) (node (lf 35738221912093) (lf 8389615675) (lf 1900648) (lf 35738221912093))) (node (node (lf 5704687641) (lf 6375989263) (lf 3375425) (lf 5704687641)) (node (lf 106113677910169) (lf 6510338141) (lf 136350717116456) (lf 106113677910169)) (node (lf 12685090997) (lf 138554371768524) (lf 1135017069340753972) (lf 12685090997)) (node (lf 8523358271) (lf 141304224719085) (lf 103365904662576) (lf 8523358271))) (node (node (lf 119857371906203) (lf 1540282755446358038) (lf 3244369) (lf 119857371906203)) (node (lf 1876137) (lf 15504023779) (lf 15034024032) (lf 1876137)) (node (lf 12416622761) (lf 1056873) (lf 96766553096206) (lf 12416622761)) (node (lf 96718788228421268288241696) (lf 1148555359906676926) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 121506840682651) (lf 14967070931) (lf 3391859) (lf 121506840682651)) (node (lf 15637881001) (lf 131407277777063) (lf 109961632120860) (lf 15637881001)) (node (lf 1126004373065261210) (lf 16712114405) (lf 130852622024736) (lf 1126004373065261210)) (node (lf 141300197630113) (lf 141304359002337) (lf 141300197630113) (lf 141300197630113)))) (node (node (node (lf 581639) (lf 1794253) (lf 3162395) (lf 581639)) (node (lf 122606218076311) (lf 69825498701855) (lf 13423050780) (lf 122606218076311)) (node (lf 3288719405) (lf 16040960235) (lf 864790088797028396) (lf 3288719405)) (node (lf 68723570810925) (lf 16980598971) (lf 127558113624156) (lf 68723570810925))) (node (node (lf 10671562903) (lf 14698586323) (lf 3178821) (lf 10671562903)) (node (lf 123705863938201) (lf 8657838173) (lf 1638444) (lf 123705863938201)) (node (lf 1515687) (lf 140203773452463) (lf 9298167925027583557696) (lf 1515687)) (node (lf 12953575599) (lf 139104664527037) (lf 122058407919676) (lf 12953575599))) (node (node (lf 1286173) (lf 122060220809366) (lf 3473751) (lf 1286173)) (node (lf 6912598055) (lf 7315693667) (lf 17047289982) (lf 6912598055)) (node (lf 12953526425) (lf 811091) (lf 140747018862606) (lf 12953526425)) (node (lf 106115691323553) (lf 70927023841345) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 120958896832669) (lf 16846119067) (lf 3408249) (lf 120958896832669)) (node (lf 1342130966965354530) (lf 1071983720075411622) (lf 7084360458003596869660) (lf 1342130966965354530)) (node (lf 35738222026805) (lf 16980549813) (lf 127555160834096) (lf 35738222026805)) (node (lf 9445602264933327044768) (lf 141304224751809) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 1216014782356905990) (lf 15906611405) (lf 3375401) (lf 1216014782356905990)) (node (lf 8191210140077751713934) (lf 140202833862871) (lf 138548935098396) (lf 8191210140077751713934)) (node (lf 4362477609) (lf 1941613) (lf 1135012667535654956) (lf 4362477609)) (node (lf 139100906021045) (lf 16846119099) (lf 140752387571806) (lf 139100906021045))) (node (node (lf 270361) (lf 6241820755) (lf 3162439) (lf 270361)) (node (lf 1008894837821505688) (lf 141302345490593) (lf 123157382692916) (lf 1008894837821505688)) (node (lf 1368215) (lf 139654017630382) (lf 1008922878186094676) (lf 1368215)) (node (lf 17114325179) (lf 14093889002892771967038) (lf 140752253354076) (lf 17114325179))) (node (node (lf 4093878299) (lf 6241869851) (lf 3375457) (lf 4093878299)) (node (lf 126455515512999) (lf 130307766132963) (lf 139654620758136) (lf 126455515512999)) (node (lf 16711622809) (lf 2056403) (lf 1261594) (lf 16711622809)) (node (lf 106115557171361) (lf 8658067577) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 52228882915343) (lf 12839366271999406669852) (lf 3219847) (lf 52228882915343)) (node (lf 3154436111) (lf 7047258153) (lf 900822190524940316) (lf 3154436111)) (node (lf 33539064504365) (lf 1693419988130267192) (lf 127555966140476) (lf 33539064504365)) (node (lf 21744091220) (lf 1157564758855778496) (lf 21744091220) (lf 21744091220)))) (node (node (node (lf 11678236815) (lf 647183) (lf 3522869) (lf 11678236815)) (node (lf 10625756950164884652056) (lf 1008928926708973726) (lf 95668786282536) (lf 10625756950164884652056)) (node (lf 12886352046) (lf 1135037413930598604) (lf 9297996781644673400884) (lf 12886352046)) (node (lf 1135012671898730676) (lf 114852675792889672121417788) (lf 140753327095916) (lf 1135012671898730676))) (node (node (lf 12349341849) (lf 16376307922) (lf 3195211) (lf 12349341849)) (node (lf 1008911880453062808) (lf 1153045214564941984) (lf 13423345728) (lf 1008911880453062808)) (node (lf 8120639541) (lf 909361) (lf 1135030264822464608) (lf 8120639541)) (node (lf 1581121) (lf 140204578824415) (lf 1581121) (lf 1581121))) (node (node (lf 6241394717) (lf 14967087323) (lf 3424615) (lf 6241394717)) (node (lf 15637749927) (lf 16443613413) (lf 8264898035527627112476) (lf 15637749927)) (node (lf 138001394393243) (lf 8121131061) (lf 103364830920736) (lf 138001394393243)) (node (lf 141300197728417) (lf 8658034785) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 105014166282395) (lf 9298167940976811344076) (lf 3383707) (lf 105014166282395)) (node (lf 131403519221927) (lf 1117020816129425576) (lf 1008916278163537948) (lf 131403519221927)) (node (lf 68723570860077) (lf 140754200461496) (lf 129755660517446) (lf 68723570860077)) (node (lf 127008023060679) (lf 3178761) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 122887) (lf 1900745) (lf 3244303) (lf 122887)) (node (lf 122606352326799) (lf 53332690034775) (lf 98966515908636) (lf 122606352326799)) (node (lf 855780697969049742) (lf 8255299691) (lf 954873083440300072) (lf 855780697969049742)) (node (lf 68723839311917) (lf 17114833147) (lf 1933420) (lf 68723839311917))) (node (node (lf 1243039678521868306) (lf 22549364814) (lf 3440961) (lf 1243039678521868306)) (node (lf 123705863954585) (lf 70925010329693) (lf 11677319212) (lf 123705863954585)) (node (lf 134153036562613) (lf 1957999) (lf 1144024268595511348) (lf 134153036562613)) (node (lf 8523341883) (lf 141304224653533) (lf 120958090969136) (lf 8523341883))) (node (node (lf 981886983952629915) (lf 122609976631495) (lf 3260753) (lf 981886983952629915)) (node (lf 1876149) (lf 15772475619) (lf 15302459492) (lf 1876149)) (node (lf 12416622745) (lf 860209) (lf 103363622961166) (lf 12416622745)) (node (lf 96718788228421268019740704) (lf 2105473) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 120957017759898) (lf 16846151899) (lf 3473779) (lf 120957017759898)) (node (lf 128105521225897) (lf 131407143526599) (lf 1008892084880769052) (lf 128105521225897)) (node (lf 137451571470490) (lf 16712114357) (lf 140748226822176) (lf 137451571470490)) (node (lf 7121298999747529801888) (lf 141304359002305) (lf 7121298999747529801888) (lf 7121298999747529801888)))) (node (node (node (lf 4764852231) (lf 1925325) (lf 3440927) (lf 4764852231)) (node (lf 105014032031887) (lf 52232909938719) (lf 116558702215196) (lf 105014032031887)) (node (lf 3288719401) (lf 15906726115) (lf 1135006070465789996) (lf 3288719401)) (node (lf 68723570810909) (lf 17114816747) (lf 140752253354076) (lf 68723570810909))) (node (node (lf 14429659287) (lf 14698602707) (lf 3195205) (lf 14429659287)) (node (lf 123708011454621) (lf 6510321697) (lf 16912449580) (lf 123708011454621)) (node (lf 1515671) (lf 139654017663206) (lf 9371954901322555981888) (lf 1515671)) (node (lf 17114341567) (lf 9445872513900345000124) (lf 140750105870396) (lf 17114341567))) (node (node (lf 2214830107) (lf 1794139) (lf 3277149) (lf 2214830107)) (node (lf 11745435815) (lf 7315726437) (lf 136354475212896) (lf 11745435815)) (node (lf 16711688377) (lf 1666398940121808978) (lf 87971265249306) (lf 16711688377)) (node (lf 141300197744817) (lf 8658083961) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 1302559) (lf 53332555817045) (lf 3424633) (lf 1302559)) (node (lf 7315365933) (lf 1908841) (lf 900818891990007836) (lf 7315365933)) (node (lf 35738222026797) (lf 16443547861) (lf 108864268189756) (lf 35738222026797)) (node (lf 9445602263833815416992) (lf 1157564759124410592) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 1216014783430647814) (lf 647239) (lf 3408169) (lf 1216014783430647814)) (node (lf 1318945) (lf 123710025162911) (lf 139648446742556) (lf 1318945)) (node (lf 106114751783081) (lf 8389500973) (lf 123158724870188) (lf 106114751783081)) (node (lf 139101174472885) (lf 9372081034554964132026) (lf 130857453863016) (lf 139101174472885))) (node (node (lf 101165808427158) (lf 7852499029) (lf 3211591) (lf 101165808427158)) (node (lf 8265006124671624773784) (lf 141302345474209) (lf 138550545711156) (lf 8265006124671624773784)) (node (lf 104465954029718) (lf 909421) (lf 1117009269243183188) (lf 104465954029718)) (node (lf 12819226783) (lf 141304358985967) (lf 140752387571806) (lf 12819226783))) (node (node (lf 6241361947) (lf 6376087635) (lf 3391845) (lf 6241361947)) (node (lf 1384489) (lf 15906676963) (lf 139654889193596) (lf 1384489)) (node (lf 9150449853405299277976) (lf 1859795) (lf 120956614574106) (lf 9150449853405299277976)) (node (lf 141300197728441) (lf 70926889590849) (lf 141300197728441) (lf 141300197728441))) (node (node (lf 86441664369572614550798358) (lf 12839492374438441861148) (lf 3416479) (lf 86441664369572614550798358)) (node (lf 4228243471) (lf 66527500738601) (lf 9297996768450533867548) (lf 4228243471)) (node (lf 33539064504349) (lf 141303956185273) (lf 1622086) (lf 33539064504349)) (node (lf 1630279) (lf 1157563659344150720) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11678236815) (lf 7449731143) (lf 3359031) (lf 11678236815)) (node (lf 88521357631641) (lf 1144037465621479582) (lf 13423149096) (lf 88521357631641)) (node (lf 105564995961000) (lf 138554371817700) (lf 9298023803242437673012) (lf 105564995961000)) (node (lf 1135012671898730652) (lf 114852675792886373586534460) (lf 140753461313646) (lf 1135012671898730652))) (node (node (lf 10404368998033204142098) (lf 134155184283858) (lf 3342667) (lf 10404368998033204142098)) (node (lf 319523) (lf 140752589652128) (lf 138551351017536) (lf 319523)) (node (lf 8120705081) (lf 893033) (lf 1144037464077221984) (lf 8120705081)) (node (lf 35738221944865) (lf 140203773386943) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 51131384602653) (lf 14832853203) (lf 3457383) (lf 51131384602653)) (node (lf 128104984289447) (lf 1892455) (lf 810733698323677212) (lf 128104984289447)) (node (lf 138001528610971) (lf 8389566517) (lf 1310752) (lf 138001528610971)) (node (lf 106115288670369) (lf 8658034753) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 122606352326811) (lf 8265136760400524181660) (lf 85772107743256) (lf 122606352326811)) (node (lf 105015240155279) (lf 1049465172316979368) (lf 1026930676673052700) (lf 105015240155279)) (node (lf 35738221977645) (lf 136905574121656) (lf 130855172161606) (lf 35738221977645)) (node (lf 14362935495) (lf 3227913) (lf 14362935495) (lf 14362935495))))))
set_option maxRecDepth 524288 in
private def p10898 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x176c2004053879a014a03ac22500e904f623d8170807f04f401f428584420a12178c07f08d1010602b804081970bc4065435786da0d5a1ebc4d509820f5c26b445183b20482223c127019110962ed81f2883f107c1974011801a004220dc2170c29102e03f826900c60112200c219054a089a1f6c2190a150086027802080030abc11c803500ba1144200840b00010d7616f861484eb09d410c85cb088d071610e860c807f0d7420d803e80a70e0c1f681c480a301440294229851608a21dac4250769186e1ef85a887db10a41cd435d86ba048a1bec3ed029e0df20e4c3db03910dc60d8833283df0dc40f741498292049a2fbc2210bed18662c383410b1502ae156858a80bf0534055805e8c2f01e4022430785ba0b5c1ac40a38146006213fc20d04fd0c061808307087517de0078403086a17dc00b4615801a07ea139c43304e5184e16d831e8bbb021c00c451b87520c7a289c1d30a2303840904229805608a201bc151006d111e2238226836701240d980448a170aac11341f9844207e2247c47f090e009424744e3843a089a23dc185031605ec28d417788f605c426f816d09c505c623d817102ee143223ac00708ea004a23dc4e10a160604288417382e61454287816d0a2505ce0b9851102f214320b9c1730306142a23cc21d002d115623d845488bb0844106831c807f0d7401f43fb87f611e2225c0070025105e3068443085e114a142c00f03f50a06140820d050907ae03281ea83f3003c0fc43c184d201fc14e4389886609d2076c30301d90c9600681f8863f0c7c1078324810b0e241c58212803b021400e41c5879a06940e243578332051a1a6c30d06450b861c383c280eb01d412d835700290b4e1dc8334848b08c430240d988ba112c170834d048903062ee829b03760f0205fc0c1017e036420b82d2889f09bc0f8427f84220c82131c06504c609fa20bc44f082d1846159854e88eb11d41fe460f83ca0482204c4090891183615782268c1710e4222460984aa082a303c087053d10fe186833286af102421f421f843e0d5a302c5f906410b1616283588c070c0c10545ff809217fc022403f827a0dca013c0f904c10006013800100210086010803e8447088c1fc44218032006c0db8420811f091c118403f80e2096c01f408b811e022a208c411013901ce1128073002906ce0d981628c030c342e145ff836617a22fec007002117ee01a80108bf30c4418783588bef07ec07882df066117d612f83590622084a1abc3090415093617583570499179606b801288af0c342f2427983f6175c130411f84d60d6206fc457020609e404280810bbe037c0ef811e81e7100c07945f3874a0d622f8c2150bdf0e9c18e4453847207c21e2c3f707ea0e1c1e2443b85a6114c21d40f381e609822f1c30d064116fe125803286d70dac1d74477881a11da238c5e3077211c22a7c3b9053511de0108057007d11d62018014881b10340fa4473885a09541fc447184220cba235c2f5002511a613485e283eb08e40fa446787720fca020c2550081118e081801a88c3020c09b4459800e005222bc1030039108e1c981b502c50dd61ae83748817108c205440988461022105c4750415001623a800488a7118c22c41e788ee079a227c47708ad10e6235843887f311cc1fc443d88e6114a1a7c469069d10ee233834e841710f410543f98876082a002c3f90009098611085be84bf098412f442b81f60352210c0fb026d0bfe16f82fe882b050420a440188461002072c0e5026d09e6082801a8117022c09b425f84be0d62094c12908561082029c55d0aa2014c2b941c3838616ba104c209047209e40f88433889e1184219446587220f0a099c14d00bf04cc01b405188ca014402f855688cb158402c854e88bb11c422e40b5817202d40a681e8845708ac1ac41e788ca0d3a099c13303cd01060108040881b1034239842c889711c42254411881a11cc20845ed82aa04da209c4230825178e15a85e28bd70ee419945e9871a058a2f3c25d07720acc14f45e585c60cc22f1c3b9053d178610782e3065d11462248451044e082413a45df8102021409b40cb819616e22eec211053916f60da85bc828f051c0934095825e04ac04a443f887e082a2edc42f088511f60d9816087ff11ac1ff4425884a11ee23e847a8bb3054c1bd442f88ea10ba2ebc43908d6101a214c429085611e22eac1b7020d174e0a9823c86eb04f41ba441f83720cc220ac0d90252107c20a441d80c2155a1fdc3fb0839050e0cb814308df0db40934427884e11c4237446d8286049a1bac3750246106e20d846c8ba3015c2a7445f86da0eba226c44d08c6117a2e7c36702920dea20dc477083516f61c983c2847b0d8c1bd403b872616f2017c02f007507be115823c83d7098c022403d871a059a01cc03d025e00e20f0c1ef025607aa0e7c1e1039e04da218c46b08610e060a580e9026207a21a9c153070109060a58151017508ee11d8353048117360aa838086cb0d941bc42cf859e07ca2e5c461089d172600782210029171e18682128b8b09941ac441988ea10622e1c26904250df61b1837c8b8305340f6443588e610d220fc47d083d16fe0078016880711cc201422984520912068c0d1026d16f60da816882cb06d41c9816485db034c17645bb81a20baa06fc0e701be04da2dcc2c105c1) (ReplayFast.packedGroup 6 0x99c189821284ef0cdc2c44273882e1602108c06f07620a420e0c30d0bdd06fe0df85a9038216920d6c3b9035a08442a7829f048601bc19285d70b9109ae185820a838707241fe40f5888a0ffc00685e501e906fe0df81c284ab1714109424f83e607c41b08235058508b613f85fe81e703cc220421f861a06b20b3c39502cd08160f985f7085903de19f856281eb110c220842f086a07cc20d820505fd005e10b8027002a101400b8226805309743084017885e113c10f4015800e0874220844508060ffc00b8015089617f407b80f500521052115c37f07ed08861bf83ee831f0dbc115418b831e062c257420988ca0b7c1e141fb842e16e430581fa819f033c198412386be048c1fd839a83eb01fc02a41ed8162170209ac12f026a03a2060c211018105560aa802e820b053c0f640d5820a03520d6c22105b105de1068176827706b423b41238276048a0e4c403086a0ca20d2c16d0b5d060e27d816d030613da0cdc23b046105961db8396821f0d242cc407980f2012a020c2db040e0314087804103360fac0b2405d8392016c02e419b86320b6c08780c50636127c17c831d0991043e18c831b049e010408782db07320b2c151858d0b22094411c827303e90106020818785b61612020c31b06320104087823b03360df41b482db06fe04e418e83c7041208e429a85390a520ce41a382af054a06940c3419b821e08ec062822d0335093e109808504ca0c1a117c267060d08b611c8209821e16020cdc50705f214da0b2c49f05f21322087c36906360c6416b825f042503ae24d810f094d01061c380c705ae0c6418d836905960c1c1978213049e08bc135822d00820d9c12f85bd075e066c0268319063616042c1858b054e09da020c39907520e9c1f3806b02ca04f42d680550ae6154410482770082114c12a823901d60a2c28c432f8696084a117c38b045d0c5e08085ea83930174030856080bb157402e857282fb0c5c08981c9085205f20e3c2f3007d061617c803e827f04fc0e384270309034e19780d306650e7e186832e82f305e426f439d842a097c2e342c183ba0b02191c3190636084a098c131025603a213bc32306420e64165827684eb0a941288274808310340204391848e080a117c22f060d0ba6089848a83570ba4100411589060454245409984e202641e581aa871f0f8c1704383829e0dea1b3c1af08c9048e1af8183024505261b3814886f30794160437385e613221adc50105f2136a158c1af078507b60d783e903d9013e1588557009e15821a5c3910b890ac602e85d0851b076c15f405780ae163a0d5c383051a06ac15842f78922124c17b8482855b083414f42838b660ab202cc5590aea01642c6405580aa16d2107c20f0505015602a841c84f3003c1108278863b0de41b2836306390b9e10e842d0862100c21a8445031317240fc828b044d061e1da81c6830b0d6c1798372830306040c281910316147a0c2c1810a2a063c2864181830a06240c0850e82fb0e741a5839e82f7051409b40dd81ba05d40c6818b09ed037606e84eb0322147206ec17d02f613c2039c16f030e05fc28e407187da1024039402180e2008206ac0dd01a90b2616b82c885bf0e3c10942d9801e0ee413cc333065e03c416f827880430084155804f006a104216ac2d505b109de0f9843304ed0b2617382c887a7107c08343cf8bae07e2195c3d7079e0f4c1e48530858f08e42d342c58656034c16342c3858610ea160c2b508cd05de132826704220ee41a68321065e0e9416240cb8582032a09ec177027a13cc275816f09d913ce0bf817509e50f8629783e10a560f4c2a143e187a20f84299452f87be0f741e7852e8b6b15cc02b85508b670aa415285b4855b16dc15685b285930c3c16444bf869216ba25cc0e305b6032220bc217082d12c625884b902f212fa302c2150b8d13ee27d817909e50fd610a860507560c7a16cc2d90bb50bae0e783f4858f0b1c1754623867e1612176c0e305b60bb2310c3390b09187e1d3831e8c3b0cdc2c343098aaa0c242c14593843608642c94615809601140318162892f122c1e98496891b081c24640b98172032206dc0e101b604da2dcc217044d077e07182db03be184a084c12d02110bb618f83210bc6048408d830f06fa0bb417e410982560422226c08d026d0a0e108828285ff0b2c17f424584fe0912114c329050a07e42e48261019a16e4226822888ef06bc199447388d210ae0b4819c86530984194828487f3036c174842a844b08941fc445388e6114a0cac24b040502e60ca8048805b02f401680b888e3060c2544455823e012a1d9c10107760cd2043c08708e10c16045801e85630ecc22a82b086030c14180425584aa11da2fac32d05f9177e03d81ea83d306b40f442fb85f6080a260c2430649116e174820288430b8c10141e7877a0e5a065c1e708b6032a1c4c58705cb0d0c2b440e581ba039206ac2e501a9077e0648143024103fe0ec81a281f708341088322810300640408420808f01ec02340e784720e24229401d81fe007200dc01b01f613040ef80e70241176e10a85f4884b10941f643098432096c1fc422384a20c24111426d81c2142a048c0910031047e136811e8b97081c100450b824a032226bc19d00c605a2260c5df003111ee018813688d3067402181a2879b077c090417183e6)) (q (ReplayFast.packedGroup 6 0x48e01a85a0821706ac0c44047808e15d2030c3f307ee0eec2f6404780c21632007c02b026217a41c0804700f609a400740f189de13fc0e3850080930c341d283a1023e050402440e781ce15041ef852c81cf0f6c1ec83d50a55026629285270a0a148c290809909b1038613381e681bb16fc15c40db812611540af81408023004417c82f509a5034606981070665033e1fb83b70be502de09b82070355023609a808d01d102ae0e881e9035e10fa04ac487091212542458183070a048a049c1bb036e0cca046c0d1019d01e625f85a480a30284090403d823e0112015c07900d601440158101039a07dc21f8423007900ae03c8055005602340618149030e081c1ad408d80f2058402a802b00a200f40f28092807b00f403c805500560b740288463027a15d404a80e1011a0dec0734095823203c405582a3068a16bc1bc81770a9e0e841238306807b01e402a802b05ba0144231803d018611b40a381270232025407880b70546081c05584f509ca05bc27c403d80a201e402a803d0202073421f8423027a16b42b9823904e900f603c802b00aa058401e80938082024c06e84e902f2138201ec07902c201440f2813d0b5a01440f2802b08c6031408c80f101560a942b9402b80f201ac18f802b06da11b4288846e805700ac03c831f007a014406480e100aa023411e80e7039a036c125810e81cf04f42d78207021502361868317056a079401680da805701e418f803d00a2118c035802b011a04040e6843f027a0eec049c5af068a15d2015c05500d600f40a4836d08da051c23780e1012a0bdc05b802b012616642c880e70b19042e27c83df0a01024e04b810b078e081c27a84f909fe140c28081a7027d023603c805500d60c7c01e830d0592032406d808d05c20ccc08b813d092e16ba046c3a5074201a61ac8249021d014603c806900a2123203cc2c903521804046807905ba024a05fc0610b1d024e03f8269008a115421182ad015e01f6062812080f301f40fb8078811b01b40de81c10352024c186806d04d206f40d983bd01a601140468137018a180418d805d0242073c0a78175092a124c1ea85ae80e701cc25840938202024c05f41a98352070c0fb81c88157151c05584e282e316540b8858e83ef04ac0b9846f01860c7a0e4c1c100f30c7c13f814300f204820e1c1a900fa031416481a900fa0b7408f8323038607243078121015e081c14185230a2e063429e41c98b5a183c09085af070602bc15482070a7a0f5429d40ab8882100c003847880fb0c7c13f80c900f2040403e80aa80f3036c2f48078838706a418682c9037a0b7408f81b30c2e0124211815f01a604dc06d83cc835301b40d481bd03830b74061846d024106f6116831e835301b402e857102eb121408e8487031a05d424a85e9091105ce08081a880e706f40398172835b12b4259818d02ea132c2f484ba835310fc0d78118823b040421f81af0239062623d81fe8283108c1b88162811302241df82a0821f081c0ff40ff823e171a07ac3d5099d03ce14c820281df0af425040e7854e094407340ed89ae03fa065c3a9058102fe13480ab887e108c0254037826a00da043c28b04a900ae1c383e5075d009e1f282e0802f0f4c198401189460bcc252400f857202da006c2150bc500160028337001e00340fb80110b0e085417640118c420012007c29f000b162400780170b0a00140fb80f507da160a007c00f0022009c00640118022003c1c4402381de03b200bc33f0b0e003e00682150bc60b7416b839c801b09cc002c005001e0c5400b8023001a009e1308618801b00342c14023802e00340078315000a085c01182270b060a8c0d6861880471604002800f002e00341938303042e110c2208609067e00aa006c00f042e00340118548801b003c002800d0abe037c31140238312180c01184e30882100c21a85c9051e07e2011c289050e06a2007c017000a003c2c3830d042a178c1658204801f161c00b8005061a003c2c1821f0bee1104055400f801a00141868017001e157c17381f305960c7c2fb827907fa1104225846b080216e406b858d0552163c0f283e30bea046200bc005001a00462318548801b15a41a18587000a0c34006801105b617c41a4858a802300340028347030e043c10a81c0801b0b9400680050b02161c2b480f3069210042c5821f0b050036172801105de0014193855f042e16042a48569001a0d2420085b90b06162c1058087086e0d72009c6090aa900462b483470b090036006821708861114217825304160ffc0f881f303f6004c11b8235019500162c4861d0b12093c10b862105b6001410a86130c3e0eac00881c9085a009c0f88407046610e4260824480230cec2a640058c420bbc18a800d002e042c13581c30022004c0a081c9085a11040f881f309c60d8411480bf00460012135c24f0a91005e127862105de09ac19e80170ad509ae19e8544849f09ac2c4420b885e094c0f8824f04de082a135c55f04d6006c14f428586220aba135c58506721622129c25304d509862f3802900de090c0d4c3cf0b91062610b8405086e110c0c440ab8b7202ac2c040d9866e0cec2ce40cd81be167a03bc0fd06ee11ea015c403086a1724130828503f206a4066802b00ee03642074229880a10dc11442af84ce084a14fc33d0ad10a4608882c68517) (ReplayFast.packedGroup 6 0x53c027802c8057004418d8001001e0834186802b053a0a6c04983bd018e11ca015c30d048e081c18380e107260fcc1b283e10b5212f408984ac804b0004008800f041a00941df83bd060e091c22d829d010604dc0ea8001001e004401283bf077a0c1c123845b041a0a740418137024a0f0418d842a804b083418680d3055a0ccc30385d48023003c00082c9002e00440008025051a01f2012c1d900f90046007830d059200442f182dd010d0046000800f0592004400bc31f075a0e8c1ac8247021d0046000800f023a0c3416482dd00fa074c0088017077a0d6412380c504060cb408d401781a611341564011801e0004008804f00ce1232008c20d0592004418f826d075a0e8c1ac824708b60a74044846080230c3416482dd0636102c106801101a60ab414d80930a2611ea008c1d9077e0ef4023816906b2030c0cf824700a20a72007c00f061a0c84020834d001f0004186800f07460c6c1d48011032e0ac406480d30666052c08b80e88023000400783ad06360ea4015801705c206e40178131004a00442b6402f8002003c1d48017023a0b8200bc00f00020ea415c80168057173c2ec80c8802f0004007830d00560ea418d820d005e08f409a80c9033202e414183e10b52005c26e811109cd00be000800f07520c6c0b5850b024a174c14183e102e2133c0e384b480570c34007833301a6000418d83a3075a0b24136810100d204da007c31f018e003a012c03f01d5005e02b855a801f0c3401e800f026202340a88207047612cc24080250985003e01e8001063e0c340078017027600bc01581d7076e0c1c1038032805b11fc016849309060be409140338356042c09b8039006500ae082816b057a0a0c015402f802e003c000831f05ba0b2c01782bb03ae0c7c16e8220805f0af41c1804502e1005e01e800f00020c7c16e830d041a05ac0d1819d00ce056c021815d00320c1c06885bd002e0aec1154017803204b400b82bb02720f1c11d823103fa131424c84cb097a130c256809b04e205f2007c001007a0c7c16e82cb061a05ac01d81cb03aa07741bd802f0b7a068405781710506003a017c0d3026e00bc05481ed01b900be103802e808b0124007402f821607fc11d8283005e0264284853f0a7614f41e481848077081c00081a300c6067418f82dd02d60c54022803b012e0fc41bf81390996133425e84b306be014a022c1ab0002067401e830d0b7a0ccc0ce81b1034601140518106808b0c7c1658044807b00f4062831e808f07640ce81b50726011a024c3dd07a21352023c1d901d900f6103800102e60c7c16e82c908a2048415d81d303b6042c1418047007a013c27e404780ce064c22a404585060d940738170807f0444086849c8057133c25a80ef05f20dd2007c0f509a1000600082dd00560b24186800f008a04ec036806b0142006401f84548067092401940458002031c2b8800100560b2418682dd001e01ac08f832300e6010c00c80db007f108c068400f8002010400082dd001e11b4186802b006e00fc022818b096e06442544045890e12140c68494807f1694022802d890a0444241400f8002031c015800105ba0b24007802d06360c8c07f8166805b00b42d2803f008b0d1c023400f8056000416e82c9027a1694007831b01fe015401fc2e90909003e09e830d062a03ec03c83c7001e05940d940378262052c046402d83020114245817f090d003e09e80950b4a0d1c02c4001805a0c340158131011a04b401b8001001e01b4035803f00320904083843f004e0e1c1498614801f00b40158131006e17a4016830d005604c4046814500020d4c1c0800f00aa122c249848709120f7c0d2400f806e003c10685fe801f00b4186802b026202340a28151025a00dc00080850b860dac104848f066601740078106808b12ac23884ae806f0c34016802b026202340a2815102a604b4000838100f201cc211816306660cac1aa8351020e02fc11f801908fa010c247402d800200ac0168037008a017c05280b1029a02ac05a4045806e0124022831e809300dc01580010b9a004402381150916186c2494037806e050c18f40378056000401682c9006e01ac18f803f01920db422f811f071a012a01fc30d012601fc03d82e101a6175419940378056000401680b3017a0ae40fa848c805b078402e806d022a120c248848b05ea06fc2d04001807e00ac186800102a204c40464001805600fc000830d005a02940e88019063e0f9c068402d805600fc000802d00d602b404f8037008b0d5c064403788ba0fcc1dd83b70c2900b601f802d074a051c064402d805600fc000845d006e0fdc016806102aa116a01bc0a7008a04fa000c05d00da124409980370906045417a85a1000216aa01fc31f061a0f1c0158127029204c40a0804900d6058405d807b011a04b40a98145002e057c07881ad099200fc259416182620c341f280a301a105061f381e3026b034c07440498292049c18f830d017a0f941f580d3009103c61b984c6809300ac098830d026a05ec1d083c7059205040248055027a081c0784149805605220afc1fd021d052611d82070986127c14884ac8287050c064413f80aa1232093c31f07420f1c015830d00ba01b4248847f024e04c40468153028a052c249848709160bcc01f816d02821222093c49109060bd409181110909))) (q (q (ReplayFast.packedGroup 5 0x159400e83410199004e0168587000e0cdc2c480150c45001e2a48013002e001c02740178022005c00085890c42009c022858a802f005c02140298b360cfc2cb4017802600e430e802d0022161c2c4861905c60adc1d9801700de116423a840501ae160c217860303e207cc12d82330596155413182fd00ca17841c78280802f001c2c1830300ea07ac2aa40138026005c00981df0b0d005e310803c8027188c002857700220cdc2c4831505c6186415985e7077200a41698013006203f417540138bce00a416983b300ed0046008846300250056081803b003d004e00980110002160402182ef0a92157c00a81c48027004400985810002161c2c1854904a2100418182250881004e2c080110002161c00982f10c31004e18185490aaa087422940118022160400b85890c420bbc10d855f0c1a110c220842f03e207cc11b8235008e0c040488012808f088c2c140178022001400d82070aee177402340118b1209dc2c080110436152400b855e8023161c31080110676162a008c2db0c2612e41b680e303ca146c008400d8b96081c00681fe809f160c038855e8087188c2c3400d842a0974123828504260c3c16285f90b76007c1d58297008600340c780c88097081c023404985aa091c17d81fe808f020410081ff025e04b4126401d856e07942ee8081003a0ddc1e24045874e184a021c25d048e0a5c2ed83ab04f9010600283370afd00fe06c859a8043158c2ac80210b2100ae0158582802f18342208403002d00f62c480010b0d00ee17180f3066900e610e82190a9500de002857e80670d0c2c3402f800a16c2016c0050aed00ae155855e804f0cec012c0010b11005e00380f908f1004608c8109088d003e132808e800300142bb8001001e0b8c1cf8387061a107c16d82c90022065407282fd06c60e441ac4011861a0b8c20f839f05b6115c16482e1004e0e3c1f385f5019e03941248202801f184c000400d83de09f2000c00f001a0002007c2dd00020b2412f86050003003c00b8000801f003c008802f0b8d0046012800f063600440158001004a07540eb82be80230c6c012800f002200ae087830d052a091c0158333060e06c40704011863600440078001061a04ac0928033077200b4234801901a100b60008125063600b403381a2806700b415f8024805b000418d81250346009400780cb015a0d940628156804b0c340128321004a003c164802c805f0994117402d85ba0c34043402b849602da012c001004a005e00782c9002d0096007820d06360094015802d05360ef40cd8306805b0c340008011006e04ec007824b048e081c18381ab01c204dc0c9815d029a) (ReplayFast.packedGroup 3 0x3c13d80c08007001c0088013002a001400b857d000a0cdc2bc857f043210941f68103067e0b2c16882cd088611142bd84190c060ffc06a825704b609641a785530bf6000c0058009003e022c09c826d025215bc0ac8022802f00440038013002a161c04b8337002e00b421283ed05560cfc01482cb0892008408183f9082600d400f830500de09b404e805b0ae900b619f8590802f160c10c83ed0556110421e827702061084171801f0486084419a4015802a00bc00a855f002e177c2c282cf085a0c0c184401781be010200ac015005a005c2d1402d8b46118c00e803e802b005407b801788c6012a00ac33708c6)) (q (ReplayFast.packedGroup 2 0x1c008800300120014013858b0002164c04b83a70056089c2218449085e104c0f881f304660b2c2f8820f009a00640378035013900260008009006e157c00d862080130014004855f0002012a004c001004e002400e855e8013006c2b34005800a15dc000800d0092085412e8213050a184c30f83f5048e) (ReplayFast.packedGroup 0 0xc01980008007009419e80018ad2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10898 : (runProg 5 (evenMask 217) (s10898,get4 s10898 0) p10898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h66 h72 h82 h85 h86 h103 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6073 u6 6) u44 44) u70 70) u108 108)
  have u89 := (R (R (R (R Z6074 u6 6) u44 44) u70 70) u108 108)
  have u59 := (R (R (R (R Z6075 u6 6) u44 44) u70 70) u108 108)
  have u123 := (R (R (R (R Z6076 u6 6) u44 44) u70 70) u108 108)
  have u4 := (R (R (R (R (R Z6724 u6 6) u44 44) u68 68) u70 70) u108 108)
  have u10 := (R (R (R (R (R Z6910 u6 6) u44 44) u70 70) u74 74) u108 108)
  have u34 := (R (R (R (R (R Z6994 u6 6) u44 44) u70 70) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7009 u6 6) u44 44) u70 70) u104 104) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s10898 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3359,(R u1 Z9 1)⟩,⟨Z755,Z2378,(R (R (R Z4741 u8 8) u36 36) u72 72),Z755⟩,⟨Z1183,(R u37 Z2703 37),(R Z5154 u36 36),Z1183⟩,⟨Z1512,(R (R Z3103 u108 108) u123 123),(R (R (R (R Z7016 u6 6) u44 44) u70 70) u108 108),Z1512⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R u37 Z1971 37),Z3579,(R u10 (R u1 Z411 1) 10)⟩,⟨Z806,(R Z2433 u103 103),(R (R Z4792 u8 8) u72 72),Z806⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z2802 u86 86) u120 120),(R Z5608 u36 36),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R Z1551 u86 86),Z3186,Z7430,(R Z1551 u86 86)⟩⟩,⟨⟨(R Z643 u5 5),(R (R (R Z2169 u74 74) u98 98) u108 108),Z3689,(R Z643 u5 5)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2490 57),(R (R Z4858 u8 8) u72 72),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1402 27),(R u56 (R u40 Z2873 40) 56),Z5850,(R u27 Z1402 27)⟩,⟨Z1622,(R Z3259 u123 123),Z1622,Z1622⟩⟩,⟨⟨(R u10 Z690 10),(R u101 Z2310 101),Z3823,(R u10 Z690 10)⟩,⟨(R u82 Z1026 82),(R Z2616 u59 59),(R Z5090 u86 86),(R u82 Z1026 82)⟩,⟨(R (R Z1494 u85 85) u89 89),(R u57 Z2954 57),(R (R Z6940 u6 6) u70 70),(R (R Z1494 u85 85) u89 89)⟩,⟨Z1650,(R u56 Z3284 56),Z1650,Z1650⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u37 Z1879 37),Z3390,(R u4 (R u1 Z90 1) 4)⟩,⟨Z760,Z2386,(R (R Z4756 u8 8) u72 72),Z760⟩,⟨(R Z1200 u85 85),(R u37 (R u21 Z2716 21) 37),(R Z5375 u36 36),(R Z1200 u85 85)⟩,⟨Z1516,(R u121 Z3136 121),(R (R (R (R Z7020 u6 6) u44 44) u70 70) u108 108),Z1516⟩⟩,⟨⟨(R u27 Z518 27),(R u57 Z2067 57),Z3619,(R u27 Z518 27)⟩,⟨Z813,(R u40 Z2443 40),(R (R (R Z4800 u8 8) u72 72) u86 86),Z813⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u56 Z2813 56),(R Z5708 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u27 Z1570 27),Z3199,(R (R Z7672 u44 44) u108 108),(R u27 Z1570 27)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2211,Z3696,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R Z2537 u81 81) u97 97),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u91 Z1424 91),(R u56 (R u40 Z2879 40) 56),(R (R (R (R Z6894 u6 6) u44 44) u70 70) u108 108),(R u91 Z1424 91)⟩,⟨Z1632,(R u56 Z3266 56),Z1632,Z1632⟩⟩,⟨⟨(R Z721 u70 70),(R u101 Z2317 101),Z3841,(R Z721 u70 70)⟩,⟨(R Z1040 u68 68),Z2639,(R Z5100 u86 86),(R Z1040 u68 68)⟩,⟨(R (R Z1499 u85 85) u89 89),(R u121 Z2977 121),(R (R (R (R Z6975 u6 6) u44 44) u70 70) u108 108),(R (R Z1499 u85 85) u89 89)⟩,⟨Z1654,Z3297,Z1654,Z1654⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z163 u2 2) 4) u8 8) u36 36),(R u101 Z1901 101),Z3469,(R (R (R u4 (R Z163 u2 2) 4) u8 8) u36 36)⟩,⟨Z765,Z2407,(R (R Z4762 u8 8) u72 72),Z765⟩,⟨(R u56 Z1214 56),(R u101 Z2734 101),(R Z5443 u86 86),(R u56 Z1214 56)⟩,⟨Z1520,(R u121 Z3143 121),(R (R Z7027 u6 6) u70 70),Z1520⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z2112 u73 73) u97 97),Z3635,(R u91 Z557 91)⟩,⟨Z822,(R Z2458 u44 44),(R (R Z4827 u8 8) u72 72),Z822⟩,⟨(R u91 Z1387 91),(R (R Z2855 u103 103) u120 120),Z5750,(R u91 Z1387 91)⟩,⟨(R u91 Z1590 91),Z3211,(R (R Z7779 u44 44) u108 108),(R u91 Z1590 91)⟩⟩,⟨⟨Z674,(R u37 Z2278 37),Z3749,Z674⟩,⟨(R u91 Z971 91),(R u34 Z2558 34),(R (R Z4887 u8 8) u72 72),(R u91 Z971 91)⟩,⟨(R u91 Z1428 91),(R u121 Z2931 121),(R (R Z6921 u6 6) u70 70),(R u91 Z1428 91)⟩,⟨Z1642,(R u56 Z3272 56),Z1642,Z1642⟩⟩,⟨⟨Z728,Z2341,Z3861,Z728⟩,⟨Z1148,Z2651,Z5125,Z1148⟩,⟨Z1503,(R u121 Z2982 121),(R (R (R (R Z6985 u6 6) u44 44) u70 70) u108 108),Z1503⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z3312 u120 120),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R u40 (R u37 Z1960 37) 40),Z3519,(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103)⟩,⟨Z784,Z2427,(R (R (R Z4774 u8 8) u36 36) u72 72),Z784⟩,⟨(R (R Z1249 u86 86) u120 120),Z2784,(R Z5473 u86 86),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1545,Z3158,(R (R Z7033 u6 6) u70 70),Z1545⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R u34 (R u10 Z2135 10) 34),Z3645,(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R Z827 u72 72),(R (R Z2482 u104 104) u108 108),(R (R Z4838 u8 8) u72 72),(R Z827 u72 72)⟩,⟨Z1394,(R u56 (R u40 Z2865 40) 56),(R Z5760 u36 36),Z1394⟩,⟨(R u91 Z1597 91),Z3245,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z681,(R u37 Z2290 37),Z3780,Z681⟩,⟨(R Z1011 u18 18),Z2578,(R Z4981 u36 36),(R Z1011 u18 18)⟩,⟨(R u21 Z1449 21),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z6928 u6 6) u70 70),(R u21 Z1449 21)⟩,⟨Z1646,(R u56 Z3278 56),Z1646,Z1646⟩⟩,⟨⟨Z751,(R Z2354 u38 38),Z3879,Z751⟩,⟨(R u21 Z1164 21),(R u56 Z2665 56),(R Z5138 u36 36),(R u21 Z1164 21)⟩,⟨Z1507,(R (R Z3099 u108 108) u123 123),(R (R Z7004 u6 6) u70 70),Z1507⟩,⟨(R (R Z1787 u33 33) u36 36),Z3319,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3382,(R u1 Z10 1)⟩,⟨Z757,Z2380,(R (R Z4752 u8 8) u72 72),Z757⟩,⟨Z1184,(R u37 (R u21 Z2710 21) 37),(R Z5156 u36 36),Z1184⟩,⟨Z1513,(R u57 Z3106 57),(R (R (R (R Z7017 u6 6) u44 44) u70 70) u108 108),Z1513⟩⟩,⟨⟨(R u10 Z463 10),(R u37 Z1972 37),Z3613,(R u10 Z463 10)⟩,⟨Z807,Z2435,(R (R Z4793 u8 8) u72 72),Z807⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z2803 u86 86) u120 120),(R Z5610 u36 36),(R (R Z1329 u18 18) u25 25)⟩,⟨(R Z1552 u86 86),Z3193,(R (R Z7471 u44 44) u108 108),(R Z1552 u86 86)⟩⟩,⟨⟨Z647,Z2170,Z3690,Z647⟩,⟨(R u82 Z924 82),(R u57 Z2493 57),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u82 Z924 82)⟩,⟨(R u91 Z1421 91),(R u56 (R u40 Z2875 40) 56),Z5851,(R u91 Z1421 91)⟩,⟨Z1626,(R Z3260 u123 123),Z1626,Z1626⟩⟩,⟨⟨Z700,(R u101 Z2311 101),Z3830,Z700⟩,⟨(R u82 Z1028 82),Z2626,(R Z5091 u86 86),(R u82 Z1028 82)⟩,⟨(R (R Z1495 u85 85) u89 89),(R u121 Z2973 121),(R (R Z6942 u6 6) u70 70),(R (R Z1495 u85 85) u89 89)⟩,⟨Z1651,Z3291,Z1651,Z1651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z3420,(R u4 (R u1 Z91 1) 4)⟩,⟨Z761,Z2389,(R (R Z4757 u8 8) u72 72),Z761⟩,⟨Z1201,(R u37 (R u21 Z2720 21) 37),(R Z5431 u86 86),Z1201⟩,⟨Z1517,(R u121 Z3137 121),(R (R (R (R Z7021 u6 6) u44 44) u70 70) u108 108),Z1517⟩⟩,⟨⟨(R u27 Z531 27),(R u121 Z2093 121),Z3620,(R u27 Z531 27)⟩,⟨Z815,(R u40 Z2444 40),(R (R (R Z4802 u8 8) u72 72) u86 86),Z815⟩,⟨(R u91 Z1379 91),Z2845,Z5735,(R u91 Z1379 91)⟩,⟨(R u27 Z1572 27),Z3201,Z7674,(R u27 Z1572 27)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2214,Z3719,(R (R Z670 u69 69) u73 73)⟩,⟨(R u27 Z945 27),Z2541,(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z945 27)⟩,⟨(R u91 Z1425 91),(R u57 Z2915 57),(R (R Z6896 u6 6) u70 70),(R u91 Z1425 91)⟩,⟨Z1635,Z3267,Z1635,Z1635⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R u101 Z2320 101),Z3854,(R (R Z722 u70 70) u74 74)⟩,⟨(R u21 Z1051 21),(R Z2642 u123 123),Z5115,(R u21 Z1051 21)⟩,⟨Z1500,(R u121 Z2978 121),(R (R Z6976 u6 6) u70 70),Z1500⟩,⟨Z1656,Z3302,Z1656,Z1656⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3475,(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36)⟩,⟨Z766,Z2411,(R (R Z4765 u8 8) u72 72),Z766⟩,⟨(R u56 Z1216 56),(R u101 Z2740 101),(R Z5452 u86 86),(R u56 Z1216 56)⟩,⟨Z1529,(R u121 Z3144 121),(R (R Z7029 u6 6) u70 70),Z1529⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2117,Z3637,(R (R Z560 u67 67) u73 73)⟩,⟨(R Z824 u72 72),Z2464,(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1388 91),(R (R Z2856 u103 103) u120 120),Z5751,(R u91 Z1388 91)⟩,⟨(R u91 Z1591 91),(R Z3234 u59 59),(R (R Z7818 u44 44) u108 108),(R u91 Z1591 91)⟩⟩,⟨⟨Z675,(R u37 Z2284 37),Z3750,Z675⟩,⟨(R u91 Z980 91),(R Z2563 u18 18),(R (R Z4891 u8 8) u72 72),(R u91 Z980 91)⟩,⟨(R u91 Z1429 91),(R u121 Z2933 121),(R (R Z6923 u6 6) u70 70),(R u91 Z1429 91)⟩,⟨Z1643,(R u56 Z3273 56),Z1643,Z1643⟩⟩,⟨⟨Z733,(R Z2350 u38 38),Z3866,Z733⟩,⟨(R u21 Z1151 21),(R u56 Z2658 56),Z5127,(R u21 Z1151 21)⟩,⟨Z1504,(R Z3074 u59 59),(R (R Z6986 u6 6) u70 70),Z1504⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z3314 u120 120),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R u40 (R u37 Z1961 37) 40),Z3564,(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,⟨Z787,(R Z2429 u103 103),(R (R (R Z4784 u8 8) u72 72) u86 86),Z787⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z2796,Z5587,(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z1547 u86 86),Z3180,(R (R Z7034 u6 6) u70 70),(R Z1547 u86 86)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108),Z3661,(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R Z828 u72 72),(R (R Z2483 u104 104) u108 108),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1395 27),(R u56 (R u40 Z2867 40) 56),(R Z5771 u36 36),(R u27 Z1395 27)⟩,⟨(R u91 Z1598 91),Z3246,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R u10 Z683 10),(R u37 Z2291 37),Z3786,(R u10 Z683 10)⟩,⟨(R u82 Z1016 82),(R u82 Z2580 82),(R Z5078 u36 36),(R u82 Z1016 82)⟩,⟨Z1476,(R u57 Z2948 57),(R (R Z6931 u6 6) u70 70),Z1476⟩,⟨Z1647,(R u56 Z3279 56),Z1647,Z1647⟩⟩,⟨⟨Z752,Z2367,Z3880,Z752⟩,⟨Z1180,Z2676,Z5146,Z1180⟩,⟨Z1508,(R Z3100 u123 123),(R (R Z7005 u6 6) u70 70),Z1508⟩,⟨(R (R Z1788 u33 33) u36 36),Z3339,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z3384,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z758,Z2381,(R (R (R Z4753 u8 8) u72 72) u86 86),Z758⟩,⟨Z1193,(R u37 Z2712 37),(R Z5237 u36 36),Z1193⟩,⟨Z1514,(R u57 Z3112 57),(R (R (R (R Z7018 u6 6) u44 44) u70 70) u108 108),Z1514⟩⟩,⟨⟨(R u10 Z475 10),(R u37 Z1973 37),Z3614,(R u10 Z475 10)⟩,⟨Z809,(R u40 Z2437 40),(R (R Z4796 u8 8) u72 72),Z809⟩,⟨(R u82 Z1344 82),(R (R Z2805 u86 86) u120 120),(R Z5615 u36 36),(R u82 Z1344 82)⟩,⟨(R u27 Z1560 27),Z3195,(R (R Z7636 u44 44) u108 108),(R u27 Z1560 27)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z2193 u44 44) u59 59),Z3691,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 (R u66 Z925 66) 82),(R u121 Z2516 121),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u82 (R u66 Z925 66) 82)⟩,⟨(R u91 Z1422 91),(R u56 (R u40 Z2876 40) 56),(R (R Z6889 u6 6) u70 70),(R u91 Z1422 91)⟩,⟨Z1629,(R Z3263 u123 123),Z1629,Z1629⟩⟩,⟨⟨Z701,(R u101 Z2313 101),Z3835,Z701⟩,⟨(R u82 Z1030 82),Z2627,(R (R Z5092 u36 36) u86 86),(R u82 Z1030 82)⟩,⟨(R Z1496 u89 89),(R u121 Z2974 121),(R (R Z6944 u6 6) u70 70),(R Z1496 u89 89)⟩,⟨Z1652,Z3293,Z1652,Z1652⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u101 Z1891 101),Z3441,(R u4 (R u1 Z92 1) 4)⟩,⟨Z763,Z2392,(R (R (R Z4758 u8 8) u36 36) u72 72),Z763⟩,⟨(R u56 Z1205 56),(R u101 Z2729 101),(R Z5432 u86 86),(R u56 Z1205 56)⟩,⟨Z1518,(R u121 Z3138 121),(R (R Z7023 u6 6) u70 70),Z1518⟩⟩,⟨⟨(R u91 Z544 91),(R u121 Z2096 121),Z3632,(R u91 Z544 91)⟩,⟨Z816,(R u40 Z2449 40),(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),Z816⟩,⟨(R u91 Z1380 91),Z2850,Z5736,(R u91 Z1380 91)⟩,⟨(R u91 Z1584 91),Z3202,(R (R Z7713 u44 44) u108 108),(R u91 Z1584 91)⟩⟩,⟨⟨Z671,(R (R Z2219 u108 108) u123 123),Z3721,Z671⟩,⟨(R u27 Z954 27),(R u34 Z2547 34),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z954 27)⟩,⟨(R u91 Z1426 91),(R u57 Z2926 57),(R (R Z6900 u6 6) u70 70),(R u91 Z1426 91)⟩,⟨Z1640,Z3268,Z1640,Z1640⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R u101 Z2322 101),Z3859,(R (R Z723 u70 70) u74 74)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z2646 u123 123),Z5116,(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1501,(R u121 Z2979 121),(R (R Z6978 u6 6) u70 70),Z1501⟩,⟨Z1657,Z3303,Z1657,Z1657⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R u101 Z1939 101),Z3508,(R (R Z322 u5 5) u8 8)⟩,⟨Z776,Z2414,(R (R Z4766 u8 8) u72 72),Z776⟩,⟨(R u56 Z1219 56),Z2753,(R Z5462 u86 86),(R u56 Z1219 56)⟩,⟨Z1533,(R u121 Z3150 121),(R (R Z7030 u6 6) u70 70),Z1533⟩⟩,⟨⟨(R u10 (R u4 Z576 4) 10),(R u34 Z2122 34),Z3642,(R u10 (R u4 Z576 4) 10)⟩,⟨(R Z825 u72 72),Z2471,(R (R Z4831 u8 8) u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1390 91),(R (R Z2857 u103 103) u120 120),(R Z5754 u36 36),(R u91 Z1390 91)⟩,⟨(R u91 Z1592 91),(R Z3236 u59 59),(R (R Z7822 u44 44) u108 108),(R u91 Z1592 91)⟩⟩,⟨⟨(R u10 Z677 10),(R u37 Z2285 37),Z3758,(R u10 Z677 10)⟩,⟨(R (R Z985 u67 67) u81 81),Z2568,(R (R Z4902 u8 8) u72 72),(R (R Z985 u67 67) u81 81)⟩,⟨(R u91 Z1430 91),(R u121 Z2940 121),(R (R (R (R Z6925 u6 6) u44 44) u70 70) u108 108),(R u91 Z1430 91)⟩,⟨Z1644,(R u56 Z3275 56),Z1644,Z1644⟩⟩,⟨⟨Z739,(R Z2351 u38 38),Z3868,Z739⟩,⟨(R u21 Z1160 21),(R u56 Z2660 56),(R Z5128 u36 36),(R u21 Z1160 21)⟩,⟨Z1505,(R (R Z3076 u44 44) u59 59),(R (R Z6988 u6 6) u70 70),Z1505⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z3315 u120 120),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R u40 (R u37 Z1962 37) 40),Z3570,(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z799 u8 8),(R Z2430 u103 103),(R (R Z4785 u8 8) u72 72),(R Z799 u8 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z2800 u120 120),Z5596,(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z1548 u86 86),Z3182,(R (R Z7035 u6 6) u70 70),(R Z1548 u86 86)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108),Z3663,(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R Z829 u72 72),(R Z2485 u104 104),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1398 27),(R u56 (R u40 Z2869 40) 56),(R Z5772 u36 36),(R u27 Z1398 27)⟩,⟨Z1606,Z3251,Z1606,Z1606⟩⟩,⟨⟨(R u10 Z684 10),(R u101 Z2304 101),Z3787,(R u10 Z684 10)⟩,⟨(R u82 Z1019 82),(R u82 Z2585 82),Z5081,(R u82 Z1019 82)⟩,⟨Z1483,(R u57 Z2950 57),(R (R Z6935 u6 6) u70 70),Z1483⟩,⟨Z1648,(R u56 Z3281 56),Z1648,Z1648⟩⟩,⟨⟨Z753,Z2376,Z3881,Z753⟩,⟨Z1181,(R Z2695 u120 120),(R Z5150 u36 36),Z1181⟩,⟨Z1509,(R (R Z3101 u108 108) u123 123),(R (R Z7006 u6 6) u70 70),Z1509⟩,⟨Z1799,Z3351,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z3385,(R u4 (R u1 Z89 1) 4)⟩,⟨Z759,Z2383,(R (R Z4755 u8 8) u72 72),Z759⟩,⟨(R Z1195 u85 85),(R u37 Z2714 37),(R Z5373 u36 36),(R Z1195 u85 85)⟩,⟨Z1515,(R u121 Z3132 121),(R (R (R (R Z7019 u6 6) u44 44) u70 70) u108 108),Z1515⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z3616,(R u10 (R Z481 u2 2) 10)⟩,⟨Z810,Z2438,(R (R (R Z4799 u8 8) u72 72) u86 86),Z810⟩,⟨(R (R Z1356 u74 74) u89 89),Z2806,(R Z5616 u36 36),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u27 Z1566 27),Z3198,(R (R Z7667 u44 44) u108 108),(R u27 Z1566 27)⟩⟩,⟨⟨(R Z668 u69 69),Z2207,Z3692,(R Z668 u69 69)⟩,⟨(R u82 (R u66 Z929 66) 82),(R u121 Z2525 121),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u82 (R u66 Z929 66) 82)⟩,⟨(R u91 Z1423 91),(R u56 (R u40 Z2878 40) 56),(R (R Z6890 u6 6) u70 70),(R u91 Z1423 91)⟩,⟨Z1631,Z3264,Z1631,Z1631⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R u101 Z2316 101),Z3839,(R (R Z719 u70 70) u74 74)⟩,⟨Z1033,Z2632,(R Z5095 u86 86),Z1033⟩,⟨(R (R Z1498 u85 85) u89 89),(R u121 Z2976 121),(R (R Z6945 u6 6) u70 70),(R (R Z1498 u85 85) u89 89)⟩,⟨Z1653,Z3294,Z1653,Z1653⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u101 Z1892 101),Z3463,(R u1 Z101 1)⟩,⟨Z764,Z2395,(R (R Z4759 u8 8) u72 72),Z764⟩,⟨(R u56 Z1208 56),(R u101 Z2732 101),(R Z5441 u86 86),(R u56 Z1208 56)⟩,⟨Z1519,(R u121 Z3142 121),(R (R Z7026 u6 6) u70 70),Z1519⟩⟩,⟨⟨(R u91 Z548 91),(R u121 Z2102 121),Z3633,(R u91 Z548 91)⟩,⟨Z819,(R u40 Z2450 40),(R (R (R Z4811 u8 8) u72 72) u86 86),Z819⟩,⟨(R u91 Z1381 91),(R (R Z2853 u103 103) u120 120),Z5737,(R u91 Z1381 91)⟩,⟨(R u91 Z1586 91),Z3207,(R (R Z7717 u44 44) u108 108),(R u91 Z1586 91)⟩⟩,⟨⟨(R u10 Z672 10),Z2276,Z3746,(R u10 Z672 10)⟩,⟨(R u91 Z967 91),(R u34 Z2553 34),(R (R Z4886 u8 8) u72 72),(R u91 Z967 91)⟩,⟨(R u91 Z1427 91),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6917 u6 6) u70 70),(R u91 Z1427 91)⟩,⟨Z1641,(R u56 Z3269 56),Z1641,Z1641⟩⟩,⟨⟨Z724,Z2330,Z3860,Z724⟩,⟨(R u21 Z1104 21),Z2647,(R Z5117 u36 36),(R u21 Z1104 21)⟩,⟨Z1502,(R u121 Z2980 121),(R (R Z6983 u6 6) u70 70),Z1502⟩,⟨Z1658,(R Z3311 u120 120),Z1658,Z1658⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R u40 (R u37 Z1959 37) 40),Z3509,(R (R Z323 u5 5) u8 8)⟩,⟨Z777,Z2415,(R (R Z4767 u8 8) u72 72),Z777⟩,⟨Z1232,(R u56 Z2768 56),(R (R Z5466 u36 36) u86 86),Z1232⟩,⟨Z1539,Z3155,(R (R Z7032 u6 6) u70 70),Z1539⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R u34 Z2134 34),Z3644,(R (R Z612 u68 68) u74 74)⟩,⟨Z826,Z2477,(R (R Z4836 u8 8) u72 72),Z826⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u56 (R u40 Z2862 40) 56),(R Z5758 u36 36),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u91 Z1596 91),Z3239,(R (R Z7826 u44 44) u108 108),(R u91 Z1596 91)⟩⟩,⟨⟨(R u10 Z678 10),(R u37 Z2287 37),Z3776,(R u10 Z678 10)⟩,⟨Z989,(R u82 Z2574 82),(R (R Z4903 u8 8) u72 72),Z989⟩,⟨Z1446,(R u121 Z2942 121),(R (R Z6926 u6 6) u70 70),Z1446⟩,⟨Z1645,Z3277,Z1645,Z1645⟩⟩,⟨⟨Z747,(R Z2353 u38 38),Z3875,Z747⟩,⟨(R u21 Z1162 21),Z2662,Z5136,(R u21 Z1162 21)⟩,⟨Z1506,Z3096,(R (R (R (R Z7002 u6 6) u44 44) u70 70) u108 108),Z1506⟩,⟨Z1765,(R Z3316 u120 120),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R u37 Z1970 37),Z3572,(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨Z804,(R Z2432 u103 103),(R (R (R Z4789 u8 8) u36 36) u72 72),Z804⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z2801 u86 86) u120 120),Z5606,(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z1550 u86 86),Z3184,(R (R Z7036 u6 6) u70 70),(R Z1550 u86 86)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z2168 u74 74) u98 98),Z3670,(R Z640 u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2487 u104 104) u108 108),(R (R Z4857 u8 8) u72 72),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1401 27),(R u56 (R u40 Z2871 40) 56),(R Z5773 u36 36),(R u27 Z1401 27)⟩,⟨Z1620,Z3257,Z1620,Z1620⟩⟩,⟨⟨Z687,(R u101 Z2307 101),Z3789,Z687⟩,⟨Z1022,Z2594,(R Z5089 u86 86),Z1022⟩,⟨Z1489,(R u57 Z2953 57),(R (R (R (R Z6939 u6 6) u44 44) u70 70) u108 108),Z1489⟩,⟨Z1649,(R u56 Z3282 56),Z1649,Z1649⟩⟩,⟨⟨Z754,Z2377,(R (R Z4733 u8 8) u72 72),Z754⟩,⟨Z1182,(R Z2696 u120 120),(R Z5151 u36 36),Z1182⟩,⟨Z1511,(R (R Z3102 u108 108) u123 123),(R (R Z7007 u6 6) u70 70),Z1511⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3353,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10898 ok10898)
