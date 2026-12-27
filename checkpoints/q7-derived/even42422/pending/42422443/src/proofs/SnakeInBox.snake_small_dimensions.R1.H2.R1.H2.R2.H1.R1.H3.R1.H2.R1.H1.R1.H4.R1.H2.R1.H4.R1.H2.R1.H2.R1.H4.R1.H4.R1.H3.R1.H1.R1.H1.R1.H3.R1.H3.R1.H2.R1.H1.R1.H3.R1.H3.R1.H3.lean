import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s17755 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 792723702357032996) (lf 90119) (lf 90119)) (node (lf 103915460010125) (lf 9445471640749164757018) (lf 103915460010125) (lf 103915460010125)) (lf 61029942616103) (lf 138551351017536)) (node (node (lf 1879244818) (lf 693629115714191368) (lf 1879244818) (lf 1879244818)) (node (lf 8120639513) (lf 6936768495413189017636) (lf 8120639513) (lf 8120639513)) (lf 70926084202545) (lf 7084324429206577840156)) (node (node (lf 121506840682637) (lf 8559982881516640485388) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325179) (lf 120952588042310) (lf 17114325179) (lf 17114325179)) (lf 2072701) (lf 9298167918430513791028)) (node (node (lf 8412526040113757855876) (lf 87967238717454) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6241869907) (lf 3391797) (lf 9150666047623862812768))) (node (node (node (lf 1105927) (lf 16576659526) (lf 1105927) (lf 1105927)) (node (lf 132503030849705) (lf 990876586725834778) (lf 132503030849705) (lf 132503030849705)) (lf 504460889471877160) (lf 139652339056726)) (node (node (lf 270361) (lf 8117306057544056471560) (lf 270361) (lf 270361)) (node (lf 16845856923) (lf 8560280132286187012132) (lf 16845856923) (lf 16845856923)) (lf 2056437) (lf 116561655611422)) (node (node (lf 105014166282395) (lf 9445471633052583362572) (lf 105014166282395) (lf 105014166282395)) (lf 106115557105825) (lf 139104664395965) (lf 9298185939426093072448)) (node (node (lf 128104984289447) (lf 990888681219162126) (lf 128104984289447) (lf 128104984289447)) (lf 138553499295956) (lf 3375485) (lf 135798812950536))) (node (node (node (lf 110511187370117) (lf 135805524623468) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466515) (lf 8117306070738196004896) (lf 1466515) (lf 1466515)) (lf 68726792478765) (lf 954848893110288408)) (node (node (lf 86871888846994) (lf 9445579717244617195528) (lf 86871888846994) (lf 86871888846994)) (node (lf 33538661785629) (lf 1062946276331012144) (lf 33538661785629) (lf 33538661785629)) (lf 8121131061) (lf 1035937876733116456)) (node (node (lf 123708011454621) (lf 1062926485121712140) (lf 123708011454621) (lf 123708011454621)) (lf 15638012041) (lf 70927023841401) (lf 1135024767264325718)) (node (node (lf 102266259734690) (lf 129749620408334) (lf 102266259734690) (lf 102266259734690)) (lf 53332690051105) (lf 123155772080156) (lf 135799081844748))) (node (node (node (lf 10470137988) (lf 720650709317566472) (lf 10470137988) (lf 10470137988)) (node (lf 1515687) (lf 846764698258341920) (lf 1515687) (lf 1515687)) (lf 138554371768492) (lf 1026930676404617240)) (node (node (lf 4093911069) (lf 720652908340822028) (lf 4093911069) (lf 4093911069)) (node (lf 139100905971869) (lf 1062952873400778812) (lf 139100905971869) (lf 139100905971869)) (lf 2023639) (lf 9371954890327439704108)) (node (node (lf 450388552724029474) (lf 720660604922314766) (lf 450388552724029474) (lf 450388552724029474)) (lf 16376365269) (lf 70926621089889) (lf 1135024768069632086)) (node (node (lf 11879686309) (lf 140746079191054) (lf 11879686309) (lf 11879686309)) (lf 7315726437) (lf 14228488236) (lf 12013060110)))) (node (node (node (node (lf 18692905713670) (lf 96761721282608) (lf 18692905713670) (lf 18692905713670)) (node (lf 1433647) (lf 8560081968405024210970) (lf 1433647) (lf 1433647)) (lf 1108013067185963174) (lf 15302459492)) (node (node (lf 2080579607) (lf 9445426594857286320136) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 8707655926492527198244) (lf 16711622837) (lf 16711622837)) (lf 141303419347177) (lf 116561655595036)) (node (node (lf 990895282853224602) (lf 6936696424625011425292) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1581121) (lf 1153042459476590662) (lf 1581121) (lf 1581121)) (lf 70926889361469) (lf 1117009268303659066)) (node (node (lf 11745419427) (lf 1153009474127265806) (lf 11745419427) (lf 11745419427)) (lf 104576584825608357357961242) (lf 3522871) (lf 9372063005305799114848))) (node (node (node (lf 4764917767) (lf 1112516666074136668) (lf 4764917767) (lf 4764917767)) (node (lf 864788446912544936) (lf 9445723842328297963546) (lf 864788446912544936) (lf 864788446912544936)) (lf 132506789388457) (lf 131956697071716)) (node (node (lf 101715631349897) (lf 792708305905909768) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 1044925280483524644) (lf 35738222026797) (lf 35738222026797)) (lf 2023651) (lf 7084324435803647606824)) (node (node (lf 104464276209814) (lf 8560081960708442816524) (lf 104464276209814) (lf 104464276209814)) (lf 141300197695665) (lf 9445872513900345000124) (lf 9298276011418640646208)) (node (node (lf 128104984289445) (lf 96764405612558) (lf 128104984289445) (lf 128104984289445)) (lf 1135030266232471708) (lf 3383707) (lf 98415418261512))) (node (node (node (lf 900812293645844612) (lf 5682227753418909384712) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852171301) (lf 738678307201253408) (lf 7852171301) (lf 7852171301)) (lf 68726792429613) (lf 954855490180153368)) (node (node (lf 1286173) (lf 990866691121184776) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 8560280138883256778800) (lf 106115557187765) (lf 106115557187765)) (lf 16712114357) (lf 9298275998224501112872)) (node (node (lf 1008911880453079196) (lf 8560280119092047478796) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1843401) (lf 70927023808625) (lf 1135030264822464608)) (node (node (lf 12483674274) (lf 1044956066809085966) (lf 12483674274) (lf 12483674274)) (lf 8657838173) (lf 13423067166) (lf 1044933529236733964))) (node (node (node (lf 16493681131526) (lf 74771488423944) (lf 16493681131526) (lf 16493681131526)) (node (lf 1466519) (lf 1044923081460072480) (lf 1466519) (lf 1466519)) (lf 69826572574767) (lf 1008922874964869144)) (node (node (lf 51131384602653) (lf 990868890009583628) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298010295745849426076) (lf 8560280145480326545468) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 113643749955258445950943288) (lf 9150666019036560490540)) (node (node (lf 125905424130211) (lf 84667093172238) (lf 125905424130211) (lf 125905424130211)) (lf 16510542034) (lf 4759827492747350900800) (lf 1080989269122482276)) (node (node (lf 12684992677) (lf 8117288053041151606810) (lf 12684992677) (lf 12684992677)) (lf 130307766132963) (lf 13423198254) (lf 127555362160654)))) (node (node (node (node (lf 1204359) (lf 1044931878560006192) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 8117414153830718210074) (lf 12819243183) (lf 12819243183)) (lf 66527500755045) (lf 16913072252)) (node (node (lf 14429659287) (lf 720650711867850760) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 8560136017098110894116) (lf 16711622825) (lf 16711622825)) (lf 141303419347121) (lf 9371909845535072895004)) (node (node (lf 18144022454287) (lf 8560009903114404757516) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862469153) (lf 1044956066809102428) (lf 70922862469153) (lf 70922862469153)) (lf 114852675792889672658288700) (lf 1080973874617516096)) (node (node (lf 1384489) (lf 990882084149297166) (lf 1384489) (lf 1384489)) (lf 52782799994908) (lf 3547567) (lf 9150666050922397696102))) (node (node (node (lf 91269532549255) (lf 1062977067421630568) (lf 91269532549255) (lf 91269532549255)) (node (lf 1080969475564863656) (lf 1153006175592890394) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 136904835670185) (lf 138554572243056)) (node (node (lf 101165338640520) (lf 8707655911099364409352) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504349) (lf 1153011673151160356) (lf 33539064504349) (lf 33539064504349)) (lf 2056403) (lf 9150359772062875484200)) (node (node (lf 3542063110672340975640) (lf 846753702068322316) (lf 3542063110672340975640) (lf 3542063110672340975640)) (lf 9445602264933595545776) (lf 2089087) (lf 125358554284132)) (node (node (lf 128105521225897) (lf 103360401735694) (lf 128105521225897) (lf 128105521225897)) (lf 69825364451359) (lf 13423018008) (lf 1112518859460280328))) (node (node (node (lf 122891) (lf 630578719320277000) (lf 122891) (lf 122891)) (node (lf 846777897163571364) (lf 792721501656055840) (lf 846777897163571364) (lf 846777897163571364)) (lf 558506284292014124) (lf 9371702677753190219800)) (node (node (lf 51129505521691) (lf 9445723832432693313544) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021045) (lf 1062946276331208752) (lf 139100906021045) (lf 139100906021045)) (lf 16443547861) (lf 7084360466799689891884)) (node (node (lf 11208532131) (lf 1044912086343991308) (lf 11208532131) (lf 11208532131)) (lf 16107962568) (lf 70927023743041) (lf 1080990367828803686)) (node (node (lf 59926672416805) (lf 127550328913934) (lf 59926672416805) (lf 59926672416805)) (lf 15101304993) (lf 136350046027806) (lf 98415686828044))) (node (node (node (lf 188435) (lf 1062924286097997832) (lf 188435) (lf 188435)) (node (lf 1368215) (lf 990879885260718112) (lf 1368215) (lf 1368215)) (lf 504464188275212334) (lf 1135023664531472408)) (node (node (lf 51131384569869) (lf 76973196034060) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228243487) (lf 1062952873400975420) (lf 4228243487) (lf 4228243487)) (lf 1153058410315284664) (lf 1008916279371497518)) (node (node (lf 125905424130181) (lf 1062934181702746126) (lf 125905424130181) (lf 125905424130181)) (lf 8120967255) (lf 141304224751841) (lf 1135039061720793200)) (node (node (lf 15906349229) (lf 720660610156855322) (lf 15906349229) (lf 15906349229)) (lf 134706081079461) (lf 125356808634426) (lf 84667093377050)))) (node (node (node (node (lf 9463472261) (lf 1153024867290767420) (lf 9463472261) (lf 9463472261)) (node (lf 504430099387744296) (lf 9445579727140221845530) (lf 504430099387744296) (lf 504430099387744296)) (lf 66527500754985) (lf 15302557796)) (node (node (lf 14429708439) (lf 8707583853505326350344) (lf 14429708439) (lf 14429708439)) (node (lf 12819341499) (lf 990882084149575716) (lf 12819341499) (lf 12819341499)) (lf 16175145137) (lf 9150666010240467468316)) (node (node (lf 52228882915343) (lf 8117306059743079727116) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197744817) (lf 1044956067211837532) (lf 141300197744817) (lf 141300197744817)) (lf 141304224653501) (lf 8855446067257749012544)) (node (node (lf 57727649128457) (lf 90167335747598) (lf 57727649128457) (lf 57727649128457)) (lf 139103322218709) (lf 3506547) (lf 9372081028500401651824))) (node (node (node (lf 2684428294) (lf 1153049059969204328) (lf 2684428294) (lf 2684428294)) (node (lf 417811) (lf 1153006175593021466) (lf 417811) (lf 417811)) (lf 7449976939) (lf 139654889193596)) (node (node (lf 3320549056651515281418) (lf 846751503045066760) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 35738221977645) (lf 9445579739234849751088) (lf 35738221977645) (lf 35738221977645)) (lf 1728691) (lf 8265006128515753967656)) (node (node (lf 106113677910169) (lf 9445579719443640451084) (lf 106113677910169) (lf 106113677910169)) (lf 9445602263833815416992) (lf 1153061709118619838) (lf 139652205445246)) (node (node (lf 8560081976655523119240) (lf 1153024867290284046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 567506335982895134) (lf 131951596797976) (lf 76973800013836))) (node (node (node (lf 2952896522) (lf 8707493781512778776584) (lf 2952896522) (lf 2952896522)) (node (lf 1098981675319574692) (lf 8117414157129253093408) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 139104127590573) (lf 9371810764144247308312)) (node (node (lf 33537051025421) (lf 1044909887723470856) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138589) (lf 1062946276465541168) (lf 106115557138589) (lf 106115557138589)) (lf 974951) (lf 9371810775139363586092)) (node (node (lf 1351717) (lf 8707908114877520871436) (lf 1351717) (lf 1351717)) (lf 14430134419) (lf 70926889590849) (lf 1008923978503028822)) (node (node (lf 33538124849165) (lf 1062977062656868366) (lf 33538124849165) (lf 33538124849165)) (lf 7181492323) (lf 105564391079976) (lf 98417028366350))) (node (node (node (lf 945853788618670227) (lf 6051225685288554807304) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639541) (lf 1062937480238186528) (lf 8120639541) (lf 8120639541)) (lf 70926084202605) (lf 8855193845887406506012)) (node (node (lf 103914386186381) (lf 6936669403027247153164) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 9445777904215524180028) (lf 12953575583) (lf 12953575583)) (lf 8389615675) (lf 116561655791668)) (node (node (lf 8412526040113757855906) (lf 792721498568917006) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8053850198) (lf 9482770504547611443392) (lf 8855446079352376918102)) (node (node (lf 130304007577765) (lf 8117306067439661121562) (lf 130304007577765) (lf 130304007577765)) (lf 1099005867797004452) (lf 123158187999296) (lf 87965628260384))))) (node (node (node (node (node (lf 155655) (lf 90164651515940) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 792718201510559770) (lf 130304812884133) (lf 130304812884133)) (lf 61029808365639) (lf 139650862661696)) (node (node (lf 3489857554) (lf 8559982879317617229832) (lf 3489857554) (lf 3489857554)) (node (lf 12953526453) (lf 792723699068698660) (lf 12953526453) (lf 12953526453)) (lf 70926084186217) (lf 6862999529118679597084)) (node (node (lf 121508719763613) (lf 693631315811188748) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819226783) (lf 1044956066809086022) (lf 12819226783) (lf 12819226783)) (lf 68727732019261) (lf 9371954894725486215220)) (node (node (lf 3154452519) (lf 1044923081459761166) (lf 3154452519) (lf 3154452519)) (lf 8255152219) (lf 3359031) (lf 9298240000213807661152))) (node (node (node (lf 1006706695) (lf 127551335628870) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607919) (lf 8560280126788628873242) (lf 132504104607919) (lf 132504104607919)) (lf 540493534982864936) (lf 125359358771296)) (node (node (lf 204809) (lf 738665111987978248) (lf 204809) (lf 204809)) (node (lf 9224227824150620029082) (lf 8707854084876131860516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2007267) (lf 1117009266424610846)) (node (node (lf 87971601793174) (lf 792710504929165324) (lf 87971601793174) (lf 87971601793174)) (lf 141300197728433) (lf 139104127525053) (lf 9150666030031676768320)) (node (node (lf 128104447402121) (lf 96763331870734) (lf 128104447402121) (lf 128104447402121)) (lf 123160135106716) (lf 3391869) (lf 806234502379896840))) (node (node (node (lf 110512261243017) (lf 1153051258992459884) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 738678306127511584) (lf 1482805) (lf 1482805)) (lf 68727060930661) (lf 7895909108658213191704)) (node (node (lf 102265185861787) (lf 990866690986786824) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723570810925) (lf 96764405792816) (lf 68723570810925) (lf 68723570810925)) (lf 8389566517) (lf 1080973873006903336)) (node (node (lf 123708011454617) (lf 76973196492812) (lf 123708011454617) (lf 123708011454617)) (lf 15570903176) (lf 70927023841393) (lf 1144031966519083094)) (node (node (lf 11678351522) (lf 7382548494) (lf 11678351522) (lf 11678351522)) (lf 8657838175) (lf 136349911810076) (lf 98415686696972))) (node (node (node (lf 11543879812) (lf 738665108095483912) (lf 11543879812) (lf 11543879812)) (node (lf 1515671) (lf 9445579730438756728864) (lf 1515671) (lf 1515671)) (lf 1135039063399366828) (lf 1080973871933161496)) (node (node (lf 6241394717) (lf 738667307118739468) (lf 6241394717) (lf 6241394717)) (node (lf 7084401006900703232156) (lf 103361475559484) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8121131113) (lf 8486529189186280128556)) (node (node (lf 450388552992464930) (lf 738675003700232206) (lf 450388552992464930) (lf 450388552992464930)) (lf 6376054867) (lf 70926621089857) (lf 1026943874570682464)) (node (node (lf 12685025453) (lf 6051252716781923729434) (lf 12685025453) (lf 12685025453)) (lf 59930430971941) (lf 123156845821996) (lf 120952453488654)))) (node (node (node (node (lf 1106053) (lf 135801497763888) (lf 1106053) (lf 1106053)) (node (lf 61026184060943) (lf 8707655920994969059354) (lf 61026184060943) (lf 61026184060943)) (lf 135255501365414) (lf 15436677222)) (node (node (lf 10268893331) (lf 6051252706886319079432) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 846766894597242916) (lf 12953526441) (lf 12953526441)) (lf 16175177961) (lf 1144024266984898588)) (node (node (lf 990895282651873420) (lf 720652910891106316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221944865) (lf 129749620604998) (lf 35738221944865) (lf 35738221944865)) (lf 68727329366077) (lf 9298167921729048674362)) (node (node (lf 15503515811) (lf 792723697592205326) (lf 15503515811) (lf 15503515811)) (lf 1810525) (lf 3359035) (lf 9298276031209849946212))) (node (node (node (lf 4765048839) (lf 12013387870) (lf 4765048839) (lf 4765048839)) (node (lf 1080961229026328744) (lf 1044919782925385754) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 136904835899593) (lf 136354743648356)) (node (node (lf 828750302635278472) (lf 8117360100739585015816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026781) (lf 90167336222756) (lf 35738222026781) (lf 35738222026781)) (lf 2023635) (lf 8264916056523206393896)) (node (node (lf 1318945) (lf 792710507613519884) (lf 1318945) (lf 1318945)) (lf 141300197695649) (lf 9445872513899808129212) (lf 9372062987713613070400)) (node (node (lf 101716168319113) (lf 1153018270220419086) (lf 101716168319113) (lf 101716168319113)) (lf 69825498701911) (lf 86871619387416) (lf 1044933528968298504))) (node (node (node (lf 900812294652502150) (lf 5903588682303826657288) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93091568025198314593337380) (lf 9445471644047699640352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 558507933760831588) (lf 8412471985918548705304)) (node (node (lf 2214830107) (lf 8560280116893024223240) (lf 2214830107) (lf 2214830107)) (node (lf 106115557187741) (lf 8707854091473201627184) (lf 106115557187741) (lf 106115557187741)) (lf 16980549861) (lf 9372080988917983051816)) (node (node (lf 1008911880453079192) (lf 8707854071681992327180) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1974473) (lf 70927023808609) (lf 1144037464077221984)) (node (node (lf 1417261) (lf 1062970465587003406) (lf 1417261) (lf 1417261)) (lf 6510321697) (lf 117658348077086) (lf 1044912087350706188))) (node (node (node (lf 25289774153734) (lf 990866690986328072) (lf 25289774153734) (lf 25289774153734)) (node (lf 1564839) (lf 1062937480237989920) (lf 1564839) (lf 1564839)) (lf 69826438324327) (lf 1026937273474383896)) (node (node (lf 4093878285) (lf 76972122292236) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808193998979228) (lf 990895279497248828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 141303956185273) (lf 9372026947921477763116)) (node (node (lf 125906229436579) (lf 990876586591076366) (lf 125906229436579) (lf 125906229436579)) (lf 135254360342678) (lf 4759827490548327645248) (lf 1117018066141511780)) (node (node (lf 11611185293) (lf 720660609083113498) (lf 11611185293) (lf 11611185293)) (lf 130307497681061) (lf 14228504622) (lf 135805256138766)))) (node (node (node (node (lf 1335431) (lf 103358791122995) (lf 1335431) (lf 1335431)) (node (lf 104465417232550) (lf 846761398649716762) (lf 104465417232550) (lf 104465417232550)) (lf 57731273498665) (lf 17047289982)) (node (node (lf 10671546515) (lf 8117288043145546956808) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 8707709969688055742500) (lf 16711622809) (lf 16711622809)) (lf 16175177905) (lf 9371954881531346681884)) (node (node (lf 52229017165851) (lf 8707583855704349605900) (lf 52229017165851) (lf 52229017165851)) (node (lf 96718788228421268288241696) (lf 1062970465587019868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141304224768237) (lf 1117002671636545600)) (node (node (lf 26940786647049) (lf 90166262005774) (lf 26940786647049) (lf 26940786647049)) (lf 558499136593936412) (lf 3490139) (lf 9372026979807314968678))) (node (node (node (lf 1122313) (lf 127555362209896) (lf 1122313) (lf 1122313)) (node (lf 434227) (lf 8707908122574102265882) (lf 434227) (lf 434227)) (lf 8855486620552901755048) (lf 139654083887216)) (node (node (lf 101165808427144) (lf 792708308590264328) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723570860085) (lf 846773491667009584) (lf 68723570860085) (lf 68723570860085)) (lf 2056371) (lf 9297933724652820332584)) (node (node (lf 432380750814494744) (lf 8560136003903971360780) (lf 432380750814494744) (lf 432380750814494744)) (lf 9445602264933595545760) (lf 70927023726687) (lf 126458065911910)) (node (node (lf 128104984289417) (lf 1044938474622779406) (lf 128104984289417) (lf 128104984289417)) (lf 69825364418591) (lf 14228324376) (lf 98415418392584))) (node (node (node (lf 221195) (lf 8117197971152999383048) (lf 221195) (lf 221195)) (node (lf 9002857885867424759972) (lf 8560081971703559094304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 558507933760782380) (lf 900814493674995736)) (node (node (lf 1946378253) (lf 1062924286098653192) (lf 1946378253) (lf 1946378253)) (node (lf 103916399599773) (lf 96764405989424) (lf 103916399599773) (lf 103916399599773)) (lf 16443547829) (lf 900818893063749676)) (node (node (lf 1351843) (lf 1062926485121908748) (lf 1351843) (lf 1351843)) (lf 49483795292178) (lf 70927023611969) (lf 1117019164847833190)) (node (node (lf 33538393350157) (lf 129749620604942) (lf 33538393350157) (lf 33538393350157)) (lf 141302345474209) (lf 138549069316126) (lf 135799082172428))) (node (node (node (lf 221203) (lf 74774172778504) (lf 221203) (lf 221203)) (node (lf 2023591) (lf 8560280130087163756576) (lf 2023591) (lf 2023591)) (lf 567515133149790254) (lf 1144030863786229784)) (node (node (lf 88521223397517) (lf 1152998479010840588) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341855) (lf 103361475756092) (lf 8523341855) (lf 8523341855)) (lf 1121531563521933496) (lf 7084387492795500675124)) (node (node (lf 125905692565637) (lf 84669777526798) (lf 125905692565637) (lf 125905692565637)) (lf 6510272537) (lf 141304224751809) (lf 1144046260975550576)) (node (node (lf 15906218125) (lf 6493992588950267789338) (lf 15906218125) (lf 15906218125)) (lf 1099008067021611234) (lf 136351925076026) (lf 135800021565466)))) (node (node (node (node (lf 11074084997) (lf 120952453644339) (lf 11074084997) (lf 11074084997)) (node (lf 504438345926295596) (lf 990876586591436826) (lf 504438345926295596) (lf 504438345926295596)) (lf 66527500738601) (lf 16644735096)) (node (node (lf 14429642887) (lf 6493992579054663139336) (lf 14429642887) (lf 14429642887)) (node (lf 105016045559963) (lf 1044925280483328036) (lf 105016045559963) (lf 105016045559963)) (lf 17248952497) (lf 6346436652957855711262)) (node (node (lf 52228882882575) (lf 738667311011233804) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197744801) (lf 1062970465721352284) (lf 141300197744801) (lf 141300197744801)) (lf 141304224522429) (lf 9150593972437638709312)) (node (node (lf 89464347826477860678582308) (lf 1153011673150554126) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 123709890928797) (lf 3539315) (lf 806221308240166920))) (node (node (node (lf 21991843241990) (lf 1153049056546578536) (lf 21991843241990) (lf 21991843241990)) (node (lf 1482931) (lf 6493992592248802672672) (lf 1482931) (lf 1482931)) (lf 7449960547) (lf 6420169582758764707864)) (node (node (lf 3320675157441081655306) (lf 8560136001704948105224) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 35738221977629) (lf 990888681219342384) (lf 35738221977629) (lf 35738221977629)) (lf 9224480056518695862450) (lf 9150449844055423057960)) (node (node (lf 123705863954585) (lf 990868890010042380) (lf 123705863954585) (lf 123705863954585)) (lf 6845808711) (lf 140754603131070) (lf 1008923977697722454)) (node (node (lf 8560118005452542083208) (lf 120952453644302) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1843297) (lf 105563585773596) (lf 135799081385996))) (node (node (node (lf 24191134965770) (lf 630578722004631560) (lf 24191134965770) (lf 24191134965770)) (node (lf 93696104730989123072213014) (lf 846764697184600096) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 138554573168868) (lf 116561655562264)) (node (node (lf 51129237069837) (lf 9445777875628221857800) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472885) (lf 990895278289109052) (lf 139101174472885) (lf 139101174472885)) (lf 2040055) (lf 1026930677746794540)) (node (node (lf 24741763391523) (lf 9445777877827245113356) (lf 24741763391523) (lf 24741763391523)) (lf 134155184283858) (lf 70926889525345) (lf 1026938377012543574)) (node (node (lf 59927477723173) (lf 127550731649038) (lf 59927477723173) (lf 59927477723173)) (lf 15504023779) (lf 13423149096) (lf 135800423710734))) (node (node (node (lf 1946361875) (lf 6493947543058389352456) (lf 1946361875) (lf 1946361875)) (node (lf 8120705081) (lf 87968312967200) (lf 8120705081) (lf 8120705081)) (lf 62129856946225) (lf 9150341751067296202780)) (node (node (lf 121506572230797) (lf 693631313126834188) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 1062952873535307836) (lf 17114341567) (lf 17114341567)) (lf 17114833147) (lf 8855401024664405458996)) (node (node (lf 8412490009117514285188) (lf 846764694902669326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6443155480) (lf 9482761497348356702400) (lf 9371954913417183887446)) (node (node (lf 103915728511117) (lf 738675007592628250) (lf 103915728511117) (lf 103915728511117)) (lf 1099008066820260004) (lf 125357211287616) (lf 1062947929088426016))))) (node (node (node (node (node (lf 286727) (lf 1062947929356861476) (lf 286727) (lf 286727)) (node (lf 130303739076749) (lf 8117360110635189665818) (lf 130303739076749) (lf 130303739076749)) (lf 61029808136231) (lf 1736904)) (node (node (lf 3489890322) (lf 8707556831907562078216) (lf 3489890322) (lf 3489890322)) (node (lf 12416622761) (lf 8117360116132747804708) (lf 12416622761) (lf 12416622761)) (lf 62129722695729) (lf 7084360458003596869660)) (node (node (lf 121508719730829) (lf 9445426597056309575692) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 1062970465587003462) (lf 17114325167) (lf 17114325167)) (lf 70926889492573) (lf 9298185932829023305780)) (node (node (lf 11745435815) (lf 1062937480237678606) (lf 11745435815) (lf 11745435815)) (lf 6241869851) (lf 3408183) (lf 9372026976508780085344))) (node (node (node (lf 4764803079) (lf 12013387846) (lf 4764803079) (lf 4764803079)) (node (lf 132503030833321) (lf 8707854079378573721626) (lf 132503030833321) (lf 132503030833321)) (lf 136905372803303) (lf 136354475212896)) (node (node (lf 2214797321) (lf 8707601867903835865096) (lf 2214797321) (lf 2214797321)) (node (lf 1548349) (lf 990882085357715492) (lf 1548349) (lf 1548349)) (lf 2007251) (lf 8855446048566051340318)) (node (node (lf 104464343359642) (lf 8117360102938608271372) (lf 104464343359642) (lf 104464343359642)) (lf 141300197728417) (lf 9445872513900345131228) (lf 9298239982621621616704)) (node (node (lf 101716705222821) (lf 1044931877552914446) (lf 101716705222821) (lf 101716705222821)) (lf 138553499295900) (lf 3416479) (lf 1112479277041090568))) (node (node (node (lf 756688309476966532) (lf 140749501890670) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3825639461) (lf 8560027928508030550048) (lf 3825639461) (lf 3825639461)) (lf 62129722662957) (lf 8264843990133075312664)) (node (node (lf 102265051635858) (lf 1062924286098456584) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570745373) (lf 1153018270220599344) (lf 68723570745373) (lf 68723570745373)) (lf 16980582645) (lf 1117002670025932840)) (node (node (lf 864779649745649816) (lf 1152998479011299340) (lf 864779649745649816) (lf 864779649745649816)) (lf 876635) (lf 70927023841377) (lf 1080987069293920352)) (node (node (lf 12483674284) (lf 140746078863374) (lf 12483674284) (lf 12483674284)) (lf 6510338081) (lf 138548935098396) (lf 135799082041356))) (node (node (node (lf 11544002701) (lf 792708304429236232) (lf 11544002701) (lf 11544002701)) (node (lf 1564851) (lf 990879885126320160) (lf 1564851) (lf 1564851)) (lf 69826572574823) (lf 1117002668952191000)) (node (node (lf 33537319477261) (lf 792710503452491788) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401697964) (lf 1153024867290366012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8658034793) (lf 9150611975841031946284)) (node (node (lf 450388552992489509) (lf 792718200033984526) (lf 450388552992489509) (lf 450388552992489509)) (lf 5839151175) (lf 70926620958785) (lf 1080987070099226720)) (node (node (lf 11879686285) (lf 6493974574551758274586) (lf 11879686285) (lf 11879686285)) (lf 7047258149) (lf 125355869110316) (lf 120958292295694)))) (node (node (node (node (lf 1204357) (lf 135801497960496) (lf 1204357) (lf 1204357)) (node (lf 11142328850567662002214) (lf 792718204194914330) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 135255434215590) (lf 16107765872)) (node (node (lf 10671562903) (lf 6493974564656153624584) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 8117414159328276348964) (lf 12953526425) (lf 12953526425)) (lf 132507057856689) (lf 1035944472997576732)) (node (node (lf 990895282853224588) (lf 8117288045344570212364) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 70922862567473) (lf 1062977062656868422) (lf 70922862567473) (lf 70922862567473)) (lf 68726792364093) (lf 9298185936127558189114)) (node (node (lf 11745419399) (lf 846766893925957646) (lf 11745419399) (lf 11745419399)) (lf 68725987057693) (lf 3522875) (lf 9372063007504822370404))) (node (node (node (lf 10134560903) (lf 140749501890654) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564880044) (lf 1062934181703303194) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 136904835899561) (lf 138553766936676)) (node (node (lf 87971199107208) (lf 792708307516522504) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723839311931) (lf 1044925280886259748) (lf 68723839311931) (lf 68723839311931)) (lf 2023603) (lf 8412490009113151242280)) (node (node (lf 288248520107065368) (lf 846753700457709580) (lf 288248520107065368) (lf 288248520107065368)) (lf 141300197630113) (lf 9335178535360133824700) (lf 117661972889686)) (node (node (lf 128105521160357) (lf 103358791122958) (lf 128105521160357) (lf 128105521160357)) (lf 53332690001951) (lf 92369177608216) (lf 1112516660436992008))) (node (node (node (lf 900812294652502148) (lf 6493884492663606050824) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103916265447589) (lf 792721500045443104) (lf 103916265447589) (lf 103916265447589)) (lf 504463088763568172) (lf 8486258962213521129496)) (node (node (lf 18143888236557) (lf 8707854069482969071624) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472891) (lf 990888682427482160) (lf 139101174472891) (lf 139101174472891)) (lf 16980549845) (lf 8412499018511429255212)) (node (node (lf 1008911880453062808) (lf 990868891218182156) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1974497) (lf 70927023808577) (lf 1035953272043389028)) (node (node (lf 33538393350181) (lf 120953661784078) (lf 33538393350181) (lf 33538393350181)) (lf 8657838113) (lf 123155906297886) (lf 1112516660705427468))) (node (node (node (lf 25290780827658) (lf 74773099036680) (lf 25290780827658) (lf 25290780827658)) (node (lf 1564823) (lf 87968312770592) (lf 1564823) (lf 1564823)) (lf 69826438291503) (lf 1080980469002928152)) (node (node (lf 6241361933) (lf 1044912086343335948) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 9445723861019995635772) (lf 8523358271) (lf 8523358271)) (lf 1153058410315284712) (lf 9372062976718496792620)) (node (node (lf 99517413531813) (lf 84668703784974) (lf 99517413531813) (lf 99517413531813)) (lf 135254360342678) (lf 141304359002361) (lf 1135032464651026532)) (node (node (lf 15906218149) (lf 8560009910810986151962) (lf 15906218149) (lf 15906218149)) (lf 130307766132901) (lf 14228602938) (lf 12013387790)))) (node (node (node (node (lf 1335443) (lf 1044938479656304700) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 8560136011600552755226) (lf 1450033) (lf 1450033)) (lf 66528037642343) (lf 14363033686)) (node (node (lf 14429642899) (lf 720650713478463496) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 846766897281597476) (lf 1531963) (lf 1531963)) (lf 17248952553) (lf 8855473069064303984668)) (node (node (lf 34636831121423) (lf 9445453618654073847820) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115691421857) (lf 120953661800540) (lf 106115691421857) (lf 106115691421857)) (lf 139105067180253) (lf 9371909865326282195008)) (node (node (lf 57727649128485) (lf 1044925280483049486) (lf 57727649128485) (lf 57727649128485)) (lf 68175962783772) (lf 3514795) (lf 9298276037806919712880))) (node (node (node (lf 21991843241990) (lf 135805256188008) (lf 21991843241990) (lf 21991843241990)) (node (lf 483379) (lf 1062934181837635610) (lf 483379) (lf 483379)) (lf 9150666052579047833768) (lf 138555109113976)) (node (node (lf 32437673631771) (lf 846751501434454024) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 846773493277622320) (lf 33539064438813) (lf 33539064438813)) (lf 1859795) (lf 9371720700947792756776)) (node (node (lf 432380750814478360) (lf 8707709956493916209164) (lf 432380750814478360) (lf 432380750814478360)) (lf 9445602264933595480224) (lf 140754603163894) (lf 131955624050800)) (node (node (lf 128105521160329) (lf 1062952873400696846) (lf 128105521160329) (lf 128105521160329)) (lf 567506335982895190) (lf 123155503644696) (lf 76969236611084))) (node (node (node (lf 1155085) (lf 630578720930889736) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925874) (lf 8707655924293503942688) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 139104396091621) (lf 954857689203441688)) (node (node (lf 4093878299) (lf 74774173433864) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021021) (lf 1153018270220795952) (lf 139100906021021) (lf 139100906021021)) (lf 16443416757) (lf 7084387488397454164012)) (node (node (lf 1368227) (lf 76973196689420) (lf 1368227) (lf 1368227)) (lf 14430150867) (lf 70926889590897) (lf 1117024662405972080)) (node (node (lf 59927477755949) (lf 7382745102) (lf 59927477755949) (lf 59927477755949)) (lf 17248821409) (lf 139648580960286) (lf 84665818103822))) (node (node (node (lf 10403111059) (lf 1152996279987585032) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 8707854082677108604960) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1974385) (lf 954855490448588828)) (node (node (lf 103914654638235) (lf 5903651734897633214476) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 1153024867290562620) (lf 12953575611) (lf 12953575611)) (lf 1153058410315186360) (lf 8264979113515059462196)) (node (node (lf 125906229436549) (lf 1153006175592333326) (lf 125906229436549) (lf 125906229436549)) (lf 8120885273) (lf 141303956119745) (lf 1135043459767304312)) (node (node (lf 103915728511141) (lf 6936714446720102334490) (lf 103915728511141) (lf 103915728511141)) (lf 9003074085041039229092) (lf 138550948364346) (lf 738678303241830432)))) (node (node (node (node (lf 11074117765) (lf 120958292295750) (lf 11074117765) (lf 11074117765)) (node (lf 504438345926279208) (lf 84668704145434) (lf 504438345926279208) (lf 504438345926279208)) (lf 66528037642281) (lf 16913170556)) (node (node (lf 1253401) (lf 6936714436824497684488) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 1062939679261245476) (lf 12685107355) (lf 12685107355)) (lf 111830139851395718072385586) (lf 954855490582806558)) (node (node (lf 52231030431759) (lf 8560027917512914272268) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557171377) (lf 9445795936206219739228) (lf 106115557171377) (lf 106115557171377)) (lf 139104664527069) (lf 9298167925027583557696)) (node (node (lf 97318121824421) (lf 846773490995822606) (lf 97318121824421) (lf 97318121824421)) (lf 139103322218653) (lf 3408249) (lf 74770213355528))) (node (node (node (lf 2684551177) (lf 1153057309863182440) (lf 2684551177) (lf 2684551177)) (node (lf 1532083) (lf 6936714450018637217824) (lf 1532083) (lf 1532083)) (lf 8255299691) (lf 6641530511643681980440)) (node (node (lf 102815008792731) (lf 8707709954294892953608) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 96763332050992) (lf 68723839311925) (lf 68723839311925)) (lf 2007157) (lf 9371810772940340330536)) (node (node (lf 106113677893785) (lf 76972122750988) (lf 106113677893785) (lf 106113677893785)) (lf 5771943942) (lf 140204511772862) (lf 1080981571735781462)) (node (node (lf 8560118009301034107016) (lf 6308806670) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6510338141) (lf 13423050780) (lf 806232303625043980))) (node (node (node (lf 95118293049477) (lf 9445363544462503018504) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515699) (lf 8560136014899087638560) (lf 1515699) (lf 1515699)) (lf 131957302001836) (lf 963880281621315608)) (node (node (lf 51131384569883) (lf 1062924286232985608) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472877) (lf 103360401817660) (lf 139101174472877) (lf 139101174472877)) (lf 2089207) (lf 8855446056262632734764)) (node (node (lf 29140078370853) (lf 1062926485256241164) (lf 29140078370853) (lf 29140078370853)) (lf 14765695186) (lf 70926889525313) (lf 1080981572541087830)) (node (node (lf 59926403915789) (lf 1153049056546455566) (lf 59926403915789) (lf 59926403915789)) (lf 15504007331) (lf 125355600674856) (lf 96760446189582))) (node (node (node (lf 3557007385) (lf 6936669400828223897608) (lf 3557007385) (lf 3557007385)) (node (lf 3825541145) (lf 8707908125872637149216) (lf 3825541145) (lf 3825541145)) (lf 70926084202601) (lf 6641602571436743295004)) (node (node (lf 121508719730843) (lf 8117261023746805940236) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 9445795918614033694780) (lf 12819325103) (lf 12819325103)) (lf 16980598971) (lf 9371909858729212428340)) (node (node (lf 8412526037914533249156) (lf 87965628104718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8053850136) (lf 3375401) (lf 9150612004428334268512)) (node (node (lf 130304812916909) (lf 8707601877799440515098) (lf 130304812916909) (lf 130304812916909)) (lf 1099008067021611172) (lf 131954281152576) (lf 1153019921635999776))))) (node (node (node (node (node (lf 286739) (lf 98417297440804) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 792718203121172506) (lf 130304812884109) (lf 130304812884109)) (lf 135255501365474) (lf 15034024032)) (node (node (lf 3489890328) (lf 693629116787933192) (lf 3489890328) (lf 3489890328)) (node (lf 12416622745) (lf 792723700679311396) (lf 12416622745) (lf 12416622745)) (lf 70926084153393) (lf 7084387479601361141788)) (node (node (lf 990879889489084556) (lf 6493974566855176880140) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325151) (lf 120953661784134) (lf 17114325151) (lf 17114325151)) (lf 70926889492541) (lf 8265006138411358617658)) (node (node (lf 15503532199) (lf 87968312459278) (lf 15503532199) (lf 15503532199)) (lf 6376087579) (lf 3424567) (lf 9298276029010826690656))) (node (node (node (lf 4764852231) (lf 120958292312156) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607917) (lf 990876587799576602) (lf 132504104607917) (lf 132504104607917)) (lf 136905372803301) (lf 139653010145376)) (node (node (lf 88520954929289) (lf 738665113061720072) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026805) (lf 9445723847825856102436) (lf 35738222026805) (lf 35738222026805)) (lf 2007219) (lf 6641602578033813061672)) (node (node (lf 104464343359638) (lf 792710506539778060) (lf 104464343359638) (lf 104464343359638)) (lf 106115288670369) (lf 9445872513900345131196) (lf 9372026958916594040896)) (node (node (lf 97318121808009) (lf 1062946276330831886) (lf 97318121808009) (lf 97318121808009)) (lf 138553297895580) (lf 3539325) (lf 98415418064904))) (node (node (node (lf 900803497552822404) (lf 630578715562180616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094074917) (lf 8707601881097975398432) (lf 4094074917) (lf 4094074917)) (lf 68727060930605) (lf 9150287705672744402968)) (node (node (lf 102265185853586) (lf 74774173237256) (lf 102265185853586) (lf 102265185853586)) (node (lf 2361457992901419434012) (lf 990888681353740336) (lf 2361457992901419434012) (lf 2361457992901419434012)) (lf 16712114405) (lf 9298167911833444024360)) (node (node (lf 1008894837821505688) (lf 990868890144440332) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 7114276874) (lf 70927023841345) (lf 1117015866312949856)) (node (node (lf 12483657890) (lf 120952588042254) (lf 12483657890) (lf 12483657890)) (lf 70925010329633) (lf 105563719991326) (lf 1044912086343639052))) (node (node (node (lf 94568470126724) (lf 846751500762988552) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466535) (lf 87967239028768) (lf 1466535) (lf 1466535)) (lf 62129856897071) (lf 963886878691082264)) (node (node (lf 51129505521677) (lf 76970511679500) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401632412) (lf 990895278423507004) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8121032761) (lf 9371972904725949218860)) (node (node (lf 99517145063587) (lf 846761396367736846) (lf 99517145063587) (lf 99517145063587)) (lf 6376054855) (lf 70926084087873) (lf 1117015867118256224)) (node (node (lf 15906250925) (lf 720660607472500762) (lf 15906250925) (lf 15906250925)) (lf 7315693605) (lf 131952938975276) (lf 135804450734094)))) (node (node (node (node (lf 1335429) (lf 1044931877552939056) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 846761397039104026) (lf 11879702695) (lf 11879702695)) (lf 1908841) (lf 16644636792)) (node (node (lf 10268893319) (lf 6936696422425988169736) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 846766896207855652) (lf 16711688377) (lf 16711688377)) (lf 17248952557) (lf 1117009266290393116)) (node (node (lf 1302559) (lf 720652912501719052) (lf 1302559) (lf 1302559)) (node (lf 70922862567457) (lf 129749754937414) (lf 70922862567457) (lf 70922862567457)) (lf 114852675792889672658419772) (lf 116561655889984)) (node (node (lf 15503581351) (lf 90164651393038) (lf 15503581351) (lf 15503581351)) (lf 68176164135002) (lf 3522881) (lf 9372081021903331885156))) (node (node (node (lf 11208302727) (lf 140754065293406) (lf 11208302727) (lf 11208302727)) (node (lf 1080969475564880040) (lf 84669778083866) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 128108474212521) (lf 136355548954736)) (node (node (lf 101165808427158) (lf 8560081958509419560968) (lf 101165808427158) (lf 101165808427158)) (node (lf 33539064504365) (lf 9445777891021384646692) (lf 33539064504365) (lf 33539064504365)) (lf 2056419) (lf 8855211866882985787432)) (node (node (lf 432363708182921240) (lf 8117414146134136815628) (lf 432363708182921240) (lf 432363708182921240)) (lf 7121298999747529801888) (lf 9445872510601273245884) (lf 123159531028576)) (node (node (lf 128104447385737) (lf 990895278289027086) (lf 128104447385737) (lf 128104447385737)) (lf 69825498701855) (lf 94568200896536) (lf 1062947927477813256))) (node (node (node (lf 106507) (lf 6936606350433440595976) (lf 106507) (lf 106507)) (node (lf 134702859460773) (lf 8117360113933724549152) (lf 134702859460773) (lf 134702859460773)) (lf 558507933760831532) (lf 8855193843688383250456)) (node (node (lf 33537319477275) (lf 990866692194926600) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665309) (lf 1044931877553291312) (lf 103916399665309) (lf 103916399665309)) (lf 16980549813) (lf 6862999537914772619308)) (node (node (lf 1335331) (lf 9445723834631716569100) (lf 1335331) (lf 1335331)) (lf 16175079625) (lf 70927023743073) (lf 1117018065336205412)) (node (node (lf 26941055082509) (lf 1153042459476590606) (lf 26941055082509) (lf 26941055082509)) (lf 17248821469) (lf 125354929586206) (lf 1062947927746248716))) (node (node (node (lf 207182076540174342) (lf 1044909887320080392) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 2023615) (lf 1153009474127577120) (lf 2023615) (lf 2023615)) (lf 567515133149790310) (lf 1117009266021957656)) (node (node (lf 6241624093) (lf 1062926485121253388) (lf 6241624093) (lf 6241624093)) (node (lf 4228341791) (lf 1044938474623057980) (lf 4228341791) (lf 4228341791)) (lf 9445854497302812360888) (lf 7896017207143898185774)) (node (node (lf 125906229469349) (lf 1044919782924828686) (lf 125906229469349) (lf 125906229469349)) (lf 16510541974) (lf 141304359002305) (lf 1117024663211278448)) (node (node (lf 12684992653) (lf 8707583863400931000346) (lf 12684992653) (lf 12684992653)) (lf 134705812644005) (lf 123157785346106) (lf 140749501890574)))) (node (node (node (node (lf 89070240841860) (lf 1153024867290284083) (lf 89070240841860) (lf 89070240841860)) (node (lf 26941189365801) (lf 846761399723458586) (lf 26941189365801) (lf 26941189365801)) (lf 62129454243881) (lf 15034122336)) (node (node (lf 10671546503) (lf 8560009900915381501960) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 9445579732637779984420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 141303419314353) (lf 9150620974244193681436)) (node (node (lf 52229017165839) (lf 738667309400621068) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115691323553) (lf 8707908158857985982556) (lf 106115691323553) (lf 106115691323553)) (lf 141304224653533) (lf 8412724209487914467392)) (node (node (lf 57727112224777) (lf 1062939679260966926) (lf 57727112224777) (lf 57727112224777)) (lf 68176164134940) (lf 3391859) (lf 9372063014101892137072))) (node (node (node (lf 1610686470) (lf 1153049056546455603) (lf 1610686470) (lf 1610686470)) (node (lf 417827) (lf 9445795899922336022554) (lf 417827) (lf 417827)) (lf 9150666052578913616040) (lf 139654620758136)) (node (node (lf 50029859676187) (lf 8117414143935113560072) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860061) (lf 8707709976285125509168) (lf 68723570860061) (lf 68723570860061)) (lf 1859763) (lf 954865386858692648)) (node (node (lf 88521357631641) (lf 846753703142064140) (lf 88521357631641) (lf 88521357631641)) (lf 9445602264933327044768) (lf 1153061709118619838) (lf 136353670561912)) (node (node (lf 6789194545579406164104) (lf 103361475477518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 432397797070389278) (lf 125354526933016) (lf 98415686041612))) (node (node (node (lf 1879154698) (lf 8559919828922833928200) (lf 1879154698) (lf 1879154698)) (node (lf 1098979476296319140) (lf 846764695573987360) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 139104396091565) (lf 8412490000317058220056)) (node (node (lf 6241361947) (lf 8707908112678497615880) (lf 6241361947) (lf 6241361947)) (node (lf 106115557138605) (lf 8707908134668730171440) (lf 106115557138605) (lf 106115557138605)) (lf 991351) (lf 8412580083304722071596)) (node (node (lf 1859747) (lf 1152998479011495948) (lf 1859747) (lf 1859747)) (lf 14295916691) (lf 70926889590881) (lf 1144046260170244208)) (node (node (lf 59926672416781) (lf 140746079059982) (lf 59926672416781) (lf 59926672416781)) (lf 140752589652128) (lf 94569274638376) (lf 87964353036302))) (node (node (node (lf 14161240211) (lf 5903651732698609958920) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 1044923081460269088) (lf 4362543157) (lf 4362543157)) (lf 62129856946281) (lf 8486258964412544385052)) (node (node (lf 121506840682651) (lf 6493947545257412608012) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 8707908141265799938108) (lf 12953575599) (lf 12953575599)) (lf 8523849851) (lf 8265006135112823734324)) (node (node (lf 6641602578041397330052) (lf 738678302235164686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8120967193) (lf 9482770506746634698944) (lf 8412724221582542372950)) (node (node (lf 97318390243469) (lf 738675005982015514) (lf 97318390243469) (lf 97318390243469)) (lf 1062977070778040484) (lf 14228652096) (lf 1112492472791433248)))) (node (node (node (node (lf 90169349832837) (lf 12013256774) (lf 90169349832837) (lf 90169349832837)) (node (lf 106114751783081) (lf 1062934181703106586) (lf 106114751783081) (lf 106114751783081)) (lf 540493534982881380) (lf 123159664394326)) (node (node (lf 2214797321) (lf 738665110377365512) (lf 2214797321) (lf 2214797321)) (node (lf 12819325083) (lf 990882084283973668) (lf 12819325083) (lf 12819325083)) (lf 2023669) (lf 7084324430306089467934)) (node (node (lf 88521357615255) (lf 8707601870102859120652) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557171361) (lf 129749754937438) (lf 106115557171361) (lf 106115557171361)) (lf 139104664527037) (lf 9371954901322555981888)) (node (node (lf 92919941079177) (lf 96761721257998) (lf 92919941079177) (lf 92919941079177)) (lf 139103053717661) (lf 3449251) (lf 74774776758280))) (node (node (node (lf 110511187370119) (lf 129754385465452) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466531) (lf 738678304516898848) (lf 1466531) (lf 1466531)) (lf 1941613) (lf 7084252369413516525592)) (node (node (lf 837756402579759250) (lf 846751504118808584) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221912093) (lf 1044931877553094704) (lf 35738221912093) (lf 35738221912093)) (lf 8389599349) (lf 1026930677478359080)) (node (node (lf 123705863938201) (lf 1044912086343794700) (lf 123705863938201) (lf 123705863938201)) (lf 6845685766) (lf 2105473) (lf 1117010368754810966)) (node (node (lf 12550791341) (lf 127550328717326) (lf 12550791341) (lf 12550791341)) (lf 70925010329693) (lf 14228357148) (lf 98415686500364))) (node (node (node (lf 94568470126724) (lf 693629111150690312) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564857) (lf 8707709967489032486944) (lf 1564857) (lf 1564857)) (lf 138554573168812) (lf 1008916277895102488)) (node (node (lf 2214830093) (lf 1152996279988371464) (lf 2214830093) (lf 2214830093)) (node (lf 139100905971885) (lf 1044938474622861372) (lf 139100905971885) (lf 139100905971885)) (lf 2023655) (lf 9150593961442522431532)) (node (node (lf 450384154677518370) (lf 1152998479011627020) (lf 450384154677518370) (lf 450384154677518370)) (lf 16376307922) (lf 70926889394241) (lf 1117010369560117334)) (node (node (lf 59927477723149) (lf 129749754937358) (lf 59927477723149) (lf 59927477723149)) (lf 1876069) (lf 13423181868) (lf 103358119960590))) (node (node (node (lf 28589181566994) (lf 8117261021547782684680) (lf 28589181566994) (lf 28589181566994)) (node (lf 8120639529) (lf 9445795903220870905888) (lf 8120639529) (lf 8120639529)) (lf 62129856913457) (lf 6862963500321660567580)) (node (node (lf 103914654638221) (lf 693631314737446924) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325087) (lf 1153024867290693692) (lf 12819325087) (lf 12819325087)) (lf 17114816699) (lf 9150593965840568942644)) (node (node (lf 8412526040113556504708) (lf 990879885126008846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6376104027) (lf 3440943) (lf 9298185957018279116896)) (node (node (lf 130304007577741) (lf 738675008666370074) (lf 130304007577741) (lf 130304007577741)) (lf 61029942616135) (lf 136352327729216) (lf 792723697793630244))))))
set_option maxRecDepth 524288 in
private def p17755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e45954ba583462e92620c0e700ad30fe1e08bf4987b000c0404c3b82d6005a05cc113017130e6009817c986f045c0344c3583ce30ce246845c88cf10e4233844c9787054c5e14c31832e2ce2617c0a50ccd30b60e181c7030a0bf41094c2b83262f82102c205003a019a614c1ff00c9309e03980d3010130362648c0c984b132412a4c1d86ce3072611c20f0385308608c806c983f0f4c1d24c1d87fe0cea5dfc4e5177d306e2168153038e0bf41098261030a304a60cc4d304b1305e0138bca982b01cc069858a82af055c1fc4c1382ee05ec1f882549823124428b845e981f079c22e4c0d851213c2605c01502f52fbe5f7806a9813079c0e14c07839601625eec0d317b9301608c8068980700645994c018a2e116a5ffc53d0aed2ff62bd857909ff13ec29e4301860213fc29e4bfb87b610225fcc01900c52fce5cf84a1095e13f45f9845e97ef12341fc4bf3891a2fca05cc38701712fd61bf8390814f02a40534bdf86fe2f7a5f9c3f908c12fc624683ed08b92fbe104842c97db0bf45cf4beb87920e5a04bc07301ae02e2049c093012e005a5f4c10f00d12f9e1ae861897cb11041ca4be38022011a5f0c023014600d25efc3bd07212f7603980b897a3014c5e84bdb86fe0d1a5eccbaf00892f5e21c8bd097ab014421c8346967f008c59f422f836608ba5e9c0ed00ad2f461c28346979f03b402d4bcd870a02ee03980ba97970ffc19f4bc98036069c0224b73841e09d2333c023006d1696011806a8b47009c5dd459f84162c9a2cdc1190b16000c03444738872082c2394599804e0cf22cac0c900ad162e029858a8b2313541af41bd89ba06f2274c3770ccd135e26b84e88177014c05d40b980a602e2036c05100d9092e119824a80df0144037406980a201a202dc04f00b516362c8858c84b7167c12d43898b2a0e222c9c5a50b4512762cd849c8b0f166424e43898b260e2212dc58704b52c9e0288b268b53136c2d4436b86b20daa1fec4dd07f92d3626d8b4c9693136c5a4436189b60d825a7c4db169d061e26f81868a6b137429a453d89ba14f2279c4db09e513be26d84ee89db136c276453b89ba14ea03cc24100f113c626d84f084ab08ec12a4b2389be2c8a206c4df0819101e26f84068813137c20441b189c206c21b4c4e106d10dbe270836e895b12b45b9442d83da0fda19cc42d06712f1e0f083f6978b008c2cb4bc383c205ea5e0c17709a616025dfc5330f2d2ef6299847297770d9c19e419b8306066a5dcc1dd00b12ede27e81c6976b014401b8069013a043c0a34baf805a2eba5d9c101176307940324057809e015a5d7c02f04e9066e01c803704fa066a20fc3ff083d2eb60808bab803201825d4c0f70181165e0518036809b06cc025c04b001601322c2c0a5079604d20c0c25b093a165c2c241798302003c0bc4ba7800a00d25d2c1b504e9162612d85910b110a2e145832e974710dc21a83db08191b2e0128b988d93075402c46c78d921b1c2a586ca9743074c02c4b9d85f22e7409342a3847a0bfc15145f98c0617e42a585fe973f08f41514b9d84c60cba5cdc5070a1a273a1b6c4e106d92e660528036972f054c0e34b9583322ce25c9c01302f52e461e583908d4b048c08983c50d492e3e136832e971b02840404b8b813e2e260398080970f006c05481ab00992de600e8b78970b07ac1fb421b8616086a5c1c15302ed2e06079806096ff0efc1c94b7d801a03125bdc1eb16a12dde00e815316ed2de60f5806696ef07ac0bb4b75820201825b9c267096e10225b8c10302992dbe14e80c296db07a45b5c15302f52da60eb8058865707d4114431b86360cac13a4b67848208fc00b4b65809e037c02b436b812a0daa35dc4dd06021aea29cc4dd0a712d8e11d828704a92d86131825f025113d626d84f4966f136c59b45a985262cda14bc235016a0a5a2c7c235052d162e1c3811901710cde13683368b07163c2c885a68afb16a42c5453789b614da0cdc19b04b6160c2be4b5f81de23f25aec4dd09f614d25adc23b05b60a0c267825496b3115c1ee4b57899614a212cc23b04b1160611d828304a904962c0859c8247048c13681248a4b12bc29246bd89b6132414484ee8b0316942c046bb89fe14e229bc4c509dd14be26982568a571374182853a84a708ec12942578476095a1fec4fb0a6d0fde0a981c284a308ec12843dd8a5e1284295433989b6131c5a7418b89be062c1ee840881670fdc25183fc815b02cc13180ac866b0ce412f83348d731af435c854b0d752d5638f87850ac61e223cac7230f2a151c3cb432989a20fca18cc329063209d25a9c20516a30074031440b84d60cc21b0c28f09e90a4626d829109e906f60de826d0a750d761ae84a506c107de0fb8062837b13741b584b10a69061e0c3840a837306e413081bc969f0a442794b4b969619ba5a6c29309e92d2e334866786e2199a5a4c4c709d92d1e0e78058890b12145a2c3e108992d0e0cb8038968307cc22e4b3f841601aa02cc04f00b12cf6245845c9677064c59cc02500712cde26284f0966b003c599c1f300c501ae028806a966307940314b2f8026003c596c1b30091165e2d28596965711ec22645838b52160a594c1a700912c9e013806a964b06bc02440a7814e09d2591c18f08192c861bb83710cd61d6c0d8c09106d506860d881a104e9) (ReplayFast.packedGroup 6 0x206c29186378926117a301c6370c06156431c481b97a608e440d4a19864208c240bc25502f1204e3ac88130473014411c8237102d26e607b83a4927304845b748c185ee084a40cc52308c1205e01380088d43008c5f74695835e012a2f4c29d18f602fa11ac1d30469162e26983f28867006c66f440d8682013424c81b319ba0d421dbc121062e0522163c48f08bd08d611a823301ca0b1a1bbc5710b510b1e18582c6859b009401b4299859a0b540a2427d83c60a6410881c084970f141db40219372008457c8ae5004e09f2106c01b16510086010893900b201ae1068ab9004224e403588c10396075c0e78afd152e006c0d7815307da05ea106c06b11820d040d9804b013a12641a883bb15ca0dec1b38af4829713c425184c7081a10ca04bc3ff0841008603588c1175603241068a1918a201ac460820d143201cc5d580c900420064531824b15da0d741c2809701020e44087809d06ee0eec0a583610c3515fe1058c2084fb2f2c57f420d841a03ec576827d15fa03cc53180c9137201ac4608bf90042072c57c8ae5079602841f0833f06fa0e4420a8345089909f60358c031181060e1f285dc80d701ac49c827d14c626e457a8023030603cc6028a1880d709f4531857f07a22bb44dc806b15e915fe2ca89b9004609f45da8a6287270dfc1c9435583f22fc2178c0cb18a109f661789b88173032c05c425b813e038c626424b96ea298a106c183137106d60128bba80fb01f401e4183978a2eac460406b86fe008c035806902360bc40da8a1914c6014440b8819007200dc13e818304b615fc1a38bd3127203cc0c18209170a2a5c0c98ab9041a30a421c8afc836b336c034413786aa0da2010c019166204dc57a89b9004206d461b8a62836b2eac4dc80c901e62864039858b15e904de00c8bab0682012402381a3036a092c5d680f3026e0d7450c8cdb0d41092e57f8ab91372082c2f4821304da02ba092c24b024a1a52260c0ed01d622da176c4f709820bb2288c4f90a21160e06980d71295143e26a8b6284ff09fc26b44c18b06143a125c4c104950a3e2b9828f166d337e0d3817a99bb050c1184cdb9372046457a416f850a134c0b78256851313241444cd980e60212144c28909e5094e14484c904a5335e2488cd58a32117a669c52308bd334606f805a999f0a340574ccd969a0a440254569861a14242b44ccb86fe0eda664c01b049a06ac0bb4cb3803232ca663c105197d2dbe07e8b6e835b09340d68176998b0a5405d4cc381d6016a660c1ef00c932fe00e8cbe8b0b0c2c2c24cbf8402019a128c28704a104be050812e997b0d743024b93852614da389c5530e25002e0058b929977006c5e1440787b6101a65cc1c1002a03125b8c32116e132de07d8baa823f01d408f80c0996b0a141284cb381fe017a658c1e907ed32be0cf815102ed32b60d382309957080c37944bb87e20fac25d4ca9850e02c2653c29d0389329629183d102060e92651c1ed172d2fce0f28063001e070c0e3821117e530e61038064843b0c2c10e4a5f803207bc031475380462d0a379c153053a071a18ec31d034a08c236ac0fb074519f612381cd0cf91b4607580df14bd18f6123863c819b033402b46cf851a0cca362c00b1871011661c80448d8307ac031468181d60c1e0ec805a811704040324079811601e2160c5230a420fca15fc3070a750aee15d899507c2265a15dc3e507ce276215ac2bf05820ad437942b185760aac33e82a70d010aae15d82ab05621b4233fc7530d8a105436042bb8cfe1b3c15d86d49943040c1734c9f811a04a2047c08f0116005a3f0c023004a1f8264ec3f303da0fe264dc195048e0592189c0bd0626052a64cc023004e214204ac095002d325e26a82569503077c0ee8a8095272a4c55b81d915112a4e0e981cf1525247648e83e712b11996011806e8cbf325c1b9865f06e219921b9c37506e61d1a64bc73b0cba0ddc39f417382e602ca629c02700dd2d2e20484108ecf06640ca88a48d2b130462945a188321a522bec57d0b411d4e20e84170ea51d7e013802311511d66075805689d32d2c274875f06e61d9a274c4e906ea1d6264ac1d708f6113a649c50d072d32460718c3e97230e140688b90991f077c02c433f804e0cfa646c08900b1322e00c8c48991314cc1dc4c87820a32160fd806499072f3404282b3072932062868394812f0e1404b419b83e6071a044c0230b4a01a401c803705e2022410b819a98ff0a7463ec0c518f700540e34c79804a0cf263bc0db00ad31d604f80cb171131ce14e80c498e314ec29a825f094213c23a7c431169d063e0c784088e9b005c5b3818904e91afe2bc8577098a2d3a209c3e308990c4e17a8b9e85db151c176831285c3127c255835e85470b845b140bd817a0a8a208c4130d8a1b0420886be8827104c20d84190e99104e3a984130e9d2dfe1bf8b7e98df14cc3c24c6d860e14f20fbc01d03ed31ae07b83a298d304046144c6781b60e141c84c6581a6015a631c33d06e60202630c32d0461317e0c9815f000a00e262ec4fd173d316e013806898b3082c0364c5780322cc262ac0fb00c1314e13c84d698a301cc5c64c4383a2310a627c09f189b02040018036817301cc05c4c4b8b26143a624c1ff00c5311e0128bca988b008c61b4c4387ce2caa1dbc367076d026604c836e9657)) (q (ReplayFast.packedGroup 6 0xc8417382ff052a0a744e787f112e9204e28280ed10250bfe19083d102920b9c67c82ff13b511063f4848307c2077c0e5814513a2110428285950a02054c13e832105ce0a744ed896b0fbe271a4edc3d1011a04a40a449d182a6112c1a28d1117ca034c66247eb813a021a3f4c321039605140358d0313ba276c21c84790fd2112c28085051392040c6508aed053a090c126896f140233623f4c06b028a276c0a9827d0fd61fa419081cb07be1f74114827513a227241e88103011908a60ce820f045128060a9827d0fd61fa406480d312de2cc408f8b7291ab140411a47a58342141460b8ada8ccb10e423c844a834310e423b844a828b01ac68181a1028a0162318c0eb004105160ee81df0f4a05141908630828b1e940ef81dd028a18c65488021152a120c21c844b0a021414546862387a217ee2ca83a4828b1e940ee8057019210fc0598609028a2ac45578bd301a610e423b8aa71402112c1e8850119f105162fd8145090618a41a78623029a157c2b2862d172618aa0a2c63108f22ab201cc0230cce00e404e8191028a199411447a583be07741f08a9106422f4c55083d1020605240878c5b153518c63148aaf069e2ab43188622834301640d08321087e01ac15d80b31a061e92409c81308951e960ee89951336120c30485fb0c520d3c31189990c63157c21c844a83432ee402c81df131901ae6818bbd00b2072c0ee8499081a01ac3188321045a08c40c881a117c2013c45088a708722f6c45141a1864212641e881031a3a02340a487a50f460c0c0d0463183be07745e2889c862f2a2c2d18a8e80d712640e5840d03be10fc0d48d0b046208ac0358317041223541ee85a5117e22dc23c85050c6123561e8853b0b4a22e469588be918f231c2d188d498df0dfc45c4be583c2071a5decd03093231bc5f281cb03ba077c4cd898d064208b44cc820908f210e45de899297cb31bc24c8d031a4e0f441a883411a5a34bc1f38be510e6270c0da89d49a5f218c682c98f004a3412696c9c513ae06d443a4d27979e26444e78d23139931be24c8d030352342c69381cb03be01ac0a989b708f234b41e881c70d7626c41e18c6e9a5b10e402789af17b626c2695c3c30a6611e43c2445387ce114a693c4990352342c681843f00b6032469383d11a530e8c1d284cd0a4e12c41af4d2781d62f3c4d74d25935a06d44d84d2387ce2f9623c8be49a170c846854d039a060cb424d83d51a2601640e58231008616540a64d2189520fca68fccc91a1d347602c81cb1a3708c40c88be0811b02340a642e584860b925a2c4391689023604681489a07340c68bc3431a25274621c804f17b62742689c49b1a29344621c89b70de625ca681c32d1a06125c0d98d109a07344c6818d171772346644f85a31145345e6898d031772218a68ac3d506a1344e0d48497065a344602c81cb0461343e0538bd89a1b2f4c4354d0b83ea08c2684cd07099610da683c437086a0f6c1fd4665821e08243324cff892e0cb467f4d059776264a275c4eb0161340e24b8bb9065a01640e58231032206a459c8be1131d33fe0d48cfe9a030cb424b8cff83c208c267ec3a519f7032402d4cf981fa0e921c9c3c1072533de21c8477168933d607b80c299e7040c1d44cf181a628ca677c28304e92c9600d8b2499db091c06a808699d7028c06b808099d300942cb444f88f6113a673c24701aa0212672c38501ae0e42029c05317ad338e5d280a700950a8e28782a3074133862878255099e0ea203fc1db013e091c070807f02c52d8e1858b6280ff001c03f4ba7974e057a62fc3e703a2317a66fc0e30c812d8e0508b6299bb0bec29d4cdb81c60e5a657c59701c232ba5b5c09f16d600f2657c0031719113e0ea850d0872113a5b5c191003a07ac5b54c97878a0d9c63dc0a106f5085e1ff83e108f610e42268421042e11c2628c439165131361f383e1148930ee1788a0c986f0f9c5f24c2180ea005a605c25f015d1b0600c86c097e30bc45054bef847608fc25384b707e605f25f6c1ab033e09d210dc1d504352f9621c844c9717065421040d181a22e2a5c2c38517092f360038084976b03ec5bc4b8581a20e42598c15316612df607d83a696c7038409a4b31853a07a40e04b2f83de2cb614e80f916fa019a3efc0530fbd2ca61f381d108992bfe07e80c295fb034c06f80ed13d12be60ba8c3a95eb00346054aed86420baa54bc0ed01d62962531c38506fe2202231c1fd0a46118a3fac0ed14e51f8e0fe8cd28fbf0e1c1a347dd834a2a5a3ebc23b047a0ba23eac241047a031211cca4101b6278a066cc0714c608e43ee80cd17421f7a066c0cd04722f4c65287e2846b0f441d240cd84721f5c06682390fae298c3ee82350fea1f7a066c0cd0fa92b9607880568feb2d1c6558b650fe92ae60e38bed0385298e11c8a62952f09340bc4237894212bc1fc4233846e08cc0b04a81838e328c0ab479387fe11f4299879294c7298c3ac87de94c7124c6698bd304721f8a40dc08d015d0bb62a382ec856b2d4c5f942ab856a0aaa209c1dd0825204e1a28be488e711ec239427986822cb2092c279024920260eb8a8090070d0459747f9803632ba379c1e90de51fc606b8bcc8c730a1c64b42a3899e0a8a1b5c4e106d508e640d88130c7208e44048b47100632ac3f880cd194a1fe231cc81303e2) (ReplayFast.packedGroup 6 0x1484054810f04ae0b8c62d829d143d001602b8005033a01b40348bc502c101b602b806901922f1440987b10f5e03ac06988bd110a0c8449c811f00fa0f440a4806d0655067603487dd106901f60d2819d04e900161068069000a01f441b875300462e64523416181be226203ec06900fa2f141bb407d80ae01a403e81cb0fd2204a03ec1cb0ea62f4c0698aa30fb227f2002c40f10e2265c15d81971686015c002807d02c10dde452875303b222f2106c377041a00245e987d686ef08340048bd3139108361bb820d0012016424983e90396303c02b80df01d6034c52e84ab13d90fa624982eb0eb22bbc2d18ade85d7040c19081fd0a460bac231816f14310dde004820d09261f8c3ac89b2841b002403489d9041a2f4c58b420d80d208345b28a7c841b01a41e88b0d004e0834081832117d20522106c0690eb22bda004c20d091a00240d9834106a2012c60381ac863309c413080ae835b12341158c3308be0fa41bb8b230869056e03b835e80f71d340c68274809f028c32d4009841a123418c81ad17a6002461a80570192037c26080d3112607f4306887e80132f4c106848d009e008c5cc80590396015c22380eb07da2f84333819100f600240ad8a8d14322902223cc35041906b602c8319041a12345e28c3500ae1f8c075844703590c661068059063234345e986ce8c1b2864190829d02de0b8a18cc48d063230d402b80eb0c1a111e22383d1085e0d420d6c0df0359183606f80eb12f508364148059093206cc0e582310682012c1848351077602740348bd3041a037c09a420d89320d0430681b3045608c417b804b051a103419183510ff629d45d783cf041a1afc53f853b0c22150c309483d96de01b441dc29d197120de5b28898906b2d944c24829905201a45e285a4905301a428f887090272f4c46647e98fb2034c44247dd80d21f743ac89b48fbb01a45e989cb0396015c06989710fb3040c63f4229821e08a23ebcb110b462c0a3d6cbb7157116a62d4828f02991eae0f3845e8f4b124c60740e781ce03c44bd477f8a122dfa3bdc3c30a661dea367c9c7036a26ea0a5c35106460f3c0a58ba28b4b23142d188d28a3f27040da89d289570a7422f851f1501111e0e584990456082422384ab0b4a168c45c44ab8b4a22d2223cd2510cd0d6e255835a863312343f1424f870e0464644406980b200e4127806903be2d944bd8a5d14ae009c5e58a6080d3093c03480390366111c00d8499068209e40258323005e00b4603831889bf0a4c057431984fa08ac11882f706321b3a263cc0d09e2131c0be444780b200e412781dd03be2d9451e432389be136c21a424f849e016218ec323046109f611d823f02ed093e0e58069087e093c2078079049e077401c8b6512ee28fc0138bcb1491093e0e58069007210fc223831d00f3069c00d806b02a609f466481770476093c1f984a9096a2f645d780170de601e218ec1a7003612641a08279063a012c01680ae888f077401c844716ca2912223c069087e12641a081b300960d4422383771a11111e30684470c211afe59b8d0880db043c104806c8c4b03f4639406980d201620d6c0eb111d01a65b2803900d206b40ef888f00ae034c3798876835b189402d806900722ee40d6462580d200e40ee8057035b037c4454069835a189402b80590396077c5e380688c4b2d9410485a500b2077c0e5805701920f8401c897b0fb6034c107821112c2261c14e81a1018a140403a82e70c460ba205bc501034101a65dc80390c4a2d944bb8a3d0046329c02789e3149210e403480b7068d18965dc803916ca08242d28976835b06b402c4623847633ba0d6cb65007206b45e28982835b188c5e281df039600e44bd805702a609f43ec87db0192034c4b08b31053a083c062800d00ea06b413a4623977200e45e289768bf3034c4f145958a6217e42a685530c49120e5fe86bf169e128429e422d865a126c11643bf877e0932220c3e708a10cae190832a849b0dfc1c741458efe1e2c2b28720810b0b440e3406b834e32ea01cc059028a01ac6818085007211042ca81df07c20084241843f049a1e944098aea8883077c2ca843f049a2f4c574424d82a60f4411a83a3099a149c27e8be48453082462940398b2a10fc03581450396054c13e8d03010a09341908229088200e431187aa8883006c0d3843302ee08ec1278d2108811eae1f081cb009e1eac46788df0906204a3d5c321087206841a3850105ce0a743d58505070a22223d5c87f0fbe2322311c145064208a40a9827d00d6340c1e882ff011a0524280810f0c46006c0d38433199205dc160823b095209d2311c3e10342237c241844b068a2f743798886849b0c8404281cb028a05640358d0302a609f4114824d107a20e441b883b0882022446d44418036069c68f424d8b2a05140e5832100d60214114844102a609f401c8623049a199458c88d9102611d4656424d8a0214143eb8aed119620a4126801b034e343a311c3d105fe2dc42808665106a20cc05388d88883054c0e583df0fba10cc2ca844100ae2f4c06986f31445110619083d1011a02c45b842e58f5a1eac13a408583be01ac6818085136600841f08483136e10e422588130a02188c4d740858396340c19087e907c211044f081a10a022744064810301ea273c4ba80730fe2021414a82e493a3))) (q (q (ReplayFast.packedGroup 6 0x1874143806b02da09ac19781430a1e185c137828700d605b413583310a7e0cbc09c84330a1e0e3413f86a30e120bbc05a82b709f2163c2c685a704aa12f41d9427f84de0e34143806b02da09ac198853f065e04e413984330a1e12fc18d827f0836095425284d3164109fe29f838d097e09fc2ce85930bda0ece15b851086371a7435b82ef016a0adc27c84ff0a2109be035816d050e09ac197813d0a1e16fa0b6c3b300d6143c1378335027a16fa0b3c16702da0702137c23b083a09bc18d8a90886f103c5a543b3850e10dc064841d05f210cc06180c90da209445bd832a875f267430e43ad9446139451443ab87660eb42ea83ab0b950eb61d683af0c411076143841d0c451376143843680d70a1c03580b0893f155c010406b850e0954269806b04a110de0a180ae82a305440bd441d893e0952195c78d083a03b4195441d8f1a21021d9c6270c3e0ecc2e6441787da10da20ac417083a19dc20a8678883b10742d044178cf61a6420b869685f7137417d86228f1f152c2ab878e95230a1c057478d81d603545af478b8c1e106c2ed45458f1a1e2c2a2877c886710cc128499d871a185a219c28705ea2674197815303c210ca4cec50f050e0954252814309920db430b861506e2186a219c28704aa02ac269843285a70f0c16944ed82b62acc2d1899c825f045c09744c589da2d24262845a951f045c62c43db87b60fe253fc36707860de252dc18504252916625859c942728b408b89708e031c04153871c8cdf31343378a7c94230d0c1a8466f87c20f9452341b784d6097c0db46498cda192420e866e810301cc06a808093572b544d58ac4940301cc672802718c526ae2d189aa82cb091c0b249fd813e021a27fc57d0b1d0c1618284fe936b064c0cc86828a870f9c34145318a62150a38fc54d0e3d17a60f885e885c703fc17149b182a62f9201acc3d00692656648815a917b26d445e8ab715f6167c570493580e633aa45ec995117a001462b8934932b2b840128bbb02b524c60f9846091731eb4230415b82b626c4579859f15b91cae1888020856b10e464a415b956a056c395893082b7056c57382b51882296a395c2b514b6056c5738c5704b622e215ac72b126226545788c2901e60ad24cac72b1262056c57389b100a2079403280f315e62f5c509472b82b62f4c573415b8e56296c4ca88b9175a24c40ad8c651425276e14a8ca293a3072c67b499595e6056c50989950e56296c04589b1167e079455a499598ca24c2395c15b05e2284a0adc9b102b6296c4ca88b9196e1caa4cacadd004e056c5cc8a5a82b72b744d883d102b5247e1a084951a292476282850d004123e60068be283d307a45cb48df80f232b246dc1e304610dde1de837688e311dc1ff843908e11cde1048b268e5f0d7405986870e611cb6397872d06e21cda292c4cb0a4a0fea008c00d00220122404c809152523661818c9e9113004c00780488f33073c0eb8aa28cbf0dbc32f479585fa071a394c35d0e691c9630185438a861e543cc87248a8715242a885430e511e662b1854d0f311c962a485410e491e662ac87988e3f15042a5871c8d0f2474342c3e107ca247a097c3c5025d1a0e3418a9a878f0f1c29985cd057e189a341c9950b462aa227ac517183d128e0798baa884f03fc660442581fe321215cc35d0b7d018e031800f15710ac607c8cbe855f109427684f50946098420442ab884e2d22154c2b105560abc34182a90d090abe15c82af0d0d159e38f85670e3615443c4472b96ca24c22b3c54f0ace1caa38fc5630ac2152438f4841925e035c47c483f8b4624ea41ec5410c0116562ca8626907709c413080b082b703dc11a83a3099a316c087815b17511fd641d87f5122120ee07180df12910a1600d817b050a2fb45d78c2082bf064c0af483781f62ec241ac52319e520a607f8c388337066c3cd42e3847a08ec0fd832105c5204e11f823d0392099413382128ff7072c3f5c23f047a071a3f4c26704ca08fc11e82130381066e11f823d03351f7611f823d03ce071a3ebc1e104fb069c13e47d58d961efa3d8c0fb0fa91d5663788b6886b10d448d475181d2324a33fc1e30cfd1d360c38407031605ea37fc0f918711b461438ce08d9f07645e746c381c21afe12380868d5b2d743ab46658a0a1992347c1fb16591a360778c9280ff0f9c03f467f81fa20ea33ac1b512ad196e1ae85b28c1b133c12c40d981b20c1a125c1130495146e1ce845e88af115c1d244c1892608c2125c387049512364a2824709ca1bfa231c3e307d10246048836e837b1d2c0de873a888f091c0b1427d803609f204bc3e5012d10d629989208833094402543e98dc61ab420c86e486ef0dfc06d839082cb0f940b2432b81a62842194c83f108209d217fc32d07a60532169c5330c4d095e2918cf88487146c67c419d818e030416582d30461039e073897f01ca26ba0b0c67f0eaa1d4420c86c2815303ac069887c80fb0ca425a835e800b001402c4079834e006c0a98bc100d501b633a868d08321a3a005c1a7001605e45e482430fd500160ce800500ae01a4368806901a603245e980df14ea27bc0e5883c800b015c0ce820d00d203ac0028ae1182e2bea002c20d000a072c2078079041a2f4c2078069016601b455183e517cd01b606481cb064200140ce80d300d20f4417f8b710292) (ReplayFast.packedGroup 6 0x68e3508960833f2bf402b41398ea608344f28b3b13cd026e09c881a812b026c04a4041811e01020cdc2d518b905be5ae845e82a30e542808636828f041461c4145801a030205fc53f08fa14cc35640a7814e00bc0168ce2814f011c02481a3014d00c60358031017e067c0cd87ae817f204c3ee8005102501760ff845c8063204c0a2806b00ba0974133826904ca00c417281f70376088425b84a7087e0fec02f84b909e602c41af836d0c921d6c1ba876a80bb01ac409814503ee09740188221096e129c21f83fb097209a4058835f014619aa018c813028a12dc253843f03ee0fec03584b904d200c43d387a307ce0db41af875b06ce1ea2018c813028a017c133826900d600c425b84a7087e07dc1fd825d097202c41af80bf00ba051c0fd80a30cd619b42228654828f028c0a8405d80be10fc25984a704ca0974643805d079e13c429c85270666028c33985310ffa20b462287ee80bb09a425c805f06da129c12e835109d22d9c1d1843109e20e8402e8573046102fe132826905c602fc3d8810107a204a40a340bf84d212e41b6843f00be12cc25382650a5a054405f826f02de0f541968bfe82df129c12e84f1123a0dd43ba4151887e017c25984a70a5a19ac33684430ce105160a2806b102600e43cd87bf036a1f0a0a2c06b102601a43cd87d50f7901ae0358813096e129c0a8814507f21f7462b816f0382088402f84770c5105be10687c8828b054440987dd028905463eb8812828b129c409805f04ba09a41a081b31a0e0d44025816f07aa02ba05fc75b0ec2110c3ae40b581da2f7a035c8251056168c3f6405f8ff602d440984b70966129c132825d017e1264249849b095a14e4277805f04fa2fe41fa81c10476088437186e70dca11b42a686cd04461b5a02fc8130926017c0f281c080bf204c253849b092612cc02f81e30a4d017e409849902a2124c25384b707ea088405a849b04760894113825d09de0994259853904ce01ac02f834f086e078c40a405f828a094402f423b99ee20e2035c8130926126425384b702a20fd4113849b016a33dc11e823b10721a0c28383e700d508861f0854282a3078440940bf9026124c05f8151038300143e741519026126405f81c100d21f2205fc8130932204c25b84a7047e05640a8849304ce097411f81590376129c05f84ef04ca12cc29c84ad016a204c23a82a707ca10441f48cf7069e089c0fd82211086149c0cb8296854f30dc418423f9026124c11f81c103ee1a0a11fc1f71009088624987ae838302d423a8b44817f126c40940b5902611d425984a704ca097424c8493093614e42778845038202fc110823f03c20994134826704ba0ca441984b7094e0fd440383e3016908fe132826904ce09741948833095a12dc253827d07ea118c403422190260704249822517f200143e840bf8382204c24c825d094e0994134826709260ca441984b7069e02fc11281a707ea201c1f186da817f204c249849b09320d3c0e0825d094e13bc41984ad096e104405f83f48383204c24d849904ba129c2778493106612b425b8221069e07041f984108383204c11f823d038108863d98813047e08f415381c1844208940e042a790260994134826704ba124c194849910660a9c0cb880703ee01a43e842a79026126c422849904ba129c2778265096614e424982a7044e1aac35a854b0d610a9e4228265096614e425386b9052e149c0f186ab0aca1ac214bc6b90d8e151c2ac855f0f1109be41381b5103909463c78544836310e4242419f8fc2165a0b7c4a704ba13c205fc01b17dd02d622984e50a021512035c7210e0a0a9c386405f8e2e15643be404199521374020806b05b20b2416d8287152204e418a83250a5e05bc0ba805f017e00fc05a40bf8752134c1af835715f1017e1ae806b0082017c26e8a91064a0a1c297816b02ea05bc18a813905b20b2416d819f016b08ec0248011005e2ebc05f82fb0169067e01f861b0c2e005c1b8861506b206c20b6c0d3140d05465fb83fa808332a403582d7008218e426a82b7050e08ec0a880af062a0d6c05341518036067a020c287015e01ac16c82db02860a5c035832102a20adc0b682d705b20b240208065124a07a4177404180d6010416b85de82a3137403582d70bc201ac16c82db052e017c02082b702da01ac16c82db0c0e16f4308815102720944224861884a30adc0b680df14e9054616c82c9054a094422480c300aa0542128c62b0be2173c2ab84bf09f209bc2be83b282a3160c512405f899201ac143831b09e10106020806b05ae1782020cca902a2137412882b702da01ac16b82d90086010402f8331159624940ee8b6d15090cc6143806b064202ba128c06b05b20b6c14b4151850e02c40358a91062a04e40a1833105ae0b6416482db008601041c68af502a202fc17d8250871b01ac16b8a911966050c15b816d05b20b6c2f0829705df1e64177433180d60a1c18dc325015d0bbe4a581d112310ade26e806b05b20b6c1d2419f833e0542128c623016b136c27083ab0fe620bc05a8250852f0ebc2df427f81ae034c4a740b584fe0a5c05a85c10aae171214bc5f50aae17ba13fc5cd0aae174a128c5c30be602d42e8416d80d60b6c16b846082cf0f241de895680d710cc0b6806b030a059c128406b96b60a1c612806a84df0bbc14b406b8a1e)) (q (ReplayFast.packedGroup 6 0x284043435b86161caa1accc8f09d90cf660b820c866f305c48843338eb213b2198c26914750cae65a84188233046462d4189838e0c0c0c4432980d22cbc4474323891230020d6cb3503590c6e28b85fa85f7091c5e6844685df151c2a6863485cb045c1e342e38086016a0abc1c307ee055a113c1db044d0b7e1318b8e84f712fc13d8a4509ad088e0ea822285bb0bf46514185830a23020dbc185036e084a0ddc1eb03750a360fe8cd681370a3404d42db83e212aa16cc323174501e60f0807885a3073464d42c185060bd41648332856f133c27e82d10a4d021616f8084856b0984205426b8b46255a132c04300ad093621c82210899090607f806081ab0354132418f84c60cda0b0c29d03e231f205cc3ed017225240b08ca30de60a543f88900817305841f583ed058225440c7890104820e9408180b91221090605c83d11221063e655816187da0fc40b0894912660fac64e895101de0dfc3bf839512b61404163416182c2063c07b83ed0f9a328c21682a1041201dc060810f11da314c49f418f87da24cc48080d513b602ec1c3895082e30dfc4a8416187da24444a880a1078a0fb41bd8367127d02260fc863680ef090403b84ba806f098412a87f8804b0fb416c845502e200940c780370ae20222066c2b701c20ad201bc02502e20fb422a8037098a0582012c18f004a006c00e83ed0a0203341268b11036a2c0a126c3bb17a625241268950831f11541a8417586fe0e52085c59f125103364658bd310ad009622a817105b605d4012808982c200de1f583ed031e10b2012c17505ba0b6c28b852302160fb422c8455003600740ac82a9019a015c318826b05c600944df88230111009663c802506e600da154c85712a206d449f426b84d60aa437085490dbd0b8e42b88bb041a074c45742dd8732181416dc3ed05b3006c1a142a98a9e1584376426b8dd21bac2a586dc82eb145c1f684550989042e0ba817107d60fb422c845509f6007400682d916ba31b429e83010a32145c2b780c704d6042c19582a9082a24cc28b851909f600740068c6d0602031c195805685b315b429b825f07f90b4e27283cd0e8d09ae1358408856f2a5c15a80ef121901f6268807c835706ac00d804b11120a1c0bb42b5856a037c071892e856b2a5c484429785b216020b5c04311f900fe31c859102d605d41ab808f15f200fc654427d83f62fe20b6c48f08b9034e3c087830ab21c62054c3d3092e15ea021c27d01be034c03480ed00aa0324054832b10fe0a5c5028321056a05340b68043000a07f4260416d86a2344c24c816c856b03b405480d3052e281406f806900aa09f443f83d514420ad40b6832b03c6103214bc0ed0152034c14b42b594520d041d68a7f14350a5e50d896b0b3e289a0b6cccd075a183a054c0a901be034c034827d02da2da401c887a82db02a406f80d300d20f4407580c902da0d0448f8351093208d42d48b5d052e28e450b8a2f141a0f0c0eb85e305ba165214bc34106a212645b48a03140e26ac11dc367078614cc0de416d81be034c03480a9019205b411d8039056e08d428082b50342282211dc0d3015205b421f800505a608ec1f08297141108ee11d8a09183a280a15bc3e112dd05b606f80d300d202a401c897301a602a45b48a030b4605b2054c0df01a601a407580c9056e02a416d8a35143e167c0028a0a85b70f4411a85230a2e16a450a8a0f142e0084272859f08fa13b424987810786056a169ca1d0b3e281a054c27d01be034c03480c905a602a444282d78a4608d2169c3d10682247c1a8848b046a28dc51a8a2d16ba0b4a15bc27d01be034c03482d7056d025e0ca809685af0f4442f89710682122c1a842b781a625a4069896f01a625b460e8972854f139453f429796d233c2145c1f119a509f65e2827c850b05240468b61016109f62cb80d3004a25a2137c3ed167909a60bf805884cf06dc145426580e60e14641412785f2049a128c0a106f908f611e8a8d04a2265451e425d987e056a128c23d151a0994128889d09460972132c3bd02b5097667289f484a308f4546893513ea08fe0798bb0847b2ecc51e823d18ae227211ecc2f1319068e21c81a28477075c595423983ce3042113c1d109d908963d6845e8447088c5238985044a30ac44c4225839605fc5fc8912844705fc5bd8912833f1fc4034417f83ae05fc0e988bd039e291c63286f300d105fe0e9817f033e1bcc52b897b0b3e29820cfc05701a601a20bfc17f0396073c0e98057019228f40cf82230996134c174829d0bf1088e34183df00ae2a0414e823919a611d42478a4b149228fc272841e833f072c2458cd3038105fe0cf81cf0396074c0bf81c197a629020cfc1cb039e074c0bf81c11956067a0e0cbd314b105fe3f584611032117451e87f702a6328c3d6829f0382223c00d828502fd07062458a5d172a295a0ddcca3085a08141f682fd033611820c4c189042506b60f981c280d327c403489e512c2082c59389e68273023c0574069827227bc03481ad18ae21da0d6c9e7004a0cf41b389ea834711dc209406980d223d209cc96113ce009c4f88139179627b209cc13910ee124c1a0815183660d4402581e7035904e60d189e312c227ac09c88f503fe0194064815d13d20dfc0a8415d892607fc22f8c49001e019408287ac806b028c043815d0069) (q (ReplayFast.packedGroup 6 0x225a0b9c2a902e60acc15782150862138c27042b392fa311c43042af855e224459f8a4c855f167c623888c855305cc65b8069055229a44c1811914ed0aa60b980191666315c5fc81cb05520abc2cf8cf713090abe0d88a6a855313bc526429b978a212a0c3c59f121505ce19b890a8017002c0808b79175a061c0dc8173053604045bc8bad08ae0d0c05985db0c1226d411088d68537061c22b84f882e704045bc8bad030e06e40458b75053607cc23f81cb049a05cc3b385dd05760f9459f88a48537061c22b84e709c1061e63484dc8017002c0c382a9055e0a6c4918b3f10a10a6e2cf8c471099061e005818711da24a42cf893e830f002c1e881870f6e23943dd88e708fe0ffc27488e3042e00fc477418787a2305c49187bf0f82061c01f817a830f248c4a0829b1279002e005818705510abe4238c4711cd061e1e883431a260d4430381870c160ffc49e83c31289061e2038187055e0aca005c00b00fb239c27f88ec8017127c10a843108a60b141e8843908ee0f8422681cb0896140411a83a1019201f400542c5858a127e283893e858b08542188685058a114e60b8940858b11dc21182c5049a040c0ed8c171259108e60b891687bb11f45df42c591aa0682161c1f706ba02cc0fb82c50146108c67b81cb00ca03fc1ee82c288472a8c58e83e509ca19ac5a6876a8587028c23b83e119ee1da4398866b0eda0d3c5a682c30ec6127c3b542c583ee22844668cf70396076c03280ff116d0b0e16182c509710b4623c845282f711fc48b83e5032a0b44211892d09ca148c0f882c7128900fe00d842d02a607b416e844504262e0c0d5817b04c2304c5ec803f106913a61f28b8a80bb10c4274805d1342305c564405d96a60d7464583430926017420382370a1e29cc1ff87328a1f124c02e81ff08be132c4148d130a5113a64748c17129110c627484310a36115c526443189d2242c491849307a224f41a883430fc610c40fc88de8863124c3f182390f4a25142628c19078610c2274c50f0a3613a422b8a5289d3146c2748457975a022c08083d10686115c1a8451b991607fc1a1851180ca124c28d8350866f0cdc470450f89fe23b4283c0271776254227fcc17183a23aa27dc8e91292305c49d44e189f629342708ac089f7321c0fb84dd14ae19bc5358a3f09e310e423b81db089913be27784f109f3294c56b83d1175a2dd40458343003a072c1a88475049913c626e89830b4629da277c4e309ce13a660b897889cf2eb404581cb19ee311c45844e3990e07dc26e84e3182e2612271ccf7188e072c5fc888b03b6223a26ecbad06861372270c9d10115137608083d1190e344c69444db859e11140bb4491892231820aac15518110db6074836c863b07ec18e44d783b603bc1a244d3998e00da268c0fb074913264f9824b150d10c648b8431127d062e0c58c2317f50eb60f683ad08c2147440b44c183721aba0a2c0fb028a315225ec10303fa148c5768b710c7220d2229c50703b6114a25dc2f110f512e60518086896f2f444fd44b39786162c5c143d3822227ea156c1e30fb1094e19683d30aee15ec1808253055912b61b580c0860714043d5401583e2095414e81c7002a05541098303018d12ae0f9845f0a020e5a1a2c50d07ce0e541a28450894f074c0eb88bc86c72da4582431f87ca06542114045969a30341488b4900890c560ef8cf683030c7c18a8274823b0e141bf8a1c82370ed408e811b06c606020b1c0f909d9020e59784ec800f058c00380828943077c02c4473814216aa1d8c0ef07290a6e14d8bd4860b028c0508898853711cc1d88c58824315ec18285788187048414d80c2892f038431e448d878a1d12209cbc51159034e29f878519ba2d7420980d28913010c4a680d7120512160718bf488db339443d4463886e13b222cc4fd16ad115620d8058838b0c0429581c4889303d40b044438ace110c22485650aa61e5a224c4430ace1c9c2a58722818703d4061444783da117a222c2dd14b5104e29d853504be128427742518796094213dc55904f505e65a48178843f20a42094185843e0612054c32d015104a609f804a8127024c09441ab803601240d58bae81e3248c0788aba85db184c176871f0e250bb63a587490a821d1a13fc20d127d09de13b82ec82f31af4148817882d709fc0b58bd312090b7e16f8cce81a7034c22287870ac61c72222c55d0ab6155438d42ef8c060bbc41e85fe85671e2c30442ad855a1c0438542ad855a0af41598706855b1bd415686f68887159c5aa87810a9a1c6221bc0ef072110ce088811713f50cbe130832e88631234496441f883626340e9898a883b106c54181d31515106e0ec81cf09d9106612386f882cb06540e68164882b0834423441383e60f1c07980648823096426a851d074d025604a836e88170c442ec4409836a23aa0efc1df03ae13b2078c0f109d90ff60f6845c8303139c271818084ab07c465341eb8752010a01bc15303d600640d7817b16ee0fbc12a803704be084c0e143fb804e165a1fbccd304490fd60f981eb15450fce0398ce687d703544ff43e983e62cd445c43c783e62cd411243bb8b3e2b221d9c0e90b090ebe2d1891a875b07c440c43a981fa0582187c35b13560c3c276438d847a13b21becb2f13190dd6597815a86e7217c597886685f7038417d436d848e) (ReplayFast.packedGroup 6 0x12cc5c184af0a6a26c415b82c105de09ac4a2404180d6069c00d81e102a612cc5c18231045612a4141804105ee2f6203ac00b00ea02a403ecc2f014d01d6005807500fa0d0408588e50296122c47583c511ce0d9c0bd88f306221204299871119ba1d5a0bdc3cf0a2e1cec09b83a08297042c47288ef1886238a085c1550b3e2a3c49e407d80fa042c0a5893f02f6248a0a5c10b1246245c62189408217305c0854075801604ac03a814b00f901d6005812b00ea052e1a084990366012c18c80b785b20a4c0a54075801602dc03a893f127a124c11c87ab128a0b941a480be80eb01d414d40b7816e124c0f387a50f56147439b8156816f002c0df8229050901d615181e3127e245c3e0894107c60bc447d80b700e90a8e249828a837f009c5e582f1037e240214dc687127e250448b84f112590a1660b89588453009c1078bcb0f961f1c0378932841f108c341406f83b60f9c21c8051004e168c220850b0a060d1c2cc833f06ca100c233858700de04441c441ef83b60bea0dfcb6f045219fa03ac29d01fa2dbc33f862505d20b9c17c820f00ea188a005c00700160036006897e82e70d0419586f8801b29942d18a708017002c003800d02e62dec0df89a11322310c14289ca837f2dec0df81ee850b122c10f41ef83de01cc59f82758b462aea0f7cac7167e23220dfc341175603fc19584a3123e00640df835d04ea0a145998a2503de2c72142c5a318862aea13ac41902b506fe54281bf167e22820dfc4a3037d07be1e1824e837f2a1454f857f13f105ce0058007001a013c0b989bb10d606d44e341738932087c027807302e62c142d18b1282e710e402880a3068e05cc2d18387047e286a0b9cbb1019203cc5c48a2082332a642d18a9e80e723242d188c2809f12645d58341036604a41a8400d800e05cc003800b068232f2003c00b001a01cc003811912f225f40df898106ce07bc43080ad0146197409b804e83df00645998985087211ec59486c112ed06fe1a08ce910c104660df81ef17562fe465b80c9039601a408c83510736181208cc4750916046434a8253813a2e2208cc25304ea04645358c43147d09d653c8c371485094e526811914a107be1a081bf823e2cfc0a8ca4d0b46294208fc8910b462252003c07303ee1264643800712fa26044bb897b023e0d440a883cf130a0b444c4411f868206d44304007823e0174003815183fe144202ec499003206cc02e8278823f12641a0800703fe3124032800f01f60fda003cc8703ee047c4488a6b147e295c05181db048e0f9c003411f990e07dc0a88899117a047c41b806882a3054464385a307ce22540ad80a303b6091c00341518b46290a039c8e100e606fc489890f1216167c4838151036a212a0a8c48b02a106fe470890b004e06fc2cb884a837f242c4708073037e167c48341bf921606cc24c804b06a2024448783cf06ce245423c873c80e723841a0829a80bb012c00fc02f005a137c16c400d8016017400f808b03e604045bc8073001a06fc0f78d051886147a0f7c99f036a268a0dfc86310ca310c438400d801a2cfc080808b03962de468c82530b4903162d188c4801b01cc0de810116f208ec04581cb00c200341e881ef09da09d40a280c509a21b541508099060206fc26682590a4e12541298ac115a2091c1b386fb0dde11a437e427584a6047c505425388722354220423b950e168c54141bd9152168c456407387a2040464388371a520404196828505fd007e005805d003e01ec039807b167e055649385a3124501ee053884680632cfc493401f87a2017403d801f006202a40538155037a168c47d41bd823e06d4496415582b623fc08fc0a3010100c61aa80f719fe34a200fc05d07a201ec018801f0153211c039c40911cd007e00f8073014d01ee190810316e2052404680b1055a2d82039c3d109320d4403980a902fa06f403d85a311f6251407b83b70a660f0c208853b0e06091c49640a98646145c21580a880f70f443e288ff01ee047c1db89b918d613d429d851d0b52255c1af844306ae0c9c13a807b02a906f61f9815b023224b2039c073030325042d1895280e7008c1e8843902fa0604039818103b6110428089b911f6168c47f418182b6168c496407383b610e416884410a021f7c11a893d12ae03240398c6304a505f61d78916814f21442d1885480bb2eb41a0891f07a2017447388eb047623ca02ec34107a20d4424c891f175a01744a2893d124614cc1e1820b0de214ac3a5405d86820f441a8848b0932017c48f8bad00ba06bc00d8b250d2a2e1c4448095005e00b4263817d02060e8c17080a7030224e40a488d9196105f669482a3027a05f41f7872d073e0d7c25885350b460bb44ab405d87a20d4402e84750b46254c628892680bb246c21a892106ce0f0c0de400b801601744868a7312fe0abc4498a650b3e30c452781f714810abe532859f18ae293a02ec00b00ba05cc15789c9178a232a157c2af0566230c4dd8b3f15750ace159859f188e21aa159cc4711550abe0fb83431a260b0c0ff850f092608dc22e417391d22f14429405d801605cc02e89c91606315c1dd405d82e62fe40e5800b18ae017467b81f3160901760e5800b07fe017423f8cf709d20fd202ec00b00ba33dc565417389f6002e00581728553145c1634173855205cc534898307f6))))) (q (q (q (ReplayFast.packedGroup 6 0x464020820f01b60dfc1de85a3127e01440ca847f07ca08cc1a384e9063e10ec21e84d9080211ac08d83b881b702344a840b582aa04ec05a8143029a1b3c1bf83bd0b462f7c276838f157e032406d850103e2280c14e82e706120c940bd89aa829b2b3c60b8abc828705e405ac0b5150d04ee13a8ac6825307746914119968e167c5e98a9881eb167c580404d891e345201dc0210076002402640c388fa1394299862f18e218ca026cbd306ba0014249804d067a0834584847d09ca13143b7404d851a046419e868115b500ee0108041009a04a41ae84930076030c07a8303077d00ee64c849310aa028c01d819103ce2864630815b12ae14240778bea82530134249802100820d74094813b03ce103209dc50704fd04a604683bd018603d423e876506921cd207ac5a31289030e1de83d50c2d023660b893c809b008402081a3009a04ec0468859128206d44a9408d89320d740be808d014e04a423c85050ee214941f38768811b10e424c805107aa0cb40538197036a2f4426b88ff02b6030c07a8bfd029a0234275413b80a2256421c8171068d04a633a8944809b0d740de84990682247c0d98351009a00440948143027608bc060852b0e6a1a2438787390aa205aa0dec0b30d0e18620d1c041182e01444a08439032f0d1c1bf893c82f711f42728c17157a14cc1e1856a82f3065c0d1817880432f141c5800702f6008468c8b47037900861c58007004205ec0ea8331168e05420eac34107a20d44245891f03aa040c11a83a30a420d7c1ab8625008616f20eac80919f634a205bc1b30682126405b417b80420e2c0048006816f012c1a880b707a20c6206cc3d109262842010c38b000e008406c817b03aa09a452941d58716001c5a38c17149905ee0bd8b47032f2afc2d18ace82f72d1c22a810303460b5c0bccc1715810366341817901b2167c5b4805703d62a720bcc68301b2167c545841d1985036660b8a82804300840bc83a901b105e601081790716001c06c8183041a1a040bd418381ee0f442498235030631aa010c021054603661c58005000d00860bc838b000e0084034820d01b205ee60b8a5680430f440028239041a124c0bd815b098a008423e84e507861e020bdc1d905c505e61c58007032e05ec0bc83d1097a00120cbc683182e28fa0bdc0f707a208d463584cd000a0d7c249817a82f305e41e8800509260e8c11a81838a3a0d7c0bdc4b507f2303a0bcc68301920f440028493062e305c0bc825313ed05e666181cb08be117428a851d06262a02040c00b008205e40408837025602b40f18197165e04ac05681d501f6060c0bd4197965e03ec0ea819683c72f1405080fb1136082c597889b0256227418580e10c7e18ec46082f7065d02060bc812b015a020461784bb0296316408b88808103321c04041bf814210cc2d540818256048c10a81e517e601940648081037e029462285ab0b5e056c08881db142506fe05086bf037d0206050838d010231141e985aa8103020443c41d584b2133c26a8b7c832f13b40c1c0a1092d05e601e812b06822eac5fc8cb700ba04140f9812b024605e40c18197142617220cbc1110b91060e0ae817b951e056a0bcc1d509922a0a0aec20b08f6086a01ecb7b007901be0648c4e807b04ac0ae806f02f206e401e8683134a21bc0c980a5015a16b201ec179037200f40bd8195025602b405085ac82f700f4095817903722194052819707ca02b432581e10166051c276403d82f2218c4c580a5136a00f20bcc01902f21a0c4d28c43166627620bcc01917562fe408281cb02f207540bd81e1135905ee0bd8b33057505ee1ff819508fe10820bcccf71666265a037c15d00de05e4341817b167e060c09581f3015a02841788883165e0d0c45d81cd0ca5060e59f8c4311ad05e60bc81830412167c59f814703c222d20c1c1e30b3e2cfc44f4179837202cc0bc8219032a060a10cc179041307543a98b2f097507560f084ec82f3078c0ea8b3f165e05e20eacc2f114a22740ea81b083c730bc44d406f80322ccc03741e181421b0a037c15d17562fe465b810503960784341806f18860bc4519406f9022203c56b8abf00de13b20f0c1e303c2082c23f81950431078660b81e11581078e0f1859f03622a720f1ccf7151105ee61788ae82bb05ec41b815c82f705ec62b8c87106e078c43789b312de029411441e398ae078c05982bb190e04ac0568209014a0d0c3304229819e2e22104c87110ce076c0f041e398ae218c0528c87047a038441b8b8912c5078623b824c82f7315c41b8c87025602b40bd80b303ca07840f18c2f11ad078e0f180a50a8616da0f1c8bb044202840ed865683c3078461782f1110907861f185e503b606fc05285b6837f0bc443e417b83ca019407d8c2f02f30bc443c414b82223162020c04111d201d641f89468083002c02080748153215442b816f02f20f7442e40418152010464c8597014d042e14483391705010602080a991ce325c475406b879e090a020c10b0036069c0358041092607e4118874d18220d8466e80b90152239c475879311e502e605c87a48153305c49e83dd1289010603581a7008223b447788e707fe10e423b8cf7039611c423782090456126c479853311d50106020806b834e006c1a0849904f21a5401780b68083010424d801b008a069c00d812b03c2) (ReplayFast.packedGroup 6 0x2360188039023d01ce0188011007600e4040807280230104010803b00be010401083cb081e023402e81b306820044025849917aa2e141bf875102b623fc0ce809b11b50236020802101c62f7c48d405d81c602841e5839119b6021c1c1824704a209ec09a403b80ba023462b803b03fe124c03280c901260f2c255409397be00c444a403b806202b41c5835d0166024c1e580c50076235c05080a8807702b41f2866b0ec61cc4182834f0075031605980a1114a02a6110866a812700c444c888b0872135c5e88328811b0174018800b01020d7462b80ad1196228405083e503c20bc433588b710fe1bfc0594071982e23ec24983cb0f4a0b6c3d5892d0a0203a41cb405f9922215202ec02100820f2c1c5803100ba10fc107805f0fea1f2c3e3893f07220e5c0508b8d010e0db4128833f07060e040388245049209ec20284030262127408a858880bf3244046405d816201041c5835d00420f2c05986870ec600c402e87f517be254202ec68701660d7423b872f069e1da200fc341093209e400f8694807711dc3b4403986820172018c03117a600ea018c03b00620ef401c80a916a6024c02f8ca3018a0a7459f8ce511ed031601d8031077a0dfc049805f167e118a018c03901522d4c049803300be00c2049c03901522d4c054805f007600e4062837f077a024c6728849002a10dc42740938072017c042c01b03da1fac651842d02a601e417e8445053a084c049817704e6021416782c90356117c1a78148818b2154062893d09fe2542054c0390256046c047c82903e62cd410f80650386071c24580f30f2a2e7c11b83e880bf00ec01c80a90066017c1aa8d1700660e2c2498ca3085a054c3d28211088e03d4012829d1a16024c0478298815300ec1c580390926017c0fb81f906aa025468b80a8812b07e424981a70922286407a405f8072124c095821f023500ee5e2803b012a017c455859f118500ee095800b00aa00ec01c812907a2025402f812b0016015401d80f1007103d62498ca30f4a11642234095812a00e4095800b00aa00ec0fc805f0926036c1aa835d1a2e05bc07a8d1b0642328c0a987a5088e08941508b5681eb2344465853308fa1dca04ac0390256002c02a803b00be036c5e288c880bf00e4095800b00aa00ec02f80f50036025403c40f5823a04ec07a8ac682770f4408e80390256002c02a803b018a05342cf8821103e00fa08ec0390256002c02a805f007503c60f68ca3085a054c61682fd042609c4130883b075a0fc427983430cbd036e1aa80d8812b080c00d87eb002a328c2168153185a0c0417e809502ee084c049808504e60eac223834f0355031648f834109160fb40d78b87082e2cdc22d409d803601e60f68c1a80bf07e424981a7195a342c03c4039813a017c06d8039018a2cfc0da8ac0807304ac01c80550016036c04e83bd06fe0e4406480ef00ca07ec45e40db813a017c095803900aa002c4698b3f15a224d411f8a2c813b04ac01c80550016014421c8bdb00722dec02f809d167e310c451409d825600e402a800b013a2a1c02984d706ea281a04ec05f007204ac02a800b047e008e21c84b707ce2f541c28a63023a008c5e58b390cca135c51581911462056c24c831c80bf04ac01c8055001600645d584a30482032402f88bd17be0354516405f975603245ef815b01e232041c289fb03ee113c503403980be2f4c01c818080bf017c01c812b0076002c04e80db00ae016402186f3094d036e2d18ac0813b2b442cf8b0a80bf00e40028180807304ac01d80510872017c01c80db02762f6c04e413b825600ec02f803901b610e40288bdb006300c442a40db8256002c5b480db0256002c5e28c1510f61bcc1ac40db8256002c04ecb69082500e621c812b00a200e40058bdb025600ec04e84990072002c0d48d0b02b61a346808166813b04ac01c800b087200ec028834706fe25441f084770cca112c4ab850d02c2056a02fc13b00be02741a0838b1979027621c805117b605ac06d405f827604ac01d801b001605c448f8341035e1a545928b871112027401784c705b2017c5b489ab02f20f0c12784a10b462aec4058a0312722eba0bccac7101a323c5d7815b1272309c50341718256002c09d803b02d604ac0058b6906b2168c60a86f3140505ae5b4814c827710e4095803b00a200e409d800b02d32f6c06d416183ea0c841ea849b045a342c108848282870d0434a413b834e006c48f834104f2200c24c8b87005e131c16c4129891604861f683fc81e3076c1a240458036011204bc47f012d02c62298958811f06940b4808f0161029e1ea832d093604841164021804200ec053811b17a6290400480f0823700ec05ac90f0b46242a053c03b0042029c0e08bd3016a03c208cc7a503ce062a078cb47149d02d619e8a64814f00ec4888c17121500ee010803b01e2046405a817d02362cfc053411b8082247c0b38c430236168c48f8941128a12042998ce511f611242b4892c8237247c1a0895712a61204245872881e3008401d80b5081e055409d811b02521d7c0a185a300ae30145dc80f114061124560414380ae016463b8bb90192106c503816115a104a644d88010ffe323208dc0b502aa04ec48f89ab0476046c34085a309da04a456083770892280a08dc3c918ce281c36784ed0252112456840b5816a)) (q (ReplayFast.packedGroup 6 0x54008807100c22c6c03980190946090451a80d511790186038801b00c200545bd8011084e2f1403a4061802a006403080c9170209045bd801100f201f426b83ea80fb00445718a01142d01e65758aa507e6289a03ac8cf114e135c45f4071803600545d68bc50061006e0138011000a01c40088b69003501ce5e288dc80e32c7c2d18b0e80db0e1406e8394806b02b401a405f80d2035c1ca40158022005453d8011002a168c536405d8a2e0f3c1d2405389960f6a00ac0150142199c018c011118d005600a8c030061006e56185a315a5005600a805d0616014c00d821501420d7432d82df0bed0176029801b00222bac039815a80a7005400d805300ba017c18580a1178a00444438111019e04b202fc011185e22fa02ec05300ba006c00a8215014202b402f830b01c203ec31f8335173a0f3c25684d10c8a190c14783710c8d017e00880530142006c33388be80a7005400d805d196e017c18582150022048c02985c705be11ca02fc01105e2285a02ec01100ba017c4ae405d80360054008805d078a056c364895480bb006c00a805d003600540088b63126d017e00d801500bb129c6684021962a168c583401b8036028432d801b0042017452f80ac80bb0044244810705710086597801b0042028432d40218022006c00a8021042a017c0978011163e25545dc8b311555008606f80e31299006e010801b020a2eac05680110142048c02985aa80432cbc00dc0210036005410a806b031e049c5b7401b803600865b280110042240c2cd895480a7044408b8a2e8043037c065890280370054008801b062201ac5b2895e8037028400d80df002225541e281170265006e07e85ba802b0054010801b0022014c5e288b280a7004465b8c3a8037006c010c031002a004402981f7190e20dc0568123037e008461788dc80a707dc5d58c87196e032400880a11712021c50b824713fd00c65b280278022255400885a3128500861f38c2f05e207bc43e401596ca004400a8ad9159a24ac0088c2f11662eac1e58b9119b628342868162802b2d940088021002a2d940108c5716ca00441e5848512a900860108075015a07dc01388a105e221fc0f0868f116d009e1ae80a50b6500860088c2f00fa23740fb88a7015a0d7405084d705e2038c45f888701f2190200dcb6502a9005662b894c8023005400d800b006209a40188011002a054200dc01b004e300c0104037994610b40a984db00f1009e5e280150062047a010c01b00421b040188011002a006c01080370716297c1ae8053148e29ac45e8247004e2f2c0b98a7c80a700c400a844f188628f201bca5514be2dec27684d71475008600d8015178a0044018888d1132014c0348b2f089e223a00dc015004200440188153006e07b42168795185a1fa402f821304e6098400d803100222f1400a8021006e10b402f805d071607b41ae884b02fe178202ec42d02a607b43ca821304c209cc3f48c2d111a006e00d8bd8806f00c400a803700ba167c535405d8062005401b8b69030d00de0188011002a2f4c483401580ba01c400a8037178a07cc0368bf905e221fa036c05d00e2015400a8037007a06ec040405d80e20154036803700ba00545e281f317f22a3c4644071802a0232036c015008200dc04080fb0409017600a8b65008200dc0f98bc500222fe4455806d04de020200ac031002200541058070802b0f2c01b8bc5002201740f9801517f211b200ac03700ba07cc008838b06ba0f2c018801509da03a45fc80ad014212ac334848f07ad017602e838b0062004401b8015019a043415c408983e20a7412a81890bd101760088c41172223da01bc01101260154044838b007a02042698bc500ba00dc049808907160154040814b176a2212049c089071602365b28040806f0044046805501120e2c01e8081198e00dc02e808d01120e2c0ae8bc500aa020466382f1176a21f2044c05d04160044018835d01420222046c05d011a0e2c5b48040811b017404680410b3e0d8a046c05d0416004401880718142023202ecbc50022024c02e88b100e232dc5f84071802201745658c9115a101760498055002201741c5803d0102134c049805d00220e2c02a8081178a2ed425d405d8022017455d8c97158d017607183cb0022024c5e28bdf00ba22b45fc82010ea213b202ec01108720f2c5c28bc50062017401d807080bb0d7443d80ad113602841f3864101f20172049c01116ca01040398926811b0e2c1ae80898bd6017c2d9407381c604ba038ca5f09d901b601e88aa80bf0c64109826d1815017627682270a1a1142008c01116ca004402f805d00aa1a84010405f80220834207801100aa008402e81f90f4a0224012810b07e20464249803100be0d7460b889114ca069c076806d04620a5c5c1405f802201540108089081e124c0188239182e299c53780bf0a6611f41e1834901a501760028010806b028c01a865480a302b400f40118022028c3338010803f16e42d8834f0b69004600881f70082017402f801100ba07dc0208031003e01445c880710171007e0d3801b003d014600881f70162004421c81f7008201440b4405d806200440fb80b480770f2c3a8402381c602841e58cdb010e1414286812504a10046018803b081e004401c8073011a346402e83cb07162f541bf87510eaa07ec03280f90045) (ReplayFast.packedGroup 6 0x4c200fc055001600bc020803d006600c408d802b014a11ec0958019015a007c33183cd092a0262019c033009f33a405c4033803a00cc23d8439089a0f7c5b54041805a00e6674811c8067072c0378066806300bc02a800b0062310c0a04031803200c4621813e806310e462180a5006226ac1e780390882140426880328073089c035803385e204ca018c12b003211e41e68050805f00bc64384250d1e00341788150805f07dc02a800b005e00b4048807f024d00be02a800b03ee20dc02081e105e204da00ccbf9039600cc21c802f005a0064018844d08f611dc228850d09da035c027803880632fe40e58bab006203fc13e8439089a11ec09982f102010066017809507be00cc0168bab0192006421c83e107ce02dc5c0809b00fa029a05bcbdf17a204b204ac3e70d820102017cbf903960064019805507162dd4005803d016e0d040178b2b07be01f41f3804080fb0d040d78143164a222409c82870d8901060498c97010d00ae0158217008100ae0158ce90083310c049402b8056310c086402b86820252014c36906de129413184f28007049407e804101e201f40b1800186ce0ef41bf8bbb0676332c1da837906f60e3c0008003005200ac17984f7097e0a045ed83530b120f6424e4011802210520b5c011083d05a6008837282cf00441be40e78022039a0b1c0110f710586008897482bb00444384155802221ca0a9c01113950546008896a829b00444e0414b8022269a0a4c0111309050600889a0827f0044432413d8022270a09dc011136d04de0088966826b00444b9413380222592098c01110bd04be0088962825b00444b6412980222692093c011135d049600888e6823f0044434411d802226ea08dc0111315045e0088866822b00443cf411180221e82087c01113190436008886282170044430410780222622080c01112f103f600888f081ef00444b840f1802223aa075c01113a903a600889a881cb00444f040df8022261a06ec0111399036600889ac81af00444d940d3802225ea067c0111379033600889a2819700444c040c7802221b2062c011138d030600889d2817f00444eb40b98022267a05ac01112f902ce00889c4816300444ef40af802221ba054c01113b9029e0088982814300444cc409d8022265a04dc01112ed0266008899a812700444c7409180222642046c01110e9021e0088992810300443ed407d80221ed2026c0110f39012e0ac84110cf9011e0e286d8805f00b4017801108ea0124023897880930f441a840478022011c23a89a300920f3c4d584790a66269c02583a708be03240e5805b18062392025c011079e0e745ae852317561a2c27680e511c9012623a8350808f11d41a88011133e268c1e78399026e26ac1b387410a6615543a18c710e7d00be00889a3005e26ac1e78049008e269448f8495091a25e2023c01100d632dc47283cf1346012c4bc83c500221d1424780468097004402680468093004401789ab079e268c02489a5183a267a024c01112ca268c48f84950d4a25e2023c315134d00be00889a3078614cc4cf8367008e00bc4b283870769011e00889a3133e0d9c299853f057e02643a1402f802232dc47289a3078614cc29f802f09da03ac023853b060209b412f80c719ea02bc47c4047808e0f4407b8692808f00444d1899f06ce25e419a80a1061e19640488714805f00444cf83670a6614fc07e8aff01821aec1b5877b0d220f4406f8978805b004400989a1002201e462b88e9041a26ec60e89c6802701e4046807d0022004c3608086802711ec04d80131886024a009c011042a1f943f3899106822fe452f8bab135e011c009802f005a0204024849516b202745cd804b0c0204f419a40499756297c1a083510bfa050419a857505b201245d2408180220c34185808080930bd40c281c8808f00445d589af17f20d0400c8049008e064404e8351027e08744bf409d802226bc24a8b5908522e6c1f3862c813706c404acc430d05024e02c8918811b004403c807d1396300c043c05911d102064e7891f12fd01f600881cb00f22fe447481d303ae073c4d789cb132232ac632896a80f30044435403f807e1a9a03bcc190c1a24c203ac03d001500de01b820480e7123c012c1f119a9005e247842d194607b422382dd02da14642898b9f004a01dc00b407183ce124c3d587a50996344c053874f092101861f081a0807f183460c8460802f10b40a982dd002e0634109400980120362018c0f91755009e0808b7880430dfc1d8401b96a6023a008cbc5002100562808724802300440188bd30036300c01340118022008401f8015119e2a945668061168e2532030cc030035005601f80210022018445388b3002a2d1c42d4015802a023c00d406180c2099400a806100e20f4407b83a3137213341af83570182043c02c8c5b083901c600a8ca50035018600a8bad004d00fe010801b00222d4c01f894d00ae010c0758cab15d500fe00d8015002200fc65280610eb222fa030c0150036329404e403f802a0f4400d8b5300221f4c3e8803f10b5008600d8015002201840108015003600441e88c69097a01c442d88a70d0222fa038c015003631a405b8183004e005400d83d1097a00440218071060e056c60a8a1680e300445558c1513fd01860308095119d01860fc849301b60bac46f401b8036))) (q (q (ReplayFast.packedGroup 6 0x24001801101ba2e445978134802b109c06f4013801602c45bc84d70141004600080090006028c00880e903ee321c41b80a1027633b409a40118002028c0048003001602c400880df0116009c0e580a103260f9c5d34011800200240018011198e32bc09d401180020024001800b0162317c050400980122d9406f40098026037400880e90012004400280e880270044074800500262b9409d4013802203a424981fd041a103c62080df1a2e0c8450c80eb02de03941488015077d00465b480b100222da4058801301be2e8409d80eb01ca0f0c00b80dd07a2095c6328134802f085402b8c670192022409a401380021b2c09e401180362f4c06e40018002057400e800300222da409f4011803a000c00280018002005c08584930f5614040088355023202bc0f68155018e004c012811f0f2602340398c1101ce0e4c03c402580220c0465140118022043200bc011021a0444012808d00e2005a012c155004a045c0638011021a004c29f853303da10b465181c505fa00bc09f821303a60c3415a86d8805f036c07a4025802632945e9807880230094000840f003a0042012c02f091e00d40128116805f0074001803502b202bc08b802f006e04fc0dc81cf032a07c40e286b4806f02340aa80c7015e00d408b849303fa05bc08c8793023d00d6340801d0005000609f800102162d9400940018026013408a811f018e000403c8ca51742045a019cbd3000500c602c8002805b00b406e402f811a031c29981548057002c45e80ef02a5008e1a08021816602a460e80be803b007400c8154803b002c0ae401b879e0c6a009c00b00f5003600580190181002e005800d16a60282006c00b003600340828207003a0324601801302a900360ac8077001900760ac808e8037002c00d8c390275006e102800d054a01da006c00b001a04ec41481471872037c06e80f9001f2e4409a400d80160a9400680e9001630a4064849316a61eac5f98501106e03ac0ba80dc801b002c5a980a1048e300c0aa8215032607340d68c03036e07cc353400b801630a4624800f03fe071c24987ab038608440cd82d509fa02f40a2850101920034093817502b5003600581f709261eac2808c291892003c0ff81c705aa070c108819b09fa02f40a2801b011e03246458247001a031c4fe80ca801b002c0fb84930f5614046148c49001e07fc0e382d5038608440cd84fd017a051400d808f019205d40f0800c8037043c0488021010d004e1ae8034801707cc00e80130056008c0058b2f005e006c0f98bf9136a06e4018848f06b60cd42ec40318372117422f84cb00a62a040ab829f0602084c138826101560294328864d08ca193a017c0130056008c0058b2f03e6122c090802f0062064c2eb81cd0d960362018c09f059a024a017c1f3166a30b2011c00b165e006c009802b03e6034c011848b167a048460c802f0136064c123803f085e1b4a011c01b0102002c5978013005607cc5fc80a708fe0664011848f002e00bc26040238056002c00d80cb165e034c0f98335020e0c34299804716a200ba005c02b0016122c0098b53136a07cc5fc81b90046175a005c00b0046006c01581f308be14040198073006e00c424085e6806f01a41c2805e806707cc5a083df0046004c0158225029e057c5a9800b0036004c01580410135002e011801b002600ac0f98bf900162d4c019800d024e0244185819302a20034062812302261a6c133869e806707cc5a980230036004c0158bf900320aa403b8335038a00f422f848b037226d435986a70d521ad426182bd06b609da011c02b03e600cc0058b53006e00f4011845e807b14540314037824e0734048400b80aa002c01b828b0047122c0114037802631d40a84033802600ac0f9838b16a2019459a808f185a071c084829505aa0b2c039845f0916067c4da840b00632e440b0402f81a6073404d401383e62fe4009801b0215004e0f98bf9005e045c01580e10062004c01980af091612ac1e080c6806700ac0f98bf9005e045c0b2801d021900c601181f3003a122c01581f317f200bc08b80e1021a012c07d83c6805f07cc5fc882902160a940f98bf905e205a200ec01d006d00ae0f98bf9009e04fa011c38b00aa01d200cc02307ce008c00c81d11655006600c802b027e00bc12d801e8057008c017801f003200ac26b8b91022e1a3c098402b804600bc00f802b0d1e038c26b825c805700bc00f80d1005e007c071802f003e30fc0964023805e007c00c802b0066008c01e8023003200ac019802f003e07dc0688132804700ac017801f004607dc158803b09d9008e015802f003e046c347823d0a1a0184011402b805e007c0158031008200bc0378b78806300ac00f8019006101061d9810e805700bc00c8b2f008232fc0648c4f00550106597802f003e0064086803d81a204ba019c13f03ee0432018c44f022d00be018802f003e00cc04d81f70562040422780d2806700c400f802f1886135c080868f01a500c601780f300ca07940178b81003a007c01880831702007462181668063135c227811a805f007c0178031007a00cc286806c807b007c017803108721f7c0654033803e00642138935022d00c6099806903ee109409784d7026d00be5bd801f0032310c0868935025d007e018801900aa002c020801f021a2de407d802b85e2) (ReplayFast.packedGroup 4 0x8c18f805d09ca0082014c097183a021a012c38b004a00040088b650006002c00f86cb02990096012800b005100965b28003004a32dc1c5801f001a053412580f680532d940014025804a04f2013c01901bd006e00d820c80470324081816b00b5007613481008013103c011800b00060024272801d01d2009c0758367078600ac06f83d1005e011401482ab01420f943bb402f86961d1a015c00b000600242078b47014201141a5834d05a5009e2078023003a03a424384e501d60d9c1e1802501be0f443bc80290f01007620780230016000c00480eb00360d9c1e18c7b0039009664b80ea80470084072401b8016000c00d840f09260124262802500460392012c40f0926139415380eb07fe11f408c8790803b037c60e80ca8037145c1e78c11039633f200bc13d0016000c249820d0036033c06180b2802b124c065820d0036030c08340138066003c009800b003200041c5835d014600540a480ad19bd005600c838b001a2f7c213802a8027003c00c800b002622f400a80f301aa03da00ac00f0192002c00c8149189e0002009c019001603fc07c80f70032002c1788148801f00040048003002203740098015027603fc07c800f01bd005600580b1126a04d4079803b01bd004e00880dd0012000c00a8013027500560048003002a)) (q (ReplayFast.packedGroup 3 0x9400c8027175a003a00ec1cb003a0084001808b0292088c0e880d3198e026a010c01d03ae129c0e7809d0de6099200ec1cb0202052c066808b0006077c0ee811b0de6010c099838701760a540f44009804a002c001801d00123294199400980120004674800b0006009400e802103a6329406c401d8016007400140098016000c012800909160d04024810102fe008600580308013009400480b50016000c0048025020205fc05380250196002c001805b0192017415381068013002c0018009025232945d080d68013002406680e9183a02e2004c00b00060214010813d0012008c02e40218016000c23f80290126) (q (ReplayFast.packedGroup 2 0x401c802c800b03240768bab0005000600380050016000c10680170012000462380108013001400380090016000c00d80168013001c002802501be002c00a8002800b001c012838b000a000c004801f17660522004c00f175a037a003c0250012001c00e8058800f0094004838b0006006400380b08033) (ReplayFast.packedGroup 0 0x38003000200240028bde801300340754005800a004a003cbd30003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17755 : (runProg 6 (evenMask 217) (s17755,get4 s17755 0) p17755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h72 h74 h85 h98 h102 h103 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s17755 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6355,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1138,Z7319,Z1138,Z1138⟩,Z2601,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z6774 u111 111),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1404 27),Z7501,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2868,Z5091⟩,⟨⟨Z712,Z6928,Z712,Z712⟩,⟨(R u91 Z1592 91),(R (R Z7782 u99 99) u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3158,Z5636⟩,⟨⟨Z935,(R (R Z7077 u71 71) u111 111),Z935,Z935⟩,(R u37 Z2281 37),Z3564,Z5847⟩⟩,⟨⟨⟨Z88,(R (R Z6584 u99 99) u111 111),Z88,Z88⟩,⟨Z1234,(R Z7383 u111 111),Z1234,Z1234⟩,(R (R Z2670 u36 36) u180 180),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6800,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u85 Z1493 85),Z7553,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z2931 121),(R (R Z5268 u36 36) u42 42)⟩,⟨⟨Z753,Z6958,Z753,Z753⟩,Z1646,Z3203,Z5741⟩,⟨⟨Z1022,(R Z7112 u71 71),Z1022,Z1022⟩,(R (R Z2376 u102 102) u109 109),Z3873,(R Z5960 u71 71)⟩⟩,⟨⟨⟨Z182,(R Z6704 u119 119),Z182,Z182⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7405,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2762,(R Z4912 u42 42)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6838,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1517,(R Z7657 u99 99),Z1517,Z1517⟩,(R u57 Z2950 57),(R Z5377 u36 36)⟩,⟨⟨Z819,(R Z7006 u99 99),Z819,Z819⟩,(R u104 Z1863 104),Z3265,(R Z5766 u36 36)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7142 u71 71) u99 99),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2439,(R (R Z4761 u8 8) u72 72),(R Z6068 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z6733 u71 71),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1380 91),(R Z7442 u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2804 u102 102) u117 117),(R Z5015 u36 36)⟩,⟨⟨(R u10 Z683 10),(R Z6886 u71 71),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1545,(R Z7702 u99 99),Z1545,Z1545⟩,(R u121 (R u91 Z3041 91) 121),Z5493⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z7053 u71 71),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3281,(R Z5794 u42 42)⟩,⟨⟨(R u85 Z1122 85),(R (R Z7172 u71 71) u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u34 Z2553 34),(R (R (R Z4804 u8 8) u42 42) u72 72),(R (R Z6134 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R Z6457 u99 99),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z1148,Z7339,Z1148,Z1148⟩,(R Z2642 u119 119),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z518 27),Z6778,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z7509,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2896,(R (R Z5148 u36 36) u42 42)⟩,⟨⟨(R Z720 u74 74),Z6935,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1606,(R Z7786 u99 99),Z1606,Z1606⟩,Z3174,(R Z5677 u42 42)⟩,⟨⟨(R u91 Z973 91),(R Z7081 u71 71),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2299,Z3579,Z5851⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6660,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1248 u72 72),Z7387,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2686,(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z608,(R Z6820 u99 99),Z608,Z608⟩,⟨Z1502,(R Z7557 u111 111),Z1502,Z1502⟩,(R u121 Z2936 121),Z5316⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z6978,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,Z1650,Z3207,Z5750⟩,⟨⟨Z1028,(R (R Z7116 u71 71) u119 119),Z1028,Z1028⟩,(R Z2381 u102 102),Z3881,(R Z6010 u111 111)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6715,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u10 Z1327 10),(R Z7409 u119 119),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2771,(R Z4943 u42 42)⟩,⟨⟨Z671,(R Z6869 u111 111),Z671,Z671⟩,⟨Z1527,Z7674,Z1527,Z1527⟩,(R u121 Z2976 121),Z5415⟩,⟨⟨(R Z827 u72 72),Z7023,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u104 (R u103 Z2042 103) 104),Z3269,(R Z5772 u36 36)⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z7159 u71 71),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u44 Z2447 44),(R (R (R Z4774 u8 8) u36 36) u72 72),Z6086⟩⟩,⟨⟨⟨(R (R (R Z322 u8 8) u39 39) u135 135),(R (R Z6739 u71 71) u99 99),(R (R (R Z322 u8 8) u39 39) u135 135),(R (R (R Z322 u8 8) u39 39) u135 135)⟩,⟨(R u91 Z1385 91),(R Z7457 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2815,(R Z5022 u42 42)⟩,⟨⟨Z687,(R Z6895 u71 71),Z687,Z687⟩,⟨Z1551,Z7719,Z1551,Z1551⟩,Z3074,Z5503⟩,⟨⟨Z913,(R (R Z7059 u71 71) u99 99),Z913,Z913⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z3288 u192 192),(R Z5803 u42 42)⟩,⟨⟨(R u85 Z1126 85),Z7301,(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2568,(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z6154 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6479,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1176 85),Z7347,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2649,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z548 91),(R Z6784 u99 99),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z7518,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2900,Z5171⟩,⟨⟨Z726,Z6942,Z726,Z726⟩,⟨Z1626,(R Z7833 u111 111),Z1626,Z1626⟩,Z3181,(R Z5713 u36 36)⟩,⟨⟨Z989,(R Z7089 u71 71),Z989,Z989⟩,(R (R (R Z2351 u38 38) u42 42) u174 174),Z3620,Z5863⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z6690,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R Z1253 u72 72),(R Z7391 u111 111),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2693,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6826,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1506,(R Z7566 u119 119),Z1506,Z1506⟩,(R u121 Z2940 121),Z5324⟩,⟨⟨(R Z800 u144 144),(R Z6987 u111 111),(R Z800 u144 144),(R Z800 u144 144)⟩,Z1654,Z3211,(R (R Z5755 u36 36) u42 42)⟩,⟨⟨Z1033,(R (R Z7123 u71 71) u111 111),Z1033,Z1033⟩,Z2398,(R (R (R Z4741 u8 8) u36 36) u72 72),Z6020⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6722 u99 99),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1354 u74 74),(R Z7429 u111 111),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R (R Z2778 u38 38) u182 182),Z4951⟩,⟨⟨Z675,Z6873,Z675,Z675⟩,⟨Z1533,(R Z7679 u111 111),Z1533,Z1533⟩,(R u121 Z2980 121),Z5432⟩,⟨⟨(R u65 Z859 65),(R Z7027 u111 111),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u104 (R (R Z2063 u72 72) u102 102) 104),Z3273,(R Z5779 u36 36)⟩,⟨⟨Z1108,(R (R Z7163 u71 71) u111 111),Z1108,Z1108⟩,(R u104 Z2476 104),(R (R Z4781 u8 8) u72 72),(R Z6094 u119 119)⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R Z6745 u71 71),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1390 91),(R Z7474 u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2829 u39 39) u183 183),(R Z5027 u42 42)⟩,⟨⟨Z691,(R (R Z6899 u71 71) u119 119),Z691,Z691⟩,⟨(R u27 Z1570 27),(R Z7724 u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z3101 u108 108),(R Z5544 u36 36)⟩,⟨⟨Z925,(R Z7065 u71 71),Z925,Z925⟩,(R u44 Z2229 44),Z3302,(R Z5812 u42 42)⟩,⟨⟨(R u85 Z1130 85),(R Z7305 u119 119),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2585,(R (R Z4843 u8 8) u72 72),(R Z6257 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1224 u8 8) u152 152),Z7352,(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,Z2656,(R (R (R Z4870 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z557 91),Z6790,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1475 85),(R Z7533 u99 99),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u104 Z2904 104),Z5187⟩,⟨⟨Z739,Z6953,Z739,Z739⟩,⟨Z1641,(R Z7838 u119 119),Z1641,Z1641⟩,Z3199,Z5734⟩,⟨⟨Z1008,(R (R Z7093 u71 71) u119 119),Z1008,Z1008⟩,Z2367,Z3840,Z5871⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z6698,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7397 u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u37 Z2703 37),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R Z640 u141 141),(R Z6834 u111 111),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1511,Z7642,Z1511,Z1511⟩,(R u121 Z2944 121),Z5366⟩,⟨⟨Z809,Z6991,Z809,Z809⟩,Z1658,(R Z3260 u111 111),(R (R Z5760 u36 36) u42 42)⟩,⟨⟨Z1038,(R Z7127 u71 71),Z1038,Z1038⟩,(R (R Z2406 u39 39) u175 175),(R (R Z4747 u8 8) u72 72),(R Z6031 u71 71)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z6728,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1358 u74 74),Z7438,(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2797,Z5011⟩,⟨⟨Z679,(R Z6879 u119 119),Z679,Z679⟩,⟨Z1538,(R Z7685 u119 119),Z1538,Z1538⟩,(R u57 (R u27 Z3014 27) 57),Z5463⟩,⟨⟨Z883,Z7031,Z883,Z883⟩,(R u121 Z2106 121),Z3277,(R Z5789 u42 42)⟩,⟨⟨Z1112,(R Z7167 u71 71),Z1112,Z1112⟩,(R u57 Z2499 57),(R (R Z4788 u8 8) u72 72),(R Z6110 u71 71)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z6765,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1398 27),(R Z7480 u111 111),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2861,Z5084⟩,⟨⟨Z705,Z6921,Z705,Z705⟩,⟨(R u91 Z1585 91),Z7729,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z3112 57),(R (R Z5608 u36 36) u42 42)⟩,⟨⟨Z931,(R Z7070 u71 71),Z931,Z931⟩,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z3315,Z5819⟩,⟨⟨Z1134,Z7314,Z1134,Z1134⟩,(R Z2591 u98 98),(R (R Z4852 u8 8) u72 72),(R Z6313 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6365 u99 99),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1139,(R Z7334 u99 99),Z1139,Z1139⟩,Z2606,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z6775,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1421 91),(R Z7503 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2870,Z5115⟩,⟨⟨Z713,(R Z6930 u119 119),Z713,Z713⟩,⟨(R u91 Z1596 91),(R Z7783 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z3167,Z5637⟩,⟨⟨(R u27 Z941 27),(R Z7078 u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z2284 37),Z3572,Z5848⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6587 u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1236,Z7384,Z1236,Z1236⟩,(R (R Z2673 u36 36) u180 180),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z6801 u111 111),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1496,Z7554,Z1496,Z1496⟩,(R u121 Z2932 121),(R Z5282 u42 42)⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R Z6973 u99 99),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,Z1647,Z3204,Z5747⟩,⟨⟨Z1025,(R (R Z7113 u71 71) u111 111),Z1025,Z1025⟩,(R (R Z2377 u102 102) u109 109),Z3874,Z5974⟩⟩,⟨⟨⟨Z187,Z6706,Z187,Z187⟩,⟨Z1307,(R Z7406 u111 111),Z1307,Z1307⟩,Z2764,Z4913⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6850 u99 99),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1518,(R (R Z7658 u99 99) u119 119),Z1518,Z1518⟩,(R u57 Z2953 57),(R Z5378 u36 36)⟩,⟨⟨Z822,(R (R Z7007 u99 99) u119 119),Z822,Z822⟩,(R (R (R Z1868 u98 98) u99 99) u108 108),Z3266,(R Z5767 u36 36)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R (R Z7143 u71 71) u99 99) u119 119),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u44 Z2441 44),(R (R Z4765 u8 8) u72 72),(R Z6082 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z6734 u71 71),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1381 91),Z7443,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2805 u102 102),(R Z5017 u36 36)⟩,⟨⟨(R u10 Z684 10),(R Z6887 u71 71),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1547,(R (R Z7703 u99 99) u119 119),Z1547,Z1547⟩,(R u44 Z3066 44),Z5494⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z7054 u71 71),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,(R u44 Z2171 44),Z3282,(R Z5796 u42 42)⟩,⟨⟨(R u85 Z1123 85),Z7293,(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2554,(R (R Z4806 u8 8) u72 72),(R Z6145 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6460 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1158,Z7340,Z1158,Z1158⟩,(R (R Z2645 u99 99) u119 119),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z541 91),Z6779,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),(R Z7513 u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u104 Z2897 104),(R Z5156 u36 36)⟩,⟨⟨(R Z722 u74 74),(R Z6937 u99 99),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1620,(R (R Z7788 u99 99) u111 111),Z1620,Z1620⟩,Z3176,Z5691⟩,⟨⟨(R u91 Z977 91),(R Z7083 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2329,Z3589,Z5860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6682 u111 111) u119 119),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1250 u72 72),(R Z7388 u111 111),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2687,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R Z612 u74 74),Z6823,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1503,(R (R Z7559 u111 111) u119 119),Z1503,Z1503⟩,(R u121 Z2937 121),Z5320⟩,⟨⟨Z777,(R Z6980 u119 119),Z777,Z777⟩,Z1651,Z3208,Z5751⟩,⟨⟨Z1029,(R Z7117 u71 71),Z1029,Z1029⟩,Z2388,(R (R Z4734 u8 8) u72 72),Z6014⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6716,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1329,Z7410,Z1329,Z1329⟩,(R (R Z2774 u38 38) u182 182),Z4946⟩,⟨⟨(R u10 Z672 10),Z6870,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1529,Z7675,Z1529,Z1529⟩,(R u121 Z2977 121),Z5417⟩,⟨⟨(R Z828 u72 72),Z7024,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u104 (R u103 Z2043 103) 104),Z3270,(R Z5773 u36 36)⟩,⟨⟨Z1095,(R Z7160 u71 71),Z1095,Z1095⟩,(R u44 Z2448 44),(R (R Z4776 u8 8) u72 72),Z6087⟩⟩,⟨⟨⟨(R (R (R Z323 u8 8) u39 39) u135 135),(R Z6742 u71 71),(R (R (R Z323 u8 8) u39 39) u135 135),(R (R (R Z323 u8 8) u39 39) u135 135)⟩,⟨(R u91 Z1387 91),(R Z7458 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2817,(R Z5023 u42 42)⟩,⟨⟨(R u10 Z688 10),(R (R Z6896 u71 71) u111 111),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1552,(R Z7721 u119 119),Z1552,Z1552⟩,Z3096,Z5505⟩,⟨⟨Z918,(R Z7062 u71 71),Z918,Z918⟩,(R (R Z2219 u108 108) u111 111),(R Z3289 u192 192),(R Z5804 u42 42)⟩,⟨⟨(R u85 Z1127 85),(R Z7302 u111 111),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2574,(R (R (R Z4817 u8 8) u42 42) u72 72),(R Z6156 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6497 u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1199 u71 71) u119 119),(R Z7348 u111 111),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,Z2651,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z550 91),Z6787,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z7519,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u104 Z2901 104),Z5177⟩,⟨⟨Z728,Z6943,Z728,Z728⟩,⟨Z1629,(R Z7834 u111 111),Z1629,Z1629⟩,Z3186,(R Z5714 u36 36)⟩,⟨⟨Z1001,(R (R Z7090 u71 71) u111 111),Z1001,Z1001⟩,(R (R Z2353 u38 38) u174 174),Z3739,Z5865⟩⟩,⟨⟨⟨Z141,(R Z6694 u119 119),Z141,Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7392,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2696,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6827 u119 119),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1507,(R Z7634 u99 99),Z1507,Z1507⟩,(R u121 Z2941 121),Z5325⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z6988,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,Z1655,Z3219,(R (R Z5756 u36 36) u42 42)⟩,⟨⟨Z1034,(R Z7124 u71 71),Z1034,Z1034⟩,Z2401,(R (R (R Z4742 u8 8) u42 42) u72 72),(R Z6022 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6725,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1355,Z7430,Z1355,Z1355⟩,(R (R Z2779 u38 38) u182 182),(R Z4956 u36 36)⟩,⟨⟨(R u10 Z676 10),(R Z6875 u111 111),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1534,(R (R Z7680 u111 111) u119 119),Z1534,Z1534⟩,(R u121 Z2981 121),(R Z5433 u36 36)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7028 u111 111),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R (R Z2086 u33 33) u42 42) u169 169),Z3274,(R Z5780 u36 36)⟩,⟨⟨Z1109,(R (R Z7164 u71 71) u111 111),Z1109,Z1109⟩,Z2477,(R (R Z4782 u8 8) u72 72),(R Z6096 u119 119)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z6746 u71 71) u119 119),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1391 91),Z7475,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2830 u39 39) u183 183),(R Z5028 u42 42)⟩,⟨⟨Z699,(R Z6900 u71 71),Z699,Z699⟩,⟨(R u27 Z1572 27),(R (R Z7725 u111 111) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z3102 u108 108),Z5587⟩,⟨⟨Z928,(R (R Z7066 u71 71) u119 119),Z928,Z928⟩,(R u44 Z2230 44),Z3303,(R Z5813 u42 42)⟩,⟨⟨(R u85 Z1131 85),Z7308,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2588 u98 98),(R (R Z4846 u8 8) u72 72),(R Z6276 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6577 u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1225 u8 8) u152 152),(R Z7364 u99 99),(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,Z2662,(R (R (R Z4873 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z558 91),Z6794,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1476,(R Z7535 u99 99),Z1476,Z1476⟩,(R u104 Z2905 104),Z5193⟩,⟨⟨Z742,(R Z6954 u111 111),Z742,Z742⟩,⟨Z1642,(R Z7840 u119 119),Z1642,Z1642⟩,Z3200,Z5735⟩,⟨⟨Z1011,(R Z7094 u71 71),Z1011,Z1011⟩,Z2368,Z3841,Z5954⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z6699,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7399,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u37 Z2712 37),Z4907⟩,⟨⟨(R Z643 u141 141),Z6835,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1512,(R Z7654 u99 99),Z1512,Z1512⟩,(R u121 Z2945 121),Z5370⟩,⟨⟨Z810,(R Z7003 u99 99),Z810,Z810⟩,(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163),(R (R Z3262 u111 111) u119 119),(R Z5761 u36 36)⟩,⟨⟨Z1039,(R (R Z7139 u71 71) u99 99),Z1039,Z1039⟩,Z2435,(R (R Z4757 u8 8) u72 72),(R Z6032 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R Z6729 u119 119),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u27 Z1377 27),(R Z7439 u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2800 u102 102) u117 117),(R (R Z5012 u36 36) u42 42)⟩,⟨⟨Z680,Z6880,Z680,Z680⟩,⟨Z1539,(R Z7699 u99 99),Z1539,Z1539⟩,(R u121 (R u91 Z3029 91) 121),(R Z5467 u36 36)⟩,⟨⟨Z884,Z7033,Z884,Z884⟩,(R (R Z2164 u98 98) u108 108),Z3278,(R Z5790 u42 42)⟩,⟨⟨Z1113,(R (R Z7168 u71 71) u119 119),Z1113,Z1113⟩,(R u121 Z2516 121),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z6112 u71 71)⟩⟩,⟨⟨⟨(R u10 Z460 10),Z6767,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1401 27),(R (R Z7481 u111 111) u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2863,Z5085⟩,⟨⟨Z706,(R Z6923 u99 99),Z706,Z706⟩,⟨(R u91 Z1586 91),(R Z7730 u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z3132 121),Z5628⟩,⟨⟨Z932,(R Z7071 u71 71),Z932,Z932⟩,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z3316,Z5822⟩,⟨⟨Z1135,(R Z7315 u111 111),Z1135,Z1135⟩,(R Z2592 u98 98),(R (R Z4853 u8 8) u72 72),Z6338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1140,Z7337,Z1140,Z1140⟩,Z2613,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z6776,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1422 91),Z7506,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2872,Z5116⟩,⟨⟨Z717,Z6931,Z717,Z717⟩,⟨(R u91 Z1597 91),(R Z7784 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3172,Z5641⟩,⟨⟨(R u91 Z967 91),(R Z7079 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z2285 37),Z3574,Z5849⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6594 u99 99) u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1240,Z7385,Z1240,Z1240⟩,Z2678,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),Z6803,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1500,(R Z7555 u119 119),Z1500,Z1500⟩,(R u121 Z2933 121),Z5294⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z6976,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,Z1648,Z3205,Z5748⟩,⟨⟨Z1026,(R Z7114 u71 71),Z1026,Z1026⟩,(R (R Z2379 u102 102) u109 109),Z3875,Z5976⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6710 u119 119),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u10 Z1321 10),Z7407,(R u10 Z1321 10),(R u10 Z1321 10)⟩,Z2766,Z4914⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6853 u99 99),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1520,(R Z7659 u99 99),Z1520,Z1520⟩,(R u121 Z2973 121),(R Z5379 u36 36)⟩,⟨⟨(R Z824 u72 72),(R Z7008 u99 99),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 Z1885 37),Z3267,(R Z5770 u36 36)⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z7144 u71 71) u99 99),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u44 Z2442 44),(R (R Z4766 u8 8) u72 72),(R Z6084 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z6736 u71 71),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1383 91),(R Z7455 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2811,(R Z5018 u36 36)⟩,⟨⟨Z685,(R Z6889 u71 71),Z685,Z685⟩,⟨Z1548,(R Z7704 u99 99),Z1548,Z1548⟩,(R u44 Z3069 44),Z5496⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z7056 u71 71),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,(R u44 Z2172 44),Z3283,(R Z5798 u42 42)⟩,⟨⟨(R u85 Z1124 85),Z7295,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u34 Z2557 34),(R (R Z4807 u8 8) u72 72),(R Z6146 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6476 u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u21 21),(R Z7341 u119 119),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R (R Z2646 u99 99) u119 119),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z544 91),Z6781,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z7516,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2898,(R Z5160 u42 42)⟩,⟨⟨(R Z723 u74 74),Z6940,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1621,(R Z7791 u99 99),Z1621,Z1621⟩,Z3178,Z5696⟩,⟨⟨(R u91 Z979 91),(R Z7084 u71 71),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2345,Z3596,Z5861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6686 u111 111),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1251 u72 72),(R Z7389 u111 111),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2688,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z6824 u111 111),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1504,(R Z7562 u119 119),Z1504,Z1504⟩,(R u121 Z2938 121),Z5321⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z6983 u99 99),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,Z1652,Z3209,(R (R Z5753 u36 36) u42 42)⟩,⟨⟨Z1030,(R (R Z7119 u71 71) u99 99),Z1030,Z1030⟩,Z2389,(R (R Z4735 u8 8) u72 72),Z6016⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6719,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1344,(R Z7425 u99 99),Z1344,Z1344⟩,(R (R Z2776 u38 38) u182 182),Z4947⟩,⟨⟨Z673,Z6871,Z673,Z673⟩,⟨Z1530,(R Z7676 u119 119),Z1530,Z1530⟩,(R u121 Z2978 121),Z5425⟩,⟨⟨(R Z829 u72 72),(R Z7025 u119 119),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u104 (R u103 Z2045 103) 104),Z3271,(R Z5774 u36 36)⟩,⟨⟨Z1106,(R (R Z7161 u71 71) u119 119),Z1106,Z1106⟩,(R u44 Z2454 44),(R (R Z4777 u8 8) u72 72),Z6088⟩⟩,⟨⟨⟨(R (R (R Z324 u8 8) u39 39) u135 135),(R (R Z6743 u71 71) u111 111),(R (R (R Z324 u8 8) u39 39) u135 135),(R (R (R Z324 u8 8) u39 39) u135 135)⟩,⟨(R u91 Z1388 91),(R (R Z7459 u99 99) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2824,(R Z5025 u42 42)⟩,⟨⟨(R u10 Z689 10),(R Z6897 u71 71),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1560 27),Z7722,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z3099 u108 108),Z5507⟩,⟨⟨Z920,(R (R Z7063 u71 71) u111 111),Z920,Z920⟩,(R (R Z2220 u99 99) u108 108),Z3291,(R Z5805 u42 42)⟩,⟨⟨(R u85 Z1128 85),Z7303,(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2580,(R (R (R Z4840 u8 8) u42 42) u72 72),(R (R Z6162 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6518,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,Z7349,Z1201,Z1201⟩,Z2652,(R (R (R Z4868 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z554 91),(R Z6788 u111 111),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z7520 u119 119),Z1447,Z1447⟩,(R u104 Z2902 104),Z5183⟩,⟨⟨Z732,Z6945,Z732,Z732⟩,⟨Z1635,(R (R Z7835 u111 111) u119 119),Z1635,Z1635⟩,Z3192,Z5731⟩,⟨⟨Z1002,(R Z7091 u71 71),Z1002,Z1002⟩,(R (R (R Z2354 u38 38) u42 42) u174 174),Z3763,Z5869⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z6696 u119 119),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7395 u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2698,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z621,(R Z6830 u99 99),Z621,Z621⟩,⟨Z1508,(R Z7638 u111 111),Z1508,Z1508⟩,(R u121 Z2942 121),Z5326⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z6989,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,Z1656,(R (R Z3258 u111 111) u119 119),(R (R Z5757 u36 36) u42 42)⟩,⟨⟨Z1035,(R Z7125 u71 71),Z1035,Z1035⟩,(R (R Z2403 u39 39) u175 175),(R (R Z4744 u8 8) u72 72),(R Z6029 u71 71)⟩⟩,⟨⟨⟨Z247,(R Z6726 u111 111),Z247,Z247⟩,⟨(R Z1356 u74 74),Z7431,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2790,(R Z4957 u42 42)⟩,⟨⟨(R u10 Z677 10),(R (R Z6876 u111 111) u119 119),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1536,(R Z7681 u111 111),Z1536,Z1536⟩,(R u121 Z2982 121),Z5443⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7029 u111 111) u119 119),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u121 Z2093 121),Z3275,(R Z5783 u36 36)⟩,⟨⟨Z1110,(R (R (R Z7165 u71 71) u111 111) u119 119),Z1110,Z1110⟩,(R u104 Z2481 104),(R (R Z4783 u8 8) u72 72),(R Z6105 u71 71)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z6747 u71 71),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z7476,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2859,(R Z5079 u42 42)⟩,⟨⟨Z700,Z6917,Z700,Z700⟩,⟨(R u91 Z1580 91),(R Z7726 u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z3103 u108 108),Z5591⟩,⟨⟨Z929,(R Z7067 u71 71),Z929,Z929⟩,(R u44 Z2233 44),Z3309,(R Z5814 u42 42)⟩,⟨⟨Z1132,Z7309,Z1132,Z1132⟩,Z2589,(R (R Z4847 u8 8) u72 72),Z6293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6578 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1227 u8 8) u152 152),(R (R Z7365 u99 99) u111 111),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,Z2665,(R (R (R Z4874 u8 8) u42 42) u72 72)⟩,⟨⟨Z565,Z6795,Z565,Z565⟩,⟨(R u85 Z1481 85),(R Z7536 u99 99),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u57 Z2929 57),(R Z5199 u42 42)⟩,⟨⟨Z744,Z6955,Z744,Z744⟩,⟨Z1643,Z7841,Z1643,Z1643⟩,Z3201,Z5736⟩,⟨⟨Z1016,(R Z7107 u71 71),Z1016,Z1016⟩,Z2371,Z3859,(R Z5957 u71 71)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z6700,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7400,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u37 Z2714 37),Z4908⟩,⟨⟨Z647,Z6836,Z647,Z647⟩,⟨Z1513,(R (R Z7655 u99 99) u111 111),Z1513,Z1513⟩,Z2946,Z5372⟩,⟨⟨Z815,(R (R Z7004 u99 99) u111 111),Z815,Z815⟩,(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),(R (R Z3263 u111 111) u119 119),(R Z5764 u36 36)⟩,⟨⟨Z1041,(R (R (R Z7140 u71 71) u99 99) u111 111),Z1041,Z1041⟩,(R u44 Z2436 44),(R (R (R Z4758 u8 8) u36 36) u72 72),Z6042⟩⟩,⟨⟨⟨Z290,Z6730,Z290,Z290⟩,⟨(R u91 Z1378 91),Z7440,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2802 u102 102) u117 117),(R Z5013 u36 36)⟩,⟨⟨Z681,(R Z6881 u119 119),Z681,Z681⟩,⟨Z1541,(R (R Z7700 u99 99) u111 111),Z1541,Z1541⟩,(R u121 (R u91 Z3038 91) 121),Z5490⟩,⟨⟨Z894,(R Z7034 u119 119),Z894,Z894⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3279,(R Z5792 u42 42)⟩,⟨⟨Z1114,(R Z7169 u71 71),Z1114,Z1114⟩,(R u121 Z2529 121),(R (R Z4793 u8 8) u72 72),(R Z6121 u71 71)⟩⟩,⟨⟨⟨(R u10 Z471 10),Z6768,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1402 27),Z7483,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2864,Z5089⟩,⟨⟨Z707,Z6926,Z707,Z707⟩,⟨(R u91 Z1590 91),Z7731,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z3138 121),Z5631⟩,⟨⟨Z933,(R (R Z7073 u71 71) u99 99),Z933,Z933⟩,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z3508,Z5840⟩,⟨⟨Z1136,Z7317,Z1136,Z1136⟩,(R Z2593 u98 98),(R (R Z4855 u8 8) u72 72),Z6346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6394 u119 119),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1141,(R Z7338 u111 111),Z1141,Z1141⟩,(R (R Z2641 u99 99) u119 119),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z6777 u119 119),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1423 91),(R Z7507 u111 111),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2877,Z5127⟩,⟨⟨(R Z719 u74 74),Z6934,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1598 91),(R (R Z7785 u99 99) u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3173,Z5656⟩,⟨⟨(R u91 Z971 91),(R (R Z7080 u71 71) u119 119),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z2291 37),Z3575,Z5850⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6654 u111 111),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1242,(R Z7386 u119 119),Z1242,Z1242⟩,Z2684,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z596,(R Z6804 u119 119),Z596,Z596⟩,⟨Z1501,Z7556,Z1501,Z1501⟩,(R u121 Z2934 121),Z5314⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R Z6977 u111 111),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,Z1649,Z3206,Z5749⟩,⟨⟨Z1027,(R Z7115 u71 71),Z1027,Z1027⟩,(R (R Z2380 u102 102) u109 109),Z3879,(R Z5994 u99 99)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6713 u71 71),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u10 Z1324 10),Z7408,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2768,Z4918⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6854 u99 99) u119 119),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1521 u158 158),(R Z7673 u111 111),(R Z1521 u158 158),(R Z1521 u158 158)⟩,(R u121 Z2974 121),Z5401⟩,⟨⟨(R Z825 u72 72),(R Z7022 u111 111),(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39) u165 165),Z3268,(R Z5771 u36 36)⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z7158 u71 71) u111 111),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,Z2445,(R (R Z4773 u8 8) u72 72),Z6085⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6737 u71 71),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1384 91),(R (R Z7456 u99 99) u111 111),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2813,(R Z5021 u42 42)⟩,⟨⟨Z686,(R (R Z6892 u71 71) u99 99),Z686,Z686⟩,⟨Z1550,(R Z7718 u111 111),Z1550,Z1550⟩,(R u44 Z3072 44),Z5498⟩,⟨⟨Z911,(R Z7057 u71 71),Z911,Z911⟩,(R u44 Z2175 44),Z3284,(R Z5799 u42 42)⟩,⟨⟨(R u85 Z1125 85),(R Z7298 u99 99),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u34 Z2560 34),(R (R Z4809 u8 8) u72 72),(R Z6148 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6477,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1175 85),(R Z7344 u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2647,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z546 91),Z6782,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),(R Z7517 u111 111),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u104 Z2899 104),(R Z5162 u42 42)⟩,⟨⟨Z724,(R Z6941 u111 111),Z724,Z724⟩,⟨Z1622,(R (R Z7794 u99 99) u119 119),Z1622,Z1622⟩,Z3180,(R (R Z5708 u36 36) u42 42)⟩,⟨⟨(R u91 Z980 91),(R (R Z7086 u71 71) u99 99),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R (R Z2350 u38 38) u42 42) u174 174),Z3619,Z5862⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6688 u111 111),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1252 u72 72),(R (R Z7390 u111 111) u119 119),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2689,(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6825,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1505,Z7563,Z1505,Z1505⟩,(R u121 Z2939 121),Z5323⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z6986,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,Z1653,Z3210,(R (R Z5754 u36 36) u42 42)⟩,⟨⟨Z1031,(R Z7122 u71 71),Z1031,Z1031⟩,Z2392,(R (R Z4736 u8 8) u72 72),Z6018⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6720,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1351,Z7428,Z1351,Z1351⟩,(R (R Z2777 u38 38) u182 182),Z4948⟩,⟨⟨Z674,(R Z6872 u119 119),Z674,Z674⟩,⟨Z1532,(R Z7678 u111 111),Z1532,Z1532⟩,(R u121 Z2979 121),Z5431⟩,⟨⟨Z830,Z7026,Z830,Z830⟩,(R u104 Z2054 104),Z3272,(R Z5776 u36 36)⟩,⟨⟨Z1107,(R Z7162 u71 71),Z1107,Z1107⟩,(R u104 Z2475 104),(R (R Z4778 u8 8) u72 72),Z6090⟩⟩,⟨⟨⟨(R (R Z326 u39 39) u135 135),(R Z6744 u71 71),(R (R Z326 u39 39) u135 135),(R (R Z326 u39 39) u135 135)⟩,⟨(R u91 Z1389 91),(R Z7460 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2827 u39 39) u183 183),(R Z5026 u42 42)⟩,⟨⟨(R u10 Z690 10),(R Z6898 u71 71),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1565 27),(R Z7723 u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z3100,Z5513⟩,⟨⟨Z924,(R Z7064 u71 71),Z924,Z924⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3294,(R Z5811 u42 42)⟩,⟨⟨(R u85 Z1129 85),Z7304,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2582,(R (R Z4842 u8 8) u72 72),(R Z6166 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6529,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1202,(R Z7351 u119 119),Z1202,Z1202⟩,Z2654,(R (R (R Z4869 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z555 91),Z6789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1470,Z7521,Z1470,Z1470⟩,Z2903,Z5184⟩,⟨⟨Z733,(R Z6950 u99 99),Z733,Z733⟩,⟨Z1640,Z7837,Z1640,Z1640⟩,Z3198,Z5732⟩,⟨⟨Z1005,(R Z7092 u71 71),Z1005,Z1005⟩,(R (R (R Z2355 u38 38) u42 42) u174 174),Z3835,Z5870⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z6697,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7396,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2699,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z622,Z6833,Z622,Z622⟩,⟨Z1510,Z7640,Z1510,Z1510⟩,(R u121 Z2943 121),(R Z5354 u42 42)⟩,⟨⟨Z804,(R Z6990 u119 119),Z804,Z804⟩,Z1657,(R Z3259 u119 119),(R (R Z5758 u36 36) u42 42)⟩,⟨⟨Z1036,(R (R Z7126 u71 71) u119 119),Z1036,Z1036⟩,(R (R Z2404 u39 39) u175 175),(R (R Z4745 u8 8) u72 72),(R Z6030 u71 71)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z6727,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1357 u74 74),(R Z7435 u99 99),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2794,Z4960⟩,⟨⟨(R u10 Z678 10),Z6878,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1537,Z7682,Z1537,Z1537⟩,(R u57 (R u27 Z3003 27) 57),Z5458⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z7030 u111 111),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u121 Z2100 121),Z3276,(R Z5785 u36 36)⟩,⟨⟨Z1111,(R (R Z7166 u71 71) u111 111),Z1111,Z1111⟩,(R (R Z2484 u108 108) u111 111),(R (R Z4784 u8 8) u72 72),(R Z6109 u71 71)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),(R Z7479 u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2860,Z5083⟩,⟨⟨Z701,Z6920,Z701,Z701⟩,⟨(R u91 Z1584 91),Z7727,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z3106 57),Z5601⟩,⟨⟨Z930,(R Z7068 u71 71),Z930,Z930⟩,(R u44 Z2242 44),Z3314,Z5817⟩,⟨⟨Z1133,(R Z7311 u99 99),Z1133,Z1133⟩,(R Z2590 u98 98),(R (R (R Z4850 u8 8) u42 42) u72 72),Z6308⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z6582 u99 99) u111 111),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1232,(R Z7367 u99 99),Z1232,Z1232⟩,(R (R Z2668 u36 36) u180 180),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R u10 Z576 10),(R Z6797 u99 99),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u85 Z1487 85),(R Z7552 u111 111),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u121 Z2930 121),Z5211⟩,⟨⟨Z751,Z6956,Z751,Z751⟩,⟨Z1644,(R (R Z7846 u111 111) u119 119),Z1644,Z1644⟩,Z3202,Z5737⟩,⟨⟨Z1018,(R (R Z7109 u71 71) u99 99),Z1018,Z1018⟩,Z2374,Z3861,(R Z5959 u71 71)⟩⟩,⟨⟨⟨Z176,(R Z6702 u119 119),Z176,Z176⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7402 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2753,Z4910⟩,⟨⟨(R Z665 u69 69),(R Z6837 u119 119),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1514,(R Z7656 u99 99),Z1514,Z1514⟩,(R u57 Z2947 57),(R Z5376 u36 36)⟩,⟨⟨Z816,(R Z7005 u99 99),Z816,Z816⟩,(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),Z3264,(R Z5765 u36 36)⟩,⟨⟨(R u85 Z1070 85),(R (R Z7141 u71 71) u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2438,(R (R (R Z4759 u8 8) u42 42) u72 72),(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6732 u71 71),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),Z7441,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2803 u102 102) u117 117),(R Z5014 u36 36)⟩,⟨⟨(R u10 Z682 10),(R Z6883 u119 119),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1544,(R Z7701 u99 99),Z1544,Z1544⟩,(R u121 (R u91 Z3040 91) 121),Z5491⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z7036 u119 119),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3280,(R Z5793 u42 42)⟩,⟨⟨Z1115,(R (R Z7170 u71 71) u119 119),Z1115,Z1115⟩,Z2541,(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z6125 u71 71)⟩⟩,⟨⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z6773,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u27 Z1403 27),Z7487,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2866,Z5090⟩,⟨⟨Z711,(R Z6927 u111 111),Z711,Z711⟩,⟨(R u91 Z1591 91),(R Z7732 u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z3144 121),Z5635⟩,⟨⟨Z934,(R Z7076 u71 71),Z934,Z934⟩,(R u37 Z2278 37),Z3539,Z5841⟩,⟨⟨Z1137,(R Z7318 u119 119),Z1137,Z1137⟩,Z2600,(R (R Z4856 u8 8) u72 72),Z6353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17755 ok17755)
