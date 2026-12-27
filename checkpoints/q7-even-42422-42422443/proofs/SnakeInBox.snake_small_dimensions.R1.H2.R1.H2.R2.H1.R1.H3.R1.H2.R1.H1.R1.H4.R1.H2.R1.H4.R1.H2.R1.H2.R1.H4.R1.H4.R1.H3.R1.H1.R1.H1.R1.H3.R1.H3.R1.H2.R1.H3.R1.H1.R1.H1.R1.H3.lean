import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 105564659515436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 1062926485121556492) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 9445723845626832846880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 900812294652502150) (lf 3342687) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416781) (lf 8264852997332330070040) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 8190984947447971807240) (lf 6107619411) (lf 6107619411)) (node (lf 70926084153393) (lf 140753058660456) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101165338640520) (lf 17047249022) (lf 101165338640520) (lf 101165338640520)) (node (lf 105564995944616) (lf 774711502401011752) (lf 105564995944616) (lf 105564995944616)) (node (lf 9224371956933029675162) (lf 8117288045344570212364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056315)) (node (node (lf 7010483411371519295630) (lf 1035945575126450262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953542813) (lf 117661166862422) (lf 12953542813) (lf 12953542813)) (node (lf 8657838173) (lf 129751902421006) (lf 8657838173) (lf 8657838173)) (lf 70926889525313))) (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 10737836064) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915945) (lf 129753378816036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593097067773902854) (lf 3482023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906250925) (lf 109961364242456) (lf 15906250925) (lf 15906250925)) (node (lf 14765695186) (lf 8117306057544056471560) (lf 14765695186) (lf 14765695186)) (node (lf 2056419) (lf 9445732885811436437596) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952629915) (lf 1116999920441557020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 954855487496159272) (lf 516153) (lf 516153)) (node (lf 139103322218709) (lf 108861046964236) (lf 139103322218709) (lf 139103322218709)) (lf 70926889558109)) (node (node (lf 53330676293657) (lf 1135043458626453624) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980025501) (lf 8412724220483030745172) (lf 16980025501) (lf 16980025501)) (node (lf 123709890896033) (lf 8707601877799440515098) (lf 123709890896033) (lf 123709890896033)) (lf 141304224751809))) (node (node (node (lf 1543577607) (lf 3522881) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 16644636792) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679555) (lf 16577331248) (lf 1679555) (lf 1679555)) (node (lf 62129722712109) (lf 129754184122416) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3557007385) (lf 3416479) (lf 3557007385) (lf 3557007385)) (node (lf 12819243183) (lf 8264898035527627112476) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 8191291192222633558024) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114405)) (node (node (lf 121506840682651) (lf 1026927928967725100) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361316282518) (lf 9372080988917983051816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 8191345237617185357836) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17249050861)) (node (node (lf 1008894837821505688) (lf 138548666662936) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (node (lf 59930430972003) (lf 8191291202118238208026) (lf 59930430972003) (lf 59930430972003)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3195219) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 138553498501216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989263) (lf 16577822828) (lf 6375989263) (lf 6375989263)) (node (lf 138554371571884) (lf 127556637229126) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (node (lf 35737416605737) (lf 9298167905236374257692) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248956272664) (lf 8190993956846249820172) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2023655)) (node (node (lf 86441664369572614550798358) (lf 1026927930309902400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 1144024268998164538) (lf 12953526425) (lf 12953526425)) (node (lf 1008928926708973726) (lf 87970459942926) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881521099733975230)) (node (node (lf 55528894341157) (lf 117658348077086) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705503264) (lf 806222408020246540) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1099008066820260004) (lf 8191147090228696973344) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178773)))) (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 125355869110316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 806232303759261710) (lf 1859779) (lf 1859779)) (node (lf 66527500754985) (lf 9445777888822361391136) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 221195) (lf 3539301) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 8264898033328603856920) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 78074452492296) (lf 14295916691) (lf 14295916691)) (node (lf 13577380161132188991536) (lf 8560280150977884684358) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 85231410240267290920763402) (lf 954870333587488792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 417811) (lf 810740299420041256) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 9445453618654073847820) (lf 68725987057693) (lf 68725987057693)) (lf 8523833403)) (node (node (lf 8191210140627843072142) (lf 1117015865977405536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980074677) (lf 1135030264822464608) (lf 16980074677) (lf 16980074677)) (node (lf 70925010313249) (lf 8191246159524894654478) (lf 70925010313249) (lf 70925010313249)) (lf 70926620958785))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 116561118134336) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 936847139521822752) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 8117504231320823922724) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10604372102) (lf 3424627) (lf 10604372102) (lf 10604372102)) (node (lf 130303739076749) (lf 9150539907251877609496) (lf 130303739076749) (lf 130303739076749)) (node (lf 16376365269) (lf 7674638242969750470664) (lf 16376365269) (lf 16376365269)) (node (lf 1859763) (lf 9445795942803289505896) (lf 1859763) (lf 1859763))) (node (node (lf 2214830107) (lf 878300894658461736) (lf 2214830107) (lf 2214830107)) (node (lf 1515699) (lf 8412724196293774934056) (lf 1515699) (lf 1515699)) (node (lf 139103053717709) (lf 127552744914956) (lf 139103053717709) (lf 139103053717709)) (lf 14020102025499227553884)) (node (node (lf 10625756967207516225564) (lf 86871619387416) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1135012671697354908) (lf 9371954912317672259668) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1013431976714698912) (lf 8707655920994969059354) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9482770506747171569856))) (node (node (node (lf 2617368583) (lf 3227975) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 125358553464916) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832771277) (lf 16577511494) (lf 14832771277) (lf 14832771277)) (node (lf 62129722662957) (lf 8191246178216592326704) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10182836931263069306884) (lf 3383707) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12819226767) (lf 8412490002516081475612) (lf 12819226767) (lf 12819226767)) (node (lf 8120885333) (lf 8707854069482969071624) (lf 8120885333) (lf 8120885333)) (lf 16980549845)) (node (node (lf 10805813389) (lf 1026927929504596020) (lf 10805813389) (lf 10805813389)) (node (lf 8120639541) (lf 8412670155297269645356) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 8560289126291302236172) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 16980549853)) (node (node (lf 1008911880453062808) (lf 94568469331996) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 1135043453861691504) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483045) (lf 8707854079378573721626) (lf 64328477483045) (lf 64328477483045)) (lf 3178765))) (node (node (node (lf 1188972292462395396) (lf 3277145) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8560118009301034107016) (lf 16643981424) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 184724396580942) (lf 1062958375723958342) (lf 184724396580942) (lf 184724396580942)) (node (lf 17047535790) (lf 122059750096976) (lf 17047535790) (lf 17047535790))) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914795126824) (lf 9298275991627431346204) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8255152219) (lf 5903651734897633214476) (lf 8255152219) (lf 8255152219)) (lf 8658034793)) (node (node (lf 105014166282395) (lf 1135014321366990912) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622809) (lf 1117002671636545600) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 7305649321597894688782) (lf 1843297) (lf 1843297)) (lf 70927023841377)) (node (node (lf 95119098552483) (lf 136350046027806) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 792710503654096908) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 114359947362336) (lf 57731273252903) (lf 57731273252903)) (lf 3326229)))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 139649520484396) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 16577052686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642281) (lf 8117360116132747804708) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1206988891270258698) (lf 3228009) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906218149) (lf 9150359763266782461976) (lf 15906218149) (lf 15906218149)) (node (lf 8043744303020015894674) (lf 9445372551661757775880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007667) (lf 9445777909713082318918) (lf 1007667) (lf 1007667))) (node (node (lf 85232590957989897410068490) (lf 1116999920173121560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1466515) (lf 954873083440300072) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 7674584201973245181964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816731)) (node (node (lf 35736342749213) (lf 1117018065000661092) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953493677) (lf 1117018065336205412) (lf 12953493677) (lf 12953493677)) (node (lf 70925010214945) (lf 8707863079980758712334) (lf 70925010214945) (lf 70925010214945)) (lf 116061638501487749844697152))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 136352327729216) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839325832) (lf 1062947929088426016) (lf 127556839325832) (lf 127556839325832)) (node (lf 1049465172316979368) (lf 9445723847825856102436) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 11142112670088899641358) (lf 9371909843336049639448) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376054855) (lf 108860778528776) (lf 6376054855) (lf 6376054855)) (lf 8389599349)) (node (node (lf 6241361947) (lf 1026927928699289640) (lf 6241361947) (lf 6241361947)) (node (lf 2023609) (lf 8486529186987256873000) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811278492) (lf 8117459182130410602508) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249050875)) (node (node (lf 123705863954589) (lf 102264782405656) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 1135023662652325972) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 122056126218266) (lf 6913040483) (lf 6913040483)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 139652204838996) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 14765416540) (lf 14832738445) (lf 14832738445)) (node (lf 13429788193594314407980) (lf 8560226095687728234544) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10182981059645553180676) (lf 13087473688) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819226767) (lf 954873082634993692) (lf 12819226767) (lf 12819226767)) (node (lf 8120885273) (lf 5682236762817187397644) (lf 8120885273) (lf 8120885273)) (lf 16443416757)) (node (node (lf 990879889489084556) (lf 1135014320561684532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825541145) (lf 9150593961442522431532) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 9445777877827245113356) (lf 140202833862871) (lf 140202833862871)) (lf 14093889002893577470014)) (node (node (lf 1351843) (lf 116558702215196) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1112466082901360648) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 90170691190816) (lf 130307497681061) (lf 130307497681061)) (lf 3293453))) (node (node (node (lf 110512261111943) (lf 3244381) (lf 110512261111943) (lf 110512261111943)) (node (lf 102266259734690) (lf 139654620758136) (lf 102266259734690) (lf 102266259734690)) (node (lf 184725470445649) (lf 1062977067421630568) (lf 184725470445649) (lf 184725470445649)) (node (lf 17047535790) (lf 122060555403356) (lf 17047535790) (lf 17047535790))) (node (node (lf 270361) (lf 15033983072) (lf 270361) (lf 270361)) (node (lf 97318524526761) (lf 774706004842872862) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853203) (lf 8117261023746805940236) (lf 14832853203) (lf 14832853203)) (lf 141303956283577)) (node (node (lf 105014166282383) (lf 138551888470140) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104751532957909018) (lf 1116998268758130752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051105) (lf 96766553096206) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808577)) (node (node (lf 99517413531813) (lf 95668786282536) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559289) (lf 16577036300) (lf 17248559289) (lf 17248559289)) (node (lf 15638257863) (lf 129753110380576) (lf 15638257863) (lf 15638257863)) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 116560312827956) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044231) (lf 10335739930) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835916005) (lf 114360215797796) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112161729912964) (lf 3309933) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879686309) (lf 954873082366558232) (lf 11879686309) (lf 11879686309)) (node (lf 6241820755) (lf 87970057289736) (lf 6241820755) (lf 6241820755)) (node (lf 2007267) (lf 9445723872015111913552) (lf 2007267) (lf 2007267))) (node (node (lf 120409073885339) (lf 954870333855924252) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622757) (lf 109962437984296) (lf 12416622757) (lf 12416622757)) (node (lf 139103322218715) (lf 7674638245168773726220) (lf 139103322218715) (lf 139103322218715)) (lf 2072701)) (node (node (lf 53330676293663) (lf 1135033563021803622) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980123821) (lf 139651399532656) (lf 16980123821) (lf 16980123821)) (node (lf 141302345490641) (lf 90170288537626) (lf 141302345490641) (lf 141302345490641)) (lf 141304358969569))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826474012186542088) (lf 14362935382) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876623) (lf 990882084149420068) (lf 876623) (lf 876623)) (node (lf 8255283307) (lf 114361021104176) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 11879702671) (lf 7084261378811794538524) (lf 11879702671) (lf 11879702671)) (node (lf 118211661586583) (lf 127552476479496) (lf 118211661586583) (lf 118211661586583)) (lf 8389566565)) (node (node (lf 51129505521677) (lf 1116999921246863400) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 9150620980841263448104) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 8191291194421656813580) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719085)) (node (node (lf 123705863938201) (lf 117657945423896) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341791) (lf 1117015860944175200) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 7674737332057157451802) (lf 15369789603) (lf 15369789603)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 128105521225897) (lf 139652339056726) (lf 128105521225897) (lf 128105521225897)) (node (lf 6376005711) (lf 16577708126) (lf 6376005711) (lf 6376005711)) (node (lf 130307497500845) (lf 8707854091473201627184) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 13087604776) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688749) (lf 954848890426392604) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967193) (lf 78074720927756) (lf 8120967193) (lf 8120967193)) (lf 974951)) (node (node (lf 18144022421519) (lf 109964250579008) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622761) (lf 1008916279774150708) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 7674539167076483022862) (lf 122610245099679) (lf 122610245099679)) (lf 17249067199)) (node (node (lf 1351717) (lf 10469900316) (lf 1351717) (lf 1351717)) (node (lf 70922862534689) (lf 16577003528) (lf 70922862534689) (lf 70922862534689)) (node (lf 134706081079461) (lf 9445471644047699640352) (lf 134706081079461) (lf 134706081079461)) (lf 3244303))) (node (node (node (lf 756688309476966532) (lf 3211615) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12483674274) (lf 7822122132363240767512) (lf 12483674274) (lf 12483674274)) (node (lf 14027423944) (lf 6493884492663606050824) (lf 14027423944) (lf 14027423944)) (node (lf 70926084186193) (lf 127558247841886) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88520954929289) (lf 917571) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 1008893185466564638) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846151899) (lf 9445426597056309575692) (lf 16846151899) (lf 16846151899)) (lf 9445854497302812360888)) (node (node (lf 122606218076311) (lf 116561319690324) (lf 122606218076311) (lf 122606218076311)) (node (lf 1532059) (lf 1026937276695609428) (lf 1532059) (lf 1532059)) (node (lf 70925010329681) (lf 114358739402766) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590897)) (node (node (lf 125905424130181) (lf 125355600674856) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288670369) (lf 999897532962947084) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 8191291205416773091360) (lf 15503777959) (lf 15503777959)) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3522851) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 13423181868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1062947927746248716) (lf 680003) (lf 680003)) (node (lf 57731273498665) (lf 8560289137286418513952) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900812294652502148) (lf 3514795) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926403915789) (lf 900812294651707416) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 8559919828922833928200) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129454063665) (lf 140753327095916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101165808427144) (lf 878287699444989976) (lf 101165808427144) (lf 101165808427144)) (node (lf 434227) (lf 9150359772062875484200) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 8191075021639542636556) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 8191075032088930599054) (lf 117660831318102) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980123835) (lf 1117010368754810966) (lf 16980123835) (lf 16980123835)) (node (lf 6510321697) (lf 140747018862606) (lf 6510321697) (lf 6510321697)) (lf 70926889394241))) (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 136351925076026) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 12013797408) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 140748495257636) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593105863866925062) (lf 3539313) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577741) (lf 1117002668952191000) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184283858) (lf 8191093033839028895752) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 8707908158857985982556) (lf 2056403) (lf 2056403))) (node (node (lf 981886983818403986) (lf 1135014318951071772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466983) (lf 9150539916047970631720) (lf 466983) (lf 466983)) (node (lf 123709890928797) (lf 114358605185036) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492573)) (node (node (lf 10625612834976808796184) (lf 1144050657881211000) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16979959965) (lf 1008922872280514644) (lf 16979959965) (lf 16979959965)) (node (lf 141302345474209) (lf 96767358402586) (lf 141302345474209) (lf 141302345474209)) (lf 141303956119745))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 16913072252) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794253) (lf 13288128563) (lf 1794253) (lf 1794253)) (node (lf 68726792478821) (lf 140749300564016) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5704491033) (lf 3473789) (lf 5704491033) (lf 5704491033)) (node (lf 11879702671) (lf 756690506821730332) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553853078) (lf 8560226073697495678984) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114389)) (node (node (lf 10537361549) (lf 107213927350316) (lf 10537361549) (lf 10537361549)) (node (lf 1515577) (lf 1008916279237279788) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 8560280119092047478796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249050845)) (node (node (lf 8265006124671624773784) (lf 139648178307096) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 1117018059967430756) (lf 17114341567) (lf 17114341567)) (node (lf 57731139264549) (lf 8707800036183045177370) (lf 57731139264549) (lf 57731139264549)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 139653010145376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712209) (lf 17181335680) (lf 1712209) (lf 1712209)) (node (lf 1135037413527748780) (lf 129755660517446) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 62125695672361) (lf 9371954881531346681884) (lf 62125695672361) (lf 62125695672361)) (node (lf 1549304248956256280) (lf 8559928838321111941132) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2023639)) (node (node (lf 86441664369572064459407374) (lf 1035935129564659776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711688377) (lf 8265096210403906191418) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 7674566188674247294990) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 2105473)) (node (node (lf 88255274414894044227608610) (lf 123155906297886) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806492703664302850080) (lf 639588120886624268) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1099008067021611172) (lf 8560081971703559094304) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 11543642156) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 9529876494) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 9445795903220870905888) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 15906250925) (lf 8412471985918548705304) (lf 15906250925) (lf 15906250925)) (node (lf 14698602707) (lf 7674485120582419595272) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161131920359472) (lf 8707854103567829532742) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 85232590831888008332066826) (lf 1008913529116033048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 8265006128515753967656) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 6493992581253686394892) (lf 68725718556701) (lf 68725718556701)) (lf 17114833147)) (node (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12550774941) (lf 1144037464077221984) (lf 12550774941) (lf 12550774941)) (node (lf 8657838161) (lf 8117504219226196017166) (lf 8657838161) (lf 8657838161)) (lf 70926084087873))) (node (node (node (lf 73733) (lf 3408183) (lf 73733) (lf 73733)) (node (lf 31338833158153) (lf 117660629778496) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557309112518) (lf 1112511164489383968) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835670185) (lf 8191291207615796346916) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11678113926) (lf 3539315) (lf 11678113926) (lf 11678113926)) (node (lf 15906218125) (lf 8265105198911463276568) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 8117360100739585015816) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 18143888236557) (lf 878307491728326696) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564857) (lf 1008898683024703528) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 129751768203276) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14020102025498824900700)) (node (node (lf 10625756967207516225560) (lf 92369177608216) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1135012671697289372) (lf 1026937270790029396) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1153045214564941984) (lf 108861986488346) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157564759124213952))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 14227996756) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906513101) (lf 13960110160) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930605) (lf 8560181059691454447664) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981046451145162756) (lf 3473791) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564847) (lf 774704905331245084) (lf 1564847) (lf 1564847)) (node (lf 5839167513) (lf 8707863076682223829000) (lf 5839167513) (lf 5839167513)) (lf 16980549813)) (node (node (lf 121506840682637) (lf 1035935128759353396) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 9150539918246993887276) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195735) (lf 8707863078881247084556) (lf 123710025195735) (lf 123710025195735)) (lf 16980484317)) (node (node (lf 1335331) (lf 98966515908636) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1144050653250650224) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 8560289133987883630618) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195149))) (node (node (node (lf 1188972293469052932) (lf 3342681) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11745468579) (lf 16912449648) (lf 11745468579) (lf 11745468579)) (node (lf 184725470322766) (lf 1062963873282097232) (lf 184725470322766) (lf 184725470322766)) (node (lf 1884334) (lf 127557308317776) (lf 1884334) (lf 1884334))) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 9372062967922403770396) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6241869851) (lf 6493947545257412608012) (lf 6241869851) (lf 6241869851)) (lf 8121032761)) (node (node (lf 122606352326811) (lf 1144021520621748288) (lf 122606352326811) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 1144024269400817728) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 7674584203072756809742) (lf 6510338141) (lf 6510338141)) (lf 70927023841345)) (node (node (lf 99517145063587) (lf 138549069316126) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744801) (lf 9395658764) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400238713586335782) (lf 120957017227296) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 105564793733166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1062947927880466446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040680) (lf 8191147092427720228900) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887652997285959254020) (lf 3309929) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417357) (lf 900818891721572376) (lf 1417357) (lf 1417357)) (node (lf 1744981) (lf 84671522357256) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 8191345275000580702288) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 1135014318682636312) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 1008916278968844328) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 8117306059743079727116) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816699)) (node (node (lf 53328528793629) (lf 1135032463510175844) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953493661) (lf 126457259884646) (lf 12953493661) (lf 12953493661)) (node (lf 123710025212113) (lf 8707908115977032499214) (lf 123710025212113) (lf 123710025212113)) (lf 141304359002361))) (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 57728185999369) (lf 138551351017536) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747592) (lf 12013830180) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129196200) (lf 8707863092075386617892) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 188435) (lf 3424633) (lf 188435) (lf 188435)) (node (lf 1360121175480778766) (lf 1008889886931681304) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 103367511432038389123694614) (lf 114358336749576) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121131109)) (node (node (lf 51129237069837) (lf 1035935127954047016) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564851) (lf 1026913081534218280) (lf 1564851) (lf 1564851)) (node (lf 9298154428528259072156) (lf 8560181039900245147660) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067180253)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 9372081013107238862932) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 127553684439066) (lf 7181492323) (lf 7181492323)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3260747) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906480269) (lf 14764925020) (lf 15906480269) (lf 15906480269)) (node (lf 13429788193594314358828) (lf 8707800048277673082928) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2080579607) (lf 10469531676) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 7896161312436369653788) (lf 1450033) (lf 1450033)) (node (lf 8120967253) (lf 5903597691702104670220) (lf 8120967253) (lf 8120967253)) (lf 9298276040562678857908)) (node (node (lf 1302559) (lf 1144021519816441908) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 9298167914032467279916) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 9445795892225754628108) (lf 123710025162911) (lf 123710025162911)) (lf 14093884496544902398014)) (node (node (lf 15235063971) (lf 117658213859356) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 9127223304) (lf 35738356162593) (lf 35738356162593)) (node (lf 134706081112293) (lf 7674584212968361459744) (lf 134706081112293) (lf 134706081112293)) (lf 3326221))) (node (node (node (lf 92919001325701) (lf 3277149) (lf 92919001325701) (lf 92919001325701)) (node (lf 11678351522) (lf 139654889193596) (lf 11678351522) (lf 11678351522)) (node (lf 123709085556937) (lf 5239505895649074839560) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084186217) (lf 127558113624156) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 204809) (lf 15302418532) (lf 204809) (lf 204809)) (node (lf 106114751783085) (lf 8265006123018195828766) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846135515) (lf 8191048000041778364428) (lf 16846135515) (lf 16846135515)) (lf 136905641238713)) (node (node (lf 122606352326799) (lf 963886881576763476) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564859) (lf 1135012667536048192) (lf 1564859) (lf 1564859)) (node (lf 6510338129) (lf 7674638246268285353998) (lf 6510338129) (lf 6510338129)) (lf 70927023743073)) (node (node (lf 95119098552453) (lf 105564391079976) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953460897) (lf 936847138179645452) (lf 12953460897) (lf 12953460897)) (node (lf 15638257831) (lf 140748226822176) (lf 15638257831) (lf 15638257831)) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 125356405981236) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575462789314) (lf 16577151002) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608659657) (lf 120957285662756) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112161730035853) (lf 3285391) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390243469) (lf 963880281621315608) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852499029) (lf 8191075019440519381000) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 9445732879214366670928) (lf 2007251) (lf 2007251))) (node (node (lf 120409073901723) (lf 963877533110681628) (lf 120409073901723) (lf 120409073901723)) (node (lf 134702591025317) (lf 1117002670025932840) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890977949) (lf 8117360102938608271372) (lf 123709890977949) (lf 123709890977949)) (lf 70926889607277)) (node (node (lf 35736342732825) (lf 136352529055856) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980123805) (lf 1144050658216755320) (lf 16980123805) (lf 16980123805)) (node (lf 123710025113761) (lf 7305649328194964455450) (lf 123710025113761) (lf 123710025113761)) (lf 141304358969537))) (node (node (node (lf 90169349832837) (lf 3440961) (lf 90169349832837) (lf 90169349832837)) (node (lf 89464347826477860678582280) (lf 15034024032) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 647179) (lf 11811577904) (lf 647179) (lf 647179)) (node (lf 1630370142566047842) (lf 120958090969136) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 1450159) (lf 7822131141761518780444) (lf 1450159) (lf 1450159)) (node (lf 122609976533143) (lf 129751499767816) (lf 122609976533143) (lf 122609976533143)) (lf 8389566549)) (node (node (lf 6241361933) (lf 1135014319756378152) (lf 6241361933) (lf 6241361933)) (node (lf 1564823) (lf 1116985074618597416) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 8560226075896518934540) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719069)) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 1135030259722092640) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 8117459189826991996954) (lf 15504007331) (lf 15504007331)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3260753) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 125359358771296) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465167) (lf 15570722920) (lf 5436465167) (lf 5436465167)) (node (lf 138554371768524) (lf 114362497499206) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 8265105201110486532124) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272724) (lf 7305550241306580729868) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 974935)) (node (node (lf 34636831121423) (lf 954870336271843392) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622745) (lf 900825491073138746) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 8559982882616152113166) (lf 140202699612319) (lf 140202699612319)) (lf 141304358756543)) (node (node (lf 29140078370853) (lf 136349911810076) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862469153) (lf 1112511162878771208) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008067021611234) (lf 96767761055776) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260687))) (node (node (node (lf 900803497552822404) (lf 3244383) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 8264843990133075312664) (lf 1417261) (lf 1417261)) (node (lf 15034097868) (lf 76974940848136) (lf 15034097868) (lf 15034097868)) (node (lf 70926084186161) (lf 129757271130206) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715631349897) (lf 1597552) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318457409704) (lf 1026907583976079390) (lf 97318457409704) (lf 97318457409704)) (node (lf 14967070875) (lf 6493974566855176880140) (lf 14967070875) (lf 14967070875)) (lf 1153058410315284664)) (node (node (lf 122606218076303) (lf 1117009268907638868) (lf 122606218076303) (lf 122606218076303)) (node (lf 2056379) (lf 116561655234644) (lf 2056379) (lf 2056379)) (node (lf 53332689952801) (lf 120955809267726) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590881)) (node (node (lf 125906229502117) (lf 11275206696) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 1044912086343639052) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 8191345248612301635616) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211553))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 116559775957036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 1062926485860220940) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 8707863089876363362336) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 7822176175558769311768) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 8707493781512778776584) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 8117504250012521594950) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1269787) (lf 878294296514854936) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 8264925063722461151272) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 8560009903114404757516) (lf 68725987057749) (lf 68725987057749)) (lf 8389615723)) (node (node (lf 8191210140627843104918) (lf 1026943873429831776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12550840493) (lf 123158725001312) (lf 12550840493) (lf 12550840493)) (node (lf 70925010313297) (lf 7674737325460087685134) (lf 70925010313297) (lf 70925010313297)) (lf 70926621089889))) (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 10738393120) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 7674737337554715590692) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105864873598986) (lf 3359091) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11611185293) (lf 7896161310237346398232) (lf 11611185293) (lf 11611185293)) (node (lf 16376307922) (lf 8707601867903835865096) (lf 16376307922) (lf 16376307922)) (node (lf 2056371) (lf 9445777921807710224476) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952621714) (lf 1144021518205829148) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516135) (lf 8265105207707556298792) (lf 516135) (lf 516135)) (node (lf 139103322218701) (lf 120955675049996) (lf 139103322218701) (lf 139103322218701)) (lf 14020102025499227619436)) (node (node (lf 10625756950164884652056) (lf 1144052856904466556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 864793395117523100) (lf 9150593983432754987092) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 141302345375905) (lf 7305703371390492999706) (lf 141302345375905) (lf 141302345375905)) (lf 1157564759124410592))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 17047289982) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 13289021510) (lf 1794243) (lf 1794243)) (node (lf 68726792478765) (lf 7674737344151785357360) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5704687641) (lf 3539325) (lf 5704687641) (lf 5704687641)) (node (lf 11745419407) (lf 7822194192156302082076) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 8707800026287440527368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114357)) (node (node (lf 121506572230797) (lf 1135014320024813612) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543157) (lf 109962706419756) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664186910) (lf 8707854071681992327180) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 139104664527069)) (node (node (lf 1008911880453079196) (lf 86871887822876) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 1135032458745348196) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 8191345245313766752282) (lf 59930162520101) (lf 59930162520101)) (lf 3293449))) (node (node (node (lf 9740061028098481635332) (lf 3211609) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118005452542083208) (lf 15301738596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62128917192783) (lf 17181892736) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114652847) (lf 140750776959046) (lf 17114652847) (lf 17114652847))) (node (node (lf 14429708439) (lf 1638595) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446957) (lf 1116978477548830748) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794139) (lf 8707502790911056789516) (lf 1794139) (lf 1794139)) (lf 2039929)) (node (node (lf 88521357615255) (lf 107215269527616) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 954873085050912832) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621446814) (lf 8560009904213916385294) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023841401)) (node (node (lf 88255274378863047984037892) (lf 125354929586206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 806229005090111500) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 8707655924293503942688) (lf 1892455) (lf 1892455)) (lf 3227925)))) (node (node (node (node (lf 548883) (lf 3375401) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 136350985551916) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504854511682) (lf 12013649934) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454227497) (lf 96768029491236) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1206980094170578948) (lf 3424615) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417381) (lf 7822194189957278826520) (lf 1417381) (lf 1417381)) (node (lf 14430134419) (lf 8190993954647226564616) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279994892218925104) (lf 9445723866517553774662) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 85232590957989897477251082) (lf 1035935126880305176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1532083) (lf 9150449844055423057960) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 90169349013516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980599003)) (node (node (lf 1318945) (lf 1035953271707844708) (lf 1318945) (lf 1318945)) (node (lf 16980074669) (lf 1035953272043389028) (lf 16980074669) (lf 16980074669)) (node (lf 6510223393) (lf 8191291195521168441358) (lf 6510223393) (lf 6510223393)) (lf 116061638510497148659695712))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 123158187999296) (lf 57728185999397) (lf 57728185999397)) (node (lf 114362699792520) (lf 1044923081459916832) (lf 114362699792520) (lf 114362699792520)) (node (lf 1117020816129425608) (lf 8191345250811324891172) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11678236815) (lf 3252619) (lf 11678236815) (lf 11678236815)) (node (lf 1433647) (lf 963853890657894424) (lf 1433647) (lf 1433647)) (node (lf 6376054867) (lf 8191147077034557440008) (lf 6376054867) (lf 6376054867)) (lf 9224480056518695862450)) (node (node (lf 51129505521691) (lf 954870334661230632) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 9150593959243499175976) (lf 1515687) (lf 1515687)) (node (lf 8265136760400524181660) (lf 140746884644876) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224768237)) (node (node (lf 10625756967207516209176) (lf 94568200896536) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1135009372759752860) (lf 9298185950421209350228) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 9445746397716005126304) (lf 114359544709146) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1157564758855778496))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 97318121808009) (lf 136353669906516) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432077) (lf 16577593424) (lf 14027432077) (lf 14027432077)) (node (lf 68726792429613) (lf 8117504237917893689392) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182981059645553180690) (lf 3539327) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1433743) (lf 9297933718055750565916) (lf 1433743) (lf 1433743)) (node (lf 8120967255) (lf 9445732839631948070920) (lf 8120967255) (lf 8120967255)) (lf 16443547861)) (node (node (lf 14832378013) (lf 107214464221236) (lf 14832378013) (lf 14832378013)) (node (lf 4362543129) (lf 9298113870836938735660) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862875) (lf 9445732841830971326476) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513900345131228)) (node (node (lf 10699552943005363372067) (lf 105563585773596) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325167) (lf 1144052852273938544) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132963) (lf 8707863086577828479002) (lf 130307766132963) (lf 130307766132963)) (lf 3244301))) (node (node (node (lf 92919001325703) (lf 3178845) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550791341) (lf 17046683760) (lf 12550791341) (lf 12550791341)) (node (lf 1513271053890756686) (lf 1044956071842349148) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2080942) (lf 129756331606096) (lf 2080942) (lf 2080942))) (node (node (lf 1677910025) (lf 15033171979) (lf 1677910025) (lf 1677910025)) (node (lf 11216124835161333678120) (lf 9372080982320913285148) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6376087579) (lf 84671790792716) (lf 6376087579) (lf 6376087579)) (lf 113643749955258445950943288)) (node (node (lf 88521357582479) (lf 123158725681248) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 8265105220901695832128) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 8117306060842591354894) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808625)) (node (node (lf 125905424130211) (lf 139648580960286) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953526449) (lf 12013633548) (lf 12953526449) (lf 12953526449)) (node (lf 15638257891) (lf 122056528871456) (lf 15638257891) (lf 15638257891)) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 11677859886) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 10335182874) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044840) (lf 8707655926492527198244) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 94568470126724) (lf 3441003) (lf 94568470126724) (lf 94568470126724)) (node (lf 1941677) (lf 9150395792063801491480) (lf 1941677) (lf 1941677)) (node (lf 6241820755) (lf 8191047997842755108872) (lf 6241820755) (lf 6241820755)) (node (lf 2023669) (lf 8560280156475442823248) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639461) (lf 1026930677478359080) (lf 3825639461) (lf 3825639461)) (node (lf 12839492374438441811996) (lf 96766418878476) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846119099)) (node (node (lf 35736342749209) (lf 126456924340326) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980123829) (lf 1117019164847833190) (lf 16980123829) (lf 16980123829)) (node (lf 141302345490653) (lf 87971265249306) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002337))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678582308) (lf 139650862661696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127557309112456) (lf 11006828580) (lf 127557309112456) (lf 127557309112456)) (node (lf 1117020815994978472) (lf 9445795905419894161444) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 221203) (lf 3449251) (lf 221203) (lf 221203)) (node (lf 11879702695) (lf 9150593950447406153752) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 120955406614536) (lf 122609976631495) (lf 122609976631495)) (lf 8121131093)) (node (node (lf 2214830093) (lf 92366493474856) (lf 2214830093) (lf 2214830093)) (node (lf 1466535) (lf 9150611973642008690728) (lf 1466535) (lf 1466535)) (node (lf 9298167940976408625308) (lf 9445624755439914237964) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980599021)) (node (node (lf 123705863954585) (lf 13423018008) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592287) (lf 1008923971792142422) (lf 4362592287) (lf 4362592287)) (node (lf 6913024035) (lf 129752707727386) (lf 6913024035) (lf 6913024035)) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 14362214486) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298815628) (lf 16577691740) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127590605) (lf 8191345257408394657840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 13087506460) (lf 5838725143) (lf 5838725143)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510256153) (lf 6051171644292049518604) (lf 6510256153) (lf 6510256153)) (lf 991351)) (node (node (lf 18144022454287) (lf 107214866874426) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639513) (lf 1026915280557473836) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 6493947546356924235790) (lf 140202833862815) (lf 140202833862815)) (lf 17249067259)) (node (node (lf 1368227) (lf 123155772080156) (lf 1368227) (lf 1368227)) (node (lf 70922862583857) (lf 12013600776) (lf 70922862583857) (lf 70922862583857)) (node (lf 130307766132901) (lf 8117306070738196004896) (lf 130307766132901) (lf 130307766132901)) (lf 3162383))) (node (node (node (lf 110511187370117) (lf 3342685) (lf 110511187370117) (lf 110511187370117)) (node (lf 12483674284) (lf 5829873772398985314328) (lf 12483674284) (lf 12483674284)) (node (lf 123159329734856) (lf 5682227753418909384712) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695761) (lf 129757136912476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214797321) (lf 15436636262) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783081) (lf 7896161313535881281566) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832853147) (lf 8559982881516640485388) (lf 14832853147) (lf 14832853147)) (lf 141303956185273)) (node (node (lf 122608365609119) (lf 1008922871206674499) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325083) (lf 9298276011418640646208) (lf 12819325083) (lf 12819325083)) (node (lf 8657838175) (lf 8191147080333092323342) (lf 8657838175) (lf 8657838175)) (lf 70927023743041)) (node (node (lf 125905692598437) (lf 13423149096) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559281) (lf 1112503466565697548) (lf 17248559281) (lf 17248559281)) (node (lf 128108608413863) (lf 7674737335355692335136) (lf 128108608413863) (lf 128108608413863)) (lf 3440927)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 12080513076) (lf 15503581351) (lf 15503581351)) (node (lf 963880284776317062) (lf 1112511164086730778) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659625) (lf 122056797306916) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 918828892453707908) (lf 3441009) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 1008916277895102488) (lf 130304007577765) (lf 130304007577765)) (node (lf 761941) (lf 90169080578056) (lf 761941) (lf 761941)) (node (lf 2007219) (lf 9445777915210640457808) (lf 2007219) (lf 2007219))) (node (node (lf 837756402579759250) (lf 1008913529384468508) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16443154597) (lf 7896161319033439420456) (lf 16443154597) (lf 16443154597)) (node (lf 139103053766869) (lf 8191147079233580695564) (lf 139103053766869) (lf 139103053766869)) (lf 70926889607261)) (node (node (lf 53328528777241) (lf 138551552344176) (lf 53328528777241) (lf 53328528777241)) (node (lf 12148121757) (lf 8265105231896812109908) (lf 12148121757) (lf 12148121757)) (node (lf 141302345490593) (lf 7674584209669826576410) (lf 141302345490593) (lf 141302345490593)) (lf 141304358772929))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678565896) (lf 15302459492) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 876635) (lf 12013928496) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 122057602613296) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 8264852999531353325596) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 140746616209416) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389566517)) (node (node (lf 88521223397517) (lf 878300894926897196) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 1134999473396514856) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 8707800028486463782924) (lf 69825498701855) (lf 69825498701855)) (lf 17249050869)) (node (node (lf 123708011454617) (lf 10201464856) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228243487) (lf 9372063005305799114848) (lf 4228243487) (lf 4228243487)) (node (lf 1035953273856082082) (lf 8560181047596826542106) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3293521) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 15033303136) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 16577790056) (lf 6375989319) (lf 6375989319)) (node (lf 138554371768492) (lf 120959567364166) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688745) (lf 1008892085954936860) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549291054145634328) (lf 7674485122781442850828) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2040055)) (node (node (lf 52229017165839) (lf 963877535526600768) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622837) (lf 9150449853951027707962) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 8707556835206096961550) (lf 140202699579551) (lf 140202699579551)) (lf 17114816735)) (node (node (lf 55528357437477) (lf 138548935098396) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806492703664705568816) (lf 1062947927477813256) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1062977070778040484) (lf 7674638256163890004000) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293455))) (node (node (node (lf 900812293645844612) (lf 3277151) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941055082509) (lf 900806797093486616) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097864) (lf 7674476113383164837896) (lf 15034097864) (lf 15034097864)) (node (lf 62129722499121) (lf 140752387571806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87971199107208) (lf 16644595832) (lf 87971199107208) (lf 87971199107208)) (node (lf 105564995961004) (lf 8264916056523206393896) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569883) (lf 87970325725196) (lf 14698569883) (lf 14698569883)) (lf 1121531563521933496)) (node (node (lf 122606218043535) (lf 1135023667417153620) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953542837) (lf 1117009269243183188) (lf 12953542837) (lf 12953542837)) (node (lf 70925010329633) (lf 122055320911886) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590849)) (node (node (lf 125906229436549) (lf 136350717116456) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 1044933529236733964) (lf 141300197630113) (lf 141300197630113)) (node (lf 1908841) (lf 8560280130087163756576) (lf 1908841) (lf 1908841)) (lf 3244321))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1152998479011143692) (lf 1728707) (lf 1728707)) (node (lf 62129454243881) (lf 9445732852826087604256) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 122891) (lf 3457381) (lf 122891) (lf 122891)) (node (lf 1450157) (lf 7895963151853741735960) (lf 1450157) (lf 1450157)) (node (lf 14698586323) (lf 9445363544462503018504) (lf 14698586323) (lf 14698586323)) (node (lf 13577380161132188991568) (lf 9445669823322025230406) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 8264952085320225423400) (lf 417827) (lf 417827)) (node (lf 53332555767837) (lf 8707583855704349605900) (lf 53332555767837) (lf 53332555767837)) (lf 8389615675)) (node (node (lf 8191210140627843104910) (lf 123158389456992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12550840477) (lf 1117015866312949856) (lf 12550840477) (lf 12550840477)) (node (lf 53332555735073) (lf 8117459183229922230286) (lf 53332555735073) (lf 53332555735073)) (lf 70926621089857))) (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 13423345728) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 16577200160) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 8117459195324550135844) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723245044522893318) (lf 3391859) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906218149) (lf 8265096191712208519192) (lf 15906218149) (lf 15906218149)) (node (lf 134155184283858) (lf 96766150443016) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859795) (lf 8707908159957497610334) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 107212987826206) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 9150548923247225389096) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 122055186694156) (lf 139103322218653) (lf 139103322218653)) (lf 14020102025499227619420)) (node (node (lf 87046201075363972919820312) (lf 85772107743256) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1135012671697354924) (lf 9298167936022699835476) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1153045214564942032) (lf 8117360110635189665818) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1157564759124410560))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289447) (lf 123159530176596) (lf 128104984289447) (lf 128104984289447)) (node (lf 14631403714) (lf 13288529990) (lf 14631403714) (lf 14631403714)) (node (lf 68727060930661) (lf 8117459201921619902512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5704687645) (lf 3359103) (lf 5704687645) (lf 5704687645)) (node (lf 1433767) (lf 8264916049926136627228) (lf 1433767) (lf 1433767)) (node (lf 6510272597) (lf 8560280116893024223240) (lf 6510272597) (lf 6510272597)) (lf 16980549861)) (node (node (lf 14832345243) (lf 878307492533633076) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 8265096202707324796972) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 9445723834631716569100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980549869)) (node (node (lf 1008911880453079192) (lf 92369446043676) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 1117019159479058534) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971941) (lf 8560280126788628873242) (lf 59930430971941) (lf 59930430971941)) (lf 3326217))) (node (node (node (lf 1188963496369373188) (lf 3227993) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118009301034123400) (lf 136354743648356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1513271053890756686) (lf 936857586157355078) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2080998) (lf 120960238452816) (lf 2080998) (lf 2080998))) (node (node (lf 14429642887) (lf 14227767363) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446953) (lf 1134992876326748188) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376104027) (lf 9445372553860781031436) (lf 6376104027) (lf 6376104027)) (lf 8121131113)) (node (node (lf 88521357615247) (lf 1116999922857476160) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622825) (lf 109964048597056) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088606) (lf 90169483231246) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023841393)) (node (node (lf 88255274414894044227608580) (lf 10604118046) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575585) (lf 806232303625043980) (lf 12953575585) (lf 12953575585)) (node (lf 57731273482311) (lf 108862389141536) (lf 57731273482311) (lf 57731273482311)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408169) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912532515) (lf 138550008840236) (lf 6912532515) (lf 6912532515)) (node (lf 12027664488512300269574) (lf 9530433550) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 7674638258362913259556) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1206988890263601156) (lf 3539303) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11611185293) (lf 8264916047727113371672) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 8707502788712033533960) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 8707908146763358076998) (lf 1007733) (lf 1007733))) (node (node (lf 85232590957988797898440714) (lf 107212585173016) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 9371810772940340330536) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 7305649320498383061004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980598971)) (node (node (lf 18144022470681) (lf 125357412712548) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980074653) (lf 125357748256868) (lf 16980074653) (lf 16980074653)) (node (lf 8657838113) (lf 8560289127390813863950) (lf 8657838113) (lf 8657838113)) (lf 116061638510494949099438144))) (node (node (node (lf 106501) (lf 3522871) (lf 106501) (lf 106501)) (node (lf 57727112224777) (lf 12885819456) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 1044923082466983968) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425576) (lf 8707854084876131860516) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95668115988614) (lf 3375481) (lf 95668115988614) (lf 95668115988614)) (node (lf 1360121175547961382) (lf 9150548914451132366872) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 5839151175) (lf 8560081958509419560968) (lf 5839151175) (lf 5839151175)) (lf 2007157)) (node (node (lf 1946378253) (lf 1008913530189774888) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 9298167911833444024360) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344028) (lf 7674737324360576057356) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768221)) (node (node (lf 88521357631641) (lf 98966247473176) (lf 88521357631641) (lf 88521357631641)) (node (lf 1135012671294636188) (lf 1117009263874408532) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1153045214430625952) (lf 120956614574106) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 1157563659344150720))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289445) (lf 138552693194836) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906611405) (lf 14764703795) (lf 15906611405) (lf 15906611405)) (node (lf 13429734148749317144620) (lf 8191291214212866113584) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981059645284696068) (lf 3309953) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 11745419407) (lf 8265006121918684200988) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 9445795890026731372552) (lf 6510272537) (lf 6510272537)) (lf 16443547829)) (node (node (lf 14832345229) (lf 1116999922052169780) (lf 14832345229) (lf 14832345229)) (node (lf 8120705081) (lf 1008900882047959084) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195679) (lf 8707908114877520871436) (lf 123710025195679) (lf 123710025195679)) (lf 2089087)) (node (node (lf 11208532131) (lf 13423050780) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 9372081032898448162936) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425509) (lf 9445795899922336022554) (lf 128108474425509) (lf 128108474425509)) (lf 3260685))) (node (node (node (lf 110511187370119) (lf 3195229) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550774947) (lf 138555109113976) (lf 12550774947) (lf 12550774947)) (node (lf 1513271053890756686) (lf 1153057309192093790) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17047535790) (lf 140751448047696) (lf 17047535790) (lf 17047535790))) (node (node (lf 2214797321) (lf 15033172035) (lf 2214797321) (lf 2214797321)) (node (lf 11216124835161333661736) (lf 8264916051025648255006) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967087323) (lf 7674539165976971395084) (lf 14967087323) (lf 14967087323)) (lf 141303956283625)) (node (node (lf 122606352326807) (lf 13423370352) (lf 122606352326807) (lf 122606352326807)) (node (lf 1414197357364863026) (lf 1008911877164236864) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 70925010329693) (lf 8191093037137563779086) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609)) (node (node (lf 125906229436579) (lf 94569274638376) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526433) (lf 9396215820) (lf 12953526433) (lf 12953526433)) (node (lf 128108608643271) (lf 127554087092256) (lf 128108608643271) (lf 128108608643271)) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 13423247412) (lf 15503532199) (lf 15503532199)) (node (lf 127007083520135) (lf 12013748250) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196226605860028456) (lf 108862657576996) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 112160656171140) (lf 3195245) (lf 112160656171140) (lf 112160656171140)) (node (lf 15906218125) (lf 8265006119719660945432) (lf 15906218125) (lf 15906218125)) (node (lf 696403) (lf 8707556831907562078216) (lf 696403) (lf 696403)) (node (lf 2056437) (lf 8707854109065387671632) (lf 2056437) (lf 2056437))) (node (node (lf 102814874558611) (lf 878307490923020316) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363716797751741530148) (lf 1035937876733116456) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890978005) (lf 7305703363693911605260) (lf 123709890978005) (lf 123709890978005)) (lf 1144052860663316666)) (node (node (lf 53328528793625) (lf 1117019164512288870) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953428125) (lf 136352864600176) (lf 12953428125) (lf 12953428125)) (node (lf 123710025212065) (lf 8117288053041151606810) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 89464347790445215167578120) (lf 14228717652) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 745551) (lf 16577232932) (lf 745551) (lf 745551)) (node (lf 7315742819) (lf 108863462883376) (lf 7315742819) (lf 7315742819))) (node (node (lf 679955) (lf 3473785) (lf 679955) (lf 679955)) (node (lf 12819243183) (lf 9372080980121890029592) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 122054918258696) (lf 122609976631447) (lf 122609976631447)) (lf 8121131061)) (node (node (lf 6241394717) (lf 107213658914856) (lf 6241394717) (lf 6241394717)) (node (lf 1466519) (lf 1035920280788975656) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 8117504218126684389388) (lf 1826911) (lf 1826911)) (lf 16980599005)) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 9150593984532266614870) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 140747824168986) (lf 15504023779) (lf 15504023779)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222793) (lf 136353804124246) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465223) (lf 14899634270) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590573) (lf 8560280138883256778800) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622125) (lf 8412670146501176623132) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120868889) (lf 6493893502061884063756) (lf 8120868889) (lf 8120868889)) (lf 1040503)) (node (node (lf 52229017165851) (lf 1144021520219095098) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526453) (lf 954873084245606452) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 84671925010446) (lf 140202699612375) (lf 140202699612375)) (lf 17249067231)) (node (node (lf 1859747) (lf 125354795368476) (lf 1859747) (lf 1859747)) (node (lf 70922862534705) (lf 9127780360) (lf 70922862534705) (lf 70922862534705)) (node (lf 134705812644005) (lf 8191093047033168429088) (lf 134705812644005) (lf 134705812644005)) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3162463) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483657890) (lf 7084252369413516525592) (lf 12483657890) (lf 12483657890)) (node (lf 123159329734856) (lf 6051162634893771505672) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695729) (lf 140752253354076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825410057) (lf 917515) (lf 3825410057) (lf 3825410057)) (node (lf 864788446912544936) (lf 8265096195010743402526) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070931) (lf 8707556834106585333772) (lf 14967070931) (lf 14967070931)) (lf 1153058410315284712)) (node (node (lf 87421577519247) (lf 1008922877850550356) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845889723) (lf 9372062987713613070400) (lf 16845889723) (lf 16845889723)) (node (lf 6510338081) (lf 108861181181966) (lf 6510338081) (lf 6510338081)) (lf 70927023611969)) (node (node (lf 125906229469349) (lf 123156577386536) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559265) (lf 999876089398845452) (lf 17248559265) (lf 17248559265)) (node (lf 15504007367) (lf 8117504229121800667168) (lf 15504007367) (lf 15504007367)) (lf 3490079)))) (node (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1112479278651703328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 127554355527716) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 11879686285) (lf 1026930676404617240) (lf 11879686285) (lf 11879686285)) (node (lf 134155184283858) (lf 7674584199774221926408) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023635) (lf 8560289170271767347292) (lf 2023635) (lf 2023635))) (node (node (lf 981871590655615122) (lf 107212853608476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098979476296319140) (lf 8265096200508301541416) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928845) (lf 8707655913298387664908) (lf 123709890928845) (lf 123709890928845)) (lf 68727732019293)) (node (node (lf 53330676293661) (lf 139651063988336) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980025517) (lf 9150548947436481200212) (lf 16980025517) (lf 16980025517)) (node (lf 141302345474257) (lf 8117306067439661121562) (lf 141302345474257) (lf 141302345474257)) (lf 141304224751841))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 1638512) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063621130) (lf 11812134960) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68727060930667) (lf 127555160834096) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 945853788618670227) (lf 3391869) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015240155279) (lf 9150296715071022415900) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 8707754990291166740488) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980582645)) (node (node (lf 10805813403) (lf 878307491996762156) (lf 10805813403) (lf 10805813403)) (node (lf 2023575) (lf 9298275998224501112872) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 9445669791436188024844) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653533)) (node (node (lf 864779649745649816) (lf 136349643374616) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 1035953266137808996) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 8117504225823265783834) (lf 1876069) (lf 1876069)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 136354475212896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302181903) (lf 15839158380) (lf 5302181903) (lf 5302181903)) (node (lf 130307430383788) (lf 122059079008326) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 9150593952646429409308) (lf 62126769446959) (lf 62126769446959)) (node (lf 12691900407449786155032) (lf 8117206980551277395980) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2089207)) (node (node (lf 52228882915343) (lf 1008913531800387648) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526441) (lf 1117002671233892410) (lf 12953526441) (lf 12953526441)) (node (lf 1144037465621479638) (lf 6051252710184853962766) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17114587327)) (node (node (lf 55528894308389) (lf 139648446742556) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705568800) (lf 639588116323221516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099005867797004452) (lf 8117360113933724549152) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326223))) (node (node (node (lf 7379454317793297612932) (lf 3318163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416805) (lf 7822131139562495524888) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 8117197971152999383048) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 129757942218856) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 101165808427158) (lf 16913031292) (lf 101165808427158) (lf 101165808427158)) (node (lf 105564995961000) (lf 8486276985408123666472) (lf 105564995961000) (lf 105564995961000)) (node (lf 16846119067) (lf 7674566187574735667212) (lf 16846119067) (lf 16846119067)) (lf 1153058410315186360)) (node (node (lf 122608365592719) (lf 1144030866671910996) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953542829) (lf 1008923977697722454) (lf 12953542829) (lf 12953542829)) (node (lf 6510321745) (lf 127552879132686) (lf 6510321745) (lf 6510321745)) (lf 70926889525345)) (node (node (lf 6641602578041397330052) (lf 95669054717996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933327044768) (lf 1112516660705427468) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129454243941) (lf 8707854082677108604960) (lf 62129454243941) (lf 62129454243941)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p33763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166423d4fcd906a1f4a79fc01b015510ee21d84371e7d3f2e02880aa9f930a3c04e47ff91361ffa7e3c0511ed93f1645d886e9f870b340564fc18eae3e227dfcfa3002202a27dec58d08e13eee14781fe9f7313bc3ab85950ac53ede1668f109f6b16142384fb38b2211c27d8c0291f353ebe1b682789f5b162c2384fab80a202a27d4c4fb023d3e9e439889b10b611c27d2c7d3106a217c2384fa388a2052c04b4fa18052023a7cfc47105de3e7640f885c9f3710e47bf4f9988863e5e37186df0abd3e560e880249f2702343e487cb117222ec3f587bf0216001c03444658b1611927c8c14d039111967c8846508b2116c6c18e7d1f2616346f94f9380ba05cc7b946f38de61ab27c8c46508ae162c7324f8f805201a27c6c37902413dc60958f8c88cb11947b8845708b615a42218d770eae158c0b9858d1bcd3e367af80b51e791fc644d87f09f130b34336446588ca3dc422d856908863e242288cd90eae158c0b98f8b8b1a33f27c4cf7108b615a42218f6f0eae158c0b98f678afe16346f54b278eae158a232cf711ece116c2b48463011611942c68b2708a91cc6398873d0d592c9e22187570abe1d0c6b083f7029a1ea429786f18d862c9a232c5691ee23d9c232846308861d5c2b1855f02e605f40bf84b50b1a3e0c371805d011615a46f7845518461d0c378841f0ce210d415682c3059e376c1a083f10f520d9c1b48079006e37447c3c2291df91bc661186e3088617dc2fc834107e21ea437886ad1f0b0dec38b4f838be2199a7c0c28d03a2080a7bfcf77011d3df61f583fb06813dee2208f7986220c3c0124f779d7a19426fdc57f0b1a37ea7bac0fb00f53bee01482311df53dce16680ae9ee3116422b8e5f08b635f402e80ab08b2116c1668d7c9edb0b340554f679eda3d9c2328a3e9edf15fc6bd4f6d889e15fc7b4c58b1ced3d9e22784591ece3da240fc87f103d3d9e227845708b615a42218f670eae158c33384151aee39740b985871bcd3dae3ab87a49ed315fc7384f678ad2110c7b2c7570abd3a6e0b985609d33217c43a8469086e143a749ce931d3215cc2bf8ea09d333a4c74c856b1d353a4e2ba858b0b023a4a7b1ceb5083d3d8622784469ebf0214017813501193d7603e807b06ca03fa7adc16d02e20d027acc20d1d593d5e2c38470913321fc44c471381c212fa1e4c6df07921c4a3b0c6df0ec13d561b382669ea7019c3eac7d511721ef27a8c32f0656062a7a7c5970a613d360478f4b88d23d263e9883510bd3c0e36e8f029e5322b43e046ff8dba1bfa463cf29118d3d1e45d88969dc71b747714f4586d23b8a1b8c305020e0dc20c0c32f06560602464c8c9118d20e641c83dc9e8713b40af810a9e830cec1ff4f3f816a042a79ec10b1e773b043e44f038c563c0a79cc0e5090a130279bc849115a1f6279ac87711722152420c84110862312418c8c910613cce10b85fa9e6317343564f1b8dba0d9c78d4f2f8dba189c37c4f2d8dba3c6a783c3c107fd3b4e1e6866a901b08d41938ed31019209e0b083271e0e1fd23dcc7b9104d3cae0988d949e53232445748119142204241dc83b116722d445948239022228445b4187904622c20c1c1830676061a674c13119d13c9e0d28f258f963c8e45d87fa9e431ee44204f1f8dba1b0478e832d0df1229636e86c506ba1be23ddc7bb114a1a4a78ec5b70bf520e641c88239182208a389c7130ec120a63dd8829064d3c6e35f86f8913f228444f4f198d9e0c7a78bc30d0dbe1c4c356431f86160c7a78ace410e4638ea789c70706df0c141b7488b911623244064f1183a209ca548ca9109a62a32787c0dd02011f9e44d87e6964f12142524b0f89ea047a2f1c6dd0d822aaa2eec6dd164d040e2ee86990bc503f6081832f01f92c365878b0b0ede2c325e5c32b067209925e4cb7117921dac5e54f0d86ca099a449c0391d751ede3db88929e170aa4229803901313c261b186fe85630ac419388131e0f22d4416441f880a107a782c6dd1e070d9c37f44a986be0d940e344a189421a6c2544f018d2e1a8c24f4ab58536026240ac8a110292abe18880df1d6909a63ab866c84c7098c196826895570d9c37e4aa995562aa455784c715692cb61b486fe964f0da437e4b239e022c9c59684c716453c067808b2509922c7a780c4cd09a62c72555caa5155613245534aa5899a134c5524eff8d821bda77ec03104fa3bee047881d85d21f2c45d881c9df302a4055807d00f603941e583651d693bde15d866a9deb1f3c779c89b10e53bc6016822f00d13bbe14b865e901321fc4044eed89ee1ab2775c4fb088d201e0188807011f02140474ee9802a3b7a773c2271dcb01140344ee38d7e1bea051c08701453b861458a029dbf0a2475d4edd857202aa76dc01b002a3b6612d807c9daf0d9c12f4ed586c20ffa422c8b910893b4e46488289da3093403e4ecf81de0692766c04b01453b2e12a807c9d93112c23c4eb7879e1c2c75b4ec78f923b1645c87d49d8703e41a04ec191721faa75fc7ed11761f5a75ec89910fe1f4275dc44d0131201e0f287cd115a201a75cc5c70c9d3ade36f85550f2a1d8275ac6e1042e0d025e3c1ed03f2009259cceb5178e183459c4eb58bfe180c59d4eb38bfe16c42e54eb181ba12fa757c259048e0d02756c5b10bd53aae0f481f300492a561a2834d1529) (ReplayFast.packedGroup 6 0x438e2f8841aa1c3089c01690df807e03cc03250dd8ad6143a86dc05700494366391867b0ca1435e139827503960db43da87ef021d3ebe0e58faea1ab00b41138068a1a71f5c3f690d1816a042a867c4b10f7a211420750cd909e21c2864c0392191432e4068078a1930a3c04a509d83a64272863c757218b0aec33650c387fa071a860c25b05fd42fe3388565217b17942558412a1773f34857410d89d6043285cc3fd05fd42de41988cca16b17dc2de4b2789f62c9a859cf210d2542c62f28412a15f04ec04850ad89d602d408750ab806e093403c50a980520232853c7570ccd429627688a0a14700fc0505089a11201e2850c2811f41427e1408f3ca13b173c2f685bca11f17c43355077807e019a7d8c03f01453dc602e8f6c9eb301740574f458962104a10fc5f3043d3d0e82e8f3d805e023a77cc08f0002028a756c04b154b12c420748cf82be221c460c007014122fe2f8841e84af091412b83409177012c20748b980ba02a245ac03f0f923b1405148ad80ae101484748ab858602b21a8c02906a122a60288ef8914f02247b848a1805e3cf244dc45720ed225622b846a91230a047d8488781123d0a442c6d91eb1210e36884a4906b136455247538db23ab22f5c6d90bd512ce36d84b28ddb1b5437646d78dae1d4a3a8c6d70ea1104e200841282230224088410981120422087c089021d0436044810c881b1004206441188021042085c0890215029604380a4862f0c0c18b40a7810e029a050c0870141103e200840e811b02140464091810a0242049c0850125073642181cc9067210c419481990862062415c8b510550c9e45a83268fe720d43f947e9906a1fa23efc8350fbd120e45d8482901722ec405400f9176003a402c8bb100921fe450888690ef23044534869918222fa433c8c11109084e43f821290c321fc4674853913621a23dac8ad0f6921464568890909f22b44334849915a2122401c8b910051ec645c87b0905b22e443b469391561a4a415c8a90d2518ee44a863a89072184241443f90a610fa405c851087d200e427843e864f20b419347b390560c9a109c80b0425073640181cc801f1ecc00747b58f6a003a3d8c7b1001d3b3622f80871d993cce36e8f449e5f1b847994713891a1c4a78fc3671e5d186630c8f1e9e3b1b8478e4b2d8dba2cb277fc6dd1dfd3c2636e8f0895571b745554421880a108220dc40508352a561a78a948923101c24846fd8dba1bf237cc6dd0df11bde36e86f6817f0c4405f46fb8dba1bea2fdc6e10bf51076202841c8b7b10242de4eb18dc63ac225ec6e30979131637184c4897f1b8c25f44c38dc6130a84dc2911e21178e31385e2a133017476e487d913621f279ec085025e02d479e809284df007c1378122a12f0aec84ac2851e21424e3748616a1230a14101504b811e1f2e3e588bb2095418e2799062a11f00dc7ca508d82ce3eaa74dc4ef0b2e3a6a845c2c30cd542261fc880ca10f1c3c13b5085810e1efc3eb8067014203ac0a981c0901b014c406508387d20b0417f508188a241fe0a5907d8512026a83bc08520ed203602a834086a33e3c0338351101941ee193882d116a204c157507189de165c2b0488b805641c211ac88b046941e6228814b1fdd41de01490768f8f20d43e35077811a1f4e3e9883510be11aa83ac141161d41ce3e588bb0f7e41c607980668107096c040c0810022020a837c2bb04e541b6224859f08f541ae0228f8ea0d303d42c181aca0cf011481e420984a60d02100c209002a0802832c05b059e02aa831c4f10d59097612e8340a06b0da43d6482f864e210c41747ed91761fb2791c28f1f6d21be791886e90e740d44394f9389f605ec7c95061846201aa82fc7bf20bb22ec3e5505b83ea098a82cc099002a410282bc0f501fa26f282ac407088d414e015903ca0a300a4805504f89aa144a7c9d047023d2d063888760967f00a47c94b2f967e2cbc3b78b40a09b0b241a0504b8f7e019a824c6e300b2130a823c0191ee5411651a8a2d0ede28c2821c5890a214106166827289831b8c260503f8f9622ec3df903d81ea019a81dc28f2073074413b488d916a223281bc59d20231d5c3d5500b84623b92453c8a70d25220e1b687f7859a402a3f5c8830fed069e3f59011034d40d644d87c2a06712845255031893a143a817c0d91eb940b607a806aa057055c2bb8ecea053143c813cfc510ad225e44b88bb10ad3f6e3d58fdb0cd93e967d2808ea04b032c811c7bf0fc722ec3f147c1915a1f040355021807a01a280fc7cf0ffe06b280ec52b1e733ee43ab855f0dc63ce280dc0f101951f9645687e4a033164c224847aa02f08c480ac0f300d700ac03550138fd6404645c87f89e9f13bc7a74801906a2002807c2cd0ce1403601e8066a01709e4804c01b015d401e0a980aea00b05ac7d4500389f2111a800c4490b4211da7ffc44d1ffb166c23d44a9895209827fdc36d04ed3fe627d8120964f16745934ff786da09d27fac75f0ac53fce01b80fb04a2020a7e4c0391f913fc620486ac9fdf00d404b4fed89de111a7f5c28f1e213fa60e881fe9fcb04f47f280969fcf15bc2884fe58886047a7f1c5a508f53f8624e85129fbf11247eec5a108f53f6e15683d105d53f660b98fc29faf004c0914fd58ad211ea7e9c44d1f9d3f4614788929f7700e40e88fba9f9f)) (q (ReplayFast.packedGroup 6 0x41f294dc013012d4a661b282649eef3ddc04950f589d643d294bc29704ed4a5624e90dc8fe71fcc43a529382ce02a2948cf4908d90d46014803f1f6202847c78067077a034c16a820b06a14a3e00080a0a51b110c945c3792513048c943c01f04ed4a16234928390ae4a0682e927f805e04ec046527d808a103a93dc379024547b622991ec955718ac5554219804a3de410c8340a4f31c3422352778022006c103527585a205c4056519b884e466a939c7ad0f561afc5554ebd8062171c75e527180ba02aa937c7030ea149b63b583b707bd49ae1da83dea4d319f444a526788b611ac91980a2a4cb1c2c3b052638022107a930c44b08e93f9e2738fe6a4bf00c4141808ea4bb000404648078b8e201a92dc89524663b3292cc7570cdd495e9168894a4ab04e4915922ea4a71c643304ab580722ad2928c8111049493e0a084f50a59203e7598867101d20ee376883b07b949362ca8f64a497491c7a4922ea4933f3474c52478052491609c808ca487489423450efa1de1ef2920c6dd0c5d48fe017812f016a02343e487cd108a1f9491f523d828248f291fc40f23ce133c065443fa1ba139c21f523d82d6071291dc1531f7148e682e923910ae11a291cc0450f921f344228f29081e133c033523787fa0c0291ad0ef10a948ce3ef885ea463215476290a2a45f161c23452278cea00b47728895244b1f1c42f489b88ae489c44d51bd805246f2911c73f0a5545be22b8029244645bc912522d909221628adc2c320ca456c32f522b9e920232912c0450f7e211c9125229a04e1452913c045011a1f243e688451e524896208860720d53af63278ebd011d488e0149221912a487e7a4808ea43b13ac40548ab82e622aa40dcec51035486e762920aa43313ec0c45217805a473288ec4532239485611082faa4270a24909417d82fa02a2909c2b9242302ac907c01b04e548362db86aca417012c22f80a0a4131f7c8ce51e581ea4792903cfab07963f2a902c54309561072454c057083e22a420e5203806a478a900c40509ea111a8ffc29704e547f639185890a2947ee1a486eca3ef47dc06551f989ea11448d751f7800e019a8fac0b52381464685191910fb147ce0a990a2a3e305ec7d551ef90d21c928f6c2a3013147ae429884aa35305742b891a8a3d31d5c2b3443f9de610fa8d0c02b007e40f43df87bd0fda3b148d051198fda4462817d02f00f5479e263840ea3cb00fc8d551e3851202623f7c8490fdd47862588542a3bf113c32f51dd81ca130a12ec24904b9476e2778f6090f704ac27681570a8621e443d87ed1092042c003840ea3b31fa443a504d858a41328ebc4cb034947560be817f0681474e24684c0a20b15c488251d1855a02aa8e7d1c920cd47368338045219f117486751cb89de14aa8e4c7bf20ba42a225bc4b70921471e25a8490a32b00a48ca9066a38b07bc012469390661a4a8e1c32b030947060ab91bf89da042a8dec135224f449c81e488580b2016c1a04235841a08d444251bb89d6055408591b9a02606928dbc4eb02aa229a81fc03f207d43b6275815521da042a8dac01b040946ce82f9066a037127480d51b1897212428d7c405088d46b60ae81a4a35705742bb91a9a33a469e0d287ff0fb546960308340a33b11848ce51a381fa269a8d0c155087602828cfc0b5019546760ae80a0a337015c45f51998096117c0aa812b232f0284763808ca12307448484ee5845e3b928cac7bf232741747af51919e5240f28c7c56f0a1946262299188a31b09cc00a809c8c6317c4318518b88a60aa401c809ca3130a5c04e518788a60a8c04d5185811a460e3f387cea3031f943f7517f84fa023a8bec1d70b7945563629154a2f7057c45050f7806e43da8bcc46102be02928bbc1731f5545d68328f5b1f5545ce2f28612a2e3168c298516fa0ba023a8b6c0b5025e221a8b5c1d70bbd45a639f8660819f007c05881ff0626033a8b3c41122cb0ab48b1c5e50cd54586208915f8bca3bda438c84910e1452e2ea914aa2bb0b3413c515b9e3a19aa8acc6e90f19455e145865ea2431184890515586ba1bea8a9c01f0405448e13e8227224641aa8a8cec521fe3b328a7c411229b3cdc766513f84fa089c89f514ba13a44ba8a4c27d228f089c8a2cfa12287417c7c75073a0e63e828a0c28b04e544fe7d0913d8f9a3ca480a513ba0c63d8289cc03f0f9544de27e86aca26b417c047513391560b0c832817102da3d6c75783f905fd44c6166909aa25f113c32d912d8e8a1ccc82ad06320aa1ab2828d12320a144ae09790d0a25301143e5c029027603cc3e5808ca24f417c0465125853a197a891d05f1f4144860af80a0a23f114c01a911d852e026288dc1531f55446643c8542a22f0a2c12d82fa8c771c14415863a947312c451c51158e721ab2889c44f22231cfc32d5089853a4222887c7d720ba0242886c48b0aae12fa885c22720d53cc62e98f30a21302a402c8340a20f13ac0875089806e093417d908306020af47619088a20b139c2874ec381f63b0a881c4bb01d1437627390dca2033f3404650ff855a426a87ec54321f721f44254f838eae3e0a87cc0390536025287bc25500f143d605a8131021543ce1a090f181be038c01250ef9d8a0282876c7f10fb60282875c7230cf6194a874c28921ca005404a50e78d4e1782872c28920dd) (q (ReplayFast.packedGroup 6 0xc7aa10c423117d507e362835d0df9459e22f9166a83b0ab417f541b8e821982a0cc74b0cc1505e20284072665505647880249fcb059c8238fe4a54701f4951825ca8270ab413a5411826a024aa07c36101fd503636185dca8171d6c0ba8562a8132904a03cb2d1e0a0202440c8810a8550161b28340a8073c0c5968078a3c3139c8f05401827202429ffc037063209440ff53fd806a4e529fdc2e906960baa9fcc29326214fde0a78fc8a7eb051404e517f806245fa9f9c27b1f6d4eae22d803f04624eaa9f8c4f524f54fbe1569392a7db1d243564f8d89ea051c7c653eb844e09f417753e989ee157a80bc7cd1e52405a9f3c05d00494f9618c825303fd4f8e1568feaa7c33ca4445531988c24c629efc02d275d206e40d82e8a7bb0a4c04d53db852602729ecc58708d93b3e09b8ecea75b01149d68894a7af39d487a8db49f7f05cc7df53d590b23ca481653d388da215c82e87ed011a000c8e053d181e206929e7c05700f94f362558420a797163423353c986da40ea813d0270a21464601f9190a78f0af476153c58962294a9e1d19308e143be427885882b3011c0ac80a080cf43bc03353c1807e00a4235885710aa216482e8ec51e5242a40508067024e054c07581c2a77f014476e53bd807e414a8c9d19310ad3b960168ee4a77700d476f53b9884a4ede02b841e910322043ef80a0a76b09c400f8122a7670f2433853b182a603ac2b481c6a75f116c01f846b275b489403453ab88d648947c753a9912a489483553a7912a4e9642c8f2920a54e8e01a8eba903b207404853a189d62282940d2810fad3e461f98f90a73f05249cec29f01293fbe22881451fdd4e6e2ce8e82a73302e40b2811ea72f0a4c9cac14901294e4e1468f10a723017445f538f8482073c0ff538d849a0c029c5c2a726c54e262ec85d10d594e1e948927ea70b06c445c53838ada11ba232c46b08ca11c29c0c4430cbd4dfe1ad8100a6fb1a0c238537b86f209d245dc45f11754de62c680f5265d4dde1489038a6eb113c7f693739682111a9b8c5d508a60aa432f516780963b14422916701454dbe101820103a60c74356536d88a60aac04d502f80a240bc7d552099d5a012c904884ca6d7113455a410b89d604b40855369806a4d9e1498ebaa6cb162c234520589ce20b47628571233a057401e920491772114762804b1176028495dc4ab25754d8e0e8936186f209da9afc04508214d76140808ea6b70f6c99f51cf805204e48e7535981ca12fa9abc5d50cb911de21284769ebb01ec20e80dd1eb94406288910110e902f627d84b5017a124299bc58d01ea4cdc23853559e7602329a9c3ed05f14d463a0865ca69f0fb41258300a44713bc2ca9222a5634ac4048534d889a3fba9a5c01f01724d2654e8188a68f00a499751a580be46929a2c02f011a3d2444a534381b215829a0c67f08e12d465a884d7168d4cfe2c781aca67b216c2344f4b9e96023299dc68508e14ce601f888aa66f4894035533580ba1072999c0dd09814cc643388b093a7276c4e884c913a54cbe01f845b265b490c033532b802246d2994c03f10794c9e208922d08d54c9622b93238b1a11a2990d1b500f14c7e07889b6a63b117c45d49cb934e272c06289d0a637116c23447c18f821f3298cc15f21454c5e1478098a62b11440a5809aa627359c6c085c71afd4c46228814f01390d5636a835501a60c9a987c4bf10692e565ca8b1b0c0a2c5a986c29d0cc14b8601f90ef00d114d622c8534a58b02d401792e1021d412e9628d16907b00a4825473b8e861cea40ac81510794c2e06c818a8e771cec96e40d781b6035c012530988b6028a7a9c45b007e3d4c051530786520cdc0805305858e0b2c1a05303829a1d0c297530184522cca39dc73b09e205343a184a50a5d1cee39d86c325ff053429752fd90aa11aa97dc5c71a514be633a846a919f3b047628461119d4bde3f8885aa5eb023c33a87d295530ab455452f39c7a057c6b852f18b9a418a977c68308d54bb63128834a5d7038401252e9861e075c83152e783a200dc10252e58bee1082971c04511154b863f887cf0125484637086df0ce12e0e166921096ff1b4418f4aa38e761b342974a9d87960f1c13c4a9b95362dfc54e84cd15452dfe26884cf170d2a6e5bf8a9b09b22e0a96fc45b0149029e025845f014d4b761fb87aea5b739a40af8d78a5b315cc237c45908dd2aa66d180b5155132961188229194947ee35b91faa5af1ee446252d591662272969c83111792e56308860717294b4637086df0ccd4b3e221809d259b005413b52cb88b611aa964c05f083d2ede01f9266973f13c42524aa99c7a2aa46b84b9d9d8a3b32554d179110f3afc4434835955220d45ce84cf09962e925cecb9f09aa2eda41ac4d7106a13445ce4c6998263b3463452c7a58e4b245c7860f172d4b26306861117214b1e58c8b1b0c162c52962c4b11a394b0e3418894a583127495952bf8cfa11b295ec13f25194aee0a98560a573230408552b7826613ac08552b5806a01ea959c13b24fe4ac677a850ea55f3d2c7af52ad89ce116440552ab8096104229ac57308d114be29784430a694aa62268096a54f15fc23451a18252468208dc11b04f14a3e82e8ec5251e0232952c44d08f14a8e07180d900f54a86258856b17394a7e3ff81a4a3db00d48f6529d829e) (ReplayFast.packedGroup 6 0x42b2abac173015d55ce332862eaae31fcc87a4883a1ea220c856556f80224a4aab6cf231c4d55ae96c9569a45a2a929cac2a52729559e37186df0ac955960b6825d84ba3b0c040556382e63ee2379c34104121bcc31755618b162e12aafc57314b9086602894f922e905c62029271117205c47ad8219043a1c4c21054f9806e03eca7c555d912e194aaadc7ed238155663f691f4aaaf17b4333488382a6220aaaac4ab24f919a61568668aaa7055c2768546aaa311447f6554f883a10842f88434aa9b490c833554b8bf21082aa4c435083d53ee1668f8929f602ba803c03d200d551e2f884208e2f1d7438b5545886a28fa807c6df0dc2403aaa1c4e7292555061ce8204aa7f243c4cd84d1130554f63ab85950f5954ee05c8024aa730c2c1878204aa6f161c72a5317806a4c5aa9ac00302153e762358f9d05d14c5e22893168d530c2c187869d0d52176c10254bb8d0a52eaa99c25104820d02a98c4b125192c1617082d7160954be06c8340aa5b0a347db552b86da0442168c01f03fd05fe0bf82d11eb1411e0bd90470249434609490d0aa4f13aca935529855a49c28c6c451029e0a4c8c65527825a143a9fac45127e909c61ed857d0351090e0e882708413090c1044fc382f63f0a138c379051a09c2946c15709da150a7ebc29306f2050c94692cf1fae0272a92c7131159548e0a3852eaa430f6c177551f80a200dc7bc42bf857e02b41e082fc9b2f04bc09a813b1b2d47160fe91c4a2a7004c8a9551d86160c3c103417d80b205f2a8dc4eb02661442a8cc405085e2392a8bc3f3075d545637086e300ba1082a75c16702411a9675886ab1d85038e16194eb24ea19b407182fd0d4a0ff43b055138542477a90fd21f08d554462b685851c0d543e09d8dfcaa1b1b84210550b885601f2a84c2a1296d541e09c9104aa0b0b0c1345503849653a2a80c2b926f553fe185830d075953f6188830d02453a862bd85911d4153ee0a9874f0a8d53e61288078a26f13fc89b54f7825e0232237c57b08dd53d682e94f0a9e7110c33154f190ae4e0aa77c6e909c553b6948808ca9d705cc05654e986320802a73c6970d42177a884cf5b2211038e161908b1dba19b417d82fd015a038c1e7835f1d69539637180e50681538e1d38113075d53863a09264a4831b8492054df8be2422aa6ec2fb05fa0d7c13254db84ee4ddc8b554d9889e1d2c0a68f4e821304bc08454d78d8e177aa6ac4291d91534e06c80fea4db1dac93650ed825a43b28ddc12d237521ee22e887aa8831ae4a20483b85ce20ea77cc45b1df1482622f9208a6974d2c0c154d188ae48ba8bdc4ed22f54b1609792c4913700a444d4ebd85063af276cc4291db1032601580c8830f0d240c35439889a3f8a9d5c6832755502e2ce940aa2071de4a1c4ead88be3ab239dc5a30e75120e02f91028807100c24141cd860e0732a48c2912921533e2148edaa92f0a54a4b47538bfe1d4aa1ac34928694e3e01b938ea557117c9555363851a4d8a981c5a326054a76228929c964f05ac59350ad826242b29fbc45127ed2dfe1ad8b7e8e271b8c3894f1f8d823c7aa66ca71146a532e3be8a72a9930ad415b8ec2a98f0fcc1805201889e4802a62c057084a3b42a61c4231d9153062cd947ea97f109423c54bd836a41d2a5dc3db05d552e62c6931aa96f113ca0c54b589ce150aa59c153024952c61bc9287a50e0472a57cf350a8d52b636785daa95709ec83754a985764dea182c309060a441a769ced30ccd50c601b9430a85b10a4041825b285a11f2a53c16907d20712800c4252001529633f94a38b0a11b2064c309060603bc06454a1805241caa4fc59f08e952763cf8f32a937115c9af549982d613ec09f811ea92f0dcc13a5495800e1fec3f180caa92715dc258845d0a853b4601b8ed0a92300dc12a81d1291f1754101548d86d21beaa45c28127b23d24a00548988b64a9aa43c58d27a152162c6937ca907515497b91f49ebb00d402b84251eb9520614b93a2a73b00d49ce547f889611eaa3ecec72631421601f90848a331464223547b88b215b4234545588b25152a3cc03f233951de3dd88bd0e4d3fc62038ff0a3eb04a48fa54759d321f1c3f491f6a8e703bc8cfc129233d51c64dd84d114a551be36186f6a8db3f147a3850f087a193aa35d3e31d9951a68b387bca8cf115c0149239011d48561569214a8cb21343e3888aa8c73ca442c92a6a8c313bc2cb88baa8bf0114552545da7c21f32a2dc0450f922114552533d9de64cf2a2cd225202949262bf927f0276127492453df845e4f7a8dec03f237948c622d9231245d515e226907ca8ab15ec234488182ba11842b884e71101514e22d922ea8a306d403d544f8cea2252a26c45b25f1512e21492a48a3f147c25050b787761c241b790b70ea1061ea1a818723f52a9622e8aa4a893176c22784a6a86f037407f526d8e0650dc93654478e0e1c9aa22c6b90e0e191c3925443825e04c46a2475384221d4aa20c64d0e4950fe1a986eca87b03940c5543b90623c4a41dc34b0c221adc3c3883a95571b0c55554398d621844376543790821c92a1ac6b7062d3c863d083631dc5228e79088a2a8670534a125431849a080aa17c6bf0ded50b60de8300a8573c141025429a46645e2a13c3cd24c950963a18530a39300a401f91c900d1508e1ac86cf03ee)))) (q (q (ReplayFast.packedGroup 6 0xac0798f5297bb0c349bb4acf9d8a55bc7d8419f9e86215a039d6012ade59b456792192cb209ec0398c031862304c22d819f0d0631c45ee87d720ba50425eecc1318d23ec48cd8bdc80e74864b2c827b0cfa01cc5f08be518112f9e42b885520ba3b1477c4be5a4ce0004ad34be18b1a2f8490c867d08e12f868c98072833f116c0cf8ef9014a1f4482e881f10ae0bac0cc846c833f1f5c3ee8ec520ba207c42a809105d6067c2364073a43219f45678be717c2116c03980a51d8a21549e5407397c205545f2406d80e601b4012566f84f65962b36c2952cb159ae186903a8667050c19956698252521ab33c67d27592b3e149965894ef00ac0cbc68304624eb20c7ca77032e063c5674a77952e064c53b5601861a0c3c8ae556f855a55ba94bc30f061a4a5a90cd21918794bd601492f4a51f215c9478854abff116c01495e32bfe11a4b0090a8accb00a4af5566388a2480a5fccbf910aa514aaf6c03521b518fe7e2845b010e161c09684eb27b2202c31f8510a9fb2154a5c5219861e0c34af64bf99d8a3b040854be582a60c341888be117ca057409284fb17f10cce1998337061a0c4408e921929f958a614e9628a437486c3e45661861e0c341458276acbf034c83d55ff8052116c3e487cd1d8a3ca4aff5629849a58a2b2ec58d2785592622b9648a24f00a48e0812b000e449a7a5c02f1e95436e1878311080a436a9d2c457008a4e94917504789f6411a9f0d3e110b1596e35e9446acb30c3c1868276acaf02d4876513b8ba644eab2ac0f5045e01aab29c7f90349594609b8d24ac9f0a1c9da431b8636175c1004ef59dea1452978c5d325e159360958daea9e34ab4a7853a7808a4e9ab25cef310b64f62b24c0292a99591e91c808eac8b46cc049564382ae4292587c713161d55362c6954cac83212c43e8540aa030a84a80563f89d604b4821563b805a58ea9dac4f5028e4ed2b1ec49d136d58ee8338283226950460179410a23313b488c912aa53f1f3c2c6929ea64b3d7c82e8857264958e609d90af2c6f3bd494a417f82fe11bab1ac85b270558ce3748bb8ac6316442365323a646023a3f8d1f50fe2216c237493d927a077c4a0562f81ba130ab16c02f00663432957c58d255d2146309885110b158ae15c9140a9af1024220866129ae197ab14c0372be1589e2c3856d1a05538e1d794e302a157760b395dc9ef301d47bc562587fa168c0e453ed81b20612084c0b502111cde39b93ecac47049408f838107160c02750c5871d4158861438272ac3f4a44047561d86ca3d440df4b93972a2e5c5c986091631586e366849f0d4e177aadcc58b29dd23062c094ee849708048a995b8847f092c11f834082170554460810aac331094764561780ae109420e5513829a0fcc150874b075e544ca1194c6974b2e943bc8ba2ac2b115c23453b586f24ed2b09c379024958460978d5d251713d40a6928aab8f054cae3560f8266233ab06c28b0cc1582e12d82a1298d58260ab8d58ac0f112c8ab523988ae48e24daca4109ae26d2b02c46100cd580e27b8566a647417442b9322ac03064c0ce8066abff437c90a8fb0abfb1a7c24f55fb86d203fa334c5e50cd157e61e1866ca7e30af49f855f78b3211f2afac6e10dba18caaf9c3f5060157c6185830f03fd0f9615b83e505ed4fc616083409d5f051c9f842fb9d5e0beaaf7cee30df61b0c29951cb8846472a1abc30b06ad57b615d8278abd7023c82e88570f923b1422d95ad2146065c98d5009a01241baaf4cf250119579e1fa82f8abcb1d940c355e388b6215c42a885920ba3b1479490a92146063c83b55e18e9e41143b8877714bd577e1fe90c0abbb04fc0df55db87fa0bf2aecc43108f1575e11082f6aa070a64a8155c1850e5702aeac5f121c64b243338ed3097e1a8c3b055d388c2200aae8c2bb050e0be2ae7c28720dd57362a88666ab973bcc28945ef849e00dc9e745cf8b9e17baae4c019083945f61c482768bdf17bc8be55c7855a029aae2d1a509761082ae1c23f2b830ad417b55bf8b4211242984067807e019aadec4e70a1956ee7628f2906a156e61c48122ab6f10f428655b5888611e2318c4230c6156ce33c95a6ab43166cad055b18b3611f2ad7c2bb05f556b67d0905f20ed564e1f99592ab57105441a55a98dba1b7c3d64f799ef23b0aad3c45b243d56569ff9594ab4b05ac09f83791ff1568e0e480d9038956860b7847b038e110c06e8560ab3f2114756559da26e0492acdc5a508f95666214847cab2f1f644248eaca79f109c9e755959d86432aac9c2990601563eac786c70c69564609991c8ab1f18d431985b70bc156362f88ef6ab171bd40805589888211eaa4fc139208548ae1669162a0871c8c82151cb8892527a379c4490b26472a167c6791f5905fe095922a82e701740b9817f2aea0b3c379417180a253e401b9177080a5454a8f8170ab0f15dca9851d7898e475aac2c12b0349548e3a195229d9701447655583aa2a017420294f92a3e45d29aac13b0e463dda8e0c12b26aa4702ac0c3db0359470609591c0aaff1b1c2f048c7918e1d42abec2cd241d0d5e1ab8340aaf71f4c79e55798d0a3ecaab7c30d061e09e2765c0371d954e5601c93949fcb55bc7f240cb81e604c406555778b2e13bc7fa46f38be242742cb84ef097612d42b1875d0d5a175c37953c9a792) (ReplayFast.packedGroup 6 0x36c476092b680e34efc0288443088201c4a7c80de973b06bc4e840a78892029c23e84291afe2e4415d8d710cee2e725d9c6e9175d2e766bd8b9b8942033e24e8a4a814f0ab45ce8b91095211243e480a7019d1f86018808e819f3cf413d8281050638ec70d83f32719029e3e48b91095211f421484490882029c075806f00ee01d406790af04f6531cb4940cf8fc21f24ac990af04f60a045ba802f019e3e52053c2ad1736071c0e48153024e04fc05387d70fda2ecc857827b05024e3487a8da2976700bc0498283256e36625cdc4a1055a0fdc784883509563b345cccf3726392e46224844b1cea0eac73184a9172236048bb908d1f5639ec6da81530ad611742589118972339d415692811d991f7645d87c88953112422684a91a491aa626086a70bf512a623e84290756112c2268d2b1a52348425491771f564efc69391dd1a2a15ac2588677176912a66948d2b088611041568cd909520aec68a86770d5221343ef80a702a600dc5f68bf105960b1c5c88ec307de071a354c4431d5a4aac98e8d270bca12ac34f86671eca1f743a78d2d10c21c8c37485810f1912a65f68d2917e234ac15681031a1a2e640538153095253243544b998b8e1f5c3ec8f4710923ab498e8d2709560aec7b28d151a5a09fc87546a99a52071c25490c307f234b437f86a58dd216043398bb8895334a468685c71a2a08a433b8b33042a12a234fc443014e4aec98e40df8d3e037a038c0371ef601c435440df8d4a00dc865880d042a037ca994b9185960b1c7619305101a037c8654b7982be43f234fc33f0d3e1b74af58f97261d037e197826103a2009406f81c703820e5c5bbc38104ed207640e8d2496eb127471d4b73a5e6368a5b8c49d1ced2daeaa0820296d3343497d8b7896cf4bec6864239868e08e25b0c013003201f25afc3cb26152ade00d801500f92a8614090a4953f09f41408e2e8d57127469246a5877e0f2c0e343ab884a11f435593b9043a1b842128057083a112c22485a50b360eac03d8037156e4ee42128057083a16942cd8665089a112422586e1043a1aac1d5807b006e17c4081940716be2a845b08a9f09421a9254fc4a10c162de426b8a9e96c312845cb8b9116fa19249254b5f96be2e6c5cb877516d12d7e5af87710f0e2e625afcb6b0eda2d9a550ce1f1aa20a0c75446a596f6135c55043ab84f606e492886a51d620f1434d86a30e9a0eaa5aecb5f29992d6e5ad8b5c96bf2d845e48b5b16bd2d863b687750ece2dd2355c42500ae1074225844908821aac01b8ff300f601f47bd80f91ec60efc23e85a50372166c3898eb11d56009434d86a303d61d341d746ab884a11f4b4b84252d360b349dc821d00ae107422484430b4a166c3558ab7837606dcb4c46ab8d560204178826d00ae01ec009821d031a58741d18ab696bb1e045e74b5b8f0e1dc45b04ab7810208742f88665280e09841a18ab716b62dc45bb8b5d16ea1d9c85b4b5b96d62d6c5afc76d0eca2dca5add0b716b52ade2508b5f2d3a532c55b4b618efa2f3255bcb6107620f7c41b883106de1c1c55b84d717655a761db877107be42dc41b88c924de28925afd40717365a7485b8b5ead3b1dd45e4561d837e048cb0e83cb29c95a6e9dc821d0dc2109402b841d0896112407d969b08fa16942cd92510d4a3ac41e2869b0d460c7c3a683a8ad3706e423e46ab866e1aac25f569980ae02040df82f506be22fc1305697884a280ab4acd2100963362b49c2830502383240dc81b01454f462bb93d0a35304dc8d4569182be43d475f920aac6f49fc09d9636a8cb0114a32945ead1f139c960568d89ce15cc960568b825e3d2aab4d56908d15a26017912b1e7653da87dcaa521f6524ab43c8592d0b3ca499c5683826a3c9c7af56818ae611a48b8d22d1d59216e39f91708a1f05742b684e70a1e21b443a8ef31d8a200442d80a503520b7c9c1567f858642e2921c58d248640f2b3ec2ad17c151d624e9474acf71fb4762810aa56f02d495b5679829e4f7283ac16b20e948360bd85628e7313dc27c87570cc2197c3338739241959de155941aa93f0a04a0087d10f9e226477990d9087a527a8d9c02923664d72b3ac133215159ce2df82950cb959c60148092acdf050c7e45223889e488a2ddc051015d086e10d85bb0bf559860aa920aa1fb118425890fd263957fe1b186c10f461beaa1bc77d030d49460de8361286d08e618b9251047157ae34a95fc81b7036406d80a8ab035784531556f859a423a79cc4ef1e71543e05583cb01515046a08950f1a09504609b81351a8546d601b91b500fd4f9e384836ea79715342235257806e080c1ac9533101a54ea8b4c44f22d1492e24e8e74a23704cc0464fb1805257fc13d95ea9ea7115c9254efd889a11ea77cc5892b0131c624680e1017d31a636186fa988b10c4ada49f193f627cc16f89f0986300c4ad34c13a4ae526a567c67500620a0c75e8439243d00ee62f803b252e2fb201dd66f18be00bc79e87c900763034ad38acf17aa598461e868318b6466c8b38c44959f317c01d8c0d159e3cf201dcbdd18663cf43e68f29011630c45ea803b061e31148358227182530c6039805122ee4a4c62b8c1722364292609d6611879302622d8fb0980705249b64311844e3bf2187c30f062210149f34acf8f92116c5674be581463b1442a92a697c3)) (q (ReplayFast.packedGroup 6 0x1da45754ddd8ae215b46ee56b388a6196a6fdc5731bf52c5e08e8a59803e09e2527c127162e293a4f6c4430ac514fe29f8a5913da14e44f04a598a7614f452c4aed86b65aba571c76f15d92b8656f8ae10eca2b8aaa5c0612a952f063bc8bc0ad634efc6bf56af837a03fab56c1cf040514fe5318a530a7e278a31ac5d50c692f06574878515c12ce636f83c306ad2cd62df8b3916692e361ad80fe9673183c3058936966b24e44cd860d13212cc65988b3917862cd45e04b178a1614245234b15962e2c543038b8c962b2c5458bc5ff0c1a2c5ab55c4b111d52b3652789d50a0a2742527c9dd149e141c5304ac5958e2b342828ac4ad534b4c1dd40cb8056127406556a78276226a916c895245a4c72b52c4ed2d115a8e094965382aa233cb2956a188b64abaaf1c0292bc55a7e76087f927a14976014925caa3705742b884e721f9413e275904f2a355a762c087232a355a6e2ab8666ad2f48cc9845495900259a28d5c15d235652549e8568ba47e5a2ab02c15d2c09556e763919ca577117c95d514f9da6499280fc04b08be453a37bc6f71dfe1afc32d463fa48e04e480f400d88b6055487680a1001a1f5c76288550c7d54c601a8098a80b0144832807b00fa543c06d9404a4530aec13a46b38d66182c37644db896215d426d51ef8b0e48a491750499172412405441e78d6e47ec8f788b083c700b4032400583ce00140f154f7998e3844a7b8ca0998f54c472b8227198d54c6114822f195543ee2e38e7290f315dc276815708ba54c487d8879000e556ab3bc4050861372eb4b8dee977f1834b3b46a18d4e1a842804b358c0e2cd259bc15d02aa372a598cb31177e2ccc3008b36977f183c3048bbe8e531ca43764b318c2218143058b30ad334b5437656979be25a3e2e38dd0ad031884797567b8e26009420c80e70985232e3a8868b113e232ab3bc1df1c3d599e149827297f3116c5fc50278b0e409ca29561da41648ccb0a55eba0ba215cae1c57f08e155de3368667043a17ea815c12d205522062308139110155a63ec884928bd473601491cc9d7f45b475f931890e321c494a5205816a13ac0159204aa9b491c3e687e51e5203bc09a849d23ed55060a99612979304dc5e44bcd808a2f32789c15d27a122362c98474824b007c09248419e521f948fb472b911a2272394d2d50d151a3e3c083dd108251121f1c7290d1e1caa1f0c3b91e250c861f1832107c154e60259521a8aa48cc8ce5511a33a48cc2374ee7805a3b9aa7cc22729ef08c470f519182ae464242dc44f10b5533601794f6a0130b3480443e5850e0f92a65c2852b8552c614a94b0a993161ca88534f85324d3a9f3c675176d22a618788a883a717440e943bb87764f9aa54c4532ced0c6e129831aa3a705d4abb510386a6440a070c0e123a530a60398c2898d700ec63550d78112435a59fc089167d47de01591f6a6df54e49b7547581de46a292ed03f248d481624e903123b2032a818c57f2061220690288810f924972a28d05d10ae4df2997c02b0afe03cc997542d8f7a222a9c6c15f09da15cc87e533f805248e4854532d88ae5532979d3e326114aee0258757229f19b433382ad0bca453a95bc2ad211d4a0622d9680a4a31174022924b8ae655a28dcd06524ea44228c8d1f50af604a407791b8a2eb3d24a444f7580a23dd48ba515b805e569a89dc27d243d44660008007203704dc80d50dda7c6496a85ac8572cf62152858c5cd2275074e0e990b4a07311440a58fc89fe7089c99b4f9588d6489483b42fba7c6499a15fcedd00b20b0c15f82fa9ec73b7402e915a9dd300a491c4ecb823209da755c02d26f13aa633e93a6979f089cb334bcd88ae4cb25e4c02b0afe03cca3a4bb5885211e25cec6671da62d025cdc6812a412e461448ee920dd1f2e02587ca96e3108c23a4af580524642550c3db01ea4cfa413c3bd104d287614394a8903b10a4acd44a9851a40e21d5cfab00a25142053ca0b141e191c504407180e211cc053844b08920aec2d294070942037c5bd8b71093a0eac73940df81be39fc74186811c81037e06f8e3f0ce6390a1d5c6e9172d037e33d86771d01029e038859b0ad2112c224844d014e34ac73a968f1cf5029e053844900e2166c06f8e710962113469284730756110c25084a9103a2dd404193bf04b650b40dc81b51af62d8413d811f22f636ba40ec44308920eac038847301be113469280a70b3639c425884a10952169473b82ad050219ec52a962f098612f4040832f0d36088412a831f103a031c50e44a98b4a39dc2cd84a91c7619ec52544a99ce2020c9df825b037206d4b178d7b16c2047c57a815f1b5d037e053807108e6166c2d285690756113424e80df027612a473e87230a2a21d47e690af04f60a04a168e3c895304ec24e845d096258e486e827b05020a0c436942d1c1a20b4765936316e652d206fcd2d1a4e1c8c273845d096214344368845105a52d42a081530e9e3eacb4a90b10ccd029e03884730b3616941d5844b089211346908e5d1cc6397c053963904f60a04a168e36814f3994a038e610dd219cc5cb4071875601c4224847d08522e4405382bb1c6d029e72e8e610cee2e6a038cb91095211f4214844b0892029c8bb908d1f564efc0a980711c7639c45508dae80e312840a993bf22ee127409d8b9d00e25a4c85796390f92) (q (ReplayFast.packedGroup 6 0x1982b68c38704ed5b3e364849ead9b1cd43a38ff0a31f139c391918ead9707541628272a6b30ce419582668ab315649ac43c187820622a58c13f29615b261c58662ad8f112c37b543389de50cab62c45b014248cca2952539f8a494c2885235800248d2271c0f109c54cb6016932cad870114034860729355b0612d82892b5d5afe2a382ad0e9e19b29d8d3b103c55af69059233289d5aee2298446ad730d7c10a825ea1a708c49d75023a632057c27690d28197405481180ca983f307c1408df0acbf4d8c6ca506386f612a260fc27d04f6307cb2f9062ad5f15b49c356ad896a1082831d6591bd2374461385d526ee17642e8936306f637bc1b68d9527123fc43419063299a1f2476090ad1ec237aa831cc2709ee418c6f68deb25064e0ab2fc27b2cb2307c13e844b1ba23c449bb85d90ba20ab41b68c2726c60dec6ca93891fe23f9c6f6844720c637acb2f91311ac1597e099917902be1f5c3f6810c9fcf13dc2234dd38896174ca9786609abf122c9c44c1f84f609f48ef965f1baa307c331844b2492374a60fc27b04fa477cb2f8dd50e321d046ec8c1f26f65ab46ca4c1facbe09f413d91df1baa1d046ec9659183e1d1c38c802f02765ab46ca837904ee007c0eb959d02a60ab404687c90f9e3b147798fe71bae05ec6af841f014a116c6e956ad827600bc27596a98b024402b2fc27b23be4e2c6ca937706da37ac8568f3b299940a6a878184883f112c32f406180c217e420f4467a052119aa35c8551d8a51aab28c457096215cc2a1564d9f2a023aafec57f1e99574e06b80fe814f4ebc933846b014e088c11588551d8a02841de965eaaf719d49ef4351a4be0d4289ac031226a3b92ab3c2831f41552601f8ef0a8d30114a348068a68316149a0552f8e6a1ab2a5ac5a904d216baa46c0872ba5511e4e3852593b20b9c4e645198a4a1462a21c79324c906ce0d994d2a8470d8c37c4c6986c61e8c63450f3879643ca9eec3cb2a5d4dfe35e8316a6db1b0ca4652eb8d8a0d7418f40e781ce4baa12ec87f104909260a7936c80ab092402a805304b9092603d807d04923b0a969c3fd206d4b36290849ea37702d48dd52878c1629027cad1670f913cae27592c09e33139c2b691009cb33b1498c4dff8f9a1f946eec0b50195369e21495b0911b11244464bbd8cf2390a597c05d2a9122d645a8fa0961b2c34597876b0efa1e0c5de4cf1892651ca674c57129692f060a493dc971b0e8c0e4472786de4b4c3934b39ad521c9a576c4572af52b7e07980a69037116c40d4a57855a4c22527c45b144b00a490f4897912e4afa4f4c5850b1237a2283c55716810d5e52f8a610eca298a03ad37f15da01d41c9837d072a0d6c5c681b307ce0fdc78c942303fa0d5c244806f13d1122629786cf094a101c24491c486af1284185835b06fa0e4c5c681b307ce01d478c81ef03fa0d5c57683f307ee0e449fe8b39072a2f0452b8e43149e346c2838a2515b5141e0978da71ff204845a0850695b72b5456d84c915bd2f06185835b06fa0e4c5c681b307ce01d478c81ef03fa0d5c5768b3928462c8a59cc6e3282e203401287131ff231c252bc39115da0d5c5e0807506ae2bb45c683f706b63c640f781fd28460f9c0d9839306fa0e5452b89e9861601f45b08055101a047459c89e894af01bc5258a5d098e134c47e8a57004a31c42468ff91d612f06171956696a737846ee8dde969b34ac09a8df0968f10a42ef4ae5944a2b7c5e08adc944b2894574877f15c92b362148102958b2b346924a9f87861d82510c3c30f360ffa50fc5092ca233f24f2cd9706e233c40948d008e231c4477646d199da04c46924075a6fe0e4403a8b7f0da2287c1ad830b048203fc1f395fd1d85090601b8240939f00e404a46fb826e3caa03ac35b00ea03fa1b8c13719d101d61c98395037a293c1f98371143e5ae41c8839306fa01d437d8d1b09522a7a03ac0750722280a37dd2cd012914fe01a80948a1304ec09a8dea877300bc1dc437195da0d5c1c8956707260e54527835700ea287cb5c8393072a28ec4e78a4306e206cc284864d158a299a284ca1f2d7204d46ff437187220e4c1be83710c9a4a1c045850886e3299c51089e50ef61ac4383837125a6511a284d4431b91141e29f8e5486af1b141ad835680eb0d6c03a86c506af593437d40a788b63e5203ac07507220e4c1ca835b014e5abc28340a780ea0d5c50f96b907220e545a380a71cb101d69bf835715da142450f96b907220e4c03b8075012a2d1c72c8d1b05063e047084b4786b60fcc07f4ac589a62922284c393072a293a1abc35b06ae0402283cac50a12141c5a945098a1614245a34357971a0f9c0d981bd2d760e441c9837d072a01dc03a8b4d22a65ab408e8b3913d20d5a5a6c391171a4ff40de8a1f2d720e4c1ca9567149e2a7e54f8b4cad770d6cb26c3f701fd2d366a2827f1a25141e2838b4caacf281c50684d3140931be2228024983b00d49884a1f95da0e4c1ca852f16fe0df4254424184825ab24f4d5670dba1b8c29f8c1d18de287c4f44acdac9a37aa527ca4f15995ae61ca83910cb9288e098812f1a8d287e5118a1f020e2754512c77b13b9287e512877b143d288e4f1877b13d527a64ed8a23020e27a28c1c9ed0cc50ee609d927f230603421b8c3b906e15ade4f68474ad6b1894a0f4aeb8ef6) (ReplayFast.packedGroup 6 0x122403c88d121ee18ac71188fd006209f426c8f4c891310147328445080e008499988eb249212c473b8e7d20ea165c2b08489035e23527fcc8e51b9e10142154f41a1fe496a78cc149255125de4bb890912f525ce00b801d28052426203840509b21334484933312e5373e7ef8e77093a3f7c25088e88fdf45b43f78eac9abf0cbc7a04d37a41234c2636d1eb09b92ffe8b892d897fb33bc0988d36972713ac0989030824b0de414a812504ed2c86011827696370de414a9288962317546944b09827e05ac7fc4ac388963f8a243d25310ad009e3a08b1b004e51fa10ece7d2c6e39da0fcc67f1c85009e10e80370baa10d432b86550e962c44b2c8b210dc207e400b844724f24e2427e85ab298e009c6e78ac2804f07e43a58657162216aca638ac30e96195400b92790cae2c442ea8b092cb22c8438685ab1dfe111c370938909fa121c6af84e50ad200dc013871913a644049c28e711b5e32d475f8d7a9643087401b80170022175432a84471abe10842184b1b843a00dc2ea84349623087401b80170022175432a86572cb25bc422384310a96108210ec1f916362c4432b8b210f3e2e4cb2c821c96432c6c0fc85d50caa195cb2c821d0dee2e4a10ec21d21351c36a148f1d0ccd08762ea821d0e1a3c7258dc74b0072009c2ea871917fa2c6c31e8bfd00762c825fecb110e9600e400b80270baa195438c8c6d1e3250445fe8bff2ddd504673585690b36111ca0884e522013c663a585d51ce531b6588874b006e00e401385d50e3232e478c8c6d1d3e1c34a328e889e3315a46948e7909ce04ec8804b118baa19545888f1908ea39aa78ccb110e9600e401385d50c7a00ec5908719163739cc6948b1b1cf11c36968870c96432c24b788666963704ec78c470d8caa2c848d7870d27111e863d094229623175432a8b110e821bda588c74b094207f40fc80390caa18f45c98475163600ec588849d1a4a5bc4738857308b22d640638f4aade31b8400b86552ddf111c93c84f727112df627c938896232df45884b1b8942399c58d849d16fb2dec3088b7caddb27d451f8611148126d64da8a3693ff282c4f782dd13fd2c2632b9659002e17442ea86550cae1b1c58487410792536a561c037007217546968d2918f634543408ac2ad73128424855b78d8e536aaadc3390bf63b4a590c011083a122c8d74b098dbe1c442234ac3846207e432b94b703fa2c242ea86c709422c840638ac3071e536a6afc6e30e1a357a58dcb1b1622134c589553baab63d7a877c45709ba43bc23450d99e8e3f142c287232b6e4362831c36520c50d261a486b2a7ff0f4417389f09697074414693fe95232a4426a84d916952ade128803701022adc1ad81fe80a7014ca9d520d89f64832b12c361077e4f741a080dd0acd587e1df82f507fd0c5e17a96b884bb0c5c12e8eb290c71ee4431543ba87622ba036c36501ae01b408043dd87660f723a9c61103b6061a395c7530e561a2aad6c4ef0a611f4e3e98090ab2b4694210551784624b82442c885015d50ce4218cfd025233b252cca59024550a6333821d0cd9509610d85fb08120092985c45b216a11b287dce7521f6386a44bc585112e43aa978d4292705415622792d120a9418e10a93dc9f4b0a9c8ef4f4f8afe355622d961e97c3418c9c4484397c204bc4218c9296ff168ca124b5fa5e2216a421cdcf1aaa1226a1982d3243204d40978d95277e2e0c017950909121d0c6da8c1b1aae36dc33c83f308b6162c236885720ba023c92f827b1b3200dc12694cb03a20f94aca4489824e04bc09a8d95170650cc1699219277e0fcc7d285a32c4a071407d8c1b1086110c5af940b101a3b0cb76852f16fe0a64244824096bf07149df8b5f2616577c1e383cf0752507c3d448438a5e3d3c298930b09e20f1c42183a89f4b04bc6db812f026a36545c1943307e600bcad68127025e04d46ca8b8328665424017858b2a2e3e9433c8db4aa2f455413d9516addb0a1ca8b55ad96ba4efc2c596eb0b2e56b412d919b060209ec0478d571f2a36aab75ca6114be1df451655ad8b160f24ad6847110ae4174047827b245156b633f8db2a867553cad6812f005e5baca195291a52245fab75cdb50cfa0a04910919b1b5550ceaa795ad170604d40978d95005e5bac2d18db50cfa4d7482e88570a6a1194a198db0add736d46d98db726ba417442b96e6add311642bc8f48adcf162c9be56e58cfa5b8e140921e9e934d747a492beacfb0fdc81b52f1a5e2444aad6cda11705553e0978da2a2970a541394dcf8276373c0978dae9fbb4d746d14dcf889204d40978fdd1b29373637484da9b430a54a5b4d5d8dc61b8420d4d55825e36b25f0cb8317c204d40978d951fbe36b25c1c12f17052f860978173170704ec6d7483da12e36620b9c0f308c6018c09a812f1b2a00bc5c195ad011e20f43e6905d247200f4794885700d62f8489f8231183636646ab8dab182e36cc8a5954f1b6a05cc33e92d91b612f866d18edd1aad2e0e0978da104f635541418be1170652dc6ae4be181e62f849a382ad0b1615cca5b8dcf04d237326aacd991f6e3c4484b967d1aa9368613d913f05025b8ca5b8da0adc73edc78882ad17c2355ab70c32f06560622b6fc655088d5b763a096db852a198280ec4ef0b2a4072b6ccb7701395b5e1df8278adab110415596d3ad9a))))) (q (q (q (ReplayFast.packedGroup 6 0xdf413b41db8882076cb6d423da86626820edc905044225b48438929072a08f448290ff128625340ed8c33186e5b3287fc2e311b525b61cc8929852a08f4494896d1209421e0118017291d25b649f82e312c90c8e0958da2847b25b422090870cb508de11e8323046d421e8b88c41187a5b3249ec93d03b607744a4496da2e2310461e84891c7e008c2038f3112da195c843496d85b224a424491711c7e263487f896f12da57fc7fc50ffa2e2122471f84070ba60b6422284410812008431286611ff2266c4ce8765133e3c5c15583971a2a247c0918842931b25643129402927318944b849299252110432d848922e224e471f892907a20b64a01862512e21e044b7493992722414173892907a20b64220865b12e7500c312896e92730b6449483d1280624a4499c4410812198432d82a72c8924b61cf917c925324a43a58747080e127c87f49298e96314462a96cc920b263449986bf0dba110420484071dc64554799832906ce24148968929093e24b2499d55b131a24e449982d90882101cb7989730cca0f3432f862f0c5a49941cf94110f121e1c4c38551130613249668978a823101c4cd894f0f162624a0892cd12f5504606280c71222248403b81b901f925ce16c955b12e65042b79d55b12e60b64a08898d0cae24cc2e984090046101c78b8276aab725cc495898d05b22594aad96ef1345556e4b9898d1256259449c82d9079a4994aad89672ddf0d9c771555b880e1e144af855112ba13244ad92cd8d924b324c6c97312660b644c6914b280526364b9898d05b153f63b8899ea2971104313865a92e725cc78cc02307060e6413b4c658076312a4c6c93712561e0449d492d818a24b2499c93312e71104b6d49398046452a499c48918b63174b6646f7881210144b18f2f125518262a884bc891317f422086f722e20b6447d8681187a4b4424496cd2805181e4cb860b131912262fe917105b223ec34086090cfe38e4968848908121014303832d06be17ec49989968c131024202955a8c0f45c461e82d9088a005c01083ff1e325b344b98d150ef60dfc1cb8c650b42048c5c144898912181cb7782d90bfa4b4424486070c1217948b889390d02181461e8967132219ac1af821512e607d4130493985b2122430386e91335182649c86091335181e2fe94fd2de60d8c4b28607125512262fe84410dee1224b77c6010bfe266a244c3d122e20b64b778488ade70d9ca7e44898bfa101c4cd940313221a044d18657187a310424456ef8dd20b62b6ac6df0e163fc29bfc34526fd5b4e1be9376ac8b1b042ef561f8046005c4528f1f03fd18263048936a9fb110479686f90d82196a8b8d2d12cda45c2a6bc153232d27a64f48e670b2237aaa01d403133a266c3be896493173b6447d477b8ef626244c58779130d2686491891f0ef224823bdc77b133a1e144d0477b8efe1dec4cd496d92da25c43bf896ea823268c4cf87711335268ea0887750f0e268a4d2d4d70eea1e044d254d7933e1dac4ce541192d61db44b35403a66625a43bc8966a6671e1c3c089a0a26b1e1c4c44ff985b23b6647e877911fd319663287790f0224840dd896698cb248c4d081bb0f0e25a2631d2652106188c7694489a9ae1c2c9c442d9a80653f416c84891be6465465e42d9880a0b64732497388825b4a16cc2d9280612246f993251cdd0b662048017003a101416c8e431db23a04472897311f623f4308860511b2136679788f485b3318c24488db11f60b9416c82e311c6237446c835f2c3d11d62148474899b101c20288fd09b21334468933311d5318e2028e651ff234b46318e812dea360c632829501be23ea632c27b05324efc71191351979318eb6a8c632de6360a631d6ef0bca5b547fc8d2d18ca12246f984051cca318c13d84450882101cb228e6f08ae1f4ca0880911c861f2482e867d108a215c741840d28aa11a4b6684ab1cfa15a432d855f0eba3cc2b22d6d51ff234b42448df3080a399413d88e5085232f40149644adeb5b54b79c4051cca012c22f8ff91a5a12246f9844500420a3471180312332465caa08db6addf5b547fc8d2d04f602443e496ef1b065bc6166866aaddf10148b38e64adab3fe46968489026a37ca49cc6050c0e24e2499c611126553f62028e64a82309ec04887c9108a10149df8e65197a526c2f2908aa8073fe469652a9871e09da944d6d103fd494e063895a9263263c498861113213fe67fc8e6f26d232f42448df301de03f44685101a9a2216479493bc9ff344047fc51eb82a63dca8f1c441002e02641cb8096a203440447d516d8b0e4c2a880d2d10cfa122403996d51d053e8e8b388549b9f459ca7e47e19f2a1f82244cdcf091254647d18e432202388c1279592a20331947d192191c8644048b88e82a203440469684051cca3e8c721801d05061f843e48edd22ce360a244c48923c634b2244c017003a3e8c721916d1d02096c03c8dcf091239ba8b6c4051f46390c6e78e6f2432005c00e85fd2a16093471191e31a5a2b3c8b68e82a3c73e8c7218441240545b69688409002e0074202950b21123cbc8b6517188820a84b69516d8cd60bc4a6b51019f463fe67218441002e478a7d1cff9002e34b47d18e77094243fe24e88e8a1ef088407580789ff33fe46e79075880a10b44724ff99b9e39bc7fc88e5002e00742028e6508ae) (ReplayFast.packedGroup 6 0x8f40838312863f0314093844500420c7c091949907910c4e06281270882005c18980c5024e1114010927a863f049c220801706274f6c3684107818a111422081270a5a102420380210e9208d436f8eb71e2e1cdc08f8c17124e041c4aa423592fe031c4a940c3818a026416c896708fe0c4c290897b046a0b64062809912ce11fc290897b024e11140108389024604bc0618910825f1b2c185812708821024203835b063e1cdc7e48c1b025e2fc2189c4072d9e031401184890e1e0c4c1cf8276891325ec0ed80c50e9a1b2c11a431392f608d6063894e818b08d424480c50626026416c84c128061e1c3c48527130d130611a8489018a0c4c16c84c10a4e11fe23f89888983130411ac5c109120b641898523046a240c3c0809903b61024011801716d61b044b985da8b83122416c8523046a240c3c0877a846b08d41898023123508d604c82d9046a500c11a8489018a0c4c16c852708fe44d44c3447f8f161e244cd4235846a11fc18980c50a4e122416c96ef126e1e2c49745238dba0314252c409080e1cdc1948ee288ff08d418980c5094a16fc23f8c33074624f223fc6dd0812101c39b4235894a11fc4a88971046a3c0c49d423589120d140ed81df1c42148c70f861f133a266417382348a470b64339899c88ff129424480c50626076c16c85d70d721e0c3c08405134a25344c386090606077c29189831c4230d470b937f12f211fc38d814d029e208441287bb1ba2343440885c107b6465411b45d789120b643c08916894b1224062831303b60b6425284090a4e175cabf89850f1226422ebc77f130a1e2c4c744a589120b6425289930f02263a252c2d903b6040c04c84890efe4ccc4b944898132076c16c8409091212942f081030d8e2632252c09912c2122406283130132076c16c8965094a25a4a0186471c42247404c891f1e0912962048023080e149c4af87730f0a25ac4b386bf1e2e1292244c3130046005c2eb848907420e8c10344898132175c16c94030dee455424446f78046005c452942a8baf0c4c2eb83a3053202640ed82d912ca263406f45d7862602642eb86f7070e12a237bc2d90046005c0ff8f1f2805175e1c784a8818b0c4c06280990dee175c4b446f78132076c16c8919120a040c4b090fb0e4639fc4b285ff0c1a1bda482c2d903b6246448a8099120a1dfc4b0891f123b24ac0ef81dd1239247e3158958923b24fc1ce894692330b6438c809928061c64011891912370e74b684919813225940ed8023002e122406f82992c3e081a244c2d90046005c4c689590c560812062c313018a12241ce8905051a0b640ed89150f021dfc4c7894d03be245e3bd8936922b38843918e1a8ef73c0c4b74609880e1014304448985b21e040ed8915120a1dfc4a1898f0ef61934244894c922b008c00b92890046005c4828f1f2da2081a482c2d90e320264a0140c5818a0c4c2ebc3a300464aa2062c0c509830264a0182d8849f1b3c2f040c586261304127839d1206175c4a881db0efe264c49d81df1c3603149b6849d12f9031620380c50d86127a062c913018a25f23bfc4090efd240e0ed840912061b0449c85da9207008c00b9155040a175e7818970849f13040ed8023002e25142eb89031326081c10188a5049e267417286491c81240e01180171e3e45540ff45d78626076c204877b0bae1dfe36085e08ef7008cb6845d78982264c4a281db12a2078471086491339130618981db00461afc3a6870f094b0e8c13b44899c4207844a143138132076c16c89170912129449083130f061ddc4918925094f1afc385874c86270c4c48a84a522aa2482189c91d094a248424484070982240c18989230d7e129c4c54313862612944908099122e0b6420484070e321dac49283a91e2e1b0c4c544c1894a248404c891705b252744918781123d129604c8917094a0b62244c099122e0b642448921094b1e1c48f44898132245c16c8489123a1e2c48f44898132245c244949d1206148448c84450882101c20295ef065e1304265891a89130b642228441080e248c299877d12420eb636184a4847b1b242524099847a0b64222802111f602641c8839706fe0e6409191e3088a11041d681bd091214cc6348ed889130eb436889a1122a2c8448143ad888a110429886d112461dfc48e409980462ddc0118489120a08f404c88fb07e61dec0ed82d911b653fc1d6837b0bae19ec3258d1512460de442145d78046005c6308e411a563fc413e8e210bae081a482c023120908f611e80232b9d2cd61df95f89283191c4a04b2198d2262e0628918847b076c16c8445004208f41cb839106fe0e64091898b07fe0d8c1b089a1133e243c33d8df1025236d2487c90f018225324cfcddb0252368a4c5c0232dad08f6011823d07fe0efc139423d847a008c244423d802e008c1b182d908825b64011827707020de411e40998882005c04c477b8ef60e0c59a8b208ef72cd40118b7705b23c243bd84450042262c091811f186e26744cd8765133e15541e44c379e123fe24c5c2d91e1226840ed898a966b3c240ed82d9088a00841cb837f0732048c4d0898ba3c6111436894332b7e23ec4b6c96d0ce619e4735496d9cfe19fc7364933931e19344ce4931966a24c2368cb830da112261c1827683b712240ed8c5b18ba0b64b668933131524a6a859518920b)) (q (ReplayFast.packedGroup 6 0xdec1be88df030e23f49688710830f02643b191fb11620fdc6f8838106f221a446a83e302720dc2062c0990ec6102420281d9018a0cdc0fb88fb11fa237c0c385fd0c0a1362062c23b11fe02641a984410cb631ac12e8349069a031433287a6869b076404c87630812101c47d88d111c623cc47a834d0d723acc444886710fe1ee445888c326fe1acc46f88fd0d8a07c436e86ad11b61c04a20434986a608ec10a8409080a13341a485fa899b02640118017003a0084333879b0f3a133212ec23b04ba0d2612a907484bb08ec34688e484770264ac485a50bfe03f447d88ff06a6085422084790d121ca420285ff086217f4314862b047618040ec85b103e2172c35c80990ec609744b18967128e3acc998834884bb1ae454a8607132e09744a746078d7202643b186ed286e22dc4a5887f1d6518060ec834b03e2181c32385ca847723ec2208479080a17fc218862b11fa0d4c10a82370bfe097c1a188ff088211e404c8405086218ac314865b0d5e17f423187630dda22dc44f823b0d0d17fe20284072b1223fc04c8599097a0d4c10a844108f21a242318763046e10a403b868f04c20d0c1b383590e3617fc566863d2a7e23f430096990d0d1806302898109a224322ffc353042a08dc220847908521a3c13083670d12562447f80990b32196c39585ff0c02266a395c72b0e6f23cc32388fa8e57101420384bd1d1e5aac75346018bfe2654300898e8d1f0944220847900ee10a43949589013216641a982150b4a1caa303c99512ca266c4c7868f129917fe30385ff0c0a2642395c405080e12f40118017051a1cac3d38337283e081a395c4a906e60c349b1828d003a008436f83411f6e060c0744729ab1202641a98215088211e4344879d0ccd1c264f288d48d13102420287288c4f1c2446391fa86a70d4c33643378c4e0cda1a9c09906a61e743cd868886a723fc471872b11ba23ec16f80990ec6102420288fd0d620d3c33582170bf617f430e86ed25aa0d4a395c0c50cd51ca631185fa867b0cbc19e82668c1325dc30484d709aa2622304c90b0c122442262c407080a0394262471b8d7a1ac44a746f780c610c2347c601286d1a36202868c8c93008c00b801d00421922346c077085d1a260118017003a0084266464991c650540d088d086df1c1c1d8836e8bb723f4470834f0dda0ec4a1d44cd899a50522e5c99312c22644a1b89488b6302643b188ff11ea23f447988e311b61ac41a7864d0b621bb499885ca866f110420483370d8207d433085da86970d2c4a2894112850d2e499864b0c92264a192c5a52b1108de11b88ff064a096c1a5907486a717f447d80990ec623cc3238688869717f404c88fb0ec60b4c220846308f218a4315862311e623f447a86470e561a3446e889d05ea22cc471834f0d650c962208405064a5764a8c4325880a102411b8f2f11ea23ec12683250c0a17fc47e833711e50c9611b840508123cbc47f88fb088219ac17888db0cc2192c73f423b8c8e23ca11bc2d311b223fc11b820b91fa23ec8818611115e2324105823b00c60d2c83a420b81321d8c192820b24de24021a5c6110d620d4c04c876308c61ca211bc0990ec60b4c38d85fd11f6077483a84632b121e8c3cc88e30dee24020eec5fd11b2005c00e806300fa189430f88f311ea1ae4323823703ba077c46d88df07220e1447188e106960ec43474237901e08da38dc017003a1014494941f11be23642208023002e007420288fb08f210c403c85dd0d8223cc1028bbe8417082c10688dd0cca23d2357c4090d5e1ae435885e113210f0606c83c084770d4c11d47118dde1ab211dc23b1046440a37bc703076e232a19bc4092c890c4e19b831287570eac817460989a624222ebc14d16fd17062038fe68ab31b7c38843ab875611f2299c77516b5148e09892048a171174ac342358ec608d2260c4512cf106ce1b081b2894b0d8c510449f8d7e1e82244c48b0ab111fe00a911c875b0c2c92b406f80de3de21adc4430e710c7e017935486270cbcae2423588c63a4a0edc5951e7104be3669448820f58a484440c588121014b4040c383be097204ec15f1b2902660628127013a041c061812f063e0264250823481330b640978099018a030c3b5895103b6030448941db813a04bc0618951018a4db41ad4099818a02740618099128e0304063890726da256a097c313013a1b742524107818602640978107128e027406281270812101c1d48f170d86494a097c09d018a049c0ed844508821afc38596d50e9a0ca4af74107813a031409381db05b21114220810726da14cc1d68781025e39d42858978875b0314061809d020e4db44a8835b818e25f2083c107018a030c16c8781121d0c7e2228441080e0eb4299412f85b21c8c06280c3024e02640ed831f075e287c6f5829f07b63c52083c0c50186244c06089508187455404ec09905b2500c04c82d90186041c18586cb2daa268ca7e80c5024e110400b812f073e0272097c09905b20c2c36596d512d61dbc4af8021018a049c22283890246101c20286d1286604bc2908597120e256c25e84cb12b908f63648407093d041e04c8107128e08f4250895b09ae1324483941712b908f616c81db013203141ad823d12d61dbc4af852124a50d6e62f89650cf6486211ec70b0dbe3fc43649252820f0b6420387710f0e) (q (ReplayFast.packedGroup 6 0x172e6f685b1a57637ca29ecc27057e35821aac85510b2211479496c284674f9cb5e83bd182617a444a88591e5221743db86d9041a0abc119881300d60d5430b43c387861e5c9324539a4260f7226cc0451d8a21149848669293513368ea8884898b0f74222d0971ba1101e91c925e87bb0f746ed43e389de49321eec3dd0cfa0f8c6f84405a7c249a21f1cddb080a379c8918cfd080a379c20383e2888337b42bc8df28813517c6f64407844e00b49d686851be60a5c8b444059bb6379c1f18405080e065c6f78dd10baa102434291131be51026203840919f910162028de687bb0f746f344058056065c6e893711bdd0f8e6f383e3080a110467d92491bbd11066f8926910ae41748508cfc880b379c1f184051bb600b41138441275910166ed8405088319f46f84405808a37447918feb1ac20ab493343e39bce0f8c220802b0afe1012220cd011bbe00a460f96468813307c9104407805233f21f1cde71bb6101c6f5845707c5101e7858dd0880b03cc5e643e3a8c63b9a1eec04527c222521dfd22528f50eee33c8fb4876f005c858912e814f00fc22d802d014d0ec609f837929d50e761bc87f68613519463e4307860e0c243d84371802e3d821b7c73f089e58321a9c67f1f650666025800c832b044400391208323057c2308133232d063e0c78199032a064453d434f89d6229a1a6c7f321a103469c3843725650336068800301990d2e025845f21da000c8cc43498956585a1a3c01726e50cde2e38851289d0c9622b9326862f29943078a68847b00bc11e42df8cfa30c216cd24918ed09b610d866a849f04ac127425d802e1124223424fa21e598211ec843012508ee22f815924163b340ad907a84732fa4106c6752d7a48b492d80d5041908de1bc813f162d08361de907a841719d47ab41fb846208bc70941f584e63c448b541e7a77e38da0efcf43108d07760149468830f115c45d92fc824715b4b0e40c58d7a4dfc96b87248187050c8c440998302534a011c2df07b9007610a866a802f026400b80c30f2a0074010c5e50ccd007600b80c30f3e23f400e88f5018a008437080c30812101c0c340218042005c06187950ec6008c0ef890111be0ec431340c5802e030c3ca80210dc21b2c204840706161ab438780c50e021d8c09188af11921d44480412381861b843658409080e0c2c356872f00420d3c3b186ed0d6a3c04474401d802e030c3ca85fd0419005e00b80c3003a1d0c16c40178246238c00b80c3074607720efc8e111f609b416f88dc83bb048c00e82d92b52030c20484070046061e90c8730818b0edc1d88956803b0074478402391b60b9447d40178186005c01186c90d7e1822011c0230246005c32481c9030e030c22296d511e224040ee80c51f2e30aa0eec409080e1cc2011c02311e1061eac48c288047007416c40218246238a00ec12311c61e2c47d40178186008c00b801d00425054a0b823d11d6131c47441239e32030a062c1f50a6e14e426288ea8187077c061941f0246061c06288ff11f6077483a41df830e093a091c0c30246077c31e823903f6079a0efc123088211e4ac480990b320c940c380c3046e102400b8ddb073a025c720865b054e1b3c5a384051c6e329c71e91cd1a29048e0918099088211e40c380c3046e19840ef87a72d6a0d2c72041df813256240c380c50f32082a091c44101860e44330837d004211141c9812323c6061c11b81df11fe08ec46a8de51a3e04ac6d441df87ee02620c3c0c511b2030c062818711f60b8c1c888da8187097447f80990ec6030c38d80c5030e077c2fe84450042236447d88fd11be50fc17188b111b621a48f183f7072e0dfc46a812311c22794281965a837b06f476a425d8186093e062820b91b2082c47f41df8186031412789310046005c10281df1c3d093e04c80c5002e0074127807d080a10ac062825d030e1014ac4879d0e19093e220824e84bb08dc71f88fb04ba030c47e425d818a184446c424facee11e4a8c41df818a236446f81df11e508e639b88fe83eb14f446b40c38186562436e80c50812101c04c87990f46061c90c81f50d5a1bbc106c017003a00842029429284a199a0fac4451f09061e46c88fb05ce238a061c0c5002e0074202907500c601f421585fd0c4a23fc30f818711b2237c479873711ea0d1c35e80c2830f24dc4c7894d132a077c35c820d0471031647f80c5030e07d4062823b11fd07d60fa8736830f031431e88ff0812061c34e85e10e6d061e0c38353062e478c04c83f7042a08dc1af8261077e031431e84450882102400b801d0042093c2f0861d0c521b3434a92a30cce1e74295961302a21c22127c8ff0e6e03120c3c0c511fe061c19b8736830f093c47f809906a61e9c33280c50c7a1abc0c3424f86a623fc062826d047723ec32588da83cf102412740c588825b6c062418791f623f447a860503cd03160c38237018a23ec47188db05ca3902062c187018a23fc04c876306a609b447d88e311c21c1c1b78833118a511439288f3066e1aba0f3c0990ec6176c471418786a6085411b80c506be09842fe823b11fe02643b18441030e19848a588fd0722237c1bf81e70e0e23820c3c21506be09848f185fd01321d8c0c3839106fe237c47086bd0e0e1c940f388bd11fa20c43cd83bb1201061e63585fd01321024011840704ee) (ReplayFast.packedGroup 6 0xd40288fcb1f560ab40a982e921ee06923c5cfc71acd1d4639c878b0ea11e6614f81430a7d1e2e091804b08ae595c3bfcfd71b691d463a886088ef736049df8e408ea33f1c6c047398c121ce43a88e728edf1a3439547519cea1d34b608e3a8e9b19f43a4cfa311291ce6304871b9f8e35ea304c1230e3618248808cbb0246012c006870e8e5f161c24e80f11d321fa4066460982461c6c9d2872f1912048c2c384572426329c95f88570fda0b347eb82930c12324a397c1230e364e9465d4729807a47aa38dc1231b9e048c38d8123265a32d238dcca11ada38bc9098ea91c211a4e9098c8e824b1a4c38d8729277e47b466c9695024648245fc96c51a4e33b40a984fb02491ca6349871b0e52048c63d932d1a191ca6091872f0e52387a397c4530546197c33086c700e60afc09185cd0d8a4e9465b920919111ca69968cb88e371a4c38d91ed1a491c6e34981230e36344c63f802d20ce1ef4422949b0bca422c8b38cde8e37048c73984530546198432f86c700e617343628e1b196a485c73846c58d321caa15fc45305460afc7b1469382461a4c362871b08ae48bc42a882d108a161c01087291a4d008627384b10a8210343a780208e53115c917885522ce3364028872923e233b2394c457245e21548b38cd91a2a04b43978fc11a591c6e38d8d148d8b447c36247259f8e35c2362c1230d8a13943928e0d265a329a392c457245e216479487251dce04dc39446939a4a447c34981228e6f114c7774731a44a4cea397c5870d0a0f6c9ec885f100247ac0d4472ba5a23bb4223471b98f61c6c68647298b0e114c15594a90cc232f438c86852c961442392d3a519391a4e65a8e3b1c363b9c7948859295255e473b43e18d260f8238dd4d1244a3b9a388c36d06f242b4676470f9fae324a384c035280918ee7e2812d09d61c1c31d85108e0f022490e41238246379a380c6c921951bbe14c95f28ddb15cc7a646dd9f465222029c153055a42fa00bc01700a51b3e00b96de80db005c0364519802e1462366c01721e11b2e00b90f281cf005c07346c9802e574a362c0172d75035e00b80d68d73005cb3d46b5802e4f2a1d6c017075901be00b806e8d67005c8e246af802e547a34ec01726e91a6600b92788d2b005c7f6468d802e400a344c0171dd5172e00b8bc6888f005c2234025802e009229dc67d15d90ace1ef881505650dee3ab85a883bb005c14a96dd088e0b34a4b827504e60dec0eb821b0d5a19c427b83468247077409186890b96326484b93bf1ac2374492f905d10ae225429d86791be5172e09186890b96376a10fc80d043d172e33e8c1f15d914ee02584570fae211c42b920b1d9a104420784690a760ab42f292591bd9048e6f881dd1932048c34493bf1ac254246f58457250a37ac23189e90ada172a313d4c91c01048e6f886890246368422b8ddb1bd6307c34686271bde374434187d30266597a346cc1f0d1a1a146f987410d1e37440188f671e991a3e15393568d1b307c28487d28d13048c67e468781764e22334d1510f9119263418f408bdb0ab48b192aa8b7b005c2278447076e42c434c85ed25d216f2323c01723b5189e67e8ddb1bde00c4341921e8c0f19d475c45db853e14fc126903b070e3eea091cde7002e189c09145b3910e4482091cde70b66048c2ed840100960a7c29f8127028636546f584eb016a425c15d860721ad048e6f38ddb0246447c2d9462b8cea513c2e3955c8c5313b45bc462788a2176c7f692811bd9183e307846a82473f5c6f585db1b2a189c33e86851c16048c95d8e048c4f37ac2ed82931b2a012c22d846b24ce215c15687ed0c1118761b694128c1f215c7e28b928c133fdc856460780663742300d46b291117fe919947a8bb7176c6b045fb9d8a2154a4445e1a576390a091c15f0245176e7e385b383ba32622d8c4e70ada144229ec4e70ada144477996348a73005caa844c5891e4e22220cedd0036573a203c2cd08fe47fa1ddd14f0ccd07761dd8de7098a101c0ee43dd87ba2152203c02d080e33f21eec84508810eee1ee929d0775136602284ef1f72165426c8f64877707742628de70a720eea034c85500d2211436c949a89b3054c25580a11e6e49f21ddd2271ac237ac6128c2100d20eeca3d85ca857f4b4415f41dd83ba37c2220d15f293507760ee950907b9084684592d10bda0eda0eec211088213146f3853d09b235842d8822f03b916c622b8c2f185a37f4034846928f6161470192bb1c1113660168d051a02334c77293df06aa19fca3d87bd1a12340c3ab84d88a7b0f746f3908b0a7a086ca55444187ba13142208de68a7b115c84585e52936211c424905d10b23e842348d012c4e1614a828d08888317f422b8463088235846128c211bd601a4a3d84691bda27a42d8444188ae422c2f2949b109221647b38468842308442208df107ba0a8c22884c503b2198432f87450bbe16e48724441842237c400b83dd0546379c22b91db22d214f422084688a7b0a8c0398fa30a7908466f885e1098a07641ee8de708ae0a8c22986610cbe1b1c2ef85b7211637ac2ed8d6080d3021c016804508ae100442b885510b23b144228f291d9a482ca4d927d00d208441de80d504560c9c41787f5111e17ac2d9880b255a13ac0b045e19bce0f746f8845700e60a8c6f5853d0bb73e8c234947b0b0a)))) (q (q (ReplayFast.packedGroup 6 0x30ec70680a70cf2390c24cc73b0bad101611d840b024641e41828ca687a708ec22883d3240608ec20284990a2217ac1e984570d26011482987bd1e52211442c927d06a612ac74183e30c0117ae09480b52cc246842d987d91d8a332c4248855263a0d4c25583e3199d14461e982a323da1264202803b047614448f6823b057e191c3048c888a2304a405a9661234216cc762885506a6191c8b48ccc893308ec202849908a20634205808b156a003224cc3051c8210140c6840b0116003418293711c7d101611d840b0246052c228907d07a70c1418a8e40860b08ec9fb84050816022c3c58457093219f4235885d103e215c402863d024608ec44284570cfa11ac42e87b7103e215c40287ed1e8e140c05a8129060a144413f85c70452181c31580050c2e0bbc21e86390d7a1df41e98727021d144629c8e1c893312649fb823a89331264202806308c60b4c205808b0f1608c42fe8263085e102c045878b0d062c6224cc4991926447c6da44998476101424c8451051e3c2ca988cba8933102c091808b0f160c1424c85391cf5126688f8647196d0c162bd830523e9101611d829326290c56124823a860b4bdc9be423b8476022c2058daf060a048c2f08405196a0c54a2788551d8a598438d4315847636bc20583050246022c2f08405062a32d2202c0452322414c73887bd1e52211442c949b06a617948538e76860b0c142028487806a4e7a202c23b060a0c5438d84571c7619f42358855108a21fa18ac035223a39d2182c305062a0f860a490e8862b08ec65a8045080a38ea182c23b180639d211dc4870bd60b4c04584570816205409185e10df648bc2fe88551d8a21141828db51832305433a87e9277e355c76692ab055a17a4144939d1fd609d411d8d9902060e1c18a85c714350c1622b922f10ae1fb47e28587080213ac5fc87072a4e0c1428887050d76484c6c08c0f21ea42b424c863707c120562f58833051220549fe8c92902b484c9978d56890f17ac24391ed0816324c9d2880f9806048a243c4eb0bd60a8c22984570816300c09186fb0b0e121c9174603a576388a2f5c81510ce203c43485eb1b4508ce30182328bd739042f5944e90d33c2c40a480f902a2224434880e911f02eca99488990ce29dc40a8453055221a4a988c9290d3205443392c30bd717ac42b4867902a219c4198869101f36d4791880f1aad21a69b88db28bd71fb49e441cd839a223c2f5481590ce2054961885710ba201440f886910662212443c49d28d922163418db51b3209fc2e380330452079417482ad0396599a434c869102921fe2f6925a90d3447c53b88331925205640a886788ae20bc6d148518292462240ac08b0816178440a883388ae20be2bf933d1725205640a882f106300d49cb482f9b6a324c1ee8d98904b0e3cb6445b3809616ca411c457249520863238e12902b022c2058c030bc1204e09e900490231a14741480f8cfa4372405d1771ce1180665d8db5232239ea2f0c601001a178440594891f46202ea968cd88fe711543444601801a34942f0c5e10c0217840918457245e215c3f693c91e464d8c6ab45e182461fcc40590970096548486e867d0cf2178472a480b9e4635ea3f9c1230fe6202c22b946b245d202e4058ea308a6012ca908e9f0d124aec6e38ea502aa1644b0e480ba6e239d23f9cf231afe4dc46c047e9a74e324a121c03703a22d2c1218017209913a61539350818b13a406247a19e1639fa1cec4531ce900363c5800d073916ee2c687a119c115263f492092cc233ca1cec1230b1a115c234885522ce3362006c123001a1e2c3f985bb0b1a115c2348855105a211469384b10a16103467685e5059a0e7433881530e9e15222ddc1230b1a115c234885f1002217440f8d0d265a31ec9df8d150cfa09fc40585bb1a59202e2ca8a5c8fe71fcc6a7844f088e191c27a8d49290633d23f9c0730b7a34aa2ddc3db29760ab42dd815302f650cc0d447e999c2142c66845bda5a216f21b8c4f506e11eee14a91de8f171e2c00647b19fae36c23c5c53902461e2c0cc87b08f73054cb3447b18b1a115c2348855105a4cb42288cb70a16324c3d1c4f5088d1e2e29c878b02451e8625880f121dd1e2e22b8e1d0b1a11a442a8845105a517c2858c9d1fde36623a8c79d19391ce63bd8cba8e6347d464946099afa46446ab4125824a52e21eec02d179d06661498c1c824b48ccb30410d8e624352006c00d0dba1822057c2692086339a006c125001a33642318125001a115405781230c12161c0cc8457277e014468a92bf10ae21547e2882d088e3dcc27281532926349c8f88b9319d902be0918125001a02bc639932d19a902be09186090b0e0664092800d08ae043439c82c307ba48bc42b8855108a20b43a88c75015e32042738aa5007a53ea057c2c302f602bc01e91608ea33f1409684eb0a16410c6408269190d04362c38457257e215c3f68ea9059a3db4056801b02a609e41b6837918ea04b408643dd87ba534239ccc79265a342a304c125001a34920ccc1251a5600363a887390c12048c00681991fae36ca3a6d0c71d0106667e381991afd00363a881230e7218243c5874d1fae048c3c5804b001a5b046d1478b8f163f1cb608d708f3b359c9df8e0c8f173f5c3c5827f0b0e115c95f885f1002217440f88571f8a19f409b8b931aae) (ReplayFast.packedGroup 6 0x4a9c03488ab19c51f8635d86030572102c069800d0042029c22b84ef0b2e22ac67188bb09b221549b28d508d77034c05386030d763522301c603057201148b3942c8c07008420580d3001a029c3018cd88d77494415c460385a648645f891328573034c0538d2901a6029c63d802101a60ae40538d2b057b0aec88b42b980420b4c20580d3001a486405382b9277e2f448998c828573102c069800d0042029c66c82b91a4a522442a884522be4aaa15cc0a72502349c2778597218e061c33c8d2c84b312843558a3681a74c940694211a516210a069c0d30422091e9248e1a8423008406982110816048c123827b0096034c9458d9908ae5a2a123c02f2c990846169840b0246359c3a8946704f6038a069c0d30422492473942118042034c10892490062102c9408e71048e3ec491c8123011a56945c142478062115c2058cb52c9a0a0c73a960b106508ae12382590999088e80791328423034c018802105a6029c22b8211031a59242c687e108d20a0c42b873920ba02349228ac52a0235ea108c40b0246084411192491af5084610888951111084601882d308ae1ce41088283277e3dbc7a64223ac560ae479f421185a648646448bd92265034e069817388162052069c173089e034c0188021042209eca0c4211ac9a118c20596b1085e3b820b9c0d3004200c422b84631cfe0a0c90f896d1d0259346bf96b11dba59fc65c803d0c05034e06986bb02e5034e010817300960b4c22b82bd0422034c13d828325165a2c6da40d3809600c40428401011e4ca48a287c90456088c7628845060e3b3490592ab077a034c36c907a857b008412d82bd04f6531a15ec0210062023c3e48ec51d9a0ab41f990c0842300c465d82832c9905ce01082d3243205cc108960b19124944a6c8d7c82e700840b982bd112b519c9288283115639ea15ed3bf05a648644558edd226600f44118bda82e700c401082bd28ce48e49288283011a05cc6c848899b020a0ca3342bd911200c415e8c8f050619e444e8c91218e323215ec25b11120b4c90c80310ef60a0c33c9083113a360c6be83fd2bbe0f8ca9e8fb9057a1bd4a7248898062115c44a921f10ae09ec141905d2c220232424c4ef0b2e22ec42a92bb26ca390a405c5a32abd16ce05a85b282e756940b947e188ae4c8a29dd5a52a9d10466c091771cf50f761b8884283b75694421402188ae102c1ee802103b6383471f80310a7638ec4448e412d26104444e8f4d1c7a16348bb81228a773834018857f1e9a11a413d885720ba0b3488d937b1b451046018845708160a0ca339221113a3d3433c8cad0b1a390cab1812283b7008429d8d7080430f7422b840b03b60084018912304fa10443f0889d2dca3d342c6812322ee39e44448e7a8fc3115c65c88892dca1f82208c3dd004209f4891803103b6115c208889d1e9a15fc4058f668823115cafe8cb480430f740ed84571c3e008444484051c41008622b840b1c3615fc234885710aa4174422882d1092008470e917702464914000922b0821212670d857f08ae102c64e889f2c9238744248122913f115c9288573194211a442a8845105a00820edc3dd0a76115c2058d67006209f4b72921f1e9a22746c086850afe35f46c18d7b03b6488a44ec4570dd90f7629d80a708ae102c0068cd91a52343468a889d1a4a222469583dd0cfa31ec235908d22ee3eac42a8ced1a4e054c41684ed2ca1227605384570afe11a442a8859105a3ca47738c7b22ee3eac693815323c1222631e803b0b79221eaaa8e9a910b215c434c49d21b1219e33c9630909311a442b95a520ba59d46cc47e19c42448c65d478b8d0a528a301c2212289180622b80292dc914ee300878b0a76180c7068e410d7700c435d964c8c07102c940860302461f84a5c885710aa4174762917f2cc238846cc844f0d111f8622b8e1d006209f499146038fc213bc2cb818711761a143e4917f0c051f869408e1d1cf600c413e844f24421a14b6e8e7c8a771e2cb49853b0fc2383229dc78b2d2614ea419d2af0245205699281228fd319f41408aec8f171804053840b001a345438d8d2b0e771c1c02580a72ad64e343428ced1a5a1c9e27a814110b51c6e05384570cfa4a042358d2728c22152383c6471a4d1c160258ec5108a028c90582ad02a619ac85e90708d7709eca5b46018c0216d471d8e1b0d2700c413e964c8c1319e42bc8d548c0349242da45eba2ea45fa2ebc27d00621a142c28d548b6b029c36e8d2480a7012c76288450146014c9054511850219f43e943dd814e34341ee8d14880b00bcb7243d389ea0c562288446860b433c773423b893a2742107c5c70b0e513c42b867504fe04dc44340a79fae029a092cfa32585029e11d8451014e2ad409241cd8056490a053c1cd014e0c1410792271b31083e1078124860b0494053823b08a2480c649420f84761144045840b20fe00320e6c0a7062a36d2092c0a7060a368a053c125014e0f4c20281d9008a022420080b5274e414c01586750f7e1ef400788452936083c2da81cc880b0634045840b0f1619d49d3412584764a7418280a72906049411d84510d2a32b47e38d74824b0494053c23b08a2102c091814b20fa029c11d840b02460c142028e3d1f7e35c2202c23b0816048c83c830528ca329a053c23b27ee101411d840b02460c141e98451187e)) (q (ReplayFast.packedGroup 6 0x3ca442c8085014e517c95380f702c2422c6708cdf07c6339a0b0c00d000a018c20584630bfa10cc117812584c627d207bc67f1f5903b66a686471a8d02be24e84e2800b00140578085014e3f1c66c4005a5020012027ced3068e199a002c005009e021400680a701da19fc9a0925b10ae0ab43f682950e2209d2076c085014e349c95d8d2c81ab0a549bd404f809e02be04280a718f5013e0028085014e013c692863d007600342fe840b0c06021400680a7015e1a0c68a40af80960214053956b0e0d013e0028085014e013c9df8cdf000a18f401d800d0bfa102c301404f810a00342fe80a708ae102c02786830cfe346c721844f2222111c34a870d09ca3474825874f0ae6150479a9614809f0214053840b009e048c2c6847110aa20b4692844f0d2a111c69384f50a1633b2027c04f081645dc7d591dd010a00342fe80a708c6102c2158a391a4d013e042804d814e3362002c085001a029c22b80ed000a321402693bf19ca522494088551a963b14422920b1d9a4c7495580d5055a0ef425785e50bce17a4337874f0eae354c374867f277e3394a44885d10c215fc6028c010f1a1e3c390871d10ee1ecc1ec857f180a30043c6871d10561fd44178160809b0214053800d1a3e1a0c9618855108a013443f8ce4809b003405380851a3e4b0c42e87b704521a0c026922b0c25013600685c90b86029c0428d1f2586102c22b8855105a15fc0268123108a215c6028c010bfa100416696f10bca086c2068279095e0de431d8cf6809b3eac8bb815323c2352a002c0ed010a00340538675289e171c42e88550f6e2184422857f01ee0014169804d00965af49339281245a4aac1de82ad0db617a4157820d10321a445fb88cd04d21b5c603872322b1013604280a7009a1104639404d801a513c42b8855105a3b147e28085014e102c9df82bb009a048c50e8cd10a9213ac09680ae809b029c00686750b8e513c04293bf057621743db80f70afe21840268ce70e461ba431587910c2e09ec1e895d6809b029c5f18bdf05a609a41fe8a1519c228bcab583b3009e01341584005801a513c42e87b70cea171c07b80ed10aa211404280a7024a48b495586db0bd208e4a278855108a4aac2f38675245a12bc36d804b24ce5af41de885d0f6e171c07b881f10ae201422b822904fe083c44b86170c560bbc00286e70e3e0f7c18190b2824b0034a27885d0f6e19d42e380f701da0214053800d1a2a19d42e3944f10ba207c22b822904fe083c44b833705d20bbc2f483b3056503b60768125032d08967dc83e302a612ac5cc920a832f029c0428d2a824b003433a85c7289e21743db80f710aa21141698085014e049491692ab0db617a45f5820c824b02140538c7b010a029c9df8cd881ef08b4375861681db02140538d15010a00340538d2b04521a0ca2785c704fe18ac19b885710ba1b642f38f47100a1edc32780050c2e10f431c83030d6e1ba4a3b84af092e02de05b8402810b00340928325032e226c0998f53005201140428457080249442bf92a7179a21541aa80f701da3b1418393a91826496c90582250db2209a0cbc325024a00a400681972432102c2fe86bb08ae08cc928872909b24aec8b3885526ca180c71844d98c0638b2119c325081600340928029032e1aecb24925102461d4426c8c391c5e19d49d482331825136619281250d76003422b84d909de165c0c386750cfe38d23a8ce330cea2b7a192c00d024a5a9c0928029001a065c20586bb2c92048c1928751102e22ac3238d6c902f191c7084751801a1aec092916f0052065c3a896931c291d46192840b024a1aecb2481231156359a192c40b024a003435d916f0052065cb24812324a209ec70980e31add0496092800d0bfa102c06983248c07113c15d828b22ae09cc33091690d8e086c0eb8602864b1aec7108751001a049402582d308ae19d4b5e9267064a0ef42f482af102e1fac957800d0ea219d4916804b24ce5af41de80d51112115cb45816091134a043a8c1250d760b4c3a84125a4920492410d28325851ca64108e10824b1aec7068729024a0032394c6bb11121ca46508fc71ad91ca635d8e0d089e1aec00692c310aa20b444a84470c8e13943948fc719451ca641187292ca1225635d8d6691131aec70686bb1c420034961881590ae1f8682e909e8d77102c35d800d08ae45bc1178ee50f7a4ea4794885908d2118c03185fd086609ec422927d26be17943f09649024615a4255800d0bfa0fcc83795d103aa09941b3929915351f862fe8263172a2c5436085dd099e2a0a35dd2490d751c9e939923684db09ec166826d20811aee006840b0d761f8433f8815026a210c09187272a2632d473b93bf164e35ec9408e708e4f102c40a81350246210c00687e10cfe1aec22b80211c861c9c71d4815801a1f8433f86bb08ae0084018840b011a417442b8815006202343e4884508ae3d2c2fe8463081610aca848cb509424efc51b91e7009635ea40ace3b1c86113c29a873f203a38f23f0c00d0bfa118c205842b147d1aee22b800d00422b3c35d8843143a390235dc457004200c4567808d0f92459c39c410f89d6043c001911a8c070aec91486c527650ae6034914081a70a2c837806984363bda010c0310d0644ea006c0a708ae102c01080d3001a063415c86031c3e2fec35d87e11a86) (q (ReplayFast.packedGroup 6 0x4dda177c6b5068d061e3ca926482e71d3c80f4085830e360404282ef08a647b40c3840b2bb205ca192c04d168102160c38d7f030e35c41778297030e0bbc0b99481064a02140c382ef02e6098c20f84530cc21b1c2ef85b708161c346b3822916022bfc30283350f262c0a19ac681030e360a192c2a911250bbe66c8187830e0bbc16183250156004476f82c3015600f405693bf1a8a321401580f3093a51944458d4b0f7e22ac0bd87e31a0e467c67b4325800a484c69e42ef830e02146958fc71e4639fc149826313de329472042afa30243d2106c20d05de330a0c3c187055d0c1e4fd89f90c1627f2177c20d195208a464f42b3891e02fa0c3c40b0556061a157c2af0449047600c811c855f112c223840b1f8e3112119c4a10d562742112c0051a450836a7c8e51045e383a0eec329066a099caf84173800a35e2062d4651a3902160428005018a05cc66c8d81000a35e413d841f089a198436385df0b7235ec7fd8d671afe3b943df8fd70fda42b46ab417384f607740b9820d1a55077613d80050816348c736818788a6111c1669659201e41040ee937b0036086c34d86970a023dcc2ad8670818b03146bc827b19b24e8c64440c584f603140c3820d889a41620c3c1731f8e32120b9c27b0896107c33086c70bbe16e482040c59a4639b413d84532a6232ca042c27b000a4fcc6bc889319b1013619c8f1d1da50016042804d1dd20012042c0c5009a00148548fa104f6084404240c582e60132002c005212e03140c38cbb041a329a0c3c0c5010a00142278bd917aa0aba042c085030d083e2ac8564830f03140268187041e04ec0268187267e031402684570a22329a107ce3b0c0232d20c3c187009a00145c1820f271639d2107c13b0099061e062820f030e32d2107d33f0099061e062804d000a115c6538cbb24fe0a9c82e885725861e2c65c85d526a232f2062c085009a102c0c3820f018a04d409192810a7638f2107c187009a102c0628d710276210c09a8e3b09ea0ec409140c5818a08363f4804c830f061c026802f1f2a02320c3c005018a013422b840b0a2230f46b88c41043220ca062c085018903b69b18842818b031410780ed041a3604720800504664a0473d84ef0b2e089440881868467318412a803b006e07445a584a906e61c02107c0ed1cea390400284572a5a36049408e7b2576459c1198e8281db0014a4880c5809a00140628e411cfe1a0c961885720ba03b492d82ad1e2209ec79e40ed81da0012062c0c5000a102c10791311afe0acc09194d9250239e2159c005226235fc025804d0c8e54ec73c420f818a00ec002820f1882113c157c44709e613c49c48fa4841f1a0c02683dd26890316026820f018a0abc739804d000a19a493f42af855e1b7471d42b19f2a49fa157c6490009083e7208e75104239fa062c0c51cfe00148988d7e818b001406280edaa5a3602062c463081610ac1078d710d0628fa053c1d100490136062804d014e0ac402595211a4d0316002909701da0ac40628225055e0acc33e8bbc85671d2415842af814e34aa106d52d000903b60628503009a0014053844f041a0abc58891252226191c15992091a3a1a1407642af841a012c0628503009a001405382b30cfe0abc14e91692a4203b2157c2b30d06083402680a7055e54e468e42b3841a012c062804d014e544438342af8c8e0312106c0c5000a029c1068b111f490836062844f009a06340398005041a449498685d90ba21ccc82a422d83a21b32106c0a7009a0314323844f041a1a0c68e8447290613d4675420d814e001402680c50c8e115c23588570fda08341b891f522623342106d13119c103162da80a7041a337c0628ce5009a115c917885f1002216442788571f8a1634053813701e21274a43903123fa13742dd815309ca339c25591e8818b0134205818d0bc2029c1068cdf0c7a115c917885f1002216442788571f8a163400281d9026e03c424e872f206206b48f795b9018908360538d25014e0134205818d0bc2083c2fe84631a5610ac2508675093a2dea0cbd1d307fa56a41f18fb92a7a05bc37a93f129ca17cc92c4107a5a2041a026c04d010b425c002404d814e021402682b30816048c22b928110923472042c085009a0acc205871b0245021602682b30816048c05380852502352c2778597044a061c3428d52810b0134159840b0246029c39d404d814e345410681970566102c091926910aa2114026945f010908362058123000a029c11641978566102c09180a708ae34ac0cb804505de0abc1068647104602149778d4885df029c68a42af889e00ec002909d0baa196c399874520a9065e0028197014e00ec1598d2b055e42742ea825524820eda157c0a7000a102c091803b08c610ac1574197814e00140cb8d2a8567001405382b100960acc1778d1b060719f49f7926685df1b7415842b3814e3494158948910aa3b1476682ad000a029c84d8d2a85630014a96804c845b08b466c42af98f633645f880371ee908e62b695bc846721543c5422d97da2fc410c8c7a841f44c4002420d99c629dc66b4197a26231ca042c0a708ae215442288871a4d001604280a7000a34320b0c49b092a21da006c48b0979001600680051dca1ef476281611d9a0ab422b884522c64d7a0b0c005001a115c77287bd108a49f4255935f0bca) (ReplayFast.packedGroup 6 0x57cb4445b988b60edc0fc8c3104fa368c5b996a48b6b5424a6c92010a9115663a5814d29b2480488985a307ee2a8c3d587af0bbe17743ac92e5287a070a2a4cd271a5233b468a857309da057c341847110ae21543f68ec522f244841568007052a04467fb8110876f38f40108e1c80070af41db80030826466c288cd7b1ace35fc6b8857f28a245fa279d54b0681000e1db82bd2336104c22d844f09e6000c70f8e3f1b6645fc2eb81330f923a04467821f1cf1000e22d85111c1a3664341857f291204cca76885710aa1f4c00080030fda3b1413d93090c3a441a288c03122ea446c8bf8da289e7116c227948910aa0354a588ec5099b0ab40a992de89130ab406a41f98d0607e2227ce1b1c76008473943b788260af48cd844f076e015c09f8cd91a1a34546948d251a5a116c11486830dd2529442e87b70c2a179458d94b109121082227c44f076f336469283b719d9113e14a92bd2db90a2e145922907924312209c3f305760a2c17e42bd801e396c2278413001e0af46908d771c2e38dc8bf87c920ba215c3238e5f189218f401d92d90d0a39945af81270282233c6d5444f801e396c1f4c00f057a34846bb8e611c2e0fa471b4413801e396c00782bd1a4235dc70b8e5d0bd638da15ec2bd01a5102e2b9827d0d0a35521f4c45b00410ede22d882e8613116422d8d8885530b041f482fc8547215c7e2823884e3539c02687610e1908f636683408457203405d8024844b13ac962422387ee169a10fc7412cf9021615394e88107096c76d8083210657d407c80fb1d864fc410f400f801e0b4c90c840b0446180c04242238446003c1699219057e00146bc822308a6003c15186610cbe1b1c16992190b9a1b148f680050096542413683b31ccd088e0079097044a003c50e800f2a12021415082d324320014111823d1af20b0c84593bf242219b42f9822b000a37a470c8cb3242e39a211ec085001e0b4c90c800508be012c11e8e1900620f743e48ec5108a482c766827102a60ab496894b50cd6179420984ab0ac2110c27b84a88447003ca84808505a6486400282231af2386473380311b5a3e5488d422b8ebe08ac9a984cc84e3482c04e8005076e37e211ec0051bee38a41ef8dbe821f1f2408741259d86020a087c09300623862007c10f001e4dc4042803905524c42007c559024a0014007844f047a1e8c677423d800a0494007827119fe34e45f98d19021e055c8fa81291d821fe4279823c84e304940028d39024a00141848125000a043c5f98bf50432152466e410f84e2043a261cf6d052a55f2254c68d1e62197a138c271024a00142548d190b6a35ca254c44f024a09c426185110d2a001425485b5859a4632288c44f000a33746888c7d17e600b42de86951a7634e4805845d0f7a2114915935e898709c4092911f000a102c66e8bf30b7a113c16682952dba1eeca4b96cb0d3a3c74338427186e2113c0928249000a33bc20186951a7108f61388d3e813b057404e41258816144408781250b6a156411e85b909ea05049cc885b09865244002840b085639a47358e6f09621a045c045b98b7200146bc8559000a39a42018dac847b16e40028d79021e04942ac8005047a09f471583710fde367211ec3710479100e0258402847b0014734959f0f9208f22ddce6925b642922dccfc70a2116d60028de9021e16d4227844709ea0014258857710f636b22dac44f0d2a001473444f3889e111c27991130ba2176482a45598c8e043a288c0050a2238e229dc133209d14460028cb3008a4524002853b0a22001429d810f193e113c64586951982152684d8ead055a453229dc10f089e0014a3286951cd114468988c9e8a1750046f444e39bd24674734449b82ea3fd224ac61f1069043e0028e67000a38e40028495021e003a24ac4950936003a26cd6371cd1126e93f87cd1e5200149718cb2892b003c93f87c91d8200146bc8495110636b224ac005211a37a4028927f0f9220b48f88e6908ba139c2b894fa801f0014733800f044a00147eb84951cd25a446d6449588a60214002868d25a2111c27b8494881b0f6c2c481a8801f00147338005081a126c26c850b001e35cc6b58c8b09c63562007c005080214440198cb31b5a38e40228089016a089c00787bf00ca03bc6018de8801f00cc00781cb052e4102288c0051c31142e26c849b081a001468c8d1118fa33bc271c227019702d406544d9800a12be7e38d7888671a3422384f70865126e24d82248953322ca328d8c8937114c0428005088e4b4427e84ff092b312c219cf310e6d1036042800526e2348a201d59722410f7e018919887bb446c9228d9487b302d48568faf0f690ef64388eac876f012c002919d2cc23702042c0850816034a1d9ccb31bd251d4734426d8292461a042c085024b001471c4085800a399c0428005024a0894087c10f0d263862087c00521364ddc9b182ad06da36b476681330fae41743f6810e824b0214785804b08be0014092803504d90d561c795b684db21441368de8824b0b4c002820d081610bc092426d8186595c6d64085800a39ac0028d790c7a021420583b304da00141aa43b3881610ac31e8085000a09b47338005076637a42c182cd296a0a545a143b3a11a3eac6d6815327410ec670c8e6f0d023e1a1aad05119650cdea7386a10a021a6c2ef43358792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d42884265879e000ca70865d0bbe1a5c3b08a1d2bce061419782648b73008473590990062023c3e68f29045e00c486f8d788b6b1374733451185863d640bd8dac89131f3479490de877f0a544f740219b42008217cc683086a2c6216cc68321a5064e07993288043000c010819305b232820c9c0211c36008468681930042003c70b419380420be47b881931c3e38349d58d6685f3008484c80290afe359c22d94891e9a215442c827b1d8a3ca4604921521bd064e84782ad1ace17ec60440218006144465a8511091200c41df819308b20be42fe822f004216d401f90df228a1ef413d8ec518120ab433585f91c76000ca6e45b58912064c17c84590042144471d85110b720efa2a4c459295e11a217cc193091214441df8549007e452471d857305f115260c984890a220efc6bd85b52ade11640188e5704fa1bb20c9c4890a2200c41df80030b7a116c01f85c30bfa08bc9ef8ef123924b848a2867f0f7a3ca4093815304f63b1442c8c0926360ab42b481930cd617e4738826903f238041f985488b8739c401f91491c760be42e185f10cce1d5c7b445c38b16431c75242f988b600c498d8f4d10aa2164af1827b1d8a3ca460490df055a088484782f907e637f22dec3bf0a223dc46bd45b9a13235ea2dacd7b29be39ca2acd41b0b4d15260e1929905f1144692484888a1f29743bc8a5e89bb04cc2758b3e891334942448f71077d12261df848919b2116c01f84dd1a4e143c694908f055a2f92287c03f27be3bc433f87bd1a5a3b1452b826889bb00fc22d817f1a52423c15685ff014512260018c7a86df116c762882d06dd113e22d92a7244a43821dfc00f1cba003c9248d2082ff0efc778410fa05202a2001cfc7000503566d590a51cbd034e34194f522fd000e88f80d50006191c08740038006034c06a920102fe36b40958d22821f05fc70c817f1af2034c06a920102fe54246d68d231cd238e4467827d021d0fa62ae867081ab000c0bf80d301aa114c8f691af1c7235e473384e5018636b40aa812d295239bc8689013081903560bf80d3233639ac001817f01aa348c6bc8dad236e399a06ac17f1c3205fc6918e67000600c492287d1103e202450e8e3904fa08a45cd8e6f0e8259cc06a81e4857b1f3c77987ff0f9220b409c815d08c20af4a83400382fe000c6f443dd8ff61fe43f68ec525710ede22982ab235e0cdc9c0417fa23e05fa1b7d6bf25bd05fe1b780d3076e48048cd800302fe35946ad86472906363a0bfc3b70c8e0f741b780d3076e480400195091ae235846b38d571afa1a0c018817e87bb33641b7c3b70c8e0f741b7845b01a60edc900919b07d2387c59b80311cf236cc8e0812b000e465a1f4c0d3076e0f741f4836e882709f46aa43e988b6480420980212a1238f46d18b7307d1104e22d8e1d1b3205741f4d45502564a3a1eec3b70c8e034c1db9201233654242a4436f876e191c1ee80d3076e48040018d9523360dbc1f48e0286df000c06983b724020f741b78d951bae0fa604e96a486df0f7406983b72402000c6ca884308b60084018808d0f92417446788571bc203dc1b78e0687bb000c67e43b7876e35ec1db80d3233635fc1f4841301a60f741db919b1ace1444018924520ba215c1a990c71b05104e1db8cd887d30edc0018d6087bb0edc0018cd91ac2359c6bd8d7d0062116492a43b7876e116c069919b00060f746928e1b089e00c4a5c885720ba122404643dd876e0f7422d802f24a90f761db858701a6000c20983dd29122fe442a885919da3b1442784dd02a60fa226ec4fb0ac212ac35584d981e21372209d19b082639c40ae8d2508b6113c29a928f091328745624413882604e422d948924aa4a3c018815d1c39104e693948902ba2fe442a8ced1d8a0fa624492de87bb0edca4488551d8a215c3f18003296a0ab488c9308876f034c0018dd11bd633f4018845b233637bca448857004241746ed8a1d07b9034e06983b1801e396a069c00f01a635da1b8caf915de0b9457940d380060dc4229863d0076034c39b85d30b9a1dbc01a812323da003c71b9189024e116c72f93f9082639721b8c00f1aee003c0018e1708b6003c091837100620a54a5b92551cb90dc60078d2081a7000c00783711c4a003c6fa8d8501a600d49fc80c31d0a36e42c180f12375034e0078d2f01a6391413e8295076d0dc60018123001e0dc41f4803527f2030c1d84371801e35dc06980030246003c22d83711c961364699803527f252a40618e891d2236f485a878a89b3163422d803104fa3d321b8c0030246034c0078371006a4fe4061850f1cb90dc600180d3001e0a541db837104fa34821b8c45b0246003c68b84d9006249541b88e468a1f161c71b8dab0d064c2a26cc123001e369426c864729063922061c035018513667238bf91b49104e24e850e876f10ac50143b19ad2366c5fc8e26857b475c6744003a23e000a06ac1cb052a4d82001c003057a0354900950929b238646918dad1c7239a496d827d2149035600182bd2336348c7358e67076e39bc2c084131c720ec415680d51e5636b21dbc0031a46399c10f84d880070af48cd8003076e5364a848cd91afe359c6b88d7d08b20082205c22921250ede15e80032402466c02b95090ab216d4a6c83b71c3e38fc73c8e810062102a1dbd4d908b60edc2dc8d9909da) (ReplayFast.packedGroup 6 0x197400981fd03de0c6418592d108a6026c09782d58eaa1d649c491a5004a02ec24684f2825f114c00988a50b4e04ba0dec9f113fe0b541718a14825f075c74996ea8137026ca0f87a68137229404d4013804216e40099359003a0d9c1b2831681371e9c30a4013800600842dc82a70cba4b440e98013037a0d0c59a8507025e0fc43aa9389086a026a2aecb530af654da287c9a70bce276c4e389d90c22172204dd1a500c2026c1a080fd0bd104be25285ad07fe357c54f83610d4604bc98745078686114c0de8003054e19742ec85070b520fc4153865d0bb21bf43d245078b5a508c28781d68687114c0de8003054e0ebc9b18150837b000c1538013004216e432e85d906860f9c1f783f70df20cd49689429068215740db81bd0a0d157621a855c8a1f182c287455da34a10742508e931e1e15745898b8b16862e1c5c28b890ece1d4a1a1c43500060a9c32e85d90c7a18041a1909b1fd219949314343831a1e9c37e8343148629145138a170d7a49b2300c00308a6180230acb5d03ad18062d382a70c021972305c60b14da1da4535460b8f0a1dcc538460394ba297c30889f6870305441c0959c8c033a4c77f96eb03ad143e2878a60802b005473745e38bba015c2f18078898b015c251803721b6009426291ae8bff1acc15991ae8bf7015c251803700fe10740f680e72a6517ce2ec81d30edd0dee3d7837b0f4d17ae02b84a321b60efa2f4c4b901d10b462f08fe883af075c737401380260b422f3c9c913b20b8c4e345e1a6b20d7c00e432d865a17843c3877514e11786534877114d9175e5358a690efa28ba18bc4a1062d174e51f92871479172665780ef1bc5170e15f8aae8b7b4b44a5a85a90d961d5c117409b80c2026a2dcc63d18c91646148865c8b0f354475292491d3915765ac8b5709aa2a4a2adc3cf068d153e5708aeb15c62ba227cc4f90e2d141e24185a6895329043b28a4489471b8ca86430f861e0862196ca2f14621db451a4317886a26d2102c32d039e00741024307860e0c5c308860d14cd11fea72943d0aba50a21dbc7af0eaa44521c7c1d10522081a177c341086a018200ec33d003a099a16cc2bf0ebe08ba15fc3cf079619b200eceb5003909de014828a84eb44dc08f426d8eae16743d6422f8cce10542b3420d94ea2aec26b8abe83c310d420e41d79a5a39f4b468e76813753948d2841c8043425c00140159d42189a001c00f0006078472d4003804209240108453235e000c00a85f10cce3b4c15594a90cbe08bc28382ef0ba612a427b90e309464c1c976401583c2000c65981e11c32008415581e1000609b4106809b03ae447400a802d04ee0db46bc90df0f7e1fb46d690ad1ccd075e04d805d004252a415581e1000609b4106826308a646bc82082cd1ee600540eb827523120edc1c788250702156c2a785df0d822c34737409b8042114c04d91ae851700fc23090df0faa028a04dc02108a60a5c23f8ecb013509b601082d324320afc22981e1051609b434482d91b5a46846f442d983c235e20fcd1911b5507860108249001e078470b802129520aac31e803b08a646bc0fc84a9045d07e60f08003193a07e40f08e1f00420b6422991af09ca0aac31e803b04da198414585bd0e321a240089189024e16e46b68dd52342367a0fcc1e1000632740108c030c7a00ec15f81e12952000c0fc8e1129ee38c46ea859127aa4cea0fcc63d0042078401d82bf1806387ca5481f92a2a114c8d782ab0006161c23885c310ba1a3427b87b7165e38342f285f729f2184c35685bf0e8e198a2e1c0212952300c2d681e10b0e18f401d82bf0006098c1558e0d29f22bf482082cd002a09d4582918907022c2a2c3c5850b0e376216cce0d1ace00ac16c45b99ba2409c6b341e18006003c2dc8cb10b72008431e803b0556078425494a9001e170c72e880f1cc207e47ab88591e5259522e1c5b9004218f401d82ab03c212a422986890006003c13682bf0cbe1c34091842f0d6a170c6dd91a11b0d170e2c38a3a8b7b114c22382ab0cc21d1c36285f72d364b922dcc63d0076078401082ab0b7212a6229844709ee4b4425445b98042114c0f084470d1a0aac31e803b000619843a3872b0bee199c2ab8265886a106a0f0c00303c232d4001802105160784a548ca7197a32dc1328c0319310996342938310ae1fb48fa870e83c3003c0f08e5d03c20084a5482ab08a6003c330871904ca38dc72f8e650d0a14f409885b59fae36aa132c63d007609b415f81231cbe35dc0ae923083c30084a548453235e08bc145800303c2331c6018e3b1ce609946f593d526f907860108c03004252a422991af045e000c2d681e0845f17c45ce41e1a95253241458453235e098c11781e11fae0cda0f0c2ab15fa114c3318b2903c22c1c1d08389259d0a2ea54828a85470a8ca3d45658b5237ec51d43b182ea1d7c2b2422fa9f208bc71f42659d4227a46f940e3879e4992010c0e300423862071c0210762008469180e30042000cac6826504fa38e2132ccb31c72089c0188265196514463b185a6877f44dc8d740e38042348c00180e32a12098c010820d1c7209f41df4265a27a023a071c0e30042000c1068263086a27d2071c0211a4600840018cb3004239ac11785b904f6038c6bc8e67143a56446d640e3a1160b0c07185f90bee3d64336815304ca)) (q (ReplayFast.packedGroup 6 0xc15380dc817b000c153801300ea01eca0d8eff0179039e05d88ac817b000c0e985d9006e17ac5a582a7283616b402b80bd03de17fc07384a10d9220d203dc01300ea01ec0dac0032cda015c25182d0820f1cd4262407b80ea01ec00182a7025e198203dc003054e01d4a0d85a700f503760fb81ed074e46bc38a84c4817b0a9c7f4407f80ae128c0308ec300fd01ee00182a700ea004c330873500f607b4262407b80ea000c153941b00263a4c2ec807b0df200dc02b84a3061e041c0e985eb017a56048d7874f09ca0c5c17a82ee817b0a9c9fe83b11c8501ee77f811680eb000c2ec801300ae128c01b84430caa3dec06e80bd00ea52d42d78757285201ec37e837b166a58942fd81d10b7901ee06e8013017a000c2218655006e015c7bd80750b5e17641f885e306f501d62ec8057094600dc15381d3036a2cd403a81b700f601e411785cb2a661d7434341b580ae128c01b81b503ee172c1d383af037206c403d822f05b2223c78b41b580ae128c01b807d00f20b640da8ec3045e1544aa5411784a20c641f780fb06d502f600980dd0caa000c2ec8117057e1bf405e8b3500423dac1ff40bd8006195422984430bb20a9c0e981d703ee02f20ebc057006e01e407f81cf89764d0a05ec3af074e1284a71815113da02f478b4117806e015c7bd84430946087c24d81d71dfe1d749c484b52a96158476181fd02de54cc1a083ef06d5037608b80dd044616a206ec0030bb2078400986fd022e2cd401b80571ef6195422184a3066203741ff87a505aa1d540e740dd8006004c0f0811707ea3a4c9df83310bb21bf401b80571ef6114c22184a303a612841e283c10d9203fc00f80dd0702047c4f28ada878b000c009805721550cc600185d903c2004c37e8117166a00dc02b8f7b0caa114c25182a7020e0fdc749833100eb03e403a938f1d850cc625083f7078a390c19884f2878b12841e28b7505ea127c5dc42f58d021a1473541e1822e000c1f6836307e20fbc1b08e930b5a195422984a103c2123417a84f397722e8c24fc4d71565123625083c516ea1a04b1943c5974a2e9a08bc003002600dc02b8f7b0caa110c2ec84a3057e1bf408b85a70f4e0b543aa8759039f128400f81cf271246c41a041178006004c02b865508a60a9c1e2848d03ee172c1d383af022e0542246c0030bb20afc37e86550f5e3a4cb7582a70042390c17782f585ea39ba1e2c0030bb20afc00986fd0caa1ebc74996eb08a6015c0838e430762172c389841d084201dc2e181c687630a9c17783319cde1a0c2c342ef96de2d3c1708b2a857f000c5a5801283c32c4400ece732c6e39e2009c003054e0afc32f81e10006074c15382bf004216e4009801d05de0c2e968865d0e8e54ba177c2a7096a552c133830a83c30afc00182a7063249dc19885b90026074c32e87470e6a1ab425a81e0857f10d40018013057e16e46ae82d0857f007400986550b724b4415f8b3507620bbc1e243b1803a0fbc1f885ae857f4b442dc86550886007400983b105de0afc1e2d1a503c10afe15f875f0acd0bbe96880030aa212d4177866d27120f1427c43b180064d8c00182a7063219541d883af08a6054220cc5d708321e043c38a6e883328c43bc8a328763195400182a706320ebc1d384430bb2007400981d3043e04fc0dc81b11dfe10d41b584a10762159c20e8f17003212421d8c55118e2199c20c85ca803b000c153801d0cbe007400985b90be6000a168d1af04cb13dc5be423d86be021200ec45300420ec400182a704ca13a41df85b900263e6422181d30cba1d1c39a86ad096a552c2b082bf05a200741a0817901b208f2168c0131f32000c2dc8265054e19743a381d30e6a1ab425a82d085df12ec17743bf914a3c1410043b1800609942dc80131f32110c15381d30cba1d1c39a86ad096a552c2b083b102de0d04168c31924ee078211ec9e502a2143a0fec31903de07f411e42658006004c2dc81d71f321d749c484b52136199413241d79f32110c2af84b517c104be1c19376802b27a400a409b9bb6368c3f88e3c8027075c04d8003054e004ca0d85b905a2198c39a8395153e04bc10042d18006075c2dc809b054e0efc013839505a10efe001801306870a9c330412f86be04ba19ec9e513a9075e04d8003054e004ca0d81d305a6449498683f324324b442ec839b093e16b41df918b13ca27640eb89db0f0a275204dc09b00060a9c0098558862f38e45b985491c790bd672186831d01026e0018f0b00060a9c009809b2836075a04dc003054e004c04d865e84974114af095810f1229c204dc02100060a9c009941b049646bc5ce8003004e0a9c04d88a51e3e3fa204dc32d24ca19949ac81bd1c7e026c301424b886a290c51d8783144d004e00182a700261cd432a874104960e5454f8201285219b41af82f504cd092e00180130e820cd400987410b4e092a185c44322a6147c248424b8026000c22983170b721d0432a8443054e0cf4796812f04020e841258e932b02390c1858ac115ba0b8c563433d8026000c22987410caa021478d8e932b02075a18bc0130cda50a496886550e6a1d1c00181d305a6540c1609219234a0d0435684b903c10c2e511884319f104be9ac833d04ce3ad410a8670813704bc2b785851c9d004e00180132da6026a097ce550af2393204dc003054e) (q (ReplayFast.packedGroup 6 0x57ac8504201a33608020f5c42724e222e4a8a8c5705920b14ab241cd9c7a39a40f58201040e364422d919b199600fc70281cd1995081e1008e690cfa081c8cd8c9b01fa03cc4de42079cd208048cd867d01fa081607889bc840307bc73441fd8b5237ec52e41eb83d639a473d8ded03fa3c8c70e41fd800a397c0fb8cb70cfa3fca0fbc035084e22a20f9c0f501fa2aca0f5ce3d1cf639a40f581ef03e6349c1408ded1afa599465b41f38cfa07c62138a3e83df001472f41eb8cfa349c14080051cbe07a465b8a0b24e2428415687d1103e0ba4113828d1c3907a6002919b1cbd078602294a083af405c85041d3826a4a3a0e7c0051c6d04be2c580bd8062104a03dca9100f502160148cb2801f27c400793ff0109003e51782db1429000e001800f025e02f2057c583015d03fe18680fe83833bfc1df405f80be17a2010d6c7004106e63578218836b115c184418788a20e720b4c5cd1ba5003e00180212922003a05ec0030d1e0082042c2dd1425004e366818a801f000c010800f002642742ea863d017a0a9c3478fa509d24e04968830b010a05a40108013085a000c31a93710c7a003c05e84a1030e08243af832d1d0e3a349248d34830f02ec25b4169a2aa3b8c1298200824305bc0e340858042000c2ea800f002613a40428e65066a0cb2042c02100061a3c2ea84e90776188401080030baa0a9c347820107124dda010c63d001e004c05e80210e82003c00180130c7a02f4010812f002610ac0b480030026021431e800f017a008409088a51e364b9a042c18702d218f40078013017a021401041218242289a042c42f144e021478d8121948228fc2e98120830f05a4007801300060a740c3824d2862080410d88a5166239820c3c013000605a414e842f001e39840c3863d017a008478d85d2830f080445292c6810b10bc04241698c7a003c00980bd0042000c2e885d90caa1dbc009863d001e02f4010865502cb111c192870c82431e1c74840bd8076319a010c0210026000c05e87570e1a164205ec0030b22004c2158003017a008400992d10e1a01343ae938902ca004c05e800300424b4413281210cb2111a090d2d10241039e0918df4817b004c21780e70006004c00781690cba0a740f981f126b202f41028f5482d3039c0018013001e3c7c84b80bc81cf004c001800f212e039a08bcc6f0921008600182910041039e21780e713e9021651e8a2713ea28fc30682e71c95008600180850cba4b44009804d0e1a1d549c4802102ca10ac08b4165806e09440f6822b2a6504860268117806e01f455b880c8043003c0098021010a1974730842f0e1a045c3cd85e12dd9045e009842f0042003c5138a3f14060b9471b40dd80a202a4a878037065e0cfc06d86cd03d2432a06cc8a508563c1459691b4810b03640428003066a000c01b80dd2da60e3a06ec00f0026000c01b8e6516ba037400140d980060cd400780131dfe399421580d881ff1c5424786ac810b000c042859081cf32c473082311c6d03662548a42810b004c0078021085e021405eca43148228fc3bc8e871d221a0c7214085802618640428659009d021600185d928462294009870d07920e9a009c003002602145ee85f10cce1c2c76992d10baa074c05e83130eae082431791550d7e4cacb5686ac817b17c4769866725a2175484781d324ca061ca2187972ae60edc129820909725652042c0130d1e000a03ac5731c79004e0018013054e52da00ad3cd0a81004e0018013006e015c251807509d202f400a8085047a036412681b881b30a9c1009153072a0df425094f309f2471c9b74085800613a42d78037054e547402b84a303a602143af812101b21ab425a93e881b30a9c18e8747074e0f1c8c14085800613a42d7808504a200dc153951d0482015c25181d3068219743a3873501ce1ab2042c003006e0a9ca8e805703a60214100831d00f203fca6984bb041e073a00ac00300ea13a405e80150b5a004c0da80d90676045c52f816500ee51c425f848502d10596001807509d202f400a85ad1475045e06c832b067602f40098057000600dc07f807881b3000c03a8013006e0a9ca8e80570946074c06c95332a4a19743a387350d5a02ec9c096b881b3000c03a84e9017a00542d68013006e0a9ca8e824100ae128c0e980850402454c1a0831d223e01e406c865d074209d419e40bd8006004c01b82a700ea547412084e900ae128c0e980bd09420efc08b816503823b0c1a0816f090602ec18541c18ebe05d409086ad096a580a090c73506ee13e205ec003002601d401b82a72a3a09042748057094602f409083e71d8654cc2d381d7006e07ac1c986cd038105a652f89bb09ae291a090c00300ea13a42d3812082cb0c743a386d28243000c0e9801300ae128c03a80bd03c200dc153951d027e059418e81eb226e0eb41ba81690241059609f8037054e547410383af074a007c3a3837504ea0594a9941e1836a02f40018013006e015c0eb81eb004a31c420e8077094220d20ebc003002600dc03a838e836b004c001803700ea13a406ec8a5071d02f60018013006e01d47c0407b96a22a3a03ac01300ea06d403d8003002601d4153941b01ba02f4126825103732cd41ff41b7813a58246b14107820e35f46f681551b61041e04e8d6102ae355a06ec075002602f400181ed020e) (ReplayFast.packedGroup 6 0xc3200ccde902ba118400c87c91d8a0b469f780a4842337a40ae920b0fae41749fb8018836f114404f81b71f9100666f48f5f1a45005e70c8211061e466c01a8e1904fe37a40ae809f1cd6040c33b85c7036e0b4400c8afb09ea005a187cd2322fe1f2476284e3001207ac186d19b1cd5084670c8de902ba396c90587d720ba497c0cc8d2283bf05c400a90791a460a041868211233641e46918e5b0096077c5524211a0f2348c1408e6b0cee0534146821115950c360b8801520f2348c70c917f0f923b14185919b1cb6012c905912102a63e346d6430b9c3239ac08186770b8e2992182c5f1009d0b4601a907927ea060c04e8af0857f4bac1864239a8f255643eb401784de005c9a441f3a6963aba0dbc145036e060c4f34019830606dc57d401582e2005473a8e6d08b215b400c8cbb0472360415f8df10b524a9c07a885910be3ca4400806b03e60b9c09b906883e737c40f98cba857f39b465d8459254e215c82e82bf1c420b447f2882f1b690b46695967526c636d215fc459057e4a9a11cce6d1cea00649978cba803339b40028e6300320804736868303f9006673680051cc60064100d19b1cfd006600c8e2101a64e5469540d3ac6e39d200cce7501a620c469540158402006400a8239272a0b4217ac67d051e4ff40fd8cb485a319f470d827f0526282a11bd16d0b69005600a81710032080433e88f9046d005600c8015047109067f98e16847319f40fe401582e2006433e82012706217440f80150472090416881a90cfa32246b3827f044e4adc17442d1800a06a46bb424184c6040c12094f913f508e6002823904eb466c7e38d76847323e447b823929e1005600c81710cfa4e0c42c8f29000a080441882d102e219f49c18855105a3b1413a84e70ada116484785f1055a199c984874f007a0052168ccb121c2385a13ac67d2706215427384591d8a15b41318103048253e401f8b33165624d4051948d055a190c33682750f2a2cf213ace2327be3a02120cc9d044632e211cd38310ae3f140818a650c86127411c423791ee53c414790c91416049c087c6450a79006610080191e4600640878cb3040205c470c82d9035237a490b822daade396a0d4cf6d00224e5a00cc10f1966399c6bc803f076605c4100810f035235e46598e67007e139c11682370ad6173c1478d7908c2312c6268feb0be20ab4165866701461d3c3ed887d0a8e15040a992db095636b42109595027a006418d8274846f35e401f84611cb63fac1569569014508b60d48d79196639ac1188feb055a08da0d4c2d91af232cc70c8227005a06a484782ad051506a66598e191af200fc1828e5a821f08040b88241272a06a46bc8051006a0a9404a81431f5608b408741a99cce37a42b884e7013e11840ae82a51fae36b40c1812d07ba06a41e885a906e10906418824105a2466c72d42d19cce12bca8d8de88483386413f8e6b020619dc2e3829316a90806100824102e20b4416dc0051a410b4633e8459000a5abc72e420185a209040b88e671a460a0472d8fc71af2012c10084e31d8e142a100cd231f8e35e472d82db1d8a583c766920b040236b2168c24102e232cc72d81ef1a45090617a82d10cfa05c4120830b1a1a466c08192fb14c90c361bc83a8861719f4692938310aa139c2b6952d19b20dbc0af936319d9090612082d085eb0bd4168867d02e20c341858d0d19b231ec13f8227007e4f7c40d92b71a510c2e0b882d105ea0c2a186c67d061634346928c7b04fe089c9c1885d103e54a4174430b88b20c262b9867d25223d240148c9c85eb0b4433e81712a5a0bbc6928cd918f64e0c01f88551d8a4c24156908f2a890bbe33e828105bb0a3450542db8f9249fa16cc26305ab040c7358e190cee088a168c1711a4658dc73342c9996635e4a3c8de8848309040b842c58ae64a4215fc22728b10abe8ee904884a7205495f424188b2101211ec5a3029a0fdc1159303281a072211bc02b051508be1578ddc8457168c3a192dc8447171c980421f8fc2211a10ccddd23b24a52107c1331eed081e2d1814d07ee1d0cad181c90f5e0da40804201855a07c60a9823683df516c85041cdadc2534a0b8ce3d1cf605c40e68e690cfa07c473c81ef040e00147b88e5e83f700fc17d41f182e239a400281cd03e239e20f7c1fb040105c673481ef039a05c473d867d272a040c1074209841239e20b8ce7b1cd207bc10c80051cbe349c33e828118ae03748ad8d7c81bb05c406e8a0a843339a40e681030cfa083e1078e7883df39ec0e68e690cfa37b40f79544840f35f465b93e327cd0806081826304122cca0f7c1ef1cd20734100867d040e08649fb867d1afa39c47eb916d1b610866081867d041f2994104c5c71c39081e0028e5f1172054c0fe94851fde217ca4a8db08403073473c41fb83f608a465141ef9cd207340f78ea70d06352cb2e8e0483e3349c33e82811cbe32dc9d58efb2a5235f20f7ce690cfa349cb2e8dec83d70a041148806839b38f473d81ef098239a40e681e9040d07367348005039a349c72f81eb196e44fca968e1c83df39ec10482011cd207bc7388cb70cfa35f401f844f24ce4f8c70e41ef8cfa07c40f742099cd208040e68e71000a397c0fb8cb71fca148c6d84201840239ea103cd270cfa0a0465b80292b4e35f2100ce690cfa08046938e71196e)))) (q (q (ReplayFast.packedGroup 6 0x39a20c5c6e904463c145e1416b9d8a027c22f816a81c30a0404f80550cf603840a6802f1e7a3dfc7cd87c9087a3b14760807d1b5a210c2dd912b15ce2b2c2cb81530732071203ec4f500fa3e320b5d20b0e0a4b6a070c2810cf6399c03fc581063e10f4960407d82a60de405282ad14b1015602a8e43045a41e403f807d094239dc24e8a4b0cfa000c042407d800a399202ac22d1806062c2ce822d20f201fc8bb853700aa12846b88411057e35ea02ac18b0b3a08b401a80e12bda015c2518055045a41e40c584a10b3a01fc03e8b751c8238ec71f857f0cea2e8a03ec18b045a038403e9079094201fc2ce821714ba292c0b58e751ce6134c26a8a69137a177403b82f50d82088c70d42178cfa021203ec057094657b42ce8035276e4ad403e80fb01f2085c13095331efa1d6c93940e180fe08b483c818b0b3a038422d80051b5620bc72e422d800608b4720822d00fe062c68a8e43039e45dc593919b1ae20b1622d802f1086023482e885725f238fa068c49d0afe0342116c07f031608b469580050a6e398c208808508b611ac42b95a520ba53346da422d80fe062c8bb822d1a5a19f4140915b1b0508b60c5807f045a45dc00282c91a4a348466c82c5233634a2162c45b25f2215476282c4859301fc0c5822d22ee0b2484f905d10ae19f4232849885ab0a0433e915a85930a0433e915b1af50b163ab8fb9099a19b2116c07f03160b147418503093a1284002859d1cc6021411642c580fe062c8bb82c51a5a19f414082c91b050afe33e82be859300bc7a742c58316167403f867d02d50afe24e822d8afe2e8a100c3ef07ce0d020b5c57f14b901fe418807e80ab109c9e78055276e1d6c1f586210f59038609e84fb02d603847d4407f800638e4691807f1cdd06ae0b5813f827e0712070c0e10ac101fe7368201031606ac8cd818b0eae4b447338c4b06163ee41f191d302de00dca99807f082a199a0d5c281164e45dc1fb90370e863a146c58843035508060c587570b3a08048cd83f704da40dc939873d0dfa39b45a582d4840339b4593828107ee40dc38c82bf040236e4275813304590afe1408b2722ee356409984eb07ee40dc38c822d893a144c85d887484030a0409d81ab8eae16740d4c45f03520242029c45f00a506a602987c88317000c04d4171937a295426884cb14d22aac52540eda436024204dc09b002a390204dc171002a03b40d4822d1c8638e46ed857308b2080471d82bf00ba026c65380f508d2215442f882d100247e46d18157251a554c0d584ab0e9e0f4499a8421086a187c3a187a681373fbc0c5809a857f08b400a8e3b02e203b471c8573033208aa116c1a901da00540b882011c7211646ed8503045a329c953885f100240ac137cfd71b4508b671c818b03f908060e78e38835305c400a80ed1c72080403a81a90457329c22c8d712d0e11a2108cfe50a46368a103d32f1ae1080641880ed802a3454076820102e2005422c92af1bb503b600a8d15042200547218207042208040b8801508b25a3465580290ae614d47a688570506417470880ed215108460b88201002a390c68a8211039e466c11e4211ac6e38ea100c0151c71062e33a8189a33638fa00cc675002f00bc6aa401582e2005400b8e831cda062400c8df11fae36d49fc8035232232ea0c4ce6d08b234ac0028e63031237c42bd818b1b6a449c0958cbb010a4f4a0c5cdf10af611646f88d2b000a398c7c68153169a00bcb4194ed01de1a0c1008cba831339b40c480051cc6062c3418e7f2ade02e20c5ce6d08b206246da8d2b031632ec014921f08d609f442a8e211d8a54b498c8d8083174c0c11586c30e860fdc0a68d2b000a398c0c5827b04fa0ebc71083190589062e7e38db51a5645ec6c0418984560fdc0a6874326c60afa042c6830401005e00a84c1002d00662288498802f005c00c867d010a062467e905718f506260b88019050219f422c82dd2c5a487a042c0190cfa05c422c8017002a02140c48cbd1a5a00a4b7141898cfa168c0c480051a4215cc5c2956f0869062622c952d0611021600c8017002a05c404280b9197a34b46db8d8328fa428205cc14d0b461d0c1fb81c52b461eac1e7818a810b11640428cbd1a5a360c85087c91d8a47cc7c6408589ea05349cc85a307ee08ac11e958b0391006600b8171002a39bc00c952d003232cc69182811f421f347948e1905b2089c835822c803332cc69182811f421f24762905d010a35e416484612632168c6d681412109005e00a8017262e006200bc019002e05c422c8015017215cc95f88570fda0624108826f19da47d467e426f88b24afc42b905d050250cc0484211800a06dc0398242836f545462441898cfa06dc0f940b9802e001400c867d002a05c40c495830171062600c8171002e11640c48573257e215476282ef19b233b49f791788313006400a828d251502e64058e6480333f1c00c803527f2005200cc0170cfa00540b881df0032282c0f984f5028e09bc7c683791d5e02e40c483cb04f107ce0c1810713cd06de0f98f8c8033077c002867d003206dc0a685a326060fdc11586c3038a3d441088d21058b466c37e421188b21bf48cd82c51c2d077e13f82811a19006600c81b79b0634b416f8e22803305343a183f7057e08aa00bc4af002a05c40ef80170422396c00c81b70cee) (ReplayFast.packedGroup 6 0x1a0c9ef8e20857f0c5c0ed82f91c4200e41479311062e39d417c8e210422360401f81db1fd60ab4b4b82be85f3084418b81db00ea0b4c23182f908a20c3c00a876306090c3e0ed8075062e084429c82f99b02113c73a421183b63c8c03a82d30422098ca7c831708c60be473f4211813e0c8a0edc31703b601d46958e7f27563dc46c041db80ea0c8c18b845b07021f5c762905d10aa076c108830f08d9076e6958029011a076c5a6432388c6000cab78d80861f0b4c2318e7b0af20052184c5f121c64b2425f42d99d8a4bca115cfeb1c4d084616984630d0a00520cbc3e31f72474c0cb85290931065e593903707f611fa0bfcf3b02110516229843280eb0514653814500ea00147b88e3680eb05140cb817f1c7614e403a4197828a118c0018e411a2a073c0bf8e3b042235c41158e0d27e63e8482e8857059e14d47218e3d1f72558c0a9817b1bb60c8c0cb422b828a073c1088d7108c6000c7208d15159e55bc71f421188c6000c7208211064a19e47218f830cea38fa108c3311a2901d671e8075045505160a2817f196a084423182d91972000c65d86752102326429c8cb708de215c3f6845104161cc216cc145000a56346584211828a0844161c005196108460a28c7b2b1a32e4231800319762b3c0fcd0971939067e0aa96688327081c421414582fe064c108819f08a241f434a81450296048c00281f91cbd08462318003032605fc84c82111b0239d422d958d1cfe00ac8408df101de4ef403396051e52054c73d88591f720d4c741421182fe064c94e909906f635ea0c9c19305b20014014846300060c2473182111cbe11642b98f4d0506425c70b4211858622ac1084309a132064a162c67508e1084609181350b1a00a418490a8832f03d41b5419385b2001401484630006064c1088197067a35da108cd8126f237c20cbc19302fe0b641be958d058a0c3c33a957b067e11120c9c17f05b20df40028463000648640c98d771cc610b40cb90970591065e22d8463000600147318c47188600a42fe81971cbe14d42b9885510b208447a6419788c6000c7318597032e399433c956083270b64231800303263604ac682c5a12e0b720c9c17f05b20df423180030326563416283351cf50b1623180031cfe425c8638e211d0625b49ef4193ab1a0e3c0c9828308c6000c84b8e1d058a287442a8e591b310e3e2cb9097218e116c1c782831c460fcc33c93c0871f00a497a8f4d0b163a021c0d2b718110df60028463000635ec73a8e5d06f7563484b8e732af6386a187c30f08b600a492f82830f925994ad38f4d1d8a19e42b990a31c1248ec70142d98882336484b80051a42118c0018d2b05b234321bbd091295a3fa21bac4b118d90dc614383f32bad0dae94f90a886d35a143e6433fabc64b2a19ed37902450cd62b980f3268d0cc60148ade840f0a1c945417f82fe081c6534211850656ea103c17f040e0cc41088bc91bb50cc60bf92491a29081e0bf8206864b118c33c809a863f144452e431d87e606aa18dd05d0fda54d492243199f4e2e4a0cac15f03290c5e2318002861f425c70f430d9792048a185c74f21890c263e68f290f9e1ffc07a903d200e0692144d52704a747648cf420b851248a483e8119088d05fe129921302fe0f846448c9917f21c3a0bfc25307c2094c909830b04a6484c184817f2af6082c091958d1bdd082e129921306123aac0bfc63d1ac20c346be830f1afe2874105817f020e355c42b8007025a1fb48df430f800a56346bb430d9ac200146bb8a1d1aae0c34ac68d7e861b18f410588571f8a431cb1f8d828617118c001932f1b010c261299213265e0bba17ad32f1acd0bbe84b8d6685bf04c481142d9aaf6563469442c59c42387ca268d66857f52246c0420b8416514c6c04253800a492463d8d2121324cbc66c42238ec6026a10bc0372a6601e20e0c08116c252f20dccaa3173d067e0028e5c80ab000c02a416b8d0a102a06ecb2d22aa3c1477f932080fb1ba42e38bc280ab20c406e8e4101ba01f40b5805501b300148cd8e3680ab015433c87631c7e1ba406c819f2b0635c20cfcd1526c60b120c5c6790e465574a52416b80fa015406e8d151c1a5a4c01895b30e49037603e805501ba062c0028e6323361a143b18e7f0dd25b9c0b5819f1a5505ae13d816a8317037403e80551a561a1471080310b164a442098459082104be982939281bb01f402a80dd025e00dc0c58255279e0b6a0c5c6850ec634a4374828d02d7070453440d988562e5c77f80d8825f015403e80dd0d0a04bc111800500f904be68687631a52040c5b3818a81bb01f402a800501ba04bc0b5919b037104be097919b057d04be8cd80050d0a04bc70b40dd80fa001414080550d0a0b6412981b901ba085c6bf40dd8d5e0372129c25322ee0b766bf8acf1acd094e15f80571eda094a16cc2d900fa116c14080550d0a162c23693ef17cd0b6603e828100aa58b4ad942c9800a39845678e16857f00146bb8e1722ee00c4b748e5e837331240dc8d7684a7359c6be80312dd108b60028223a336348210bc81501ed05ae22d858b04a501f603e8e3881c304ec39190af063e1f3c21e95ca80fb20c473684af1a46015414080e10e321c8c7338f3d0f923b140a6809f0ec601f46d688430b7605ac2cb8e5b25fe2b948cd946e80fb0534ad2807d08c2)) (q (ReplayFast.packedGroup 6 0x33423394350902218c25940f996ce040c25086ab149101be12683f329960f94037401f89de0c5400f816f19fa005c0028d21233634a47c582c510be200442e881f0f6e06d407c803703a22d2c14686c901e226b207cd3f326c603e466c41b5802e0014690919b1a52345433e8d0d03be2d9c0da416f802e598c00f8017277e33f416d8cd923363e2c69482c510be200450e80f9833e33b200fc01708c601542cb82d32432007c02b84a323a60fcc7c8814d01f203ec76181c527e217e41f4954a8243474c02b84a305a6486409083f9171e3bdc2fc8415068205bc8384121a3a6015c25182d32432165cae8824504ae3b0c090401f802e118c02a82d32432007a0bac3f31f22053407c81c502ea3b0c12b95c083b7165c91e41d580de049200fc463002e015427790790b2e474c7cb801f1a52096c1f98f91278e0bfa00fc01708c601542fe801e83270f94ae081248223163433e93c281d319d49e140bd893a03c41298b928147064ca76404787e64b4c13680470e7a177203ac1552b09011e02383f325a616745c64049893a136200fc2bb24220fcc14382bb2b9e48a417b801f0036086c0ea837304ae19c4761816f01d215440e3404787fa1d5c2ce872680831b9426f401780820b0c0208017057e01040ed80751ee2322422d804918f6011c00b82810cfa162c65e8fb91f06054c65c92f9246a569a00bc04103b601d47b88c89009231ec140867d002d0126020804708a2028c0248cb7017a15e424c8cbc817b01040248cb7008e11447b88c8908b601d40ed92bf10aa111c8fc84e51926057c1b740a3808201d402381db0cfa32640248cb708de215c3f691f523f2324a024c539008f010465a857f008232d40ed80750cfa3dc4644845b257e21540238cb7009231ec05e960f193a4d8c6494049808232dc0ed807508b64afc42a8ec510ae1fb4273804103b601d433e870f05264484978815f000e0ab40884047808232d403a8f711912076c22d92bf10ae417431e8463008e31ec22a828101221a2442140478082076c03a845b257e215c3f6804704fe32749e4870e808f01040ed807508b64afc42a885d103e3b140fd818d008e079464e404788b601045e98bd703b601d433e8039051e3fac0e882ad01464b7c9fd82e905d6011c0248221076a20a410188370b7e225c93541e58082076c03a92bf10ba1edc40f885703ca32e42f890a710d232f20fdc04103b601d433e8c991ee2322422d916d0e1e522c63d41e583b601d433e827f0b8e06d611481978c2645941744041808201d40ed867d08c655120b0c31f01350436b4789f881cf00ac812806a808709fc3034041832e010c03a800503b60b4c31e8463021a010472f8d77036a088c7328579257e215476293190b690106086804300ea076c169863d08c60104111816127ee00fc021810d01ce116403a81db046a4afc16c885482c3039c03a81db0cfa4b6442b8fc527ee360c6bd849d231d039e03a81db0cfa07ec6be4041821a010c020816103ca01d411381db0cfa039a0f2c075044e00b40ed867d275e35f20b0c07503b619f470e8d6725b2215476291f926323662020c10d008601d416981db0c7a118c111823502c2116495f88591e520904870804082c301d46be8e71089e3872086c04300ea00140ed82d30c7a118c111956f1cbe399422c85731e4601d400281db0cfa385c13f8227021a3e7401e91d081cf516496c4043832e14e403a81db0cfa010c7f582ad176e010c7f582cb058e08acb3581d1051e039c2f8803918220c4c9f28340808708ac073807503b619f42f88241005a089c85393af008301d4113802d03b609fc33e8d7b1816303c6c1857f2b861c8c0868f9f10ae0024020804307aa0f5c7a3880521b207943d986510b8a18e40b0424185ea386a115c0e700ba17c4aa382cd07d23dca073c1970a72039c12080050456336c9978d308457039c03a800503b619f41158d77007e113c93393e31c2d08ae03a800503b619f46c3803f08b611ac9338859055a3ca4870822a81cf3f6403a800508c6039c16781db0cfa0c3499b82272ad90b3e12080051a62076c03a800504820b3c13d827f1f6e343a167c00504820b3c7e08d34859f01d40ed867d110a570a11ac07505a6076c31e8463046a026a120c08b032f01d400281db0cfa065c690802905020b3c12095a71aed0b3e0148005061d09060ed8075000a065c69090a120ba215c33e82411f7a048a120c67d2142417442b80052b860b3c72e95631cc9065e120807503b63dc40cb8cd9007e0c0a0cbcf7100ea076c0cb90a120ba215c33e92cb1f7a35820cbc1db00ea428482e885705023dc433e81972596289422c8d7c832f428482e8857050219f49658a2508e2119460688910ad21c64ae182cf1af6360c27781970a55090603a800503b619f40ef82fb1a42385c01490a1044e1f443e487cd103e3b1479493eb07a20c3c1208123060a0be46bb4241800a0902187c63d05a6118c72f82232dd23992182c67d21421f347948311055a089c01490212ae90bee03a81db03be19f47b882fb1a1a293c6b342fb8cfa00b4113913f275e336217cc02d08b600fc85193b11aa9076e0ed8005062e398a0edc1db062e32ea15fc573196d084620a8f6483b70afc108831703b601d473f8d810d0600fc17d8211062e360403a82bf1cfe) (q (ReplayFast.packedGroup 6 0x5c2318055277e007c14180310032022c8638d83024211546bd868903161c8c6ab8439041d025600b84630246015404a8463002e015405fc25b050e56ba04ac019002e4efc23196b102064c4c2158675171d006600f82d5002e007c00c846300aa5a846ed4043802e093401b828503a222b41bb80d70085006684b801880df005c02b806f2155010e3539363017d006600b80190086007c706919b159e38fa00cc0430092007c04a810b08b60064018925f20ba215c97c86ed1cf1006670e8e1f0ae60062085c095003e001413d82831c3a042c0b58e1e8217116c33a810b1ba205740e9846e821714d442b88550fda3b140858d9909da057c89080072a5648a2085c207048d025602180172336025400f845b005e56cc047905d10ae4be43a640958086486400f8283012a5a846e84095802e015c251845b2b4a3664a66905d10ae4be40878e1e8087073c84b80051c6e0254021801f002e001470b8e5f00620a0c92f86090f92399476282bb2bbe048c8ce80072382036650e8daa812b010c90c801f012a048c002845b1c2e497c82e885710ce431c7324095800a005c70b8c4900620a0c92f95b30f923994762859d2bbe0ab496f8153056e0ad40ea90c280870b2400fc043003e036481d801704aa3eec1c390c8803f010c00f8017000a09d200fc14100860364092801f064a058404a810b02ba00142bd809f08c6005c02a82931fae060c0b5827f15de088c2d6416b802e466c70b410b812a11bc42b87ed10aa116c0858e3a812b118c04a4161802e066406c4141803e010c0f48016824b03640f28042821f109c08740d981b2010a087c3f304b6064a07cc42704b605040e093b7294e17d409240b789422e82039c25705fd010e00f80730086118c00b82d300aa19f40ac8dfb02c1010e231801700e60b4c02a801f1f16010c2d480b702062d9c52d404380e6007c6938503008602dea968463002e01cc169805519fa34a4a4288551d8a007c693845919b2057416840439a52118c00b82d300aa33f4a42885d0f6e215c7a38beb17de19f468681df16ce05ac11480430ca6185c21e86370c721b9ca3b8497095a02da039c01f002e118c03980f902b205bc02a855d064a38f471d85a9032a0a9447688ef139e281c093810e82173b14085826e832b38fc0818e0d0b8e296a0b7c159002e015c23193bf02de07ec6fd85a911da23bc0ca90f9053642ac0938a0701d611a442b885f1f8a20040cb819f021e192c2d8410f821e53c20cfc017277e37b46be8bf90f61065e6bd8e71235a37aa0cac4630b52005c6fd93bf0206296c6e59313041205744f18799030505be22c845b1af905660cc801681f3005c00f8d151a52349c9df867519b2021c07c8d2502b20a6425086ab140a0a8c473864529e10566694810316ce19d453240f99a2a425c00f8d271a5219d496c88551d8a005c9df8cd902062d9c07c8cfd02ba4b7c1568287276a060c57d40f99a5219d496c88551d8a215c3f68017277e336410380bd19da0db42768194817b0a1c9144073803e01cc07c80bd08c610ac2b28017090e03e6231842b002e48641928e3d188238dc5ff87091ae102f6b31801680e7005c68a8d291a42349c9df867517fe3362024d19b002d007e07c801f00e6012204ac01700aa0562039c09500e63f1c00b407388c6005c02a80bd0cfa03640b7919b00e505be00b8159a336048a06cc22d002d02f606c8016812b005c002919b1cb901ce00282371aed012604a80f9003e01240cb819f000a06dc00b80510cfa118c02a80bd0afe01cc238885f100205649038fab02fa054c10b80eb034a049c0b74159817a118c00b80550afe065c00281b700e605641218cec82b319f418c4049803e03e404a819f032e118c00b8055017a14dc0248fd70cfa15fc0ac83191aad0566231801700aa0a9433e857f08e2217c40088570fc600dc11a81d1115a2d2c05886c909421bec24e80f1203606b4546800105ae499a024c0050cfa076466c845b2972215c42a88590fc63b1442781590091067e0cb80bd08c6005c02a8cfd033e47c47d58d9502a655c45c9419f88c6005c02a867d1ac2116c7eb860f1b29065e231801700aa02f46ed8d15032e35c48f88fab1b46054c275834d1725065e231801700aa376c5fc8da3028605be152853e817b118c00b80551a4a39cc6f586751f7a217c40080bd23e23eac3dc8dae817b005c23180551bd635ec7eb819e812b03e400f816f032e12840da80951c3e00cc09b849d017a27440a18db2812b06d400b857f006a040c1498095024e050c120822b04064df2120cbf91b46366424e827f0b8e2d22115c0171c1a35c401991f1017a368a0dac10308c6005c02a8ddb1ba2372c13f849d05262d220cbc463002e015470d8e731bd638ec87d827f045219d4a42885d103e1edc0cb416f88c6005c07c80551a2a33f4694948510ba207c3db81b481f303e4115816e846b45b40028daa8457176c00b416f81f205bc0f2d6c1002d05be07c801f020607940fd8017045637bc70f879902de36ca115c57f002e0a7c3cc84a10df60b14101c8571f8a127450285150c9a29220fdc487002d079600b8035277e35ec739845b25f2217c400939f0f3237ac0cfc19f1b5d05be01980bc81f3001400b8d212336007c84b80f8809334942bf8cfd0d56287c07880af0092) (ReplayFast.packedGroup 6 0x10a412d808102a202644e241238092005c0218da3212e027c6cc8031024611248369019176a52fc6db81f30ce60912091c08b04ee36bc0a88121894208ea024c0430242048c0248ca68247425c00b8043024204ac09184490092327492f87c9119e1a5465b412382aa01241a78cb48243368c649819f107901d609580f5005257a403a40b1a4ba3252024c12b005240fc0464043802e010c024810b0241012600b810b002e01240178043020a38ec2848e1b011a0a3c14187c91ce23b1427d80b1020643ec1438a08816310a48cd825b16c2020472e845f04dd010e01792450f9e1ffc3e687e50a06128409c858301e2010c960849d050613944e880b11409048684b8e3a8093005c02491bd053632d427d825c809300bc07e8503094203c492287cf0ffe1f343f281390b06010c24e92c120360a0c5468a7909ca0122087cf270121042e22487a2802f005c07b4057881e212c42984e0802f006400b40438272160c0788f5f093a0ee43e787ff1de606b40d291fd0a2a0d149bf815b1071005e07881351ebe1f3c3ff8f130172005c037815500ea0d3c0d185690b1e03441e880a30e86404200bc1350076044401780170086034402b8103012a171c0a389d680af466c0b880e8808704d47af87cf0ffe3c4c05c84fb0f9a1f9412a401f82aa0c6c3fd80748033425c0884017802e425c8de8042802f03c407e810b003e006409181352272269c8d08057002d006607880fd237a006414182871359042e088810b01f102c680d804981620122085c03b058603da02bc14700ad01262c181a5071652ca00fc1210086007c1628048802f043c00b810b058b559c82f9548858758ecac680e8833f03d40cf42bf996a000465b42b788524982000c49d026e03c48d4800101e246aa15ac0f11e4a3be2151c0fd16ea12844db429f87b60a1214dccb7051f04d47af815d0f9e1ffc9e8428581ea160c31f4277811604e45624275a4ba39d2137cdaf2c46054c0d9941d014909562c180f104a7406c0d2824781625502122cdb3233239820b8d25f0f923b14018919902e201ba121ce63241239ea120c4fd09fe4e249c0423d8b3234b211bc49d263d08d602a80f8845b329ca328e3684570524a2b4217a0da576c91b8cb5055a088413b420f893a37748ec85148413000c11140dd806e037202fc0bb00bd06660cc96dc840f06643304203883e000a0fed261000507ee0cc868883ef51fc00141e99d92000a0b4c169083d035e06b810083cf38ec0f2d139194d076e2758ddd23b214320eace1b196a397473a87dd2acd074e09d929480fb1c8c03e85c7285e2f120e7d139193901ce0388072838329a4a178a6a836f1f5c423869e836b517c24e80f30ad60dd20cfc283265106662258002832f02d407341958aee594a0c9cd371a81062e3e391f68313163ca77418782ba055467941758b2656b20b8cf8d2b8e593a0b7cde70b6637b20b5cfc90075031663c80c51a2d058669094651a4d00160028bfc82b3001467f4141800a33ba092c0050d15048e0028cc4824300147294111800a38e2087c0051d2d042e0028e9481f3001465940f7800a39b2074c0051cb503460028e668173001473440a3800a39ba04ac0051cd502160028de880ef00146bc406f800a36b202bc0051b8501260028e5080870014654403b800a386200fc0051c1d00660028c9e802f001471440159a460016231800300320054695801f08c6005c16980551be2001473180852cb9007e00b8019003e37c403187392972006400f8df1002a464c695401f8032390400b80051cc6015c630801f00de3b4200fc019002a34ac00f8e75007658dc73d403b8032007c73a857f002a34ac0028e63094212740688a4700924e6a00fc0191c42390400b80630e720014731809f18c200ec00f804300923a0c05c80f90479012600b8463233625b2021c0191c82005c630803b0b2e05d200fc019002a34ac0188e41002e018c39c845b003e39ec2b980a2803f006400a8d2b1c82165c52e858b1d060ff40ed8843029a276200ac0150032007c00b846305a601546f880051cc602140248d8103ee1e8445c948502a6215c3f680430a0607f48f88db50df610ec41740158032388400f801708c60b4c02a8df1000a398c04280350b1a01246c081f7115249c445c8a5d1cfe0ab4a42822910ba27ec40f807702e20bb42a983db0029012600c801f002e118c16980551be200147318085008645b43bf40438032056473a401f8032005c72080630e72007c6f8804317f21e646da40438032005c72081872405007e00c81fb1c81006600f804300320124088801708c60b4c02a81232336118c00b82d300aa37bc231801705a6015433e802f213e0344b7287c920ba37ac21b84591d82215c6f6937d01ee15a46f987571f7248340a9912b1b290126231801705a6015433e965d1ac1010e00b8095003e010c8cd8017277e118c02a8ddb0b1a03a471f4043802e012400c8d71012a015c2f780432155025600c80050129012600c80170f3a007c024800524be417442b809502164efc2c682c50311042e00b919b05b9025600b81e71aed012600c8095021e0124085410f802e376c9df8d608217040c00c80170f3a118c02a93bf262635fc33a82bb021635f496c885d0f6e043c6c190b91dee08848b9410f8dd20dc430b410b8cea))))) (q (q (q (ReplayFast.packedGroup 6 0x3b607581a1006102962cc847d0eae16647e7866708860842029c13900a60d2c72f40999a4e546c6904069825a58fc437840c80cb108c2f890e32b9a11f2029c09f020e03b46d5403195022bcc0cd8abc803f0af4a00401780a6160c07891bb00ca005c2268031003e1a246da4053806201a473a401780ca00c400f8069002e39d42c180f12376127409b84a11a5636d493f87cf0ffe3be404c8e828063019400f806901e21284018844d00a603f4b1e8cb523421a246d74053889a01a4250801f01e2005c169934d2746512c7e7839701be014c2c1849d237628a41ed81431b6d014e73b83db145d00c603484a101e2005c01880fd136e1aac24e8281265232d2018c069143e1284032801f01e2005c0298583093a46ec01880a502a233b456a949f0b3236da052c0f10b06127427d8a4b0cf602647328d2d02b600bc084909e813313ec2cc875715aa158c5d48113216e2d8a018c01700d2007c0328a1f00a6160c07891bb093a12849dc919b084a1b8401881511b6619dc56c403185a613ec52580df0cee316c018405381e23494017909f0fa21f243e7881f1d8a1ffc9ad8e770b321d5c04c80531cb902663ab85990502466c2128e732d6e19dc0a982691fb60ab438c8f9b0149019600f806901e203442c191bb00de3f5c3f9401f80d2007c73a80011cf5007e0348017013203f4078809f0942007c08782bf089a01940c1810714fe127473882391b5d019607880651ce204dc24e814314f10196015803f01e20004a3c87d91e520194b3782271c350266034809901e21284087934d1eba048c4db849d1cba4824738412381e258bc0918e710b0646ec0a18db0824703c400081231cb9043e04f80b9033e034204cc069002e007e0788a1f013239c469385832582007c017927f0502043c2728db102131f343f2824720350266000828f1a4901a603484490d2a026404f80fd01e204240c1810713510426085806980d203da04cc0f102821124084814108921a5404c8e7b051e34aa0a0c09901ed048e04f815d096227840e689b8813303c40348449013204269a68f5d1fde049c34a809f020e04247ea815a8213397c0ca8daa813301a480c8069089203c404f809902124824693802f23321e8c6d841099a420a3c72f4099884a585c224810b0306041c53e8eb109e246ba034c01700d2114434a80f1017215dc1e996a300dd01a6034809f01e2005409a909f0f921f3c76087ff26b6028c2ca83e31f721d5c0a981a307a21d0c3d486f12a4601bc04c8109216e270a034c0b9051e0052018c757285216643ab8269154e5adc9ee96252069005e0188123002d00c603481410062329c71e899f23c900c600b83d30061050601880170282053c9a6414180d20442091c539006101a6018929d002f01a40188017002a027c03a84491a5241b480c847b297e34b469385692d2a348407886e908c2015e258805680d3005c00a80170062042c63d91a119d9010e15d80692c4100c60188e3b006204440188043089a048c0a08e3d2a3652fc71b4141a89638fc720844d1f9e012472141238062329c07a82a2808700c400b8d148063005c018804301a24eec69240438062005c02180f7277634aa021c031002e027c0918141008602e40cfc15d0b52160c25080f1093a2a9c0e68af680871284b609097012a12742c1803b0206171c0218ba08283005c0188123028105e63398bb9285e2eea0b8ca5f1dfe296a0add1a72415050600b81408093127409b80f1009105062c180f1237628740a04123a776048a095cd0d020604aa072c7570b323f3c4f6847d088650a47b284250cce0394354412b9a5201f469641238b06287c25086ab024604ac69383bd1a425314212810316d104ae35584a1025609343778d291a5a03743398bb2825734a40818b6717562e84339823c824703c435584a1143e10a412d919b153256d423e8ad116f62d8469081512a36588c693817929a606cc2aa95f72bf64d3c5b28d2d2b1e14ca018c0170062048c65a8d25089a46841058dae8247128407e823680fb19cc03e4105894208da024c8c1219a47f2018c0f901a203d42c1803101fa128424e8aa70087431c2d74041a12e00ea018c0d1000202e200bc0431c82010c00b80310082012480c824280eb11245da4049889252fa020c043237a32ea018c043002e00c40208123243239d40b8834b1cc5010601881550256041400b808b013e056c01881550086010403a8583009101d66648e8b08be2bd2024c34b00ea32fa018c043002e012409192191cea05c473190971c4200c47ca924482e339fc63094c5084a585c081847d0956220473d84bb0aa2166433694070582095c1834123808609d465d40498086005c0248e751b6a04e484b919b1cc6012c22f842904b62d84ada8e210062535cb1140498086287464b925d1b91010600b8043084617c487188bf1cea32ec255803d0b06491c07a80290f9a3ca442780650442127402086328087005c04f80430092048c0958171033e11240d2969327261a5455441a5889204ac04887c9119e1a5471e419f802e010c024812302e205541a78e3a82e30554095809f02e211248369019176a11eca5f818303e6271429389eb0c96093c73086731cc905c684b815502e20d3c70d83df1cb905c6212847d0ad203c40aa812b003e043c1418e1a82b7) (ReplayFast.packedGroup 6 0x20a00fc01f002a014c036811080fb074414693e5025d01b607b805f80520da49ae4053803e005407b909700760b14ab380950f9256348b380e8803f007c11a8000803f005407c801f017e025200fc0010bfa03dc84b803b02060a0c2e38287143a007c914806f01a20db4112401f850e28740a688431591002601490a104621222000c01f00a600046138c231bd6017c225844709ca01b414b8737040e1a640048def028a03b47988ded1bce13f42b5809d21f9002600080091932007c0298deb00be112c036807d1ba200b45c88ddb044e1cdc14b82070d8e111c6118c270bfa098c01881f52c36199c156828b1bda0d6c2ab86b500422c8a036c05f0002002464c803f00a637ac67e806d1bb6043c60f91471ba101b600f805f0896111c0008c23184e425cb03960d1dee16dc36380310be244dc3b780c280bf00040048c9900a637ac00f805f1bde01b42268b91088e376c03e8dd1044e00b407694691bcd03b62f884230836199c964910c80fb111c81d8fc906da04646ca90ad23023772036c01f0002017c6f78df1001232640298cfd00da376c85087c90f9a3ca401f8c23184e459c7c78de7044217c4a10842300ca3b4c31991a508fa1bd42d5406d8002002464c805f1bde37c484b958d1ba2379c7ca956680bf014c0008df10012326400f85fd00be33f42268b911bb608c4036810304c60432036c4471bd640ec7e48127023212746ca80f3032d017e0008009193200fc1628dd1212e03b46ed40098002007c004844b00da376ca408cfd00be37bc15b919b2922379c6e8845f009645fc3e48ec5108a3b34156866d0cd61ad42f28f451bd9017e000809f003e0024611844b0bfa017c6e8806d1bb6111c0298deb22fe1f2403e91671bcd01f627284770ad24b02004c001001237bc8cd8de700c6044c67e8053056237aa004c01f26d200046f8807d1bb619dc0298deb013e33f460f812d1ba25a3c8bf8ebd1f0e07ac3e887c908720ab400481cb11323b1413c80a121d637cc1bc8269020d04b6000807d1bb637c433b800100a637ac67e807d1bb6307c93f87c9003e459c6f38425051a2d1203ec01f000201f46f794cf2b9d01f6000801f277633f46f890971ba20a0c0298deb0bfa040c03e90c72c7237b2087c01f0896111c968800105220d0cb2c82410e3236540cc810e80db535415d96190571017e22392d1052207441a1803726ee080c120892d0d321b1c0cc812d0ba209949c481831fd203fc026806d00bd04b65a5812e80fb37bc03e8df2821f13ac0008cfd026632646f980292d51042612086ce81db4284118914280a7014c2288695021e000400f81091bde37b4029845128ca03b46f34113810a3264a258dee8213042400f810f0002042c04f8ded020e376c230802b2a2d043e0008c9900a6007c9a681271fde00046ca816f1eba3262084c01f1722014e02984ef0002097404240c39b2a00046f684031bcd014e06180530002021408580011b2a326475f8dec81db2dc42cf81148187030c00f84490002365480c94bf286605ba061c10b003d014e0008cfc803f00040424017852a081a006c2950405000600b80030896000422392d1001a13bc2e084a1055652a49d180fd003e4a5c0b4401f840e000c9d182030896111c9688021003e199c018936b0072077413240318d8e16dc2ef401f8a9a007a006c0170006112c000844700a6003401882ab2952080c2d58b9d0c3607f2018c003089600c4223400d8002005c001805329aa03f422584470186128407685ab173a04540fe861f001a20d2076c01729520002061c0030896111c27880c3173a045425e80ed0a32147424a81fc81db5acc058c61b03d1014e00b800308960004223812d09420aaca5482032746081c2d58021173a013407e81128063146c0fb401f8aae20d2000c001025a27940a880170006112c04f801f0062042405880fd00a6043c7718f210d7e0ca40c08141031e29d40768ab882831ad4aab876e821f000c225865b0c4a07a2029c017025a00040a889e500a6007a084c0170002007c0188021025a27940a8805383ee000c22584470942152c4e940318006112c7e7401f825a005c084803101fa007c04f8001030604b425089e502a2005c0fb879f00a500c600b803101635354001401f8062005c001844b0cb6007c0f480fd000204b44f28151013e00040c184a10c4a014e083820c803f005c001844b0062081c13d812d2336007c22384e5021d00c6000812d0942005c001844b00a600c4223872d00061a84280848b2c2e55dc3ca81f68063027c000818313ca054407e80b1041a29d455d879f1e42135401840b182aa05740c380b11b89026617e8301058208fa029c0170006112c32d83430281007e0008099003e014a0a0c001025a005c001844b066e111a026c70d009a4992096cda1002d048e54f82f30cd9045621195d4822756ac0fe41058006112cb0640c38006112c889873f0b3e14c40dc852e8003030c00080fd002e000c225844709ea0412061cfd7002e07ec001844b088e13d400080fd0186057473840c389ea128407889a9136e04543558509134d000600b80030896111c27a84e503f6030c08780010b064b04693410f9ce2128400b8003021e04d43558193084a28da087c0f108c205742bb8f1302b61fe4416854306923972084c5ab03ed)) (q (ReplayFast.packedGroup 6 0x15402f803f0002052c22880b9022201bc98c87d91e5243540b540659fae002202fc3e10001015607c800100aa121c00440538462032a021c13b093a3bd4857401f9bfe428200ecbcb210500260338043001232ec05b812e8013019c0218065003e000400e859b0012014c02f807d01061f3479480010b364ce403ecca7197a0a0433d85810e462d3c5dd83a3071a2b74584884280bf00042cd8b270eae3e0c02f802901061f343e78f291de641dc95d8dab0a761c64b3e405f994e210c65882810351014e00480670086019400f8001003a166c03e805300be0792041d5a5010501f600480670086019400f8001003a166c03e8001164e00fca2e80838052446c8508da280fb1d5c0008b271972329c4218c93050219dc04884eb0fa21f3c40f8ef31fb61c647f04009803a007c96880670086019400480b7196a38ec14090a10fa21f2440f80831cee19ec03e91671cb901f66288e3b084650842f8908f2592004415682e9044e01f470d40839f064aec72e400980ca010c03380b7196a38ec0048e7280cb010c00f800100ce3f7c0a08001003e00742cd8ffd1fbe010c033808300ca021c05090af0506056a050c0c30f92211482e85ed036d021e7fe84430b363f7c84b81d48107000400f801d008e166c7ef804300ce020c89c80539972014c65e4083825a39ca023c59b08fa02fc0234043803e000400e859b00da369c02180df01063a0c7ef81191ce9020e05b80670002007c00e8da700da010c06f859b2b623ff421280710106179410d80872556211c82e827304f642bc71d8e731cee45fc3748a6901ba386a043ce5d1cca16040674043803e000400e859b08fa10946d3804280a716040a2401d80ce007c00e808700a6034c0508e7b196e38f472f8f9521410286230810f0142398c73a8cbb0962139c2b580ed28bd02862fe80a10962118406c8eac821f043c7318403022502862308001196238dc72e803f00520a048508191116a1f246d582ad1d8a07c4050410f821e3ab4201884720ba08b4850810b1925043e6588e3721421f24762810b263236aa069c087003e10a4000881d00a6034c73d8e3d1cfa043633d8a3e81a7021c00f8001176a01c4336874f085211f42b48fdf003a11840698e631cea3ab425884e72c81034e000801f1fbe014c00e80672c6e043a029c001003e3f7c00e81250002007c04382d32432014c7ef85fd003a019c0698cb71ce21f2c72f40d388c2034c75684b101b3211c425884d20ba21f43e387df021a32d46278c5306a23e82069ccb11cba00fc014819101b1030e65891391cb9021e00e8067003e021c73d8e63080636d408580d2810f030c00e8067010e007a067ce371cc219dc52e4087810e043c25096371c7a39e433b80ce821f38ec72e812b1ce1021e00084491fc6021c7308e790216057a043c4490002168404381551c7a397c73e840108be012c374909f0f92042c2238db109ca48fc40181710c86043a0aac449000216840aa86e902ba3ab4425885309b6124c927815f9d5a211c82e802f0fde3f720aece37050245ec0858daa82ab390c732812b843e3ab2092ce7b1cea398c23084e70ad612c4025840f01db212c43e80ec8187010c00ec067003e000405b8065003a04ac0a080c3025604940a6ccb72c6e32d2092c00903cd030e0958125025a030a0a2c7230dd205e2092c12b028a0004169818d0ec60ff40a68e791ce615ac52e8a2d0642228c092414d825605140a0814d02aa32dc2b58cb4829b05340aac2c502aa056e84b81ce82ab000470d8e710532085a0a6c4a1010e32dc65a8461093a04ecb1c8ba312ea190421f4145800216940a280c3997239fc73c8e731d0200fc061414580021694096c12d028332ec097d1391ce904b609686e90ce604bc1628a6903823bfc37f87232a06386a097c4a1196a1c8c24e8bb1285e2eba096ce77227232f2095c425003a11f400085a528121ba410e4113821636d205bc01f014b3f7c0004067803e000469580a500ce02dc2cd8d211a2a044c69292bb1a5a19ec08cc58114b9044e00f8067203202de6908d270962117c756884b10fa02dc692810d8ad6139c076c1730a8102de69380010b42112405b847502c231ea05bc449000216846908d29016e3f8c69640b79d5a212c42980010aea3734249924f0c5233b2033c001003e019c07680b718f600fc2cd8d25021a222c2c087bf1a5a1f8c5938ddd19d903b60338d251a56007c693856b016e31ec01f800101da0432087ca61285e297a086cd25093a128452340ed98f6349c2d28d2d018712744458873231d02de212825880cf007c2248695003e00048008c7b1a4e1184079802b00ce057c0858cec814b007c0008fdf1a4a030c63d80a51a4203b4693859b2b6210c405f8d251a5634b43918581093a076c18e8cec814b000400f8fdf1a4a2fb46958065016e029404c812a816f000400f80651fbe34946958d270ad6425c0958b670206169424e80b6818734ac000801f1fbe34945f680531a52030c69080ed1a4e166c0368d2d0256037435240ed88c215ac2738ead0962212c43e830b0a81030e6958425298a566c09540bf87fa429c30f826c813b02741844099a5a20fcc14c95a10131027634d90e680c3108c03085f10c623b5c31640839ffa01c4335406d903a0392032c42300ca566caea40538852) (q (ReplayFast.packedGroup 6 0x21c21181e1012102f67ec805280bf3f6402f86950105017e7ec80531fb21124041400590860012019c15700bd00c604f84c3003b00c465b80f901a6324c05e80d7193204a4019929d20da329c65e80f107b60072019c0bd01a6035c0198cb481af03e405e80d3192632ec7ef94390456052465a8cbd0942329c098867b093a2b6205eccbb006232dc07c8c7b017a035c64c8fdf2c7232d206bccbb18f602f40188cb701a6590c64940bd85020a0c05e40d3997600c465b80f9013e0b347c48a1d1fae54b408583790e9e329c63d8c9d196a1fdc13c84e702a6059c0e5801b193215c48bf81eb0f9232e441694210a8a12c465840bd83f2329a018c09f00623f0465e4031813e110407c9019196a00c465d8ca701a63264a4f8c7b017a00ca069cfd9013d00c607c809f089617045ec8bd5059a44c414a866b0406081c0b480308067324c64c802d1fa200cc64e40bd889a1a22047c2cd1eda02b400d8059153a046c0c24085879a0d1a03ec40700ef300c05380770556081c3a382031806114c22392d10d120ccc89b85b700f901de1248083026e01dc15582070e3252a405080bb0b12083a03bd11f013d01be0a98b0f020d01a622e8056807f1124296839b007d010624e8082805b0634009401da3ea055c2be81a68027004c01d952d00a5004e0298013277e484c14380f9002a00b405e8a1d20120104047836d00de054c0bf4013822207640428053002609fc03b80f9005a01a400a808f1ee21f34794801c80d3014c166801302220a4c7eb918d208201bc068801b1ee6054c03480a304d2082205cc01501ae02e402980d31f82028a069c0d3022201dc07c801321421f4440f828101b2014c33d82e9044e54b401d40d981a6044403b80f900a60ab493880e9008a4e4c8a4803a81af01dc02980d30006044407c80f721421f24422945f1ee203a2069c44100a5010600982830081000600082ee819f00043ce40cb80021dea062c0012625030e0008162817f00046c040bb8002355a05bc0011ab502c60008d66814f00046b040a580023362050c0011b05027e0008c88813b00046b84095800235f2048c0011aed021e0008d7e810700046bd40779f8e014a033c9fd05c22832032ca2914621324515406180c2293426889b680c3132c26489be80bf5a7c8fa40338b0603c40198055893a0a22029c00100ed013e00d915c809b112cb6e401d80c60444077801c809704f494d8812807f112429540278002364a010c38b208e054200ec0f9007603a4113804503c500664ec83a314d5005e0a1934c8027000c07b400d85020032007c0610846223404e400d8cf60382004c50520650006004800118060024001844b00023ff400481e900aa003400080090026005c0fb81bb0002002400c80550026003400b81270006112c5da81150a0615a400e804f0406196c13d92651da60f34311844709ca003c5ba92b101890076001844b003a318c32d40178006112c00b800308962ed4010804f0cb5008693280e306760cac08081be803b000c225804e801b00240068013001202c4333401380120154009800d0006112c138804d0685004e00480550042000c225801d297e004c013865b24ca0f0c9ac83cd060e003c71f402780260024001844b297e007402a8019004e081c93283c326b20f340de81e51a29009e00980090006112ca5f801d00aa008432b905b004e0d1c1e6800f0832390a013c0030896005e59a83468027002400680170d8e002432b801d0032000404f802700260e0ca6d40278012005c32b83548027000c96886670062195c22594bf004e077439a938902121b1c2fb94290cda140c250937703a2111c16586b900260e2407f84e503fe045c7868417038615a43688503258212843558ad0802f005c004401d8012015400180012c320414862870b0ec20aa414e801c8033006402a80090006014c08a805f08962ed471d803f1cba012c8b387bd1a4a386c86a814c80bf0154004805300be0024001844b08f2013e30d804e80a7015401f801900120084032805304c639cca7b8e3b1cee1ba43408b3a80a70024001844b007e0154a5f82710cb6080c032802100320e640299265079a0ce41958261060e003c72b4053801200fc0018055089652fc13882030cb60e64010801900a501960048055004200fc00c800300020194b0c8e73003a019c932866d0cce00c410182f1060d019e001844b040e196ca7381230ec22d7473b406584e2017e150820280ab0024001844b1fc6000201fc00900be00fa029d01f065a3a3201fc00900321284000805300aa00fc39a82a70406013401392d10e8e174403281dd0d5a019c0f4407d8cce3b4ca7040678012000c2258447173a123c20b80a680cb0b4cac99219269e0aa40f6823f0d5a469405d84b9022d0156004800308965354a5f8065009a0152032c0090006112ca5f94d502ca196a02fc5d500ab0a4410140538e8200fe001844b0685006600480a5000500260048019000200e62268bc08033006402a803f00be002400080390076089c07981e30f7e1f8cad2853900de37740684039829243a408840198002002402f8055003214e4068805302924fdc25080d1054a00e403195a503a201bc9f280d701e612740988a7880a70004ad2806f00a6025202fc05500ca017c05c806f05be034202fc0650012) (ReplayFast.packedGroup 6 0x7a401180a701c258e2084c1530161041601892470f9e3bcc2818105013a037ca8340bd884602f2083c503014a041c005809c820f041c050886d03a5041e4368105013a4a540988137012a030c04f4105814a140c00540ff884a021a062c031003f024c0624001803e0002047c08f0001013e027800081f30abc00040218042000202ac055044503de7b880008137015404d40f1a372000200ec01d000103be02a8d5e81db015425240e9a5260002072c0551c85038602a969281bf01545ba40db81b6000206ed50f00010366b00800081af577400040d387560002067d515000103367b6800081973c8c00040c9a2120002062cfcb0001030e7f28000817f49c400040bda722000205dd385000102de8468000816749d400040b191720002057d065000102b67c9800081573d6c00040a99f56000202dc05b0001029e02a8e40814b015408840a180aa345204fc0551bb5027602a8e3c8133015471d409580aa368a049c2cd0001024602a83fe811b015471f408780aa38da042c05504cd020e02a825e80a30144000407f80aa098a03bc0ad000101d6054800080e702ac000407182f60002036c167000101ae0b6800080bb0174000402f805e01ac0368b1e80df01bc26384cb137501be52984d5137101b62658b2480d713542678b1c80d3000402d8215015500be542802f15110186000855b010a02b202cd0410001015e02a8ddb183e33f202ac4410001014e19791c280973e240004049808a01a2023c04508ba12c402b8aad0eda2ac2021c00100b205dc05440419f820002011c001006e0eaa005c02326d2002a011c0010016008c054801126cd008e01880f3004500be2638a868047003407e84a1004626dc000800b0aa600bc909800d0aa6166425080fd16ea00e4783836300c226e201cc9bd13660b9c4d5402f8b32002c00680fd005e26fc78192a4805f003407e84c91371008e77e800b801a002c0a889e50466002c0008023001a36540178031277e3eac0a98deb1bb613ac60f88a0805f00340118deb004600346cb8d95005246146ee4023801a022c0058151004604e409040238016008a013c2e505ce1f04b3840238002022c0068d9702a203c401180271f5605f44d394d3281e0d94a238e3a804f00346cb808b02a203c48d1402380024efc8d1400f893a37aa005cfc30001001e21280308003000400780828003000400680a7000e00c4000800f001600e40218041004603c42c180a10312012443280bf20ba3f1403b8515014a1c64857827b040d008e07280528017010c02980010016029403b80271fa6011a005c04301e2001c0188039000200bc02a80b709f600bc0788055016e160c93f87cd0f9e1f943ff8252800f010c04380ef0096018c000800d0a6e03f410280070fce1f8c3e1886500d6184405740078b0603bc09b849d10821ff47679069076a00ac0648ddd203647dc066800b000e02cc3e287c3068a030c42987f50fd602bc41f86d5107618140118213064d012e0778137093a0624432886b0fc6062a023c043000214dc02380a10092021a01cc053024e04e401c4043800201c4029842900e6010c038804b019601c4a6a80528097000400680a700de0294038806d0095010e038800100a610a4021807380a657dc050404380e601bc052802f00a601c421485890e46527c04e825b2b6a02045b080f100aa010c05d827b2c4606cc180407380020034053406f80de01c6000800d01fa000429b800f094208dc0234001801e0004041406d80a6049c09d8039a69a0292000c09500da000405280710072014a038c00f0942010402980a701e204dc882886d1d8247d405d8001014a005e00b814301fa29e2000d63905020a0c000809c80db02542b584e7001e010405f807725660292019c1290065003e00780531fbe029a007c00f00da02fc03b80710149003e0298073010e01d4007406fa896014a007c06d012a01cc043863d00a600c403780a5253a4fdc058800f242e0242037c02b012a06340298135239a00cc046809101761f3c21184f50ffe4f440a98147023e01bcae4407380e602942fe863d00da02540c680f100fe00c407e929d27ee0274062810304c653e4545407f831a014c7f7934d1eba02ec0938879012101ce0368071812a014c09a8033021602ea036d01900a5017e006801280ab160c02a404b856a49fa023c0a7001a025200fc167027d00761668f6d0526483a006c0bd2982011c7ec809d008e017c7ec801f003a0294006804b00da0a0406f807f014101b6593801e80973f6405f400d9fb2007c00e80a5001a02fa00ec0bd089a012a006c05f0bfa02f47ec8281093a0034050881d00da034c00e401f9fb2007c05d406dabee02f200fcfd9017e017c7ec806d00e2007c05240719ffe02f2036cfd900be02f409884eb093a01b428988751f9a00e40528281215d01b602f87231fb202f404f806d0141011e05e8ffd008e0b4c90c80bd2982166c02f8fd908863e6400e80bf00e21c8c05083f32816568403940719fb2017c05e94c10126011c22680a5003a02fc03882d30a06128484a849d0276033c08180c505062eb45a483a315ad024e02380bd0b363f64acc809e808f3f6405e822b014a00a402f859b07e606aca6080bf017604cc04c80b10506024c3e78ef32d3a011c0504099817a0b4c90c809881a7)))) (q (q (ReplayFast.packedGroup 6 0x1274028803f15a500d600f80050026030c00a844d0162054c01e85a5017639dc6db8097045e00d201ecefd0029006e07b8005003e00540098d211a5a16940068d271a4a03e425086ab254100560098005001a015405140138026007c00a8cfd089a002c0474015800a031400b8c1f1be63e843e48845002a006c05e8de728be57dc6f6401b803637ba00ac01f018a37ac00d8def0846005200dc017183e02340624015a252379a007c01f1bd50016002827b0035001601e8005072e00f4149801f09420014007800d0042005435589d1003e036436880e90086016c1004015803e003c00680210942001401e804b17060dfc00a404b872200ec1b089ca807703640784021803e316462a963917e10016002803b004211cc007844d0896005c006810d0067007c6958e7b2c7239d2010c00f004200343b180330095011e73890a51b5d00ee007800d0ec6031a010c00f007a1d8c0108f331dc60d9c149801f002e0e8c06b86d1288d00860078763001a013c196400f807a0a4c023803d007600843b1800f00670f24019400f803e02b44f2800e809f509c0718076801f007c25089cd13a2037c1ed800e8043007c002876300420e8c027800b0b55013e00f8763009e037c00783db049627345168f33033a26ca027c01f094229445148777148d008600f8763004216ac025c04b146a28cc3b48a2c8097012c539878314c5012e3b5877714c1008600f8021015a27944ef89cd0ed62772023c03d000a1d8c1cb809107220e641b18361008e012c00f84a10ec616ac2a783570b1e003c05b404b803e002c0024047803e002c00f809106c20d8c07785ab153e1a8c780930e807f06c403a403d807e00f4508403f800a1d8c01f804700c100fe505801f000a112c01f8a010f0e1e045068087141d00fe01f800501da2834501878508e6281a023c6b508f500fe06c8763001a005c01e8a110dbe0f2405980f124ca283c1f783a714020d641ae877d00cd00f650587670eda1dd45078a0d1e422802002c0050037016400d80cc802b01b402b4005852609ec0628005002a59c43e48ec10f9a00ec4698029007e005c3b180cd012600cc025803d00ee0f2414f8089008d001600f803f00760014027813702b201b41bc8057823a03a2027c13b007f007c068403b871600ce02780cc8043007c00680208057005c04e8d2b04fa388200fc07900ae031400b801f017203d40a7814719da00ac0198d2709de164c01d8d2d0e861bcc24994730fce1f0c83380951a42472c694403b818a00ac01d801f010a015c07a81270172163c1ed8aa1152e1fec01f87e319e101e602b80c50172368403c80f50052005c00f8127028e36d401980b51cf613bc2c980c91d061d0c379849328e6039c3f380230f8639fc83391cb1cc5032601d80c5003e021402b80f5024e02e42c783db15422a5c3fe803f0926210203cc0c50172007c00b90a10f9e1ffc3e68f290f923b040148057024e419c550809f00f23a0405e8e6480f3031405c801f01e6051c02b81270e8601e424986f30192472c6d591f51cbd03266d991f51cf1015e01d84c100ae031467e80c903c2379a064c03b0172030401d80c5098233f402b808d9f421f34794808c818f018402540c1817a37ba03cc8410189007e01d80c5010a032407280c7018202e44e0807920da02e4224803b018a01844e180d3003e26ca069c03b0ed637ca063c0c1018a005c05c84490076140c06980e11376164c03089c3003e26cc1ed80e513821c0c063838522aa26c44df86b11671031e05c844901c226ec4d389af018e26dc28b844681cb030407089bb134e0e7c29089af018e26da00fc017003e02441b18391073226ac4df89af1382008c11395e481c302e42248fd481a741b405c40c18182032607980c4818326b400b80c105c626f2060c0b9007626ac8368017003e26cc17289bc8173004c01dc03b20723f7c05c403b803a031400b8fdf007644fc00a408f811e111a048cb350121007e59a801e804b030c226805100e600d403a8ebb00d609ac01282b3088d02de50c80c1136d02a659a83fb0191020e0348082814b00dc05380a5006101ce028807280c7018c080408580c603f2041c063010901fe03180828093018c03f4031809200c2040c0810061029e07d8030814b094401840a1885200c201ac035006100de01b803080a30144018408981120f6204fc023205902760ef80168133414400b4095a0c2005a046c0232029021e3c984a680ab000c02a4079889205d2038c093211d01260288078808f00340388d94804708c400b401f86be024200bc0f7010e029400b80990892008c04f906d01ca007c5da90190062027407c806101ea163c07e8046803f02340528017013241b40728023013e1ba400f803101ea008c04f80a5002e026483680e50b1e03dc043804920320272011c0a5002e3f7c04c4017814a140c00580a70142027427381071d8204ec00b80952256054c05482190061005e00b809f013a041c42280b701d200c402e8022814f005c04f809d020e211476080c3012a43d40a980a9016200c4011d45f010d005e04e8107108a140c052818d00460284053803101ea517c04380b102a6037c250822f026e005c04a40a780460284083882d014a02a401a815301a6550c07f4023820a041c41680a50152054caa18087084a) (ReplayFast.packedGroup 5 0x26004801900fa0664010400b81b202a2001c01f0016000a000c00100c900fe7e98002807b50e40014039800241a201bc01f094100ce0008a2c806300045b6402f803e39c2002c0051cc900b600f80051ced00ae0028e808053007c72e4027803e386a012c0051c4500860028d2c803716940014019800a000c00f80090032013473b401980120064000801b050a379c0008003050a03040008017050a307c046401b800600145618e650162530c0a9806d1d0236dc01184dc8033007c0028003001200640068ac30439006600c91cf002e01140148c1f20e5006600f91951bd5002600f800500020364001801b1cfe008c00c8e8318c239d41428df1001a16940048a2d13ee01a4054401b800a000c741801b1be200342d2959b1cf600242118e6301f24f1200dc01f000200641428e74803300746954007a54a000e02f8003000d0056000804929f227ca003c00501350006003802d0001004e00f8d24800f007c000818d018a001c00b80f5010a004c50f80271379004e0008007018a004600f8d25031a12840428236800f007c0628001002e02bc7e8800b1fae06341498ebb002201d4029807f01ba4fb41e880f50071000600f80050026003400d821d003e006c0458013002a005c06c800d07a22b0c2d2800100a201cc03a80e902a601ac00c81af004a12840108033044200c40408037000e028407c803500de08a45238e1b0ad63872012c08b002e0a040158c61014a4c12010c01f00a2128403a81af0b4a03640068021004a01a4055836700f60e8c3d74025810200bc00380f88033007c00980150002014403a80e900e61694561801b0116036400683d103921b4400c808b002e27544e3800920c60a040104019802a004c00080510036022c2d283d10392029c03a806b00e6005c06c800d05c200849824009803e39ec2b58e748003004c00a85a507a2000400f8013002a1694561801b01160f4436890a90f923b0401281c702a64f5c00f83d1002600542d2801b01161b4401281c702a6005c0068281008e007c0098015002e006c140808b07a216943688025038e054c85487d1103e00340048019006a19dc04c82e9055a02fc06a4019803e022c36890a90f9a3ca4acd842320d613746d54009803e004c00a801700360a042d2808b0da20b9c5058a5d0012006201ac017050239e48528db2804b004c00d90a90f9a3ca401480eb004a06bc8068074804b036c01289c706ca018a012c01707a2149200dc013002a0f4400d80c3006a00f40128149038900960a9801f000a030c01294391cee08bc6db403d800a007c00685a51cfa39dc6db8e6501f2128409881b50962)) (q (ReplayFast.packedGroup 3 0xdc37a8000802700342048de68023003caa6801d0021003600b80710026033c004863d003e003406580af020653e4024801513f2002c6e5400d8046004c6f7810900460174004800d01d200d469440238026007c067800f0012008c0eb802719fa003400d8d270ad627dc019835f0105009e011801f001218f406580af0206012400a89f900165a3a00fc0090056075c00cc01d0041004e00480130ff6417485087fd1e5201c400c80cb29f240b200cc09f1a51004e00781370072003e00780f70051003e0048017003200b4017800d007e003c8d980128033005c004801903de004a00cc02d019600f40139217001d) (q (ReplayFast.packedGroup 2 0x340018001001e44a400240038002032c01040018006000400680170012001c0eb90a11cc2516c73c4007800e00340b04007801a000437b8006800302bc008801d001a003c02080f9000233f45f88d211a4e006c005856b096200c2000c00d0022010407c8009002e42843e48845002602bc968803b0016) (ReplayFast.packedGroup 1 0x9300e6002400680170002000c00390a10f9a3ca4002910b0049001e00080188007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33763 : (runProg 6 (evenMask 217) (s33763,get4 s33763 0) p33763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h72 h74 h85 h94 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R (R Z4802 u8 8) u72 72),Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6089,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,Z7478,Z2649,Z2649⟩⟩,⟨⟨(R Z192 u72 72),Z3757,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1111,Z4930,Z1111,Z1111⟩,⟨(R u57 Z2076 57),Z6726,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2877,(R (R Z7765 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4048 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5323 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2325,Z6940,Z2325,Z2325⟩,Z3105⟩,⟨⟨Z771,Z4632,Z771,Z771⟩,⟨(R u94 Z1529 94),(R (R Z5764 u36 36) u120 120),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u44 Z2447 44),(R (R Z7134 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R (R Z4843 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1817 u103 103),(R (R Z6309 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2682,(R (R Z7528 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R Z322 u8 8),Z3830,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 Z1136 94),(R (R Z5017 u36 36) u120 120),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6800,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2939 121),Z7836,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4180,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1363 27),(R Z5386 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2367,(R (R Z6992 u34 34) u98 98),Z2367,Z2367⟩,Z3170⟩,⟨⟨Z796,Z4724,Z796,Z796⟩,⟨(R u94 Z1545 94),Z5796,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2476,Z7317,Z2476,Z2476⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1890 101),(R (R Z6456 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2757,(R (R Z7649 u34 34) u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u10 Z471 10),Z3875,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u119 Z1183 119),Z5081,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R Z2220 u108 108),Z6858,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z701,Z4348,Z701,Z701⟩,⟨(R u91 Z1393 91),Z5417,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,Z7022,Z2403,Z2403⟩,(R u94 Z3199 94)⟩,⟨⟨(R Z825 u72 72),(R (R Z4749 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),Z5854,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2542,Z7372,Z2542,Z2542⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z4887 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1973 37),(R (R Z6560 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2803 u117 117) u120 120),(R (R Z7737 u34 34) u98 98),(R (R Z2803 u117 117) u120 120),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4004 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1212,Z5176,Z1212,Z1212⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6896,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z747,Z4532,Z747,Z747⟩,⟨(R u91 Z1426 91),(R Z5671 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2430 u103 103),(R (R Z7072 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3260⟩,⟨⟨Z901,(R (R Z4776 u8 8) u72 72),Z901,Z901⟩,⟨(R Z1630 u30 30),Z6030,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2592 u98 98),Z7429,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,(R (R Z4807 u8 8) u72 72),Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6110,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2656,Z7485,Z2656,Z2656⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3783,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1124 85),Z4945,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2100 121),(R (R Z6738 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2881 u55 55),Z7783,(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨Z639,Z4088,Z639,Z639⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5348 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,Z6945,Z2345,Z2345⟩,(R u57 Z3118 57)⟩,⟨⟨Z775,Z4664,Z775,Z775⟩,⟨(R u94 Z1533 94),(R Z5772 u36 36),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2451,Z7140,Z2451,Z2451⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R (R Z4850 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1863,Z6318,Z1863,Z1863⟩,⟨Z2689,Z7540,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3837,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1140,Z5026,Z1140,Z1140⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6821,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2943 121),Z7850,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4264,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1378 91),Z5397,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2372,(R (R Z6997 u34 34) u98 98),Z2372,Z2372⟩,(R Z3182 u30 30)⟩,⟨⟨(R Z801 u8 8),(R (R Z4734 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1549 94),Z5801,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2483 u108 108),Z7340,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z4870 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1933 101),(R (R Z6536 u34 34) u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2766,Z7655,Z2766,Z2766⟩⟩,⟨⟨(R u10 Z480 10),Z3881,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1188 85),Z5096,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2226 44),Z6871,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u94 Z711 94),Z4448,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1398 27),Z5475,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,Z7027,Z2407,Z2407⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z829 u72 72),(R (R Z4753 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5869 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2556,Z7385,Z2556,Z2556⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3729,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1041,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1041,Z1041⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6590,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R Z7743 u34 34) u98 98),(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩⟩,⟨⟨Z560,(R (R Z4016 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1224 u8 8),Z5190,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2284 37),Z6917,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u44 Z3069 44)⟩,⟨⟨Z753,Z4548,Z753,Z753⟩,⟨(R u91 Z1430 91),(R Z5714 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z7086,Z2435,Z2435⟩,Z3267⟩,⟨⟨Z910,(R (R Z4781 u8 8) u72 72),Z910,Z910⟩,⟨Z1640,Z6053,Z1640,Z1640⟩,⟨Z2604,(R (R Z7445 u34 34) u98 98),Z2604,Z2604⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),(R (R Z4812 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),(R (R Z6132 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z7506,Z2665,Z2665⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3795,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1128 85),Z4963,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2112,Z6747,Z2112,Z2112⟩,⟨(R u57 Z2925 57),Z7793,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z644,Z4112,Z644,Z644⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5373 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),Z6951,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z780,Z4684,Z780,Z780⟩,⟨(R u94 Z1537 94),(R Z5776 u36 36),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2455,Z7164,Z2455,Z2455⟩,Z3290⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,(R (R Z4856 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1868 u98 98) u108 108),Z6338,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2696 u120 120),Z7556,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R Z1173 u55 55),Z5035,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u44 Z2175 44),(R (R Z6839 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z678 10),Z4292,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1382 91),Z5403,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2379,Z7003,Z2379,Z2379⟩,(R u94 Z3188 94)⟩,⟨⟨Z807,(R (R Z4739 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1554 27),(R Z5812 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R (R Z7357 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,(R (R Z4875 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1940 101),(R (R Z6546 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2777 u38 38),Z7663,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z3976 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u119 Z1194 119),(R Z5148 u36 36),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u44 Z2233 44),Z6885,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z719 u74 74),Z4464,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1402 27),Z5491,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,Z7033,Z2414,Z2414⟩,(R Z3233 u55 55)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4759 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨Z2574,(R (R Z7401 u34 34) u98 98),Z2574,Z2574⟩,Z3378⟩⟩,⟨⟨⟨Z177,Z3745,Z177,Z177⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4902 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6690,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u119 (R (R Z2858 u103 103) u117 117) 119),(R (R Z7754 u34 34) u98 98),(R u119 (R (R Z2858 u103 103) u117 117) 119),(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4024 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1228,(R Z5218 u120 120),Z1228,Z1228⟩,⟨(R u101 Z2307 101),Z6926,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3091⟩,⟨⟨Z758,(R Z4584 u36 36),Z758,Z758⟩,⟨(R Z1470 u30 30),(R Z5747 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2439,(R (R Z7108 u34 34) u98 98),Z2439,Z2439⟩,Z3271⟩,⟨⟨Z920,(R (R Z4785 u8 8) u72 72),Z920,Z920⟩,⟨(R u94 Z1645 94),(R (R Z6064 u34 34) u98 98),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u119 Z2626 119),(R (R Z7450 u34 34) u98 98),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),(R (R Z4829 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1811,(R (R Z6255 u34 34) u98 98),Z1811,Z1811⟩,⟨Z2675,(R (R Z7523 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3816,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u94 Z1132 94),(R Z5012 u36 36),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u10 Z2124 10),(R (R Z6783 u34 34) u98 98),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2932 121),Z7807,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,⟨(R u94 Z1344 94),(R (R Z5378 u36 36) u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2358,Z6974,Z2358,Z2358⟩,Z3158⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨(R u94 Z1541 94),(R (R Z5785 u36 36) u120 120),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2469,(R (R Z7310 u34 34) u98 98),Z2469,Z2469⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1013,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1013,Z1013⟩,⟨(R u37 Z1880 37),Z6377,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2708 37),(R (R Z7644 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1177 85),Z5062,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2211,(R (R Z6844 u34 34) u98 98),Z2211,Z2211⟩,(R u57 Z2951 57)⟩,⟨⟨Z686,Z4304,Z686,Z686⟩,⟨(R u91 Z1387 91),Z5409,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,Z7011,Z2388,Z2388⟩,Z3195⟩,⟨⟨Z816,(R (R Z4743 u8 8) u72 72),Z816,Z816⟩,⟨(R u27 Z1565 27),(R Z5847 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),Z7362,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1033,(R (R Z4882 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1960 37),(R (R Z6552 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2798,Z7675,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3988 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1205,(R Z5161 u120 120),Z1205,Z1205⟩,⟨(R u44 Z2242 44),(R (R Z6891 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z729,(R Z4516 u36 36),Z729,Z729⟩,⟨(R u91 Z1422 91),(R Z5610 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2421,Z7060,Z2421,Z2421⟩,(R u119 Z3246 119)⟩,⟨⟨Z883,(R (R (R Z4764 u8 8) u72 72) u120 120),Z883,Z883⟩,⟨Z1625,(R (R Z5992 u34 34) u98 98),Z1625,Z1625⟩,⟨Z2585,Z7410,Z2585,Z2585⟩,Z3385⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3752,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z4912,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6719,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨Z2873,(R (R Z7759 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z596,(R (R (R Z4035 u8 8) u72 72) u120 120),Z596,Z596⟩,⟨(R Z1249 u120 120),(R Z5294 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2316 101),Z6931,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3100⟩,⟨⟨Z763,(R Z4608 u120 120),Z763,Z763⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5755 u36 36),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2443,(R (R Z7129 u34 34) u98 98),Z2443,Z2443⟩,Z3275⟩,⟨⟨Z925,(R (R Z4793 u8 8) u72 72),Z925,Z925⟩,⟨Z1649,Z6082,Z1649,Z1649⟩,⟨(R u119 Z2639 119),Z7463,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3486,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R (R (R Z4803 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6090,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2651,Z7479,Z2651,Z2651⟩⟩,⟨⟨(R Z193 u72 72),Z3763,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1114,(R Z4942 u36 36),Z1114,Z1114⟩,⟨Z2086,Z6727,Z2086,Z2086⟩,⟨Z2878,(R (R Z7767 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4052,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5324,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z6941,Z2329,Z2329⟩,(R u57 Z3106 57)⟩,⟨⟨Z772,(R Z4636 u120 120),Z772,Z772⟩,⟨(R u94 Z1530 94),(R Z5765 u36 36),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u44 Z2448 44),(R (R Z7136 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,(R (R Z4846 u8 8) u72 72),Z992,Z992⟩,⟨Z1850,(R (R Z6310 u34 34) u98 98),Z1850,Z1850⟩,⟨Z2683,(R (R Z7530 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨(R Z323 u8 8),Z3832,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1137,(R Z5018 u36 36),Z1137,Z1137⟩,⟨(R (R Z2166 u74 74) u108 108),Z6801,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),Z7837,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4184,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1364 27),Z5387,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2368,(R (R Z6993 u34 34) u98 98),Z2368,Z2368⟩,Z3172⟩,⟨⟨(R Z798 u8 8),Z4728,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1546 94),(R Z5798 u120 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2477,(R (R Z7333 u34 34) u98 98),Z2477,Z2477⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1891 101),(R (R Z6533 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2758,(R (R Z7651 u34 34) u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u10 Z472 10),Z3877,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u119 Z1184 119),(R Z5084 u120 120),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2221 u108 108),Z6859,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u94 Z705 94),(R Z4356 u120 120),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1394,(R Z5466 u36 36),Z1394,Z1394⟩,⟨Z2404,Z7023,Z2404,Z2404⟩,(R u94 Z3200 94)⟩,⟨⟨Z826,(R (R Z4750 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1586 91),(R Z5857 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2545,Z7374,Z2545,Z2545⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨Z1038,(R (R Z4888 u8 8) u72 72),Z1038,Z1038⟩,⟨Z2011,(R (R Z6566 u34 34) u98 98),Z2011,Z2011⟩,⟨(R Z2804 u117 117),(R (R Z7738 u34 34) u98 98),(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4008 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1214,Z5177,Z1214,Z1214⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6897,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z750,Z4536,Z750,Z750⟩,⟨(R u91 Z1427 91),Z5673,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2432 u103 103),Z7074,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3264⟩,⟨⟨Z905,(R (R Z4777 u8 8) u72 72),Z905,Z905⟩,⟨(R Z1632 u30 30),Z6031,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2593 u98 98),Z7430,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R (R Z6129 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2658,Z7487,Z2658,Z2658⟩⟩,⟨⟨Z247,Z3784,Z247,Z247⟩,⟨(R u85 Z1125 85),Z4946,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2102 121),Z6740,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2884 u55 55),Z7784,(R Z2884 u55 55),(R Z2884 u55 55)⟩⟩,⟨⟨Z640,Z4096,Z640,Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5366,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,Z6947,Z2348,Z2348⟩,(R u121 Z3132 121)⟩,⟨⟨Z776,Z4668,Z776,Z776⟩,⟨(R u94 Z1534 94),(R Z5773 u36 36),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u44 Z2452 44),Z7146,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3284⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3574,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1003,(R (R Z4851 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R Z1865 u98 98) u108 108),Z6332,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2693,Z7541,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3841,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u94 Z1141 94),Z5029,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2170,Z6823,Z2170,Z2170⟩,(R u121 Z2944 121)⟩,⟨⟨Z673,Z4272,Z673,Z673⟩,⟨(R u91 Z1379 91),(R Z5399 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,(R (R Z6998 u34 34) u98 98),Z2376,Z2376⟩,(R Z3184 u30 30)⟩,⟨⟨(R Z802 u8 8),(R (R Z4735 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1550 94),(R Z5803 u120 120),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2484 u108 108),(R (R Z7353 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1026,Z1026⟩,⟨(R u101 Z1934 101),(R (R Z6538 u34 34) u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2768,Z7656,Z2768,Z2768⟩⟩,⟨⟨(R u10 Z481 10),Z3884,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z5098 u120 120),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u44 Z2227 44),Z6875,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z712,Z4452,Z712,Z712⟩,⟨(R u27 Z1399 27),Z5478,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2409,Z7028,Z2409,Z2409⟩,(R u94 Z3204 94)⟩,⟨⟨Z830,(R (R Z4755 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1596 91),(R Z5870 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2563,Z7388,Z2563,Z2563⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3732,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1069 85),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6618,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),(R (R Z7744 u34 34) u98 98),(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨Z565,(R (R Z4020 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1225 u8 8),Z5191,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2285 37),Z6920,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u44 Z3072 44)⟩,⟨⟨Z754,Z4552,Z754,Z754⟩,⟨Z1446,(R Z5716 u36 36),Z1446,Z1446⟩,⟨(R u44 Z2436 44),Z7087,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3268⟩,⟨⟨Z911,(R (R Z4782 u8 8) u72 72),Z911,Z911⟩,⟨Z1642,(R (R Z6061 u34 34) u98 98),Z1642,Z1642⟩,⟨(R Z2616 u55 55),(R (R Z7447 u34 34) u98 98),(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,(R (R Z4815 u8 8) u72 72),Z959,Z959⟩,⟨Z1791,Z6158,Z1791,Z1791⟩,⟨(R Z2670 u36 36),Z7507,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3799,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4981 u36 36),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z2117,(R (R Z6769 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z7803,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,⟨Z1307,(R Z5375 u36 36),Z1307,Z1307⟩,⟨(R Z2354 u38 38),Z6953,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z781,Z4688,Z781,Z781⟩,⟨(R u94 Z1538 94),(R (R Z5779 u36 36) u120 120),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2463,Z7167,Z2463,Z2463⟩,Z3291⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3596,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1009,(R (R Z4857 u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1869 u108 108),(R (R Z6362 u34 34) u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2698 u120 120),Z7558,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3860,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z5038 u120 120),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z2196,(R (R Z6840 u34 34) u98 98),Z2196,Z2196⟩,(R u57 Z2948 57)⟩,⟨⟨Z680,Z4296,Z680,Z680⟩,⟨(R u91 Z1383 91),(R Z5404 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2380,Z7005,Z2380,Z2380⟩,Z3192⟩,⟨⟨Z809,(R (R Z4740 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1558 27),Z5816,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),(R (R Z7358 u34 34) u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,(R (R Z4876 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1941 101),(R (R Z6547 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2779 u38 38),Z7664,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3979 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z5157,Z1201,Z1201⟩,⟨(R u44 Z2235 44),Z6886,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2998⟩,⟨⟨Z724,Z4468,Z724,Z724⟩,⟨(R u27 Z1403 27),Z5492,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,Z7035,Z2415,Z2415⟩,(R Z3237 u55 55)⟩,⟨⟨(R u65 Z866 65),(R (R Z4760 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1614,(R (R Z5989 u34 34) u98 98),Z1614,Z1614⟩,⟨Z2578,Z7403,Z2578,Z2578⟩,Z3380⟩⟩,⟨⟨⟨Z181,Z3746,Z181,Z181⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z4903 u8 8) u72 72),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z2048,Z6713,Z2048,Z2048⟩,⟨Z2870,(R (R Z7755 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4028 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1229,Z5261,Z1229,Z1229⟩,⟨(R u101 Z2310 101),Z6927,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3093⟩,⟨⟨Z759,Z4592,Z759,Z759⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5748 u120 120),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u44 Z2440 44),Z7110,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3272⟩,⟨⟨Z921,(R (R Z4788 u8 8) u72 72),Z921,Z921⟩,⟨(R u94 Z1646 94),Z6070,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u119 Z2627 119),(R (R Z7452 u34 34) u98 98),(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R (R Z4832 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1812 u103 103),(R (R Z6256 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2676,(R (R Z7525 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3823,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1133,(R Z5013 u36 36),Z1133,Z1133⟩,⟨(R u44 Z2129 44),Z6788,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2933 121),Z7811,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z660,Z4160,Z660,Z660⟩,⟨Z1348,(R Z5379 u36 36),Z1348,Z1348⟩,⟨Z2359,Z6976,Z2359,Z2359⟩,Z3160⟩,⟨⟨Z789,(R Z4712 u120 120),Z789,Z789⟩,⟨(R u94 Z1542 94),(R Z5787 u36 36),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2470,Z7311,Z2470,Z2470⟩,Z3297⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3616,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1014,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1014,Z1014⟩,⟨(R u37 Z1881 37),(R (R Z6453 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2722 u21 21) u55 55),(R (R Z7646 u34 34) u98 98),(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5064,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2214,(R (R Z6845 u34 34) u98 98),Z2214,Z2214⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z689 10),Z4308,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1388 91),(R Z5412 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,Z7012,Z2389,Z2389⟩,Z3196⟩,⟨⟨Z819,(R (R Z4744 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1566 27),(R Z5848 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z7364,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3692,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,(R (R Z4883 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1962 37),(R (R Z6554 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2800 u117 117) u120 120),(R (R Z7733 u34 34) u98 98),(R (R Z2800 u117 117) u120 120),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3992 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z5165,Z1206,Z1206⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6892,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z732,Z4520,Z732,Z732⟩,⟨(R u91 Z1423 91),(R Z5653 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,Z7064,Z2424,Z2424⟩,Z3247⟩,⟨⟨Z894,(R (R Z4765 u8 8) u72 72),Z894,Z894⟩,⟨Z1626,Z6012,Z1626,Z1626⟩,⟨(R Z2588 u98 98),(R (R Z7424 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3386⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3753,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1095,Z4914,Z1095,Z1095⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R Z6721 u34 34) u98 98),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨Z2874,(R (R Z7760 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨Z608,(R (R (R Z4036 u8 8) u72 72) u120 120),Z608,Z608⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5299 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2317 101),Z6934,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z765,Z4612,Z765,Z765⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z5757 u36 36) u120 120),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2444,(R (R Z7131 u34 34) u98 98),Z2444,Z2444⟩,Z3276⟩,⟨⟨Z927,(R (R (R Z4795 u8 8) u72 72) u120 120),Z927,Z927⟩,⟨Z1651,Z6085,Z1651,Z1651⟩,⟨Z2644,Z7474,Z2644,Z2644⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,(R (R Z4804 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6091,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2652,Z7480,Z2652,Z2652⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3776,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1122 85),Z4943,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2093 121),Z6728,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2879,Z7770,Z2879,Z2879⟩⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5333,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,Z6942,Z2341,Z2341⟩,(R u57 Z3110 57)⟩,⟨⟨Z773,Z4652,Z773,Z773⟩,⟨(R u94 Z1531 94),(R (R Z5770 u36 36) u120 120),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2449,Z7137,Z2449,Z2449⟩,Z3281⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,(R (R Z4847 u8 8) u72 72),Z999,Z999⟩,⟨Z1851,(R (R Z6311 u34 34) u98 98),Z1851,Z1851⟩,⟨Z2687,Z7531,Z2687,Z2687⟩⟩,⟨⟨(R Z324 u8 8),Z3833,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1138 94),Z5021,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6803,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2941 121),Z7839,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4188,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1371 27),Z5390,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2369,(R (R Z6995 u34 34) u98 98),Z2369,Z2369⟩,(R Z3180 u30 30)⟩,⟨⟨(R Z799 u8 8),Z4732,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1547 94),Z5799,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2481,Z7334,Z2481,Z2481⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1898 101),(R (R Z6534 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2762,Z7652,Z2762,Z2762⟩⟩,⟨⟨(R u10 Z475 10),Z3879,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1186 85),Z5093,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2222,Z6860,Z2222,Z2222⟩,(R u121 Z2976 121)⟩,⟨⟨Z706,Z4364,Z706,Z706⟩,⟨(R u27 Z1395 27),(R (R Z5469 u36 36) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2405,Z7024,Z2405,Z2405⟩,Z3201⟩,⟨⟨(R Z827 u72 72),(R (R Z4751 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),(R Z5858 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,Z7383,Z2548,Z2548⟩,Z3357⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3726,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1039,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1039,Z1039⟩,⟨Z2019,(R (R Z6568 u34 34) u98 98),Z2019,Z2019⟩,⟨(R u119 Z2850 119),(R (R Z7740 u34 34) u98 98),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1216,(R Z5187 u120 120),Z1216,Z1216⟩,⟨Z2276,Z6898,Z2276,Z2276⟩,Z3052⟩,⟨⟨Z751,(R Z4540 u120 120),Z751,Z751⟩,⟨(R u91 Z1428 91),(R Z5708 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2433 u103 103),Z7078,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3265⟩,⟨⟨Z906,(R (R Z4778 u8 8) u72 72),Z906,Z906⟩,⟨(R u94 Z1634 94),Z6038,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2594,Z7431,Z2594,Z2594⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),(R (R Z4810 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1786 u36 36),(R (R Z6130 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2660,(R (R Z7502 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3787,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z4957,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u121 Z2106 121),Z6743,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2885,Z7786,Z2885,Z2885⟩⟩,⟨⟨Z642,Z4104,Z642,Z642⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5370,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z6949 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z777,Z4676,Z777,Z777⟩,⟨(R u94 Z1535 94),(R Z5774 u36 36),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u44 Z2453 44),Z7147,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3285⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z4852 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R Z1866 u98 98) u108 108),Z6333,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2694 u120 120),Z7552,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3854,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1148,(R Z5032 u120 120),Z1148,Z1148⟩,⟨(R u44 Z2171 44),Z6824,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z675,Z4280,Z675,Z675⟩,⟨(R u91 Z1380 91),Z5400,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2377,(R (R Z7000 u34 34) u98 98),Z2377,Z2377⟩,Z3186⟩,⟨⟨(R Z803 u8 8),(R (R Z4736 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1551 94),Z5805,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2485,(R (R Z7354 u34 34) u98 98),Z2485,Z2485⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1027,(R (R Z4873 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1935 101),(R (R Z6540 u34 34) u98 98),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2771,Z7661,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z482 10),Z3886,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5100,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u44 Z2229 44),Z6877,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u94 Z713 94),(R Z4456 u120 120),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1400 27),Z5479,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2411,Z7030,Z2411,Z2411⟩,Z3205⟩,⟨⟨(R Z852 u21 21),(R (R Z4757 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1597 91),(R Z5871 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2568,Z7389,Z2568,Z2568⟩,Z3375⟩⟩,⟨⟨⟨Z175,Z3742,Z175,Z175⟩,⟨(R u85 Z1070 85),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6658,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),(R (R Z7745 u34 34) u98 98),(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4021 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1226 u8 8),Z5192,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z2291 37),(R (R Z6922 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3074⟩,⟨⟨Z755,(R Z4564 u36 36),Z755,Z755⟩,⟨Z1447,Z5725,Z1447,Z1447⟩,⟨Z2437,Z7089,Z2437,Z2437⟩,Z3269⟩,⟨⟨Z913,(R (R Z4783 u8 8) u72 72),Z913,Z913⟩,⟨(R u94 Z1643 94),(R (R Z6062 u34 34) u98 98),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u119 Z2621 119),(R (R Z7448 u34 34) u98 98),(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1799,(R (R Z6253 u34 34) u98 98),Z1799,Z1799⟩,⟨(R Z2672 u36 36),Z7509,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3805,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4988,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u44 Z2118 44),Z6774,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2930 121),Z7804,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,⟨(R u10 Z1321 10),(R Z5376 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2355 u38 38),(R (R Z6972 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z783,(R Z4696 u120 120),Z783,Z783⟩,⟨(R u94 Z1539 94),(R Z5780 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2464,(R (R Z7297 u34 34) u98 98),Z2464,Z2464⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1011,(R (R Z4858 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6363 u34 34) u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2699 u120 120),Z7565,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3861,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1175 85),Z5039,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2207,(R (R Z6842 u34 34) u98 98),Z2207,Z2207⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z682 10),(R Z4299 u120 120),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1384 91),Z5405,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2381,Z7008,Z2381,Z2381⟩,(R u94 Z3193 94)⟩,⟨⟨Z810,(R (R (R Z4741 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨(R u27 Z1559 27),(R Z5819 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2503 57),(R (R Z7359 u34 34) u98 98),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1031,Z1031⟩,⟨(R Z1957 u98 98),(R (R Z6548 u34 34) u98 98),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2796,Z7673,Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3980 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1202,Z5158,Z1202,Z1202⟩,⟨(R u44 Z2236 44),Z6887,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z726,(R Z4500 u120 120),Z726,Z726⟩,⟨(R u27 Z1404 27),(R Z5495 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z7056,Z2418,Z2418⟩,(R u119 Z3239 119)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4761 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1615,(R (R Z5990 u34 34) u98 98),Z1615,Z1615⟩,⟨Z2580,Z7405,Z2580,Z2580⟩,Z3382⟩⟩,⟨⟨⟨Z182,Z3749,Z182,Z182⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z4904,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z2058 u103 103) u120 120),Z6715,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨Z2871,(R (R Z7756 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4032 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1232,Z5277,Z1232,Z1232⟩,⟨(R u101 Z2311 101),Z6928,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3096⟩,⟨⟨Z760,Z4595,Z760,Z760⟩,⟨(R u94 Z1476 94),Z5750,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u44 Z2441 44),Z7113,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3273⟩,⟨⟨Z922,(R (R (R Z4789 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨(R u94 Z1647 94),Z6072,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2630,Z7453,Z2630,Z2630⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1813 u103 103),Z6276,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2677,(R (R Z7526 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R Z298 u69 69),Z3828,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1134,(R Z5014 u36 36),Z1134,Z1134⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6796 u34 34) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2934 121),Z7814,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4164,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1351 94),Z5382,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2361,Z6977,Z2361,Z2361⟩,Z3161⟩,⟨⟨Z790,(R Z4716 u120 120),Z790,Z790⟩,⟨(R u94 Z1543 94),Z5789,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2471,Z7312,Z2471,Z2471⟩,Z3300⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨Z1015,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1015,Z1015⟩,⟨(R u37 Z1885 37),(R (R Z6454 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R (R Z7647 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u119 Z1181 119),Z5066,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2217 u108 108),(R (R Z6847 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z699,Z4320,Z699,Z699⟩,⟨(R u91 Z1390 91),(R Z5413 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z7013,Z2392,Z2392⟩,(R u94 Z3197 94)⟩,⟨⟨Z822,(R (R (R Z4747 u8 8) u72 72) u120 120),Z822,Z822⟩,⟨(R u27 Z1570 27),Z5851,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2537 u117 117),Z7366,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1035,Z1035⟩,⟨(R u37 Z1969 37),(R (R Z6556 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2801 u117 117) u120 120),(R (R Z7735 u34 34) u98 98),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3996 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1208,(R Z5174 u120 120),Z1208,Z1208⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6893,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z733,Z4524,Z733,Z733⟩,⟨(R u91 Z1424 91),Z5660,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,Z7065,Z2427,Z2427⟩,(R u119 Z3251 119)⟩,⟨⟨Z896,(R (R Z4766 u8 8) u72 72),Z896,Z896⟩,⟨(R Z1628 u30 30),Z6018,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2590 u98 98),Z7426,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3388⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3754,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1107,(R Z4927 u36 36),Z1107,Z1107⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6723,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2875,(R (R Z7762 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4040 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5320,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z2320 101),(R (R Z6936 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z768,Z4616,Z768,Z768⟩,⟨(R u94 Z1527 94),(R Z5758 u36 36),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2445,(R (R Z7132 u34 34) u98 98),Z2445,Z2445⟩,Z3277⟩,⟨⟨Z929,(R (R Z4796 u8 8) u72 72),Z929,Z929⟩,⟨Z1652,Z6086,Z1652,Z1652⟩,⟨Z2647,Z7475,Z2647,Z2647⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R Z4806 u8 8) u72 72),Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6097,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2654,Z7482,Z2654,Z2654⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3780,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4944,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u121 Z2096 121),Z6730,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2880 u55 55),Z7775,(R Z2880 u55 55),(R Z2880 u55 55)⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5345,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,(R u57 Z3112 57)⟩,⟨⟨Z774,(R Z4660 u120 120),Z774,Z774⟩,⟨(R u94 Z1532 94),(R Z5771 u36 36),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2450,Z7139,Z2450,Z2450⟩,Z3282⟩⟩,⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z1001,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1001,Z1001⟩,⟨Z1854,(R (R Z6312 u34 34) u98 98),Z1854,Z1854⟩,⟨Z2688,Z7533,Z2688,Z2688⟩⟩,⟨⟨Z326,Z3835,Z326,Z326⟩,⟨(R u94 Z1139 94),Z5022,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6819 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2942 121),Z7843,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R Z4240 u120 120),Z671,Z671⟩,⟨(R u27 Z1377 27),Z5394,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,(R (R Z6996 u34 34) u98 98),Z2371,Z2371⟩,(R Z3181 u30 30)⟩,⟨⟨Z800,(R (R Z4733 u8 8) u72 72),Z800,Z800⟩,⟨(R u94 Z1548 94),Z5800,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R Z2482 u108 108),Z7337,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1022,(R (R Z4869 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R (R Z6535 u34 34) u98 98),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117)⟩,⟨Z2764,Z7654,Z2764,Z2764⟩⟩,⟨⟨(R u10 Z478 10),Z3880,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5095,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u44 Z2224 44),Z6870,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u94 Z707 94),Z4428,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1396 27),Z5474,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,Z7026,Z2406,Z2406⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z828 u72 72),(R (R Z4752 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),(R Z5863 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2554,Z7384,Z2554,Z2554⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3727,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1040,(R (R Z4891 u8 8) u72 72),Z1040,Z1040⟩,⟨(R (R Z2032 u36 36) u38 38),Z6570,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),(R (R Z7742 u34 34) u98 98),(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4015 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1219,(R Z5188 u120 120),Z1219,Z1219⟩,⟨(R u37 Z2278 37),Z6900,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u44 Z3066 44)⟩,⟨⟨Z752,Z4544,Z752,Z752⟩,⟨(R u91 Z1429 91),(R (R Z5713 u36 36) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2434 u103 103),(R (R Z7085 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3266⟩,⟨⟨Z909,(R (R (R Z4780 u8 8) u72 72) u120 120),Z909,Z909⟩,⟨(R u94 Z1635 94),Z6042,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2597,(R (R Z7444 u34 34) u98 98),Z2597,Z2597⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3509,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z951 27),(R (R Z4811 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1787 u36 36),(R (R Z6131 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2662,Z7504,Z2662,Z2662⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3792,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),Z4959,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2109 121),Z6745,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),Z7791,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z643,(R Z4108 u120 120),Z643,Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5372,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),Z6950,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z778,(R Z4680 u120 120),Z778,Z778⟩,⟨(R u94 Z1536 94),(R (R Z5775 u36 36) u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u44 Z2454 44),Z7163,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3289⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3579,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1005,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1005,Z1005⟩,⟨(R Z1867 u98 98),Z6335,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2695 u120 120),Z7554,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3858,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5033,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u44 Z2172 44),Z6825,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z2946⟩,⟨⟨(R u10 Z676 10),Z4288,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1381 91),Z5401,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2378,Z7001,Z2378,Z2378⟩,Z3187⟩,⟨⟨Z804,(R (R Z4738 u8 8) u72 72),Z804,Z804⟩,⟨(R u94 Z1552 94),(R Z5811 u120 120),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R Z2487 u108 108),(R (R Z7356 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1028,(R (R Z4874 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1939 101),(R (R Z6545 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2776 u38 38),Z7662,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u10 Z483 10),Z3891,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u119 Z1193 119),Z5141,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u44 Z2230 44),Z6882,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u94 Z717 94),Z4460,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1401 27),(R Z5490 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2412,Z7031,Z2412,Z2412⟩,Z3211⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z5872,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2571,Z7396,Z2571,Z2571⟩,Z3376⟩⟩,⟨⟨⟨Z176,Z3743,Z176,Z176⟩,⟨(R u85 Z1073 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6688,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R Z7747 u34 34) u98 98),(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R u119 (R Z2857 u103 103) 119) u120 120)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4023 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1227 u8 8),Z5215,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2304 101),Z6924,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3089⟩,⟨⟨Z757,(R (R Z4576 u36 36) u120 120),Z757,Z757⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5734 u120 120),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2438,Z7090,Z2438,Z2438⟩,Z3270⟩,⟨⟨Z918,(R (R Z4784 u8 8) u72 72),Z918,Z918⟩,⟨(R u94 Z1644 94),(R (R Z6063 u34 34) u98 98),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2623,(R (R Z7449 u34 34) u98 98),Z2623,Z2623⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1801,(R (R Z6254 u34 34) u98 98),Z1801,Z1801⟩,⟨(R Z2673 u36 36),(R (R Z7522 u34 34) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3811,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),Z5005,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6776,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2931 121),Z7805,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,⟨(R Z1329 u30 30),(R Z5377 u36 36),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2356,Z6973,Z2356,Z2356⟩,(R Z3155 u117 117)⟩,⟨⟨Z784,Z4700,Z784,Z784⟩,⟨(R u94 Z1540 94),(R (R Z5783 u36 36) u120 120),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2465,Z7301,Z2465,Z2465⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1012,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1012,Z1012⟩,⟨(R u37 Z1879 37),(R (R Z6364 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2706 37),(R (R Z7643 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3862,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1176 85),Z5056,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2209,(R (R Z6843 u34 34) u98 98),Z2209,Z2209⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z684 10),(R Z4300 u120 120),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1385 91),(R Z5408 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z7010,Z2382,Z2382⟩,(R u94 Z3194 94)⟩,⟨⟨Z813,(R (R Z4742 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1560 27),Z5820,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,(R (R Z4880 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1959 37),(R (R Z6550 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2797,Z7674,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3984 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1203,Z5159,Z1203,Z1203⟩,⟨(R u44 Z2239 44),Z6889,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z728,Z4512,Z728,Z728⟩,⟨(R u91 Z1421 91),(R Z5608 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,(R (R Z7058 u34 34) u98 98),Z2420,Z2420⟩,(R u119 Z3245 119)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4762 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1624,(R (R Z5991 u34 34) u98 98),Z1624,Z1624⟩,⟨Z2582,Z7406,Z2582,Z2582⟩,Z3384⟩⟩,⟨⟨⟨Z187,Z3750,Z187,Z187⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z4910,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6717,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2872,(R (R Z7758 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4033 u8 8) u72 72) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1248 u72 72),Z5278,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2313 101),Z6929,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z761,Z4596,Z761,Z761⟩,⟨(R u94 Z1477 94),Z5751,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u44 Z2442 44),(R (R Z7128 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3274⟩,⟨⟨Z924,(R (R Z4792 u8 8) u72 72),Z924,Z924⟩,⟨(R u94 Z1648 94),Z6081,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u119 Z2632 119),Z7462,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R (R Z4842 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1814 u103 103),Z6296,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,(R (R Z7527 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R u94 Z1135 94),(R Z5015 u36 36),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6798,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2937 121),Z7833,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4176 u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1357 u74 74),Z5383,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2366,Z6979,Z2366,Z2366⟩,Z3166⟩,⟨⟨Z793,(R Z4720 u120 120),Z793,Z793⟩,⟨(R u94 Z1544 94),Z5793,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2475,Z7314,Z2475,Z2475⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z1016,Z1016⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6455 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2755,(R (R Z7648 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨(R Z455 u74 74),Z3874,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1182,Z5070,Z1182,Z1182⟩,⟨(R Z2219 u108 108),Z6853,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u94 Z700 94),Z4328,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1392 91),Z5415,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,Z7015,Z2401,Z2401⟩,Z3198⟩,⟨⟨(R Z824 u72 72),(R (R Z4748 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),(R Z5853 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z7371,Z2541,Z2541⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,(R (R Z4886 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1971 37),(R (R Z6558 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2802 u117 117) u120 120),(R (R Z7736 u34 34) u98 98),(R (R Z2802 u117 117) u120 120),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4000 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1210,Z5175,Z1210,Z1210⟩,⟨(R u44 Z2246 44),Z6895,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z739,Z4528,Z739,Z739⟩,⟨(R u91 Z1425 91),(R Z5669 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2429 u103 103),Z7068,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u119 Z3257 119)⟩,⟨⟨Z898,(R (R Z4767 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1629 u30 30),Z6029,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2591 u98 98),Z7428,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3390⟩⟩,⟨⟨⟨Z191,Z3756,Z191,Z191⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨(R u57 Z2067 57),Z6725,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2876,(R (R Z7763 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4044 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5322,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2322 101),Z6938,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z770,Z4620,Z770,Z770⟩,⟨(R u94 Z1528 94),(R Z5761 u36 36),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u44 Z2446 44),(R (R Z7133 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3278⟩,⟨⟨Z930,(R (R Z4799 u8 8) u72 72),Z930,Z930⟩,⟨Z1657,Z6088,Z1657,Z1657⟩,⟨Z2648,Z7476,Z2648,Z2648⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33763 ok33763)
