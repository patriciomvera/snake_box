import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s29753 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 10920940888539839889416) (lf 1144039662764933220) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14027448519) (lf 1035937877135769646) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091627) (lf 7674737324360576057356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1879154698) (lf 1008889888743620632) (lf 1879154698) (lf 1879154698)) (node (lf 846777897163571364) (lf 8264979098121896673304) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255152219) (lf 1117010368754810966) (lf 8255152219) (lf 8255152219)) (node (lf 141303419314385) (lf 7674584209669826576410) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101165338640520) (lf 878304193193394216) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504349) (lf 7084360458003596869660) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 846775147242684452) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389615675) (lf 122056797306916) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 109964250579008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862534689) (lf 900815594260381736) (lf 70922862534689) (lf 70922862534689)) (node (lf 131407143297191) (lf 9127149576) (lf 131407143297191) (lf 131407143297191)) (node (lf 70927023841401) (lf 8560280150977884684358) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 1144052856904466556) (lf 32438747504683) (lf 32438747504683)) (node (lf 7516979281) (lf 954868686198931508) (lf 7516979281) (lf 7516979281)) (node (lf 69826572574767) (lf 8707908114877520871436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745353871) (lf 864776899690758172) (lf 11745353871) (lf 11745353871)) (node (lf 1466519) (lf 1117002668952191000) (lf 1466519) (lf 1466519)) (node (lf 68176164135002) (lf 1144050658216755320) (lf 68176164135002) (lf 68176164135002)) (node (lf 2023603) (lf 8781587012478017601562) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 109962706640940) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 8265006121918684200988) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 15972810803) (lf 123710025212113) (lf 123710025212113)) (node (lf 114852675792889672658419772) (lf 15838576682) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15235063971) (lf 14228717763) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 8265105207707556298792) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 8560280116893024223240) (lf 66528037642281) (lf 66528037642281)) (node (lf 70926621089889) (lf 9445777921807710224476) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 6862945483724127797272) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 8265006138411358617658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 90169483231246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 1134992877333479452) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 6862900449926877265948) (lf 3825541145) (lf 3825541145)) (node (lf 1135028616763703452) (lf 9150621013826612281444) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16712114405) (lf 129749620178976) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384602653) (lf 1008913530592428078) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905971885) (lf 9371909845535072895004) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 1044956071842349148) (lf 15504007331) (lf 15504007331)) (node (lf 141304224522429) (lf 129755660517446) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125906229436579) (lf 123159530987616) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035209) (lf 8412526040109193527340) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 8117261023746805940236) (lf 128108474212521) (lf 128108474212521)) (lf 141304224751809))) (node (node (node (lf 13490004103) (lf 756688309610414104) (lf 13490004103) (lf 13490004103)) (node (lf 130854635823270) (lf 900815593186639896) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951382) (lf 8855446067257749012544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722695761) (lf 8117504219226196017166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 109964250300446) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665770) (lf 8412471988117571960860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 936847138179645452) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023639) (lf 990906273405468704) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 1116999922052169780) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341883) (lf 8264898036627138740254) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021611234) (lf 639585916024897544) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 115457138711701987074490430) (lf 130856782774366) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3154452519) (lf 1135024766928781398) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 1026930677746794540) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 1144040762276560998) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 1080980470479323182) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091621) (lf 8117504218126684389388) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537246853) (lf 1080947482781679640) (lf 10537246853) (lf 10537246853)) (node (lf 1098981675319574692) (lf 900825488791437336) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967087323) (lf 1144037464077221984) (lf 14967087323) (lf 14967087323)) (node (lf 1153054011597586640) (lf 114359544709146) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 32437673631771) (lf 963877533915988008) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 9150395794262824747036) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 12617932860) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980598971) (lf 8117414159328276348964) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 1008911878976176192) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664705601568) (lf 8855247895680004816936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 120955406614536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70927023808625) (lf 9445777909713082318918) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (node (lf 3910970977696465829898) (lf 6641530511643681980440) (lf 3910970977696465829898) (lf 3910970977696465829898)) (node (lf 16174948559) (lf 9298023803242437673012) (lf 16174948559) (lf 16174948559)) (node (lf 4649083970763082022958) (lf 6936669404126758780942) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 14026924173) (lf 116558702665756) (lf 14026924173) (lf 14026924173)) (node (lf 1368215) (lf 1008922874964869144) (lf 1368215) (lf 1368215)) (node (lf 68176164134940) (lf 1117015867118256224) (lf 68176164134940) (lf 68176164134940)) (node (lf 1859795) (lf 8560289133987883630618) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521691) (lf 1008913530458210348) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399665309) (lf 963880281889751068) (lf 103916399665309) (lf 103916399665309)) (node (lf 1153045214564942032) (lf 17181335680) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 114852675792886373586534460) (lf 1153049056546455594) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29139809902627) (lf 125357748936804) (lf 29139809902627) (lf 29139809902627)) (node (lf 56080328089606) (lf 8486529186987256873000) (lf 56080328089606) (lf 56080328089606)) (node (lf 128108608659657) (lf 78074720927756) (lf 128108608659657) (lf 128108608659657)) (lf 141304359002361))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961380) (lf 8412471985918548705304) (lf 129754989961380) (lf 129754989961380)) (node (lf 16376307922) (lf 1135017069743407162) (lf 16376307922) (lf 16376307922)) (node (lf 8855513644349823500462) (lf 114358739402766) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3557007385) (lf 756691608145297438) (lf 3557007385) (lf 3557007385)) (node (lf 12416622761) (lf 8264852999531353325596) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 9372063014101892137072) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549845) (lf 13288128544) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569869) (lf 1135002772938129454) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697964) (lf 9150593952646429409308) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315726437) (lf 1153057309863182440) (lf 7315726437) (lf 7315726437)) (node (lf 139104127525053) (lf 122059750096976) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125906229469349) (lf 131955624009840) (lf 125906229469349) (lf 125906229469349)) (node (lf 127556839325832) (lf 900822191598682156) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835670185) (lf 9445426597056309575692) (lf 136904835670185) (lf 136904835670185)) (lf 141303956250849))) (node (node (node (lf 13490135177) (lf 878297595049787416) (lf 13490135177) (lf 13490135177)) (node (lf 434227) (lf 7084360455804573614104) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 9150666030031676768320) (lf 8120967255) (lf 8120967255)) (node (lf 13577380161132323242088) (lf 8781587005880947834894) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642887) (lf 1026907585788018718) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 9297915703657241051164) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 98415820406798) (lf 140202699579551) (lf 140202699579551)) (node (lf 8121032761) (lf 1153035862406725664) (lf 8121032761) (lf 8121032761))) (node (node (lf 52228882915343) (lf 109964250529850) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575611) (lf 9150395795362336374814) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260004) (lf 8190993954647226564616) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358887647) (lf 130857722298476) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745435815) (lf 1080987065200279648) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173398139018) (lf 1135017068803883052) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16846282987) (lf 108861046964236) (lf 16846282987) (lf 16846282987)) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 1135039060579942512) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972559) (lf 9371954891426951331886) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399416036) (lf 8781587004781436207116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 774704907278172292) (lf 1134990678310223896) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123072213014) (lf 9298023787849274884120) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 1144039663100477540) (lf 14967070931) (lf 14967070931)) (node (lf 111830139851395718072385586) (lf 130852219371546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 8264979100320919928860) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321697) (lf 13960110160) (lf 6510321697) (lf 6510321697)) (node (lf 16846250171) (lf 8117504231320823922724) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528777241) (lf 1080969473014235200) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197728441) (lf 8855301938875533361192) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500755045) (lf 130851011411976) (lf 66527500755045) (lf 66527500755045)) (node (lf 70927023743041) (lf 8781641085360360095824) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 954848893110288408) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079633) (lf 1026930678283665460) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 738668406630514702) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114358739894408) (lf 1008892087766876188) (lf 114358739894408) (lf 114358739894408)) (node (lf 1515577) (lf 8412724187497681911832) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 9150621011627589025888) (lf 139103053766813) (lf 139103053766813)) (node (lf 2007157) (lf 11006148640) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 1135001673426501676) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 1117002669220626460) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668560) (lf 1112510067527876678) (lf 140752589668560) (lf 140752589668560)) (node (lf 139105067180253) (lf 122058407919676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528894341157) (lf 136352864755832) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093634) (lf 9150620980841263448104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404841) (lf 8559928838321111941132) (lf 132506789404841) (lf 132506789404841)) (lf 141304358969585))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 954857689203441688) (lf 1433647) (lf 1433647)) (node (lf 6376054867) (lf 9150593969139103825978) (lf 6376054867) (lf 6376054867)) (node (lf 1974385) (lf 129751902421006) (lf 1974385) (lf 1974385))) (node (node (lf 3489890328) (lf 783713205909569566) (lf 3489890328) (lf 3489890328)) (node (lf 12953526425) (lf 9371657643955939688476) (lf 12953526425) (lf 12953526425)) (node (lf 4649011904371877330974) (lf 12013600776) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 16443416757) (lf 15570108448) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730829) (lf 109964250480692) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 8855464061865049227292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 107598678076773038304280612) (lf 7674476113383164837896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445872513899808129212) (lf 140751448047696) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229436549) (lf 1008923973604081750) (lf 125906229436549) (lf 125906229436549)) (node (lf 876623) (lf 900825490133614636) (lf 876623) (lf 876623)) (node (lf 9150634525732254580904) (lf 990868890009731084) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 9482770506747171700960))) (node (node (node (lf 106507) (lf 864774700667502616) (lf 106507) (lf 106507)) (node (lf 1466531) (lf 8264952076524132401176) (lf 1466531) (lf 1466531)) (node (lf 8053850198) (lf 9372062987713613070400) (lf 8053850198) (lf 8053850198)) (node (lf 141303419363565) (lf 9445723835731228196878) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2214797321) (lf 1116979578335592478) (lf 2214797321) (lf 2214797321)) (node (lf 1126003273486450842) (lf 8264916049926136627228) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 1112497969141694478) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141303956185273) (lf 1071978764487606304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218076303) (lf 1008913531397734458) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 1144024267119116318) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 8117261021547782684680) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 140204578824383) (lf 8781541995173441486908) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15503581351) (lf 1135030260728823904) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 1026937274816561196) (lf 7449747535) (lf 7449747535)) (node (lf 62129722662957) (lf 127552744914956) (lf 62129722662957) (lf 62129722662957)) (lf 3440943)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468516) (lf 1135043458626453624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6443114574) (lf 8486340042399976734772) (lf 6443114574) (lf 6443114574)) (node (lf 1135039063399366828) (lf 9445723834631716569100) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 351306061715726346) (lf 711654512359882780) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 1515671) (lf 1008916277895102488) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 1117024662405972080) (lf 16846119067) (lf 16846119067)) (node (lf 2007251) (lf 8781496940485470027802) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 1144021519011135528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 9297996768450533867548) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838161) (lf 16577691740) (lf 8657838161) (lf 8657838161)) (node (lf 68727732019293) (lf 13959299114) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 432380750814494744) (lf 1135012668542779456) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 140750441922748) (lf 1080973873006903336) (lf 140750441922748) (lf 140750441922748)) (node (lf 66527500754985) (lf 8191291192222633558024) (lf 66527500754985) (lf 66527500754985)) (node (lf 70926889590849) (lf 8781650092559614853200) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 6641539518842936737816) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916691) (lf 9150593965840568942644) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485287) (lf 936826793187606542) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1204243) (lf 1080949681804935196) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 9298167903037351002136) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 9298276029010826690656) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566565) (lf 1062939679260966944) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911069) (lf 878307492130979886) (lf 4093911069) (lf 4093911069)) (node (lf 106115557073053) (lf 1026937273742819356) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 1044949474772582480) (lf 15504023779) (lf 15504023779)) (node (lf 141304224719069) (lf 114362497499206) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517145063587) (lf 139651399639166) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 6862999537914772619308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 84671790792716) (lf 132506789388489) (lf 132506789388489)) (lf 141304358904001))) (node (node (node (lf 2684428294) (lf 3539327) (lf 2684428294) (lf 2684428294)) (node (lf 11142328850567594819598) (lf 8855211858086892765208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122609976631495) (lf 1008916280579457088) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202601) (lf 8560136005003482988558) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2080563207) (lf 878304192522305566) (lf 2080563207) (lf 2080563207)) (node (lf 16711622809) (lf 7084306414808068325404) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 135799081533452) (lf 140202833862871) (lf 140202833862871)) (node (lf 974935) (lf 990895278289027104) (lf 974935) (lf 974935))) (node (node (lf 990895282651873420) (lf 1008913530995081268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 9150666010240467468316) (lf 4362592287) (lf 4362592287)) (node (lf 134706081112293) (lf 8707493781512778776584) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023726687) (lf 130856648556636) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8412526037914533249156) (lf 1080981571400237142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 9298023798844391161900) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 1152998479010988044) (lf 7449976939) (lf 7449976939)) (lf 9482770504547611443392))) (node (node (node (lf 1155211) (lf 116558434230296) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593337380) (lf 9371756720948718764056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8053850136) (lf 131955624050800) (lf 8053850136) (lf 8053850136)) (node (lf 141303419363537) (lf 936833390257373210) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214797321) (lf 1144001176099864606) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026797) (lf 6862972507520915324956) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 1466400) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 11006197796) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999886538786652302) (lf 1135009370007896122) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 9150620975343705309214) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 936823494652723208) (lf 131407277777095) (lf 131407277777095)) (node (lf 9445881521099733975230) (lf 8560226107782356140102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 1035953271707844708) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181903) (lf 6862999539014284247086) (lf 5302181903) (lf 5302181903)) (node (lf 504463088763568172) (lf 7305757406889440149516) (lf 504463088763568172) (lf 504463088763568172)) (lf 3424565))))) (node (node (node (node (node (lf 286727) (lf 3473719) (lf 286727) (lf 286727)) (node (lf 89464347826474012186542088) (lf 1080990367493259366) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14966989007) (lf 1117002670428586030) (lf 14966989007) (lf 14966989007)) (node (lf 132507057873069) (lf 8191246158425383026700) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2952896522) (lf 1008913529116033048) (lf 2952896522) (lf 2952896522)) (node (lf 9002857885867424759972) (lf 8486340027006813945880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 1144031966519083094) (lf 6241869851) (lf 6241869851)) (node (lf 1153054011731837160) (lf 10335109146) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101165338640520) (lf 878307491728326696) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860085) (lf 900818891990007836) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 936847139790258212) (lf 6510338129) (lf 6510338129)) (node (lf 17114833147) (lf 127554355527716) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022470681) (lf 116561320345664) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806208975238779568160) (lf 8412499016312405999656) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266394310) (lf 103363220307976) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70927023841393) (lf 8560289158177139441734) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 5829873772398985314328) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448521) (lf 8265006135112823734324) (lf 14027448521) (lf 14027448521)) (node (lf 69826438291503) (lf 8781695091172493295628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13892837519) (lf 878307490923020316) (lf 13892837519) (lf 13892837519)) (node (lf 1564839) (lf 1135017067461705752) (lf 1564839) (lf 1564839)) (node (lf 52782799994908) (lf 1144052857240010876) (lf 52782799994908) (lf 52782799994908)) (node (lf 2056419) (lf 8191345245313766752282) (lf 2056419) (lf 2056419))) (node (node (lf 2214830107) (lf 109964250415148) (lf 2214830107) (lf 2214830107)) (node (lf 106115557187741) (lf 8855301932278463594524) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 15973376110) (lf 141302345490653) (lf 141302345490653)) (node (lf 114852675792889672658288700) (lf 15972810794) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15235080355) (lf 117661167542358) (lf 15235080355) (lf 15235080355)) (node (lf 1859779) (lf 8486511172588747358248) (lf 1859779) (lf 1859779)) (node (lf 504460889471877160) (lf 9445723832432693313544) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 70926621089857) (lf 9445804944504986124382) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 900812294651707416) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 9150449853951027707962) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773255855) (lf 9529802766) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 7084261378811794538524) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232471708) (lf 9150666049822886068324) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16712114389) (lf 130849266024480) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878285) (lf 1026927929101942830) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971869) (lf 8412724189696705167388) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442787) (lf 1044956067815817308) (lf 15772442787) (lf 15772442787)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413531813) (lf 125358554243172) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557309112518) (lf 9150395803058917769260) (lf 127557309112518) (lf 127557309112518)) (node (lf 136905372803273) (lf 8191048000041778364428) (lf 136905372803273) (lf 136905372803273)) (lf 141304224686305))) (node (node (node (lf 11342520453) (lf 878294296514854936) (lf 11342520453) (lf 11342520453)) (node (lf 130853629116558) (lf 954858788715085848) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108003719927611542) (lf 9150593972437638709312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926084186193) (lf 8191291195521168441358) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429659287) (lf 116558836883486) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 8486258964412544385052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1112510063635562508) (lf 140202699612375) (lf 140202699612375)) (node (lf 2039929) (lf 999913472794427424) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 1135014320561684532) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 9150341752166807830558) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041039229092) (lf 78074452492296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 115457101795695841518534718) (lf 140752387571806) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 1035937877001551916) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 9395585036) (lf 15906726115) (lf 15906726115)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 1117024658312331376) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 8486511175887282241582) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 8191291194421656813580) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 1080971123154092056) (lf 11610988677) (lf 11610988677)) (node (lf 516153) (lf 954868684319883288) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 1035953272043389028) (lf 14832853203) (lf 14832853203)) (node (lf 1007733) (lf 120956614574106) (lf 1007733) (lf 1007733))) (node (node (lf 3320549056651515281418) (lf 1008898684836642856) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 35738221977645) (lf 9297969746852769595420) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332689952801) (lf 13289021510) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816747) (lf 8117459195324550135844) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793625) (lf 1008913531800387648) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705568800) (lf 900822191330246696) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870067985174806694) (lf 122054918258696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70927023808609) (lf 8781713137456840015942) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 6862891440528599253016) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 9371810779537410097204) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090855) (lf 7305604285601620901902) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026924169) (lf 116561320050716) (lf 14026924169) (lf 14026924169)) (node (lf 2023591) (lf 1080980469002928152) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 8412724221582542372950) (lf 123709890978005) (lf 123709890978005)) (node (lf 1859763) (lf 8781650062872800903194) (lf 1859763) (lf 1859763))) (node (node (lf 1946378253) (lf 1026927928967725100) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021045) (lf 1008916278163537948) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709958095056) (lf 1112510066856788028) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304224768237) (lf 108864268189756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 29140078370853) (lf 126457260564582) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 8855464068462118993960) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 7674485122781442850828) (lf 128108608659625) (lf 128108608659625)) (lf 141304359002353))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 129753983254668) (lf 6641602569237720039448) (lf 129753983254668) (lf 129753983254668)) (node (lf 134155184283858) (lf 1144024268998164538) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762365821102) (lf 120955809267726) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 28589181566994) (lf 878294296917508126) (lf 28589181566994) (lf 28589181566994)) (node (lf 12416622745) (lf 8855148809891132719132) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 9372081028500401651824) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549813) (lf 13959299104) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186381) (lf 1135014320159031342) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 9298167905236374257692) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971941) (lf 630578716770140168) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445872513900345131228) (lf 127557308317776) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125905424130181) (lf 136353670520952) (lf 125905424130181) (lf 125905424130181)) (node (lf 1044949476249747592) (lf 8264979109117012951084) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052579048063176) (lf 9395503116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 141303956250817))) (node (node (node (lf 13490266249) (lf 878300893584719896) (lf 13490266249) (lf 13490266249)) (node (lf 483379) (lf 900818891721572376) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 9298239982621621616704) (lf 6510272537) (lf 6510272537)) (node (lf 13577380161132323209296) (lf 9445669792535699652622) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7895918115861830975622) (lf 1026927928028200990) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844221082) (lf 6641602571436743295004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699514015) (lf 12013649934) (lf 140202699514015) (lf 140202699514015)) (node (lf 113643749955258445950943288) (lf 999920069864292384) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614550798358) (lf 116561320296506) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611172) (lf 8707502788712033533960) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358887615) (lf 140753327095916) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503532199) (lf 1080987068958376032) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 1144024268058640428) (lf 1695823) (lf 1695823)) (node (lf 1126030764565946594) (lf 114358605185036) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3457321)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 1144046256076603504) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714383) (lf 7084387492795500675124) (lf 16040714383) (lf 16040714383)) (node (lf 1080994218402152620) (lf 9445669791436188024844) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 9371810764144247308312) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 1080990367828803686) (lf 16846151899) (lf 16846151899)) (node (lf 2023669) (lf 140747824168986) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 1080971124227833896) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311917) (lf 8486340029205837201436) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313297) (lf 13959618640) (lf 70925010313297) (lf 70925010313297)) (node (lf 16846119099) (lf 8781650068370359042084) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293661) (lf 1080971125838446656) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624304824) (lf 116561655693352) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731273498665) (lf 140746616209416) (lf 57731273498665) (lf 57731273498665)) (node (lf 70927023611969) (lf 9445723872015111913552) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898317) (lf 7895909108658213191704) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898670280) (lf 1135017069340753972) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192058031) (lf 78068144406542) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13959807116) (lf 1008913529384468508) (lf 13959807116) (lf 13959807116)) (node (lf 4362543157) (lf 8486511163792654336024) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 9150666047623862812768) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389599349) (lf 846766893925957664) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069837) (lf 1135014320024813612) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 1135017067730141212) (lf 106115557138605) (lf 106115557138605)) (node (lf 140752589652176) (lf 1044943973187911750) (lf 140752589652176) (lf 140752589652176)) (node (lf 139105067180221) (lf 129754989428796) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 450384154677518370) (lf 136352865214584) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 7896134315035445444742) (lf 9150666016837537234984) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 8707502790911056789516) (lf 136904835915977) (lf 136904835915977)) (lf 141304358969569))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 7895981166252251250712) (lf 61026049810447) (lf 61026049810447)) (node (lf 6376054855) (lf 9298167921729048674362) (lf 6376054855) (lf 6376054855)) (node (lf 62129856946281) (lf 130851414065166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 878297595452440606) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 6346436651858344083484) (lf 16711688377) (lf 16711688377)) (node (lf 4649011904371608895518) (lf 806222408020246540) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 991351) (lf 15838576672) (lf 991351) (lf 991351))) (node (node (lf 103364630364300) (lf 116561320247348) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564735) (lf 9150611967044938924060) (lf 1564735) (lf 1564735)) (node (lf 130307766132963) (lf 8117197971152999383048) (lf 130307766132963) (lf 130307766132963)) (node (lf 9335178535360133824700) (lf 122060555403356) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6641602578041397330052) (lf 1008923977362178134) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 8265006130714777223212) (lf 876635) (lf 876635)) (node (lf 9150666052579047833768) (lf 999876089398689804) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 9482770506747171700928))) (node (node (node (lf 122891) (lf 878307490654584856) (lf 122891) (lf 122891)) (node (lf 1466515) (lf 8855247886883911794712) (lf 1466515) (lf 1466515)) (node (lf 6443155480) (lf 9372081002112122585152) (lf 6443155480) (lf 6443155480)) (node (lf 132507192107217) (lf 8781713106670514438158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 270361) (lf 1116999920575774750) (lf 270361) (lf 270361)) (node (lf 1126004372998078618) (lf 8486276978811053899804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 12013748250) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153058410315284712) (lf 1153043558988234784) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606218043535) (lf 1035935129162006586) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 8412724190796216795166) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798886) (lf 8191047997842755108872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 140203773386943) (lf 8560280145480326545468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15503515783) (lf 1135030264486920288) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 1117009267364134956) (lf 5436465167) (lf 5436465167)) (node (lf 68727060930605) (lf 129751768203276) (lf 68727060930605) (lf 68727060930605)) (lf 3457327)))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 1144050654123114616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7516856398) (lf 9150422829054728552500) (lf 7516856398) (lf 7516856398)) (node (lf 1957999) (lf 8560289126291302236172) (lf 1957999) (lf 1957999))) (node (node (lf 2877899257575230226438) (lf 878294296783290396) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 2023609) (lf 1026930676404617240) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 1135039060915486832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007219) (lf 8117504225823265783834) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 878300894926897196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 900825489059872796) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510223393) (lf 14899634270) (lf 6510223393) (lf 6510223393)) (node (lf 70926889492573) (lf 14764703786) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2885984291) (lf 1135014321366990912) (lf 2885984291) (lf 2885984291)) (node (lf 140750441922744) (lf 1117002670025932840) (lf 140750441922744) (lf 140750441922744)) (node (lf 66528037642341) (lf 8560226073697495678984) (lf 66528037642341) (lf 66528037642341)) (node (lf 70926889525345) (lf 9445732879214366670928) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 900806797093486616) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 9298167918430513791028) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994799) (lf 990869989521358862) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 188435) (lf 1080971123422527516) (lf 188435) (lf 188435)) (node (lf 4362543145) (lf 8855464059666025971736) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520916) (lf 9372063005305799114848) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389566517) (lf 1153011673150554144) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241394717) (lf 109962840858670) (lf 6241394717) (lf 6241394717)) (node (lf 139101174472877) (lf 1117009266290393116) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 1112516665268830288) (lf 15772459235) (lf 15772459235)) (node (lf 141304224719037) (lf 120959567364166) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125905424130211) (lf 139651400097918) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035271) (lf 7084360466799689891884) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 6936669403027247153164) (lf 132506789388457) (lf 132506789388457)) (lf 141304358772929))) (node (node (node (lf 2684551177) (lf 702645114081869848) (lf 2684551177) (lf 2684551177)) (node (lf 131403384938639) (lf 9150359763266782461976) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 1117002671636545600) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 8117459183229922230286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838725143) (lf 864777999202385950) (lf 5838725143) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 900812294920142876) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 12013633548) (lf 123710025162911) (lf 123710025162911)) (node (lf 2040055) (lf 999902477677985824) (lf 2040055) (lf 2040055))) (node (node (lf 990895282651873420) (lf 1026927929504596020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 9298275991627431346204) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132901) (lf 8781280757807751200776) (lf 130307766132901) (lf 130307766132901)) (node (lf 115457138711704186634747998) (lf 140752253354076) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8412526040113556504708) (lf 1117010364661170262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 9371810775139363586092) (lf 1925327) (lf 1925327)) (node (lf 7315742763) (lf 90169349013516) (lf 7315742763) (lf 7315742763)) (lf 9482761497348356702400))) (node (node (node (lf 1171595) (lf 116561320017944) (lf 1171595) (lf 1171595)) (node (lf 103916265447589) (lf 7084387477402337886232) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 136353670561912) (lf 1794139) (lf 1794139)) (node (lf 141303419347177) (lf 990876586591125530) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101165338640520) (lf 1144021518340046878) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026781) (lf 954858788983521308) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 2023456) (lf 6510338141) (lf 6510338141)) (node (lf 1153058410315186360) (lf 108862657576996) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 999903581552459926) (lf 1135014320964337722) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 7084324435803647606824) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 990866690986475528) (lf 131407277777063) (lf 131407277777063)) (node (lf 9445881518900173848766) (lf 8707800060372300988486) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31338833158153) (lf 1080989267981631588) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449862223) (lf 116561655742510) (lf 7449862223) (lf 7449862223)) (node (lf 558507933760831532) (lf 8117414146134136815628) (lf 558507933760831532) (lf 558507933760831532)) (lf 3473717))))) (node (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 10920940896786378440712) (lf 1117019164512288870) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16040730831) (lf 1144024268192858158) (lf 16040730831) (lf 16040730831)) (node (lf 139104127639781) (lf 8560181039900245147660) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 24191134965770) (lf 1026927927625547800) (lf 24191134965770) (lf 24191134965770)) (node (lf 1098981675520925874) (lf 9150422813661565763608) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255168603) (lf 1117015866312949856) (lf 8255168603) (lf 8255168603)) (node (lf 1153054011731837136) (lf 1071941381091835930) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12349284488) (lf 109964250382376) (lf 12349284488) (lf 12349284488)) (node (lf 33539064438813) (lf 8264952078723155656732) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838175) (lf 1466410) (lf 8657838175) (lf 8657838175)) (node (lf 16980599019) (lf 129753378816036) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749213) (lf 963875882702389312) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664705601592) (lf 6862999535715749363752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266394278) (lf 108860778528776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 70927023841377) (lf 8707863110767084290118) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 3910916933401425756170) (lf 6346382606463792283672) (lf 3910916933401425756170) (lf 3910916933401425756170)) (node (lf 132506252353743) (lf 8412580087702768582708) (lf 132506252353743) (lf 132506252353743)) (node (lf 4649083970763082219598) (lf 9445777877827245113356) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 7600842271574514024582) (lf 109961632899100) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564823) (lf 1144024266716463128) (lf 1564823) (lf 1564823)) (node (lf 558499136593936412) (lf 1008923978503028822) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 2056403) (lf 8560280126788628873242) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 116561320181804) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472891) (lf 9150449837458353291292) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490641) (lf 15972884590) (lf 141302345490641) (lf 141302345490641)) (node (lf 114852675792889672121417788) (lf 17180917802) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1017911383462019235) (lf 123158725222496) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 8855446054063609479208) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 5682236762817187397644) (lf 132506789404901) (lf 132506789404901)) (node (lf 70926620958785) (lf 8781713156148537688168) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 954855490180153368) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765695186) (lf 9298023806540972556346) (lf 14765695186) (lf 14765695186)) (node (lf 9372026984762366017742) (lf 103363622961166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 945853788618670227) (lf 1144000076588236828) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639513) (lf 954849992890368028) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 9150666050922397696102) (lf 1826911) (lf 1826911)) (node (lf 16712114357) (lf 140746078634016) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361933) (lf 1080971124630487086) (lf 6241361933) (lf 6241361933)) (node (lf 139100905906333) (lf 8486511165991677591580) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 1062971565098647603) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104664527037) (lf 140750776959046) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95119098552453) (lf 126458065870950) (lf 95119098552453) (lf 95119098552453)) (node (lf 114362699792520) (lf 9297969755648862617644) (lf 114362699792520) (lf 114362699792520)) (node (lf 136905372803241) (lf 8559982881516640485388) (lf 136905372803241) (lf 136905372803241)) (lf 141304224686273))) (node (node (node (lf 13490004101) (lf 878296495538143256) (lf 13490004101) (lf 13490004101)) (node (lf 130854635823246) (lf 8264925054926368129048) (lf 130854635823246) (lf 130854635823246)) (node (lf 1108007568553853078) (lf 9298167925027583557696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084153425) (lf 8560226076996030562318) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14429642899) (lf 963857191004717086) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 8855193845887406506012) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 1044933529236733964) (lf 122610245099679) (lf 122610245099679)) (node (lf 8121131113) (lf 1044949469739221024) (lf 8121131113) (lf 8121131113))) (node (node (lf 18144022421519) (lf 1144021519816441908) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341871) (lf 6862999530218191224862) (lf 8523341871) (lf 8523341871)) (node (lf 1062977070778040484) (lf 6936615357632695353352) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358985967) (lf 129757942218856) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6912598055) (lf 1026943873429831776) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 1080973873275338796) (lf 1794187) (lf 1794187)) (node (lf 16846266603) (lf 846753699786473484) (lf 16846266603) (lf 16846266603)) (lf 3375401)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 1117024662070427760) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165199) (lf 9150593962542034059310) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091565) (lf 8560226075896518934540) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611119757) (lf 1116976279800709144) (lf 11611119757) (lf 11611119757)) (node (lf 466983) (lf 8265006119719660945432) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 1080989268317175908) (lf 16846135515) (lf 16846135515)) (node (lf 1007715) (lf 122056126218266) (lf 1007715) (lf 1007715))) (node (node (lf 3320675158540660465674) (lf 1008913530189774888) (lf 3320675158540660465674) (lf 3320675158540660465674)) (node (lf 35738221977629) (lf 7084387479601361141788) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 16577511494) (lf 6510321745) (lf 6510321745)) (node (lf 17114816731) (lf 8191246171619522560036) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293663) (lf 1026927930309902400) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664571351072) (lf 8412553059507934543912) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841)) (node (lf 70927023808577) (lf 8191345275000580702288) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 7084252369413516525592) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206729) (lf 116561655791668) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 7674539167076483022862) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026907785) (lf 963856091493089308) (lf 14026907785) (lf 14026907785)) (node (lf 2023575) (lf 1117009266021957656) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 9150621006130030886998) (lf 139103322218715) (lf 139103322218715)) (node (lf 1728691) (lf 9445777885523826507802) (lf 1728691) (lf 1728691))) (node (node (lf 4093878299) (lf 1080971124496269356) (lf 4093878299) (lf 4093878299)) (node (lf 103916399599773) (lf 1026930676673052700) (lf 103916399599773) (lf 103916399599773)) (node (lf 140752589668572) (lf 936857586157355078) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224768221) (lf 114361826410556) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528357437477) (lf 131954818244720) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 9150611973642008690728) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 8117206980551277395980) (lf 136905372803303) (lf 136905372803303)) (lf 141304359002337))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 129754989961356) (lf 7084324427007554584600) (lf 129754989961356) (lf 129754989961356)) (node (lf 16376365269) (lf 8265105217603160948794) (lf 16376365269) (lf 16376365269)) (node (lf 9372026984762097385646) (lf 122055320911886) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1879244818) (lf 774706006654812190) (lf 1879244818) (lf 1879244818)) (node (lf 16711622837) (lf 9150296715071022415900) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 9372081032898448162936) (lf 69825364418591) (lf 69825364418591)) (node (lf 16443547861) (lf 14764703776) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230797) (lf 878304193998700596) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 9371954881531346681884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131196) (lf 129756331606096) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413499013) (lf 138552693776508) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557309112456) (lf 9150422824656682041388) (lf 127557309112456) (lf 127557309112456)) (node (lf 9150666052579048063144) (lf 846753699786391564) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 141303956119745))) (node (node (node (lf 7379454317793297612932) (lf 837753102903230488) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482931) (lf 954862087250018328) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 9372026958916594040896) (lf 8120885273) (lf 8120885273)) (node (lf 13577380161132188991568) (lf 8560280120191559106574) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1253401) (lf 1080950781316562974) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 6862963500321660567580) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 16577052686) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141303956283625) (lf 1044956066809085984) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 87421577519247) (lf 963877535123947578) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 9150449838557864919070) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 84671522357256) (lf 1892455) (lf 1892455)) (node (lf 141304358756543) (lf 140753461313646) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15503515811) (lf 1117015862219309152) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 963886880033259564) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 120955675049996) (lf 1941613) (lf 1941613)) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 1144046259834699888) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 900822192135553076) (lf 1712209) (lf 1712209)) (node (lf 1135039063399415980) (lf 8560280119092047478796) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 351297264616030214) (lf 1143997877564981272) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 1564857) (lf 116561655562264) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 1117019164847833190) (lf 14967070875) (lf 14967070875)) (node (lf 2056437) (lf 8117414153830718210074) (lf 2056437) (lf 2056437))) (node (node (lf 120409073885339) (lf 1116999921246863400) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311901) (lf 8855274910680699322396) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555735073) (lf 16577593424) (lf 53332555735073) (lf 53332555735073)) (node (lf 9372081034554964132026) (lf 12616957994) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293657) (lf 1116998270033264704) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231151800) (lf 1026930677478359080) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642343) (lf 8117414143935113560072) (lf 66528037642343) (lf 66528037642343)) (node (lf 70926889590897) (lf 8560289163674697580624) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723179) (lf 8264843990133075312664) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430150867) (lf 1144024268595511348) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735759) (lf 9529720846) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13959807112) (lf 1026927927893983260) (lf 13959807112) (lf 13959807112)) (node (lf 3825639465) (lf 8855446045267516456984) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 9298240000213807661152) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131109) (lf 936838887815544864) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569883) (lf 1144021519279570988) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 1144024266984898588) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 1153057307581481030) (lf 6913040483) (lf 6913040483)) (node (lf 139105067049149) (lf 130854501072956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 450388552992464930) (lf 138551888011388) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 8486430125394151096454) (lf 900815594528817196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 9445372553860781031436) (lf 136904835915945) (lf 136904835915945)) (lf 141304358969537))) (node (node (node (lf 21991843241990) (lf 3441023) (lf 21991843241990) (lf 21991843241990)) (node (lf 11142112669538808283150) (lf 8264916047727113371672) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6376054807) (lf 116561655889984) (lf 6376054807) (lf 6376054807)) (node (lf 70926084202605) (lf 140747018862606) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080579607) (lf 878300893987373086) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 6420223628153316507676) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 1112467182681440268) (lf 123710025195735) (lf 123710025195735)) (node (lf 1040503) (lf 15972810784) (lf 1040503) (lf 1040503))) (node (node (lf 120956816408716) (lf 963877534721294388) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592315) (lf 8855473069064303984668) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 8190984947447971807240) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445872510601273245884) (lf 127558113624156) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8412526040113757855906) (lf 1026938375871692886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58280156708874) (lf 8855301941074556616748) (lf 58280156708874) (lf 58280156708874)) (node (lf 9150666052578913616040) (lf 1044912086343483404) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 9482770506747171569856))) (node (node (node (lf 221195) (lf 109961364463640) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 9150395792063801491480) (lf 1482805) (lf 1482805)) (node (lf 65977140822040) (lf 123159531028576) (lf 65977140822040) (lf 65977140822040)) (node (lf 141303419363561) (lf 10335027226) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410057) (lf 1134993976845107230) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 936847139119169562) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445854497302812360888) (lf 1062977062656868384) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365592719) (lf 1080971125435793466) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 8486511167091189219358) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 9127067656) (lf 131407277777123) (lf 131407277777123)) (node (lf 9445881521099734106334) (lf 8117504250012521594950) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486285992611741450374) (lf 1144037459983581280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 8486529189186280128556) (lf 6375989319) (lf 6375989319)) (node (lf 68726792429613) (lf 130851279847436) (lf 68726792429613) (lf 68726792429613)) (lf 3375413)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 1144050657881211000) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61579094270030) (lf 9297996781644673400884) (lf 61579094270030) (lf 61579094270030)) (node (lf 69826572574823) (lf 8781650055176219508748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671480967) (lf 878300893853155356) (lf 10671480967) (lf 10671480967)) (node (lf 1564851) (lf 1035937875659374616) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1144046260170244208) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 8191291202118238208026) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 878304193461829676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 954868684588318748) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838113) (lf 15570722920) (lf 8657838113) (lf 8657838113)) (node (lf 68726792364093) (lf 14898937898) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6644129827) (lf 1144019867797536832) (lf 6644129827) (lf 6644129827)) (node (lf 140750441906360) (lf 1135017068535447592) (lf 140750441906360) (lf 140750441906360)) (node (lf 62129454227497) (lf 9445669789237164769288) (lf 62129454227497) (lf 62129454227497)) (node (lf 70926889525313) (lf 8560289170271767347292) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723149) (lf 7895918115857467949080) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 9150611980239078457396) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 999877188910317582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221203) (lf 1116978478823964700) (lf 221203) (lf 221203)) (node (lf 4362543129) (lf 9150611964845915668504) (lf 4362543129) (lf 4362543129)) (node (lf 1008927827197329564) (lf 9372081019704308629600) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 7852564533) (lf 344096) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 109964250431534) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472861) (lf 1135023664799907868) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789603) (lf 1062963873282097232) (lf 15369789603) (lf 15369789603)) (node (lf 141304224653533) (lf 122059079008326) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413499043) (lf 117661972848726) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614601) (lf 900818893063749676) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 7305604284502109274124) (lf 136904835899593) (lf 136904835899593)) (lf 141304224751857))) (node (node (node (lf 10268778631) (lf 878287699444989976) (lf 10268778631) (lf 10268778631)) (node (lf 131404458745999) (lf 9297933715856727310360) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976533143) (lf 1144024269400817728) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084202577) (lf 8560181040999756775438) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893331) (lf 878307491057238046) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 954855490448588828) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 1112492471449255948) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089207) (lf 1044938474622779424) (lf 2089207) (lf 2089207))) (node (node (lf 120958896808076) (lf 1035935128759353396) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228341807) (lf 9372062967922403770396) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644005) (lf 9445363544462503018504) (lf 134705812644005) (lf 134705812644005)) (node (lf 115457138711704186634747966) (lf 127558247841886) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526040113757855876) (lf 1117010368419266646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695883) (lf 116561655726124) (lf 1695883) (lf 1695883)) (node (lf 7449960491) (lf 7674584201973245181964) (lf 7449960491) (lf 7449960491)) (lf 3547567))) (node (node (node (lf 1269899) (lf 963853892469833752) (lf 1269899) (lf 1269899)) (node (lf 134702591025317) (lf 900822190256504856) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376104027) (lf 139652205445246) (lf 6376104027) (lf 6376104027)) (node (lf 132507057856721) (lf 1044919782924877850) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268885128) (lf 878296496611885096) (lf 10268885128) (lf 10268885128)) (node (lf 68723839311931) (lf 8264925057125391384604) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 135802974158880) (lf 53332690051153) (lf 53332690051153)) (node (lf 2056315) (lf 114360215797796) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459918) (lf 1144021520219095098) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 900814494748737576) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 999873890375434248) (lf 128108608413863) (lf 128108608413863)) (node (lf 9408965512754617893054) (lf 8781587036667273412678) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112224777) (lf 1117018065000661092) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989263) (lf 1008916279371497518) (lf 6375989263) (lf 6375989263)) (node (lf 558506284292014124) (lf 8560136003903971360780) (lf 558506284292014124) (lf 558506284292014124)) (lf 3359031))))) (node (node (node (node (node (lf 18692905713670) (lf 3359035) (lf 18692905713670) (lf 18692905713670)) (node (lf 10920940896786378424328) (lf 1135033563021803622) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14027448463) (lf 1008922876441264174) (lf 14027448463) (lf 14027448463)) (node (lf 139104127639725) (lf 8781541968785162420236) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24191134965770) (lf 1035935126880305176) (lf 24191134965770) (lf 24191134965770)) (node (lf 1098979476296319140) (lf 9297996766251510611992) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 1135030264822464608) (lf 6376087579) (lf 6376087579)) (node (lf 1153054011731804368) (lf 108861986488346) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1269787) (lf 116561320149032) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 8855247889082935050268) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338081) (lf 114361222430762) (lf 6510338081) (lf 6510338081)) (node (lf 16980599003) (lf 130852890460196) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528793629) (lf 963877535526600768) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241696) (lf 900818892795314216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076843046387410583718) (lf 114358336749576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 70927023841345) (lf 8781650087062056714310) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3910970976596954202122) (lf 6420169582758764707864) (lf 3910970976596954202122) (lf 3910970976596954202122)) (node (lf 15101206735) (lf 9150449850652492824628) (lf 15101206735) (lf 15101206735)) (node (lf 4132570630350539702318) (lf 84671925010446) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 9597722761) (lf 109964250284060) (lf 9597722761) (lf 9597722761)) (node (lf 2023615) (lf 963886878691082264) (lf 2023615) (lf 2023615)) (node (lf 68175962783772) (lf 1117010369560117334) (lf 68175962783772) (lf 68175962783772)) (node (lf 2056371) (lf 8781641055673546145818) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477275) (lf 1008900883859898412) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665325) (lf 9298023790048298139676) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345474257) (lf 16577839214) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852565098911132447113276) (lf 990906273405468714) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 123158725681248) (lf 1351717) (lf 1351717)) (node (lf 47284235067398) (lf 9150593959243499175976) (lf 47284235067398) (lf 47284235067398)) (node (lf 136904835916005) (lf 639588115048153100) (lf 136904835916005) (lf 136904835916005)) (lf 70926084087873))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 103365704188044) (lf 8264898033328603856920) (lf 103365704188044) (lf 103365704188044)) (node (lf 134155184283858) (lf 9371810782835944980538) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762366017710) (lf 108861181181966) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946361875) (lf 1144021518205829148) (lf 1946361875) (lf 1946361875)) (node (lf 12953526453) (lf 7895918118056491204636) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 9298276037806919712880) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980549861) (lf 12616957984) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241624093) (lf 1116999921649516590) (lf 6241624093) (lf 6241624093)) (node (lf 7084401006900703232156) (lf 8855446047466539712540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 1112519965414375528) (lf 1876069) (lf 1876069)) (node (lf 139104664395965) (lf 120960238452816) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125905692598437) (lf 131955623551088) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 7084387488397454164012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789159081) (lf 8781343810401557757964) (lf 132506789159081) (lf 132506789159081)) (lf 141304224555201))) (node (node (node (lf 11342651529) (lf 783709907374686232) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664227982) (lf 6862999526919656341528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 9371954901322555981888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111225898279995991999184976) (lf 8707800029585975410702) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429708439) (lf 1008893187278503966) (lf 14429708439) (lf 14429708439)) (node (lf 138001528627387) (lf 9150341751067296202780) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 1112516660705427468) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658034793) (lf 1062963868517138464) (lf 8658034793) (lf 8658034793))) (node (node (lf 52229017165839) (lf 878307492936286266) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 8264952079822667284510) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 8117206978352254140424) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304358985951) (lf 130857453863016) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11342766243) (lf 1035951072684589152) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 1117002670294368300) (lf 1925259) (lf 1925259)) (node (lf 16040943843) (lf 103363488743436) (lf 16040943843) (lf 16040943843)) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 1135039056821846128) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 9298167915131978907694) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 8707800028486463782924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049477) (lf 1116999920173121560) (lf 95118293049477) (lf 95118293049477)) (node (lf 516135) (lf 8855301930079440338968) (lf 516135) (lf 516135)) (node (lf 14832853147) (lf 1117018065336205412) (lf 14832853147) (lf 14832853147)) (node (lf 1007667) (lf 127553684439066) (lf 1007667) (lf 1007667))) (node (node (lf 3320675157441081655306) (lf 1026927928699289640) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 68723839311925) (lf 900822190524940316) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 13959299123) (lf 8657838173) (lf 8657838173)) (node (lf 17114816699) (lf 9445624768634053771300) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 1035935129564659776) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744829) (lf 900825489865179176) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129454243941) (lf 129751499767816) (lf 62129454243941) (lf 62129454243941)) (node (lf 70927023743073) (lf 8560280156475442823248) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 90169349832837) (lf 3441009) (lf 90169349832837) (lf 90169349832837)) (node (lf 24741897609229) (lf 900805697581842456) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948553) (lf 1008916279774150708) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 8191048001141289992206) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9530605704) (lf 963877533110681628) (lf 9530605704) (lf 9530605704)) (node (lf 9076653869361316282518) (lf 1135023664531472408) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 9150612004428334268512) (lf 139103053766869) (lf 139103053766869)) (node (lf 9224480056518695862450) (lf 9445804907121590779930) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361947) (lf 1116999921515298860) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021037) (lf 1080973872201596956) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942032) (lf 1112503470458011718) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224768189) (lf 120958896275516) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 55528894308389) (lf 131954818703472) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044231) (lf 8855473075661373751336) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 8190993956846249820172) (lf 132506789404873) (lf 132506789404873)) (lf 141304359002305))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 900814493674995736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 8486511182484352008250) (lf 1761367) (lf 1761367)) (node (lf 9372022478413690945710) (lf 127552879132686) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3489857554) (lf 878296495940796446) (lf 3489857554) (lf 3489857554)) (node (lf 12953526441) (lf 9297870667660967264284) (lf 12953526441) (lf 12953526441)) (node (lf 3542202753600629358622) (lf 806221308240166920) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 16443547829) (lf 14898937888) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730843) (lf 878307492533633076) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 8486529180390187106332) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315693605) (lf 6936606350433440595976) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513900345000124) (lf 130855843250256) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229502117) (lf 139652205404286) (lf 125906229502117) (lf 125906229502117)) (node (lf 745551) (lf 9297996777246626889772) (lf 745551) (lf 745551)) (node (lf 8855486620552901755048) (lf 936825693675978764) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 141303419248833))) (node (node (node (lf 1138699) (lf 878304192119652376) (lf 1138699) (lf 1138699)) (node (lf 1532083) (lf 7896017195049270280216) (lf 1532083) (lf 1532083)) (node (lf 8120967193) (lf 9298276011418640646208) (lf 8120967193) (lf 8120967193)) (node (lf 132507192107241) (lf 8707854072781503954958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619768329) (lf 1080971123556745246) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029082) (lf 7084324429206577840156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 891811142040076302) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 136905641238713) (lf 1062971565098647584) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 1008908580441292858) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 1117002669354844190) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616135) (lf 6936669400828223897608) (lf 61029942616135) (lf 61029942616135)) (node (lf 140204578824415) (lf 8117459208518689669180) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11745419399) (lf 1117015865977405536) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 1008922876307046444) (lf 6376005711) (lf 6376005711)) (node (lf 68727060930661) (lf 122055186694156) (lf 68727060930661) (lf 68727060930661)) (lf 3408175)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 1135043454868357240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61579094270030) (lf 8264979113515059462196) (lf 61579094270030) (lf 61579094270030)) (node (lf 1135037413930598572) (lf 8781641047976964751372) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 351306060709052422) (lf 1144021517937393688) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 1515687) (lf 963880281621315608) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1144040762612105318) (lf 14698569883) (lf 14698569883)) (node (lf 2007267) (lf 8560136011600552755226) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 1135014319756378152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 9150422815860589019164) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313249) (lf 14765416540) (lf 70925010313249) (lf 70925010313249)) (node (lf 2072701) (lf 13288128554) (lf 2072701) (lf 2072701))) (node (node (lf 432363708182921240) (lf 1116999922857476160) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 1153027620231151800) (lf 1035937876733116456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129454243881) (lf 8117504215927661133832) (lf 62129454243881) (lf 62129454243881)) (node (lf 70926889590881) (lf 8707863116264642429008) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 6346391613663047041048) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698586323) (lf 8486511179185817124916) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735727) (lf 846754799298019342) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13959790728) (lf 1035935127148740636) (lf 13959790728) (lf 13959790728)) (node (lf 3825639449) (lf 9150593950447406153752) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 9372026976508780085344) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131061) (lf 1044925280483049504) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214830093) (lf 878300895061114926) (lf 2214830093) (lf 2214830093)) (node (lf 139101174472885) (lf 1008922875233304604) (lf 139101174472885) (lf 139101174472885)) (node (lf 477437642305986594) (lf 990906279244038224) (lf 477437642305986594) (lf 477437642305986594)) (node (lf 141304224719085) (lf 140750105870396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95119098552483) (lf 138551888470140) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466154191170060422) (lf 8855220876281263800364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 693631310576697356) (lf 136905372803301) (lf 136905372803301)) (lf 141304358904033))) (node (node (node (lf 1610686470) (lf 3473791) (lf 1610686470) (lf 1610686470)) (node (lf 11142328850567594852390) (lf 8412490000317058220056) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038389123694614) (lf 963880284305670208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946257) (lf 8117414147233648443406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838675991) (lf 837756401438113822) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 6862945485923151052828) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 1112473779751305228) (lf 140202833862875) (lf 140202833862875)) (node (lf 974951) (lf 17180917792) (lf 974951) (lf 974951))) (node (node (lf 120958896808090) (lf 1008905281906409524) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592303) (lf 9150620974244193681436) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 8559919828922833928200) (lf 130307497681061) (lf 130307497681061)) (node (lf 2089087) (lf 129757136912476) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 1035945575126450262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 9150449846254446313516) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 1062926485121400844) (lf 1925227) (lf 1925227)) (lf 9482770506746634698944))) (node (node (node (lf 352267) (lf 109964250251288) (lf 352267) (lf 352267)) (node (lf 4094074917) (lf 9297969744653746339864) (lf 4094074917) (lf 4094074917)) (node (lf 8053768216) (lf 125358554284132) (lf 8053768216) (lf 8053768216)) (node (lf 132507192074449) (lf 846761396367786010) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 204809) (lf 1135014319085289502) (lf 204809) (lf 204809)) (node (lf 35738222026805) (lf 9150359765465805717532) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 417824) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153058410315284664) (lf 1153049056546455584) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 855771350710796430) (lf 1116999922454822970) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 9150611968144450551838) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643271) (lf 846751500763136008) (lf 128108608643271) (lf 128108608643271)) (node (lf 9445881521099734106302) (lf 8191291226307494019142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 8855464070661142249516) (lf 7449731143) (lf 7449731143)) (node (lf 558507933760831588) (lf 140746884644876) (lf 558507933760831588) (lf 558507933760831588)) (lf 3391797)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 1044936279962452104) (lf 1144052853146370172) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61579094270030) (lf 900825490670485556) (lf 61579094270030) (lf 61579094270030)) (node (lf 62129856897071) (lf 9445732841830971326476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 11745222791) (lf 11745222791)) (node (lf 1466535) (lf 1080973871933161496) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 1135043458961997944) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023635) (lf 8707800036183045177370) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 878307491996762156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 7896071240443822080028) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 15839158380) (lf 70925010214945) (lf 70925010214945)) (node (lf 114852675792889672658419804) (lf 15570108458) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11208532131) (lf 1144021520621748288) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 1144024267790204968) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 8191345235418162102280) (lf 66527500738601) (lf 66527500738601)) (node (lf 70926889394241) (lf 9445732885811436437596) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 9371972909123995729972) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452495) (lf 1062927584633028622) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 1116999920441557020) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 6641539521041959993372) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520860) (lf 8855473108646722584676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980582645) (lf 127550328487968) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521677) (lf 1008901983371526190) (lf 51129505521677) (lf 51129505521677)) (node (lf 103915996946589) (lf 8265105201110486532124) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772475619) (lf 1044956066809086003) (lf 15772475619) (lf 15772475619)) (node (lf 141304224653501) (lf 127556637229126) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692565667) (lf 123159530528864) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 8264952087519248678956) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 7674539165976971395084) (lf 136904835899561) (lf 136904835899561)) (lf 141304224751841))) (node (node (node (lf 11342520455) (lf 711652313336627224) (lf 11342520455) (lf 11342520455)) (node (lf 104465350049934) (lf 6862972505321892069400) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108007568553951430) (lf 8412724209487914467392) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084186217) (lf 9445624756539425865742) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671562903) (lf 109961767116830) (lf 10671562903) (lf 10671562903)) (node (lf 33539064422427) (lf 8264898035527627112476) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025097375) (lf 1112497969007476748) (lf 123710025097375) (lf 123710025097375)) (node (lf 2023655) (lf 1153030364848504864) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 1080971125033140276) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9372080982320913285148) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 5682236760618164142088) (lf 134706081079461) (lf 134706081079461)) (node (lf 115457138711704186634616894) (lf 129757271130206) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 1135024763170685014) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 1008916279237279788) (lf 1794243) (lf 1794243)) (node (lf 7181459499) (lf 8560027917512914272268) (lf 7181459499) (lf 7181459499)) (lf 3383707))) (node (node (node (lf 1155085) (lf 963877532842246168) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 7896044216647034552344) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 1008923977697722454) (lf 6241869907) (lf 6241869907)) (node (lf 141303419347153) (lf 1153006175592382490) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12349284502) (lf 878300894658461736) (lf 12349284502) (lf 12349284502)) (node (lf 33539064504365) (lf 6862999529118679597084) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 12013830180) (lf 70925010329693) (lf 70925010329693)) (node (lf 8523849851) (lf 120957285662756) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581552427150) (lf 109964048818240) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 70922862567457) (lf 8412490009113151242280) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143526599) (lf 90169080578056) (lf 131407143526599) (lf 131407143526599)) (node (lf 2105473) (lf 9445669823322025230406) (lf 2105473) (lf 2105473))) (node (node (lf 10920940896786378440740) (lf 1135032463510175844) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449731087) (lf 1026930677881012270) (lf 7449731087) (lf 7449731087)) (node (lf 132507057873125) (lf 8781496932788888633356) (lf 132507057873125) (lf 132507057873125)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p29753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14940bc909f103223e442888c9070a0bd418a81591131232603e807b0a4a05e403c82bb057a232442f8067015d214637f86d500fa01ec2928179213e1dfc4098851109e1d7430d826311a2188441ec8ed0856237a40cd09f0efe01e482787b70f66235c47688f10e020bf436982bf0d660e1440b8819107e206c41e884d0dd61c842d0859b0bda17cc46488e9119a071c125509f86aa0d6c46b904f11f1427614a80fea137204c84cc851109d424603c807b212a4244849c525016542460c2908100fa01e4037879d0a6610c40aa88b8a10301e403d90812122425484b85272125425e03c807b0165425603e807b212a3a340b08e4ca12b01f403d816302ce389a849c06f0f3a23b42188530a12301f403c807b210205e2847d03b1329423636d82d70de9422e24381690215422603c807b210314840594f6b854a0e6a7adc93f0442249a042c6f7133901be042807d1d2601ec72a806f1eb63dac03c80b30a4210b40bc88de9ed7058476b406f80fa3a4c03c8df7026601bc0404f258d864032042cf6b00f63954792807d1d2601e46fb83dd1dae058409288e7113202cc057908911b6065442f80690866021484088d104a63db2042c07b010a098a844c39906720c8c46688d704422344829c36b20a5421e1b6839b053205da7f7c5c91fdd42160739083886a118a7b5c15f00fa01e403d8ed7016602bc7b58f6d21020ddc12f82a902ed4206042807b1caa0f9c1ee8649086615b41de8f4520ff0fe401e83a89ed701ec72a8f2500de0ffc1298098810b01e46fb807d1d26049403d8f2500de02cc3398f6b046e021283ec819103621323fcc83f0ff1201e4288806a0f701e403d80b3015e10c403389ed032a223283cc18d10bd41de0c4819511cd41d64f88195112141ce0f4825f052a08626d3c07d00f601e46e98db702d2369a2d8c5b120e307ac2c348c5917a1e24462506f8aa61aba815c6db05ae40aa836c6db0b7e1bd2835c6db20551f86135835f02121b4c16280d50fc141a636d82d70d7e171437a50438d4a1d3a80fc3790c913fb67f689e914161e944c84feda03e3fb43d089889fdb1e8c3d289e8933b26747f64ff583fe3f0e1488fc30fc91f860b582911fea1f824ced0431339413e1ba904ea0cf1b743818774a0cb01ec03c80aea0bf01f403c905ea0c710c40595061896e40a282fc137024604ec6e0505d84da0cdc16386cb050940a603e80792051416e46d87a311d941664288838a0af415c3cc87951321415e50787a3133141560c4905111e91fae41987eaa0a701ec1cd829704bd414603e807b09c205e2827c07d209b09bc38782f293eb18343a8499d933a1e944fa504b902e412641f883ca08f1b1c3a750458316236a144c26d0511410e3c5878d13110bae13782eaa0831fac4198840a07f09b41638284a07b1fdc41d503ba07627c43cc8988a0771e5c3d2899882fb037c1bd817682f305e4152817c83030dec0c050398d961d3a3eec7dd103140de1b7839a85d70da4175418180fa01ec0738180905720cc41550358db61b0481882970de940ce36d86c5059a1bd2818c5390b0d1fde42487f68ffb1c3c3bc47df8fbe1ff4148502f902e1fa641f87e8904f2144413502d83e218cc2c4502b8d7e1bd2418c833106140a619e8158a04f1c0c35750258d9e0a1a811c07d00f20552810c8130705407e4ca87a713d9407680e879d0f06267280ec9990f22287a0c0c4e90301406e13786dd0e1e1aba141c26d05050a1e13682869e2b3c54790823b1bc53c5611782311be508f611e8f14a0330d74110870105c309ac17050179e0a376c11b8ef8a02b1e7c50b42658e061dda131c26305460992809c2d501c60402808ca55156a17c455841f5833e07d2807c00104ee033a806c43508911d562478118850309b414047518eaa1a543a8500b84de1c2417850098dc2038c21a8460a00f1b6c3608fe8a00b09bc17550038d921d4a7f2c38b0ad70a447e188128acb1b6c7f2439d8dbe07b42a08584820b159434b856a81fb041414c80fc87330e7414a8398a0031b0c37c4cb798ce32dc3d18cba9fff31a4663878719913ff636685609ff715242d14ff985460e527fbc2d30df5096612c82910fe23fd641f88009fe70e7c1da4ff18db63fbe16b86fa9fdb286c4f6879313291136370862d07d210ec271870d08c20a943bc4445888a1a642264feb8d2a1a9422147f38dbe0044005863907d21c3426b8778843f20cc3f9421b84360a5c10f4fe985ae1be27f1c0df01ba13bc1f28026955b3f8c5564fe785b21bea7f2c2d90df13f8e5548aa788d22a9a7f0c1f10a7216127efc6c10de53f7607384e906f611843528778844b01dc1124fdb8a9217e27ecc2c7072d3f5e2f083e89fab12443574fd38ce617843094fd1892a0fa2041c07101053f3e33e86129f9b00e402c4fcb85ae3f2635f86f6812f01cc04b4fc785a20e6a41bc849106d3f1614887f51f8721443fe4fc1807a025a7dfc37b0e061b7427087ad0ef13ef636f81eb055d3eee1ba870f05dd3ee620980a49f6f06ec0e580269f6b0d640c6838a9f670b440814cc58dba19045d9c1f10b152ec65d98cc50b3a2ec25d9c58f0b262eca7d8c58f19313ebe0f585849f5b163c29a85509f5702341274fa981c61182656c6d70db232b27d3c2b305ee0e120e2c5350ae506de0db81c5004d) (ReplayFast.packedGroup 6 0xef443386dd06de1ebc427826490cf0f941ee84f320ee13b2427c3e707ca0f7436e836f0ed20e6c41e905305320a5c277864908c61aa42c343b580f201ec05780b307ca002c00983dd0f8a10bc41e886709e502161da8085109e01ec03c80b302fa0f9c1ee88790a4a414c84f90370c950216427807b00f202cc0be808504c625241da88790a4a1484507839920be427c460839b06720c8c1b7893112f2287c11086211e45219e84482d1059e01b2427c08500fa01ec0bc8926876b02144f8807b00f202cc0be83b510c222440c5846b11ea41dc4ef43b5885e26d20bec085076a05f443388e483034164427417d82fa060446483b510fa01bc03d807911121f64059842f134a25fc0c083e500fa01ec0bc817d07ba0ed427680e71192065407f8874911305f40c088c9076a21f403783e500fa01ec0bc83dd09da1b843de86bf0df2220603c83dd00f602cc05783c1086521f63bf881913390ed60c088c900fa01ec0bc817d010a01e41da80b310f21494037887d10322204509878d141522063c8888090fb407450748198db63f221dac07b00f2408c059418182fa01f403c8181076a2234037808507ca0f7440c8189212a13dc370887d143e225443c8159142622063d18a1a90fb1b843c6879110f2222450781591415206647c879110310ed60c0806f02fa0f941ee84f3212a239c46d879311f106060be83e507ba421c82284f3212a425c430842f11bd05f604283b502fa060482287ad11da26620c0c17d212e0ed436e808500f201ec82888c9030202bc47287a910fa22c44c4846f132921f644089db10f922c60ca88b091cb41d44cc417da12e05f436e807907ba01ec03788e520a223247f68433015e0f0437d48e5876a411484b8085085a25fc47288eda0aa2242472d097076a4114216897f11da01bc0be86dd11ca416c7e588f091cb01f403c8189030a425442d852102a90ed603c807b01660ed4828808511ca1eb42928927a12a23d2472c08511ca219e43389b491cb01bc36e815911ca05f449388671361249e3d18867135923961da905100fa01e4446c8db212a425c290905f02aa22821dac17d00f201ec43080b282fb021403e807b076a1eac3db899913e2063483a817d11e90ed636e808500f2002c009807b00de0ed443c90451192060405980af085e01b4446907520d241ec3d28881116326144e8488d8a3a26221dac3b510f301e403d9062876b01bc28e887882b30b647e4408582b202141da887990ce2692430c3dd10ce10ca1dac90b010a425c0ac871707ca01f400f801307ba01ec43081791192037c0bb82a705461db41b684ed0faa1f5c33c868102061be434c869708c616141de83b490c3218404288df10cf01e403d886690c305641f283dd212a13cc0ac8085212a3f8c0c6909700f201ec430897f10cf01a4057486187ba0b443dc810300d210ca042d09702b201e41ee807b010a21e40c090451162249c3da89570f72098c21980af078201ac49f818b10ce223444488e510c1255e042815910f2060482289270f6a22c43b49095127f41e442f49279162242e28e806e916302140ac8879030241141b7904f212e0074005888112de239c84a81831162249c3b4839920a6242a493c07900f602bc827896f06de00740058263127e0e64485c39b06720cd416781d3124e3d6c4ab890b137f06ac77c493f80f6098c49f83dd0f721ed421989e913da0f04035890b11cb168478f8e4f04a63d9a43cc15900f60214472887913a2220446486dd212e01e4057898588da26944f69001137d21e603d808511ca232436e909700f2261443e80af08d2223443a887920030f0480049db88d222324c2c085032a1474237846b00de276c3da898491cb05641f283dd09de2392042c15907ca01f41ee807b010a13b40bc88e5a12a2394473846b10bd02160429091212e056438b83e500f20f7403d86e120ee13cc84a88e710be02bc85184330fa20f041de82d30df21a6422f50a38f9641e623788f0a0ef01f403d836d01ce05da042d09702b21c5c1f2807d003e004c1ee807b208a05e446484ed0dc2039c0bb82a3010a1f543eb86790d021be434c869708c6161421783b4810b1b8400f801307ba01bc4ce80850df61a6423183bb076a16b42195045a08a262483b8880a08b411483c8870a08b065482250a18b8a4232848c15907ca0f74037883d09e64254473878511f142261b787b907353f8e00f801d0016004c1ee80e31fc523a606f80fe82b301e403d80b311d20564811c42d12fd23a64749095212201bc38b83e700f201ec1cc90a107360a9c1b783692146422429980af086223b485390a50dee3fdc36086c50426408c308824b069d429e3c087951425429650d87831415428e84890a107360a9407f50a180f201ec059909f859e0b4447650938356088477c48ed80f2002c009807b015e10b403648e9a12201bc474815911b6425c21888ed0f061e5447c88f106de0b4c1cd509191d2421e84b8525212a10b446f5081827e3a2a171c26b02120b8a4c8c26b05c523a603e807900f605e4849807b20a2056438b807900de20f480e8991016610ac4bf48c980fa01ec428c299052a05da41ec07d00f6421a0acc07900f60564037879d0f0e20f48289063142520f60ac806f0f3a424440cc83d212d0566848908100fa01e403d877f212e)) (q (ReplayFast.packedGroup 6 0x43463548460a0b71784205866f20b543061fe90c0a19f0b3437b50cd8042075a865c2cd050915562aa90c6a193125c35750c78c223fbe3a187311d363fbc35750c586e220fa861c14500e143060b48094a17f1cdc35750bd8e7a184285dc77d0fad42e61ba870f0ef941be2ac906ea16f14e42c250b58f521d3a859c3db0c2542c621a8460a15f00e400350ad8bc219bc30950ab8da221d2854c47d0945429e22e80eaa10b11f484250a58d921d3a851c76909d9427e05e812f02154256366844aa123066c112508f8d5215a2845c5790761421e24183d4a10b13ec2514fd1881e3f42841c045004d41ee1f186448aab06842aa507984a6089283bc19f004d41d60a28086a0e3120c836c0bd021d41a62b783a8a0c300cc02b505f88a62a9a82dc5790c91416620583b28aab15542ba8544a0af00cc04b5055881a012c052505380d20eca828c70f06ea0bb27d8c16912923e9e00080949efb15e47f94aa7807a0e9a226c63508991fce31f87f2934b0fb420d47e183061f824ccc4131ef925e62078978929301d484548b18dae22c2478c6d1089121262378aa6844f01dc11341c58dae07122b8c6d70ae115ce36b8572845301dc11444578db2115a375c6d30dd51d7e36a875e8ec31b543b0475b8daa1d6a3b1c6d50ec51d7636a875c821f01d4087410d80ea0432423c5911f61042e03a810a813301cc04c427984d209e204dc07301350256039809481030d547d3407180e20202043c071010d20fe1378948906726941f689989037103c4784811903620423f6c81b0fd9200641f8800904b20cc41248239092211a404c8491045200e42488088523200c148480190020a4281dc07d00f605e27e0c3f900e63f020acc6db02b10ed63e583b490fb0d9443e50358dbe41c22d8c6df0b61222621e888884cb1b74132503185ae41b2816c6df205940a62d39034a0471b7c818475580fa1d527eec6dd1fb93f9e36d8fe69fbf1b6c7ef4ff78db63fda7f4c6db1fd13f8636f8fe0823701f408d411780fa045a08ec07d0239047e03e811e87730e7c1dc43b1873e0ec27dcc07b1f71029603d80a48eeb1b743ba42f384de0bca178c26f05e11df636e877c8eef1b743bb411980fa0462220c3a10881024603c80908df31b6c37c46f58db61bd2379c6db0de51dee36e877a818b09cc062428584da0a122c3c6df0b0d2ece36f8bb28b171b7c2c545838dbe160a7d7c6df1f5d161636f85848b131b7c2c443b7873e0eda1d9c39f076515161d18544834b09c40d24fa98dc23ea222fc6e108bd119e370846688c31b8423044658dc2119239dc6a10e7540763de9068a00f16fc8034cad8da632b280ac0f700ad3fd620583e89d37123474d483787b212f2314c7590c5106a60d480ca808708ec04140418082010c15742c180b2015c1608ff48fff00e473d469185221a4441b87fe83bb084415741d583ba003c0ea500182da0aba74dc48b0d5d26964d283f507ee3e62741c215055d39e673c813d1d0539e66e781311cf12016148881b1009255e3eb89570fb13a5674a8135028239e274acee1024e3a6a73bc5d50ba614e42c54133826637346dd81291bf504ce0998125027e3a52099ced9026639da7f7c3a107d13eee1378fba9fc7262c4cf878b132d3f2e1e784a69f93122425e4f9b8e1a1de27c3c29504c13df63b5825d0c9539ee07c80569b6f36dc09e8127028237026dbce7b029204d46db4e7b9ba204c473d4f77924e13c2177c26f05dd118e37083a108c53d6e14b82609df310d43574e8b81f2066240fc01703ad1f8e40f87e2963f11b458f4e83824e36fa50fc5110945286e00c83e8942f0a941c94a138dc24212507c0f30199282e33b843293e313b437080e708c527b6534830314f527a60f4826085db09bc17649df8d0210ca4edc9b507d127463709082936b17a42f386ae91f301ec47c49a593323df41fd8f7693330fc41f78f86932b02f4065498580460fa24bcc77309e525be3b4864a92af1afc3a949498e120bb249fc3a30d5d24c61688392924f1b84231490b8a36108247cc0a511eb00fc05b48f189121da429184f291db1b243a648e78dc21b7427b48e58dc21b74276473b853e1aac2c2472f8e5e1cec35748e384be193a46fcaa508de328246bc27304e2009a468c50d0a363baa466c8c1118b2314281850d1f3d23164608f9309f63e6a460c5050a32143c7c6401b8036003404841e7873e3ef41578ff3076e079c1ee8409004e10f423048b980e204dc04048b183c6071244ac515084113d616a810289e313d41ec84f091230f6c1f184ee911b18d431683e89113039423047fd8dba0dd43fe47798dba1de2440c32f0e121d3243ec6ff0daa1e0c310875c90eb09b4165828490cf415c4ca8a170f3a282a42fd08f207640544f6484f9b9604cc76646f78db61bda41ec1451d151bee36d8fee876b1b6c16985c30df505f636d86fa810b097c0f8864480df05f403c807b016602141da906110f21f1c037883d212a148484f905f0736206445c836f118920f6042817d076a1f1c1cc83250676414c41e906100fa01e444c88d1119a235c1108de3024a3a0a1dac08502fa01f403d83b502f24254473884f0f8a242a427c07d00f605f404283b502f2425447380790166218442f8191113240a425c88e2876b01e403d80af01660f741da88810866) (ReplayFast.packedGroup 6 0x48c62448403246148de24884eca46b012c013523384f608440e952318a4213ca917c02d047e0242916c2a9042d48ae1658280832f03cc0cb5229834a009a834c03d20d1489e1f08026a44b1b1443a52238f26316a40fc009103d488620083bd243f01147f9521d8a72160a90dc2c9050148660258f7ca3e717748f952178abe155c357521589fa2962909c3cd08020f22908c26b06be2012907c413009615fc7f9498580fa12641748984954f0fe4553520d877610cc26c908aa41717848b68f9b07d148262ad82432159435e01e90d7012d3e9e0eb81d5034209fc357410f846a0b7c087800523452a9e01e8aa7012a113c7d3520787c61804260520580720ea2901c70b22f9480621a91ff81ce11828fec55b0c313f862d28fe0a3f703e454a51f98a4a19fc21951f78e7e18621e8c4890a46452212cc3eb07a20894113825106ba029412c815f057606623adc6ff0eb5439602790e4a1f7013487d515b829a456a27ac06709e947d60b8811ea3e71d6431251f18cca108220fc519083d47be03480fca3db2c4459082f716093086046824c95172c7454580c918413fd61cf8ff4a3d703c48f4c2771451479e0928070a3cb012c20683b2a117102c84551e381c6249a8f0c2a5052a040a4c2c9850239477e00490fea3bb105405b51db823a43d408c51d987da475e28d8418a3ab00840ec51d38a1610628e8c3f9154d473e0a18070a39b12cc364874aa39713841bd877aa39310c405983990a6646ce0a88090a283249c8a0846097731184424430586220c5c1828c1295d72ee45dd8aeb05ee2bba5ddcbb905f60c045dd4b97a3662e6c2ca8b96a38f2f945f0859b17cd47161f791c38a0610625e3c5790c92097c025846107712ee65768bb9061a2f1a8e0c27719fd2f66119823d1e412f3e11e8de7046a378a5e2d1c117b22f1417b8bcea38347045e383031775470617e830f177108f611b823c81c3038406e8026a0af0fcc82b4fb187fa3ec28dfc67122e546f62a98e9aa377039401351b98dbe1b743274e218da20a1a6efcddf0a9e3882640c7390d9a130a624cc4918fe2a642348aa098ff11b42358c84989331fc54b846f1901026e01e83f90135297618d8301189129661f7841e94af297452c85ef14ad46de3388610a25b1adc89651b5a09220ba5aac59916a946ce2d08597192946c61f183d9235f1b7c36e8644995300f40198d84994f00cc02c4ca5809a3fca556c5b30df121265568849194e11ac6544849909211b465251ad8b52408a8d5c04100d92e565ca91ab191a167c64c51ab8b3a16846474b9597322e6c2cd8b94a353101433c84329f4f057c277410b9f4e042a8d3c4830252287a8d2c37704c1427e241909e858300cc82b809500b2015c1b180d503c20b028d1c5db044d0e9e01c83a6a343143420c519f81e2048c87c519d80120054247814d023a1d5404884bf06e60cbc41f502f857640ba8cdc1e30b26080a8ccc1d303ae16dc81951978ef61dd414a86950ded46562e48fe8a32707c42c251918552161a8c7c1e90b7e08628c6c495023540be102902f07151c16382870707d10d961b2875ca31716440e251898012005c0ed5187877e01147be5185866a0e5a8c1c6ff0eb90e1e3c3835b070d460634a869909b211841528778a2ff0d641c3517d911a1dda349c6930d3e11228bdc34310e945e63658874a2ef45dc5cd8b970b222e528bbd1770b3e16646455177992a164c647517587e6106a8b9c5e10c2945c63818778a2df19f4219516d891245ae20783e8a2d30fc432d841aa2cf0dec3be516587b62244276837b0eed458e2f08610a2c309e40ff915f8fd61fea8acc1ff22b215428aec3e30c25456e24784bca2b320243f351578a46428a8aac48f0239428e20790a2a2a71b6c2e650e18c32184c38290e0a2a30f8c308514f8d5217aa8a6c3f30831452e28a8418a2931cf425d5147833606ca8a2c41109dd450e29184be93b70e7c4ed514188123fca89fc2cb01fd44f624a817ea277178432551318d9e44c289cc1b300060162177c70905dd44de4028842a26b176c1ea5133807a0fe404a5131839e0a0a897c7690c89276e20589daa1df04748778118a25b0ae4375512b84a63f02894c2a904c1449e05e8a0ea247448c0665125897e12f436487050d5d448e0008056835302f40d451218e1e447e1ba8776a23b123c0bf83730239446e4118720a233057c04c511783da15040d24e8381ce1192106c20d1d05133e2438163099d44561b882eca22704fc038425b84b60974157417382e644460ba82aea21f10f4493510d8a0242a2885c489097544260e08026a20f0a540bd41a982c6121c08540078352001a882c5dd0449440e0238049055d41a61fb9068a00305bc80051018906058408550ff802e076287ec9b51fa1439e1cf90e6a1f7013c15750f787fa43da87cc0bd019943de0b38094a1eb0dcc17650f3807a0fe40b08094a1e317847e8c07d1fa143be1b9883e9f9b07f47e650ed846e020a875c0f920c13df62058f7ca1d3090c0168090a1cf17847fa50e58afa0eda867c6c5219d438e2f290e18bc61aba86fc61507d21c5c86ec47b094d436e3678288929302f40958948a1b3074c0eb855f0509435e1d482510ada192286ac453074d41e62ee819b20f1434e74d86af0bca0fa22aac07b082619bc2f0855b0aa9))) (q (q (ReplayFast.packedGroup 6 0x15761f7841888e34d2412d932d08e23b2486a8ece88e34c548eb425ba692104c9a1807b04b6157402592e7265a3ac4984905502e239d49a0844f08b2139426d84e9254e3b34286933d090611c425086510cc61b8c38b87d11dad4a9e67c839f22da179c89280f70242448a7edc0f908e51576209855d1d920fb41d39205089e15b41f689a50832194433184f91dae1da49a8455d8aba4a9c8eb83ed1e8a206c0b8931a8abb198c28f842084b7104c9a1807b005a4d4c1cf804b25ce05d446b932d2682113c22e855d1d9a143423886e30a1a468499e83cf0ca2198433184a11da23b5c38b871d03ba1da43e98ec70722096a2aecebd0bb648fc76382350aba276e76886ef8cc23f6a2aec07b073e45b42f3804b005a235c97384590912276c22e8175082607742ae825b04fa1bbc0ea932120aa023426d9124a6a74d249a993579d924d5601c9014a6a74d4c9aa83ed25163cea9aac7ff23423cea9a9d23f0ffe4cdc7955351a0f6428a953d28b01e24a9c79d53499aea4d24996c04b08264cb49a05349a69235d29a7c0f315294d362279110a69704ec2545349a3b236129a3c71105e14d0e76993431ed24d161f891d6a687363c769841301f2146c3ff8f4100964d042278472a6830ecc1dc857907994cfe2c083b8821b049c16f810ca67b1434210533b8342151299cc2df024e2c3299bc139266b40540008a0ea28712248a153338ede1c52998c90b016d4cbe4158840a65b113c28d91109043209c410490b92164cae0538deaa65309448488f18a64f3ce497dc50708a64446079847284b7096c7dc92fb22214c966e791271b7d242e053890aa6130944984532388da2762894c2a522514c860ec802507d218ec31785cca63f0db419c83929d6f153c2a48eb69f0f0a5c7c3531d861e40f298dd1271d0d4c6682086eaa62f09b413881d8a62b0fb41f78f3c8503070c164833f05014c4e13682710d361aac2b081d8a6230aa414b80fea61f083c10482ae9217242c986cde907da475c6e5530ba3a637ba984cebd2123176c11890909217029c48553078cc2195c7b3490b9be6372c4858df5082f195c1f8851b082d242e6e58df3230e37c4330890aa60b00840e9417582ea4c0e12e9054a5cf103497350f9825203c487c5301890604a425152ff81be02fc3aa420b84ba05d47dc41f5a00202840fa41dd8416077297ec14d091e130297dc57b03e94be60a6848f02354bde1b68392a5eb01ec01f802b11ad4bce01f804b079120f6095883ca213074488450cd801a4332978c26d04e2076a977d2d9023a030c87152ed82e23ee4975c015023d4ba61f18614a5cf1b7c370804b0771481e30c92070c2d4b960a281431db14b8e1f8841f8cba107a779c4fd0a263bca970c1451dd94b7e36f83b8a20b066c88252dd8c220f8c25d410d890e058c08652db84da09bc1a752d984e609bc08e4f9f8a16147c7cf52d78d9a112296ac431097d432624c90c894b3142c52c4cf7917233da969c3e30c2d4b463738478a59f1d2426052cd8d960a12965c3cd1fe54b26008802503a54b1e20880a4a58b09ec0ea52c387b6185a960c6950d46159a95fc3b907914af629884bea57705541a352798dc2039c157520d869204441a851538e7e45c2314c6df22a50fee1fd8628a203100490644cf825244021fac3f5099d47ce35c927897770fec8f94305860a2eea81ec2b920790f7635c83dca4b33f7c92c52738f2a49ca82fc3f920bd2f6617a8bd8a30b0b1c8c2518f85ae463a853c04d214d187e2c7861ea4c30d6c93051f9880647e2556c6c3155941c609790709163164c45852b9882205d41bc80a4a49b0cd49265269866e49a2710c2cb1c4145ee365917aa56f038c4e848898dc22222818c6c120614ad614281d4a5670e7c1f452b1891e3fd2957c51b22994ab63a492a4a03f407c32252ab89f21062954c66108354a9e01c8056a54b123c0a784c0a54704ec88652a18b16173a94fc2d90ded4a761f991a0a537146c0cb529988020eca94bc4ad07d14a561f784fd0831474e1f791d2a52700cc87b529187d224fe1d0893e9417101450551278246449a0d4c12303514a3e1218616a51b0f3c20c528b81e204ec89152898d861bca943c3f1250b195c20d52838c92191c1bd85e909c21de286ac03921a94a060199014a4ff10d422f526b865e4312326c409081e160a323c64d07b6191a81ed26b207a44b283bc39f009e41da86ac3f521a949f607180fe8c8718f432183e8a4f71c043914db78d721c042f78720826736dc099461f83ca187c0e25279862617d439052778d6a167c84dc2c30dd50f7618c81b104f102161f383dd00f602141314761a1361d8211ec23d1e6549d63619194a4e71acc2d086eaa4e307840ff526fa0fa1c82936c5c51fe149ae35b8278a4d30b1c141c6cb0505499e3e082d31031499625b8532a4c71afc37952618f0e497e37f875ea4bb0dc4179525b86e2192a92cc01d0016433c7f881d8a4af42643ae52558e46208c41d52538da24032928c2c90d9e07241434f7d87763df2822c6c524a140ee81d9044a4a30b3437c524f859a1b1414150d787f2435a3f8c8010fe2095a926c6d1207d492e3f481fea4931d2430a52478f522062922c6c30ac9490e19c8398a48300ac13d820f03a548fe0a8922ea47b0534048523b8a1a107291cc7470d5d) (ReplayFast.packedGroup 6 0x29b4668824f2516345a536c24f19f201bc34d82930d5a0a8422380ff01e621ec9de8a9493db125408f424f849e33e414e82930a460e6c6948a7301e629b41278cf905260a8407f89ec945f2c9c1818b0c93db09bc13689ed1a1228bc1a5814f276d28be03784b7277233cc0918a2f10ba4ef2539c293049e148c694829d073629b467c82a119a2040c07c89ed14e634224f6c26f04da0dfc4f68a7b15220c0425b8a2c94e7105405b80b524520002536c24f19f201bc20a86a70d360a7414982a104da29b41cd8d29183e334437b8531020614cc07c8a75016a12244358a690f1a1e8c20883e914f229cc3168776a783094c6824c1fa78e29b414e8293073633e413693cb2782307a9e5ccf9279322e466d53c1a78201bc138826d04e600a4053802719d6017453593c100de09c41398029004e0fcc018818901294f1e12784f919f201bc9de839f26fa342a9e2c2930542040a536ca6d2787346c1f791d719f14f06136895094db093c2918cf900de1a6c14986ad054209b42218c2d12a64ef4668810301f229b29dec06100ca235a2fdc2371a09093e67c824f1a2e17ec9de928b19a14efe1228090a77b029c67583f32296345a267c0bd099d4eee24a814b25b117ee1278d172186336a127c24f19f210542fd80b300024e2c9dbd12719e517ee67c851b049e0a74149815124524ee468f93b7091212fc38b8741073634a49968663045634142ed85faa76f33cc67c8123276d4ee624792d8a76f346c67c829d054233cc0bd8163159148a60a88749048a4b6a127ccf90a36342414e829307261054137826d24524edc6118c4113160c0417f8b21049e2f4a9dbc26f04da4edc60b8971061a0c2c588824f17954ede13682f705f60be45df8b0512b2093e046824f01664bd405b52299a120a74149839319f209bc13692291a520dfc6118c4106020bfc5908bd3011a4ece0418cdaa45309bc13693b31846310418082ff06062c845e9922918c94ece137826d2766305c186830f06162c44629922917954ed6046815ca76709b417b82fd05f60be45df8b05187648a6046873d02b944d687087430c3115f6025840d073e01ec89a8ff3111215f491453b18ab2434a8a7c6a5229d4ebe29f8584a75b1b3c35753ab86f641528dec55923794ea61ec84c0a74f05c40525145892a05c48a253a58a4611129d1c73d0c312e665cc84c2a5d74bac05253a1892a05c408c41ff858607fa9cfc71d26954e76365828887ef0fdc3ac850508a6134a5a8cb5115ca06bc583539b923606bc49553998d4a1d329cbc32102393a068938e80a72b1b34952534d881a0efc9a69134a72737f40938dd4a723185430c85e30acd410e34c9042a71f17943bb538d88922ee29c5c7490a6d2eee32c8bba96532ca45988469165548e63a085368e6b1cd491c4f9f8a2a3e7a9c4cb2116961e1c5a653878d2e17aa678ccf11e592e662478152972f2e5c64c8c930b322e629c2c6a90acd4e0e597859d15b54e067fe86a908914dfe89e811ca53301141de9298a6fb0fb420c537b818611229bac0f715294ca697492b3a6ea12fa88cc2532231484e90992b307913b6e2018521265133c679b851f0a123b6a677ccef19e21aba9bcc3e309814dde2c585cca6eb04840384fc98a423f229b9c3bf07654dc639586aea6df1d2430b536d86de192a9b5c37302fd4da616c88e8a6cf1b7c36d85d2a6cb09b413881d2a6c712d42225361823a030c357514783fa451a9afc8190dee1b0c260490b84da242a9aec7bf219d4d6e2ec85490ca617e29acc49b07d14d4e2a785fca6a315e48458ca50c8a407c23086a50ef14d2687d845d07714d0e28981fa8bef176432a85f6a66f176432985f6a663050c796532d84da09bc1a3532989122a9a990c3ab10914c6e36d86dd0fb14c26864811ea5db20fc82887d682030a5c08052858a4e46a289ac04b07652a6654f8431153114de247814f097d06760ce853693bf149c4ef510ba5ce34c287cc5212215000687c800111723b4a87cc001010608dc45c8ebc9e4712549764f07a0024152745c153098534962cf8b509a431b1c2b4499584f60b6a12cc3f104b1242e16382ae8e3303dc09780cc88e318dc32085cc84b31764313422787e246820fdc483025e128a0fcc92709ed06d637086dd09e101de03b913481df146421040cb83d20862003c36b04c1000648580012662361c7a68ecb04b23bf42a780cb1e8e001c11c871d0bfa00d62ed8f18800f153c6878d1321f23c6403b85db0462066c8a390910bfa089c0fc81fb06ba1c644c8880b100202ec07780350276001a065cf4d1dfa153c2388f4903523a244ca8f2d047203c413b8139019606d24cac14d091e153c78c85db0462066c2fe8227036a1c5c16e8275097e4be41a584f902be0df474544719e9a3bf420891271d1205c40a68755002a4ca4052425b824e03c413b899484b33b2c6c3825925163d1a12ccecb04b2361a065c0050195096691f93371e59033e2d483b8806f17641fb83d480070dbc3bd400192164cc49a1825b08e24a141f88ed526123c1c1f883ed1e86012c6928d21012603c473d805b0006000401a80370a36033c0d582591e454c261f884711daa4c241f8923f1e6a0fc423893371da94a169a1825b25094c269458f58a50b475c9428ed488e34a1c6c8425b84b611c4953d1c51d9d)) (q (ReplayFast.packedGroup 6 0x39f61ef84bc9b8b1b1495a924e826304c49c98dc4826304c474b813d1cf904c609881251db93a9636d86dd0fa133066608edd1d2e04a47b94cc1998239f409a8eec95db39f475f8dd51dba0b7c5764cc3965e2c3c5988b350f123ca2576c23315d933060a081271d49325683b858496ab32545aa8ae30b2a2b925aac5a116a932565738b590b2e2d5a649c4f1158e3cc2647c6dd06de242a646cbad02ed211e4238c950b36324a5d4c0691f652d062a38ba91681322e6478c8b0b2a32325d8cb570b262b9a5d6d37f022d2ea62cf859b12252d0648a8a0d0b3a27f259fcba91762330c5d68cc0958f2b1c5a08b3f099a2d325a0c4cb09922d02563cac9158e131c5684f358756249a797c1e923493b1e16a84f500ce48b23f7c8030fdd224631b82608c7b0f8c27b88910c7a0de429287769c8b17a41f44de79e6a50ac6f380ad1e5a029c72283f31d8e50948a58f2e9fb7145409f83ce9e6b3b1c6c18de7284a444c7974f2b8c6641526c1d4211e56360c79a94251e5e509c7634f359b06509479794231e5a0f148d0850d253a0fac1f88e451e6a012c9a08ec7089e3f6aa16c54d03fa06caa14c0930169509676394251e5a50a48eb5425a856379c0568ec7284a360a0cbc167032d50ae45c8ec6a85310541f883ed07de0fcc79a8f2b1e6239141cf807b183e0002a13c0f90a2211cc227906123ca3912a12c8b92846379aa03c3f923a2501c22783e32145508e05492811c890fde0b383f6a8434d546c1541fa03e45c21d4c03d07f20ea2a0ec6f31fbe1afc308476187e644cc8e884c908311c960e1872487171d841c5453d8a7a009aa0dc2cb050d50662598444a82f1c2c3ba43cf879e4682959c4890e7a4acaa0ac67308654c7633d931c9faf01ec2098fd6a8273ac476990e91b955046169935ea6e312dc19e8750a6b3446c41d531da63a438c39b85590c314c7630986150ab2154c9b84ef59dfe3d540fe8d88987730ec17b8c649d731aa4351849a9d6f3adc75c8ef49d8b00940d286a90d46150c9ac4ea989c205ea65fc2bf0f463b125d6c59717592ebe1cf931c9757059c0b08ea897532ea465f8bab0b222eba65fc59f0b3232fa762cec50dd52ea62d085950b362ea275cc5490a9a3ae298ec40107d116d62da90348cd7187433543af9112009c1d780e908c919ae3ae866b1062215a948c05302053ca679b8ead05be3ca28dac1af1e0541f61518295042d3db639886010e864a427b1c64b0c8a07c42c34f51824a3ec27a2c3e321ad3a4e38593f09cab148420184329b2746d46c98e932502395276bc6c920193a4e7498ed6819b02f409680cc9d2741f47a88001236a364c3ff851b224e47147a28e931ec60e7c878841907e23db283ec0a920f946d683e8ed7263a3d4428d80a723694f1e2bb93c6a63b02b483e51b5a29a395283ecdf711723b5a7dcc25d1f713f9621c843702393b168da866a9b6f1e7417e838520fa36da394c59f035e4c72392c2c905051a2e392868b0e5139fe76282df1cfd0e3636b82bb03c63f921c4c7a920cd0a2e1c6828b0711304e18c83071825405e20384329e2b3c5480b4fff85f20c4c1858c1c99974fac7ff8ccb18d92f662a78f02847b2f6411e53eb8eae4faa9f4c78d27d145fe15e917ea56301f49584ef38a2a3bcaa01c5572805177e0548000833b177c0ce5273858649ca9fac0e727e9443e072910e9a7b093c69e4bc788162f1a0f3d0fb03cd3e9e98b8fa6a24b0f8c892540f8e160fa2a06c63109d9502e0798478a81314342515407807a1da420783a98c8a15b41d451c387e6470aa02c3fd00e60f529d8c5532761500e0d0857f278d448e07b9122a803090c30953ffa03e097a9fec57921ce4fee322901f1f354fe61dd8a0a9fc318cc7f053f7809a02fc1d980e70ea94fd626d90b0a7e70a9412f53f18c6e4fbe1bc8776a7db332c7ff8ccd999633329f5d3ed1ffe332c9f553ed8f121e443c18c6e999b1e746664ccb8f461e3466553eb8f121e046354ccb8f32332a9f4c7810f1631929f3c2a10d5a11826efcddf0a9215346f041978a0e065a31dc63b03e24eba9f2c53b0ac54f8e0ae918ca7c309148d953df852e4eba9eec6c30df14f6e0b884f2a7b309149ebc73f237d46a629291a8909b21343904ae9811a2ba29eac14b245d4b1e01f92c68a8307b42a08586a7a7168489653d185a61b043e686f6a63b1e6498e517f831245fa9e7c27922be080a586c5b71fbd2bae356869b08850c165758305161a2bfc17c8b00961b0c2c17f8b0c862f0c5c58253cda79a4f3c631879119754f3e3c787a718e14f363d187a10f12319a18bc2ff062e2c429e3c5e30a8904061548100942712248518a1310354b869e392e11ba94f1e09d81371c2943fe01590ff00d9137626e84d707d14f0e39e91bea77b10f407280c4a7731b0c37b53b786de0da438a52d9809610347f94089853e0a4c89e80890ab6087250dc07b0826286c7dc408984e209b412190e90112076a91ac1fd19a144f6138826d005a090c0e9508384663412694c07b04e209cc1cf9234983f17848b64b2799fe08bc68248f591ea3ee253dc26f04da28bc5804a798a2a452c1e7c3cf094529ce0a58a72831729e40c58183164129e65468187145929d603c802914d929ce14e82a104de09cc08b913d25b129b61388273073e420a127d3c319f2) (ReplayFast.packedGroup 6 0x1fea177c33105dd0fe620083bd08650f9e25a844284e312cc221421984a64242081c22f010502f61378273092a47d204bc47d09fa129204ac0bd0e31010e2168848806f511c04a8cd1006e33fc0158cf900de29b468580ab19d600f4021409599f2014c01b8cff012a347c04493c8812b4f2c2f68053006e33fc019829f053a00b404a8103012e0eec2bc908b2432097c323910127cd025e01b8cff00a617b40168095053e09c415082730bbe01441f3809682070a7c149821d2625025e685840500660a7c14e8ceb04be0fe4324856d2409025601b8cff005a01e4029829f053a0a4c15080950152099c5ff805111ae33e408180f910d10256691803719fe00b403c839f1a52235c6758bff00620ffc04b404387f209bc13990f7012a43cc10c40378086336c01b823b8456020a10cccf302be27b468d4043a896010ca2341b3a7d64fb46394043843206cc68e8037045608ec685854b27ce47948458043015d158e32a8d928a97086466880330d360a4c35682a11caa110c67c810323f508ee10c84150366347414f81a70526085c66880330d360a7435082a104da0e9411d8d1b080610cc27c85250dee0e6c67c81031cee03e430d8a9914d62a8454486b7197d08ee86a8cd0843306cc68e8cd10776342c3ff8cf8836715346828cd1006e08ac8a34037834e1aac34d829f052600dc68e82190366347c2b1854b047648d46008b7e847700dc68e81b31a3e152c0d3869b0d56158c14f85fb015a15bc66d858704760ef45f045fb806e34740d98d1f0a96069c34d86ab0ac600cc688866118022fda2b7c69b052600dc0d3829f04321aac0d985631a3a00cc37c8b3e8367069c01b8d1d00661aac34d824f1a2217ec66d8b2703661fcc91085670c2615342f0856f17e91fce01986ab0d361cec2f085670c2517ee1278d11015a06ce01b8d1d246a34140cd8293034e0a7c10c80330d561a6c14e826f0a9a159c5c681b30c2608842f08261170500de0d3829d054209bc139824f1a0a344401b8b27045a336c6f380ad19a217ec67993bb0296045c054817e8bf7467c67c4037a76600dc1278d1100660a7c14e82a100f202b42fd80a90086097c20285e1215a416c324864b00a246b450589230f5a1fcc46b45fb806e093c688803322e6010e6918d05015241e467540379a3e069c355869b006e336c2b48d05046209b42a78bc1034e176c9a991c10e2e379c021815125b5010e34d86ad08862fc201bc0431a3d00ce2fd8d1f006e3474019822b176a33fc6828237046a336c6f3802d1ff616ec9b24bb5980617ee01b8d1d0cfa511a01bc033045617ec01b8b272106093c2c6829f053a0a4c137826d1a22379c33f8bb5043a0754304839b06912ed62c685fb049e3444339873b006e00cc1158b270ca200ac910936525e215bc0fb85470b4517ee01b80330bf6347a01bc58d006e3424019822b053e0a4c66d8cff176a512c10e4d09806e511c66d8cff015a022201bc24f1a1200dc6884d09806634241168d04806f0a4c601867f053a00cc115826f04da0e6c1a486090b1a300c339873b05260a7c0d382190d3619fc37a80369807347c0198c01846234125dac6ab0d3609b42b081d494f7012c20692ca8c4f164c8da43fb8862322204dc0f1151100cea238033010602a466d4037885e45da019cceb006e33440198a7b1a460ffc5ff8096806f29ec5ff8a7b1a462ed468f85d919d60ffc14e94470ca21a9c6008d1d0d021ddc01b8d0b244215b431340379b26347c2ec807304de09cc01b809b07f611ec0af8d1b023e48c467984831a2d3006691858d0e7648848348d0a976b29ec14f829d04ce511c34d82930cfa19fc39d8d1d0dea2ffc2178bb484071acc10187810fda210c84d456f9a4615bc6854bff9a464f046754bb598022ed4601860b0b222ffa7fdc02d047e4bc26c1c5eb175d30363c0878518192eb6015931694f729ec339944694f7347ca23944d28924ecc3288679289e02a42178293053a0e6c34d86f5053e08743538271054209bc13682731b2633e47fd802d03a6023411f8bad1b061d34679812706fe29ea7fdc293053e0874355869b0ac633fc8bb92350ada3feaa27d4491a3951369d9944b815a511aa24c677288f093c688544586c603543ef544389fe3b8aa20c4e31f3550fe5988adb0b422cba280cecf0a023b32a1ec3a1097e112a9f2c5ff27c950ee38a893ea7234e44082543986d60e6a1aec42b0a610b86110835d05c150de6f68eff045e3c6aa1ac36f0ef150ce1b787b5073520f641e94331b82048c6e84df78e1a3f5238dcdf70e3637ca75fc02b1d7d50ce0978db8a863000405952a987e64aa2913c409078d0f9e1f39226a85f123c24580c4a85700a48d9542787ca130275fc2091d7d0176059805d014950966a694239be207f46ed5421825e04ac70c539387ce185a9bfc3e10c2d368e6d185191b2d4d0696192d309e50b8e1af82e2a67f132c1b3925e97630c2493d4b4f914a229c0134ae395c62ec45a94ae3969e2b842c88ae2969f16642cf8b4ea45b18841b242038586078410151a58b42426a645c7970f0a2d72280c50109fa3b2a5a1cb491686167c56f4847908e322a468c50311a1452e2ef80b483430684357490b82723baa0f7c36b03de242a5afc78b16bd3ece5a48b4b0f022d32776c04f08164cfa75fc19f03ad)))) (q (q (q (ReplayFast.packedGroup 6 0x10a42dc84630d1e0f7c5bf849522da131441480b5014a00c480a80d91b4614342878d9c9053163402980d9105221e4459889d16ed20a62378469146622cc51e40d9910e20a445a80d91742291c2368ba6916b32bc558846d195520a65b9882916c122ce08481871ce922765b1882916f1221e6588a6f15651a3e31a836f0f720e6c16982991f8e13bc446943507421a549c644638c5a51044468ff508c510a63dc86850c5a18dc03c836f07360b3c7e384292882223450d801900da02d2214c7b906de0e6c1698fc71891000e03c836f0f720e6c16982991f8e10bc21884290006221c3bb86a50e1a1c2c34784ee910f0dbc3dc8fc707360a6416782d300f210bc2188003110e138c62448878cee18b431884c5086210bc4468105110e45dc781889b113a235447f886b159a258244ec7e1122a218c237890c8fc3078c0d788eb110a1f844fe489b913622740d788b480071ee45bf943500061a943858ff508ce3122275c36f0f720e6c16784e91f8e13ac21788b311922dfca1a80030e1618dc4468a1b0032004403680ae91930dbc3dc8fc709d20e6c14c82cf05a613ac21788b31192138c2188c48919323241f09202919310c421484ef1a220e8434748b38026002c03690648d1f2ebc49344eb86de1ee41cd829709d202dc05984eb0006098496344eb8c6e23d2274cb6706720c843dc836f07360a6446484eb09d23234848802309ce2232274c4eb0c6e0dbc3dc839b11920a647e38b6706760ce4190868f0ef2139c27084e91e46223425f8985115e217423588b2930b20f412285de90f32d5c5738b5315aa2c24437c6bd035e4f3a347c6350c5a1dbc4c2817a89d70dbc3dc839b05a63f1c5b3833b0672000c3bb91cb09d6139c2748695287a21222b9c68f0ae60dbc3dc839b05323f1c5b38339064221e4385886f02fe05ec051898490df0dbc3dc85730d1e3f1c5b3832109c21dbc275897108de21ba43cc77909c213a443c8a8108d229fa43cc46d08de3132347cb6706de1ee41cd82d3289a0c8460d8fc7150a0ce458b44eb8e161c341b787b90736232400184eb07d115ce5b3833906420dbc3dc944d0ae61a3c4368b17183521b616990888d1f1ee45b3832106de3f1c2b98a85076a29f22b9c36f0f723f1c59387770c624fc43bc8b6706760ce419082f5289a0e6c15882cf0ae61a3ca258879168a11b44b6468f8da621b45c28b6515fe30745fc8c19182e035435981e106c616645b487970d1e44dc375486d8da609a40648b1916262b045888ad715f22b542cc8797288a20e489645738c62186c533886f14562a1c4368a5f150629040f08599168a2a045b487970d1a44b49978572968b18b426e4b2796ce0c841b787b9168a10c443c8b7510de14cc2988b270ede1a125bac46d0a6614c426c876f12da2c9c3424b6988de2da45414b4596ce0cec19c832106de1ee4a268b4508de2a1c3cb8d9296d311bc5208a67150e166435b8797093e49543754b678f720e625a2cc17162203245404b1781922c5a519ca3308d228d256ac1e303ca2b52566c1e30fc129be5ba8ba31816513c5a248879a2228144f3846f110d28e63428683085e174206cc1e30dae22c4416921101aa036406d8a6f116220b43f681af202a466a414c8b110521fdc5668a3916d211bc5b34acd8d7a06bc13c830115922b342378a22a89f07843f0544d858e0ccc1ca544b89b250d2a24c6df03e20abaa23c42b0b720f0a97bc85125ed4f2e32281f10c954f262a085870746009a9e0c3f308394eee2f0866f0c894ece09b8196a74719ec9d1538f8cf61cac30845db8bb608c43774f2184a63c825ecc54917b14de62f08413235e24fc74d8fd6a62747ec7eb4cbd89824de41ef8cbca5b7090430c4cb5996632d43cc8c60a5970dd41794cbda3f61842095c137025639d21d8c6e10dbe0ec265dc67d08020eec2194c67997632f43cc8c66a5671cfc33d8618a51b0a6414a817ea46b18141f451ff852a0a64088817aa3f7122c1f283d9276147d624b9216a3e30b1c16781d8a3830f8412291010c2946ee2ed82310bf1467e3648442a28f1cac39b893ea2031ccc3a2893e91db1c1447650f385460a5410e50cb8c2a1c5c252480f847649223f1c4e523fd0d7e0f28623038905ae1af899102d61f8c407509186da05fa617cc2f06163162841c5e10ce650727fdd28d09413f1624a81189db3147c2898ed89e8b103c7a28d0a9b8b01141df806c9a530f349074d23819e186268fc7691e61347621d84e30935346e3da87769a2f1c041714d1188060fa2685caa709f24df2684c14f22a9341622c83b899ff100c24883e8884b109425f4cf98cfa15645ff861499e710ec90b4ceb885218525aecceb16ba1e4c5a44ceb8f1a1e945a64cdb8a464aca668c05301ee03f42248a94997f01e401483ae809f013c2c08ff281c3038407f4c7383fa329a601c51323e130061e691e497ff1ccc3574bf7846e3af24b7c5e10a5614cc207867112dd2fd613483591f8a27b25f8c3790e0645c4132874f183e1d325e0c7a922e12ed616986f497070b4c3e693b896ff0dbc7cd4b27983e4e3c26e405d80ba02da4f6c6bb061e09e2166c2cd1b8921a6361929e8fe70d0c81c4719896a14ba362c33f27691ab636290ca8d431b14166828681d303a48dd45fb9fce159435f87d68adf0cd4912454b904a) (ReplayFast.packedGroup 6 0x2fb231fc3e91fea10141e345858e061b74016800d0eda419c8b3877d21721cfc39e87af261216140ad8133060a2d5431f8dfc8ed71b746fb8cff244e0fa231fc73d0e7e1c0c36e802d001a459c85c9309026601c21c4c0370c7e1c0c36e81d10396155c2ad86050c1e1b1c3048389242d18fe38185570c0a1b1c31f87730ed200dc414463f8c0a004400587030dba00ac0e5802d0012155c2ad86c70c121dac3b68b970c7e099414e92b9242e33fc058476d8f5241ac14a82648ed71b74008800b0e7619346fb83e88c7f1db43d7873d0e7e1814008800b09ba00b42ad86090c7e4bb40e8802d0c1e0574182463f9ee6430c6fe43898e061b74016800d034e18fc1c4906722ce1df485c877f0e7e1cf43d793090b0a056c0998b97110d18fe015802d0022002c0d3884b109a21a43bf873f0e7a1dac3d787a910f218fc41f83e9092e056c0998b31060a2c0ca1f903c90f3069c5cb88790c86125c0ad8fbb0266221e5988305207a2c0a43cc649082602c2434c703001220a41bd8fb901612136008800b080a50541f487ad1f360a8c2c3901e9097002c004840b076610ec8734829a2e2004400586dd0eee37dc8b548118dc21c1c679453d874614f22c2c2a30ed616123fdc7030d7e1ea43a647eb897242923adc295052e02849468267098a186c3ad476f859e4222346c1ad0bea1ae42cf9277108220ec41288230aa21a348f941ffa09607fa31ac36b126115ce9728333028e37422b7c7090ea5152e528846f17e5127e766850d1d95111e09d8dec87bb1b349c0438f92961e644a34333866604dc09d8dfa86674b946e642b7a632081a145c49508224f6a0f7c0d506b21f7a06ec2d301ba0a2c37b40df8d7606ac13c915f24e1037606e80df1bcd03763e68c890f9632743e08ca30efe037c06e8aa505a61b6c1c782b7186a0cd4199831f166a2fac625849f0be61a2c42288071a2e40645b88c0504da11ac63e8c83086a039ca2481ef22810ade06e8aa5056e0f7206fc2f505a6499c6518c7d07260da462580df0606493461a40df98962cd418483011946417461a40dd8516111c644854b186a15bc59a913f01be2dc40c380e31906132427880dd24ce328c24f8c7d1dd642ac7108755247e04ac6e9454b81fa152c0338b9e8a970a2c2238c8905a631f493e8c8311d22dc426486d901fa014c07f80d309e215942c6886904d20ad41ee8f310ae609dc602820703c20d8c7e144478f9a4a7a1a9c2790a963eb2188c79d07090a2e3618c7c8507023412341f1a25a210c3ee808082ef028412f41119942317415f8111186a07c442087eb06a60b2c0bb8beb05160bd48988c910506328c18a82fd166a312c43a828124561a545cf81a70b3e49c488a8c0485070b2c17a913119220afc8bd872505062cd45cf81a705f6167c31a428b82ee2fac0888c3506a60a2c1a090ab18f90a2e0bb8beb1942044461a81f11076208c62e8c890f4a328c3ea86b31e6e0c9c19f8c4b166a127c93d417786a632840888c3503e2210c3ee8c5d19121e9415f831105161f5479b8177166a0ca4625835507090a2e188917b05150c461898311194645ec59a435391be32220f8cc890ede317464487a518fa26ec4dc82cb1c4207c45cf9277192207040e880e083e311a41a98c82822331f46508c8918ba1e94088846919061b842378aa5088e10d480492b7081207c45cf835380ce404a0f8cca1225a163435b8275057e26ec4dc81f127a616646488c9d192e1b3429c80331fc21abc602849303fe205c3fc8279034e4f941f441119942317464484470f4a210c3ee811105172cd40bbc1930515044642187dd194211bc55284470f4a0afc0ff8fb5070a02046028b7106a6312c06f8111014205da223c30d061e2cd42238ca28fef12e4801444798fa11a425c86c9088d0bbe088837305dd1c961a087248fc3070c90d476f88de2a92347c2cf0725111e223843519050f761c8877f05ea1f343e587c11912327465186bb0fc22fac2f9876f0d1e301459a832318961c04390884b0ff20f7413c8c91034e06ac8c78b9e8fc31aec17a833906422cd4625849f176221144038d1701922dc44748aa48edf1aec17a85f30d1e2cd41918c4b20321c04408884c8d1f1aec24f868b10961fe41ee8279192206ac8038b9e83ff0d5c1c241f1986a32840ff876f03e107fe17a81f19942167c61a81af207a1e8c64e84eb192e0b0c35a82790ff61fac9388c050c6607c43fb881503fe081c347805301f22a948f082608edf1ca465181af0b3e0b0c18682f706162cd46258beb24d6301493887ed108649dc3bf87a50f46322464e84b713e91af6163833307251a3e0f08c05051a0a3c394838319460bdc1858c4b24d62faa31ad271189649ac602462d83c608122b9c36b05ea0e4a275c2bb03c606bc35e916089d3122425f4463a1f60ee2214d40f22f908fe0958dc082d704240b540d9a2060292001c4e90ae60dbc3dc8fc716ce0cec19c8321289a1b74019839b059e0b4c2758079048a08fc00186850c62036427c8429023622342988533098a1dbc260893f0d9a194421084631d023ad2231c89b08c6153c77381231d3d118e4fc895b0fc2243a214c4d716fd03663dc8b6709d609141b7944d067215cc274823f0116000c34486850c6a18b431b86310c3601e41cd82d3059e0ac414c8fc705ea)) (q (ReplayFast.packedGroup 6 0x1d43e08605028a00dc00580110446108c1f48811085a1cac90b843723de212203ac6090c1e18141c48145006e002c008822308460fa4408847b085a06d4395873f03a200b438b931b242e15cc2ae843702b6402c03a4317862e2bc2326c1b50e7e0e24016833300e10fae0da873f0712156c1f5864d239e3dca326d0c307d706d4395873f071200b4008800b0ab6181438b8ce51c2a339c6fe9217028e129c23e8e1b19fe088a0dac3890022002c11181450846181401b83e9036a01c4861812b1a3215720dac22307d60e2401680110016181401b864d080615cc1f481b519c612540af909f19ad19361c4876d1b2600b438b8def0c7f11f427f84a08ae7004400586051095157638391f489bf19946c943eb828a00ac2ad83cd085a05121c5c7eb0b050b06671934b19b1088e0a2802b0ab60f320a2c389039600b4008800b0012155c2ad86050c120b040a2822307160fac149829f20d62e5c326902307d213541d943eb8c1200b40e5838905820514111838b0ab6181431f8828844718240e5814505820e24016822307171cfc3df815d287e0cce2b981390665088e2ae82c109f20e24016871707d600dc1118e090716382a111c6090396051411185570ab6181426f87eb0b0620a21f5c55d028a0e24111802b0396156c3028609006e430c414856d106e1dac2fd87eb07d6365c9028f74906f15b42ae81450712155c2ad858309be3c9c7c68f9317763e42414d41d172d1fae20285fba796408c322455d805a00ac8ee4145858213e41c4802d0ab61c5c0a285fb105215747ce45fb828a093c1c4802d0ab617ea0a2c2c1005a0044005855b0c0a1c5c3f58837028a33946738e0d109733fc2018705242d051627c8145095120de3f5838900560044005855b0c0a1b1c7c78da119fe33423f5c2c109f20e24015802d0ab61c5c41b884b0fd621a46a08f9d09be43547c044df801600243028baf0802137a434c4f9218620de70a8e1b071711f425042c1871200ac016855b034e18241c588370581212e7c78f95028a11f425342c18fd637c4425901708660fac8618d431a7e0b04736484d9c1a212e8618f8e906f0e2c1c4802d0ab6093c41b85fb8bf6213442582271c45213670a884ba5c201c241bc717105238547ce83ef00e2050c7b984190e7e14247d04829a186386c27e8ffa8fd736848618d568ed7002c30286091fea46c43b545fb84461814304863f0bf51dae005860510963fd438392168bf7103c32243a78f822ed21c5c38903a2156c302860f0d8e182422283a70db61be4a0e926705320a4c39f872b242e0e2c2fd8f2d17ba30b41858c548bf70044005800d086633fc1ec840108ca11021c5c6090c0a088c1c48445074e499c363855b0df20ac4a0e877f0bf61cfc1c58389005a11140e8860f17ba30b462a8a95061603240388dfa871731e463a8c7d18aa196c28a84fd06b60e2a1d3c389039618241d3463f8dbe004400585570ab6181432683e90e0a1616248921689bf20441d943ad8926485a1d3c445172631e42d08c7a871318240e5858507120e9c5cb86df0aae1b1c2ad80371d36002c302801107d219344148609039616141c483a7172e1b7c26f802b0016155c2ad86050d8e00dc74d83ad1fea1faa1d6c63f0b0d0e9e3b58585005600b430483a71caa02c21d3c3a70dbe004400585570c0a1b1c1d683e9076f00dc74d43ad876e0e9c1c484df0b0a00ac2ad83ad08161fae85b863f820231221dbc3a70ed6088c015802d0aae156c30286090b0e48749e5840501610e9e1c484df0ed61614398873d04460044005855b0c0a18241db83a707d210cc322848b006e18fc90b43a787d600ac01681a70fd633dc6c683a71cba34cc16043a7874e00e463f80568fd7355c70d90d51c090ede26f876b0b0a1cc439e802b005a00242ad8ff3076e0f6420086e1006e485c21a84bd02421fac0388db11c363894282914c8fd739949408d9a874f0fac1d344df8e7a156c3028609283a18242ad855703961cf42c280110016181494b84df0fd612cc2568731172e1b7c00685570ab620a42208037242d20a61d6919108c91fae3268fdf172d137e25b80110016181494b85850e7a1d24111802d001a156c30487eb09be3f7c3aa88288fd712dc3b585850e7a1d2411181d1005a156c30786c70c121fac8058837060a2ed441448379e623a5c72c89491bf91fae00687ea9053402c0988cc28fd712dc256874921dd1dae2c2801100161814304876b202e101c94b476b8e7a156c7ef85850e621d2401581cb005a1b1c304883707d6104c208840d243a00dc5cb876b201a12cc3f58b29109a381470d8453105121360a181371db920de39e855b1fbe161439881cb0022002c2ab86050d8e18241f4803726f23a6c36f8b970c7d1dae2ad802b07b20fac016800d0c7e485c220844f0ed620a670283a71aad1dae1f5807102424cc495588368c7f34ec6a492e31a8d161636386050ab6002c01580370012155c90983d910223a6c36f92be87131cf42ad86050c125072111c03707121c0c36e81d10056072c01680110016155c2ad86050c1e1b1c30492170ed6161431f847b1022125c21b822316fe3a6c3fe874f068e00b40aa476d805a37b2111c7170e7e1cf43d7815b1f7601d61828f31026601c46fd8dbb1bca3f2c865807520e2421c84f82230992) (ReplayFast.packedGroup 6 0x95e6c9879d135e1bec48990cf057607844af81af17e90596069805d1762229c069805d176200641eb80a502ca248a12ac60b17d5087e1d084b5173d03ee1d1839f135616c4482405d9b261e641be801907ae22fc51e8b350e3201744bb870f27e2029407d41658862023405940fb86fa2cd41ba870f162e28f482882f30296418a02ec7191b262cd41be8a3d0f321c0417e877b10e601741c082bb056629bc4b09251050227f49bf892f174e17d41c782211d8101766c98257162e0b741be8b350dae28f41d1839f00ba33141bc80fb125e098c4f48431011a000434380b70c1601a42e840fb9b262cd458b837d06f228f41f0822b174e10c4131912904c200046f38687052e185c5b080fa80bb095c58b826b11e60d641be8a3d07460f5c1cf838f08620174497822105c2202c4068803043e20541c1816503be07942c58a5e82cb20040b2825484af2c5c4798359166a0df451e83d70c3618c431b8a5f071e0794218805d125e088417087ef04ad0176046805c8ef709ac1be8d930f322c5c59a86d70e3223cc1ac8a3d057a03544f688010ef618c431b8a5f03ca0e3a3bdc1df1b260e8c1cf858b14be07940f1838f14de0de44f446d79b2628f41d1839f0dae1b6452f89dd0c62162c26c82a30ef527b66c987990e3223cc0c482bd05fa0d6440b83828e33364c59a8b1706fa28f43cc84e1139610c438c4727873e10b41e140d381a6433c6c987990e4e272c422c3a1100b1b44225472782420f7c1d08bf281a70c540908d930f320df41ef83a307420e7c625849d097e130460c8a3d166a25845b4826905661aec0648873256e277422486d90d2a1b349f889fd071e0d5c62a8a6f0b620b5452f81e501a61f7c40287f5108a20b44f6854f0a9a1c9c0e287010c36447c4bb40d381a603fa62ac3570db20acc13481af03c227b43fa87df01a6036c479837b1d51312e6c9879f0f3a312c22289c9138231365d889a098971e6422289ca986b254c064887a985b2d5c4cf899b0f0a262a60ecbbb133e1e3c4c94c1b85264d7a60cc3df07422e142604c0b981628443d389f298171e743cf89ea97bb2f747f14c05874211225fcc2c9050d2da61ef8023023a2da408c4b35966a1e643c68a2097e723c42604bed8d920e842214beb87461b042db856097772eec3d3879113ed27d65f589f513d52fae3d387a514192f765ee89f70f1a27ba5eec7a50f2628725ddca150f2627aa5d8c39f0b862ebe21583c295ab0e841cf8ad4974f0de431b89e897471b3c2b44ba186fe379a5cfc6c308852e4e1d186c10ad1230e6c983df0742230c2608799117e2e16361844896ff283450a878114212de63c58a0c9193009400886c711910cde19b8fd896ef0f841eb8b7586d64db2495c5ef12552dce499892f0f2a24b24a0c929121a25044ac80df13e52dc608481831ce92da627087fc96130e8c1cf8b08968327ec2fa8a10910f2d044434b678d921122146c28d16ce27dc3c089f296cf1e2c3cb8a20851b286450e878513dd081e1d1839f0c662eca100c207051a08025b2d39b035606b44ad4b63858e0a1a5b0c5590ab6004400c85b90c1601b4a0d834896af2d5c510879313e52d5e3cf878713ed2c5e58b8a190f4a27ca5a2c0250022156c0ec42718d9209c259aca1d0f0e2862594c37b04c92c9e880839890c711b44314b1985a650ca589cb191626245a58cc913059e264a58bc7990f3e27ba439c88f0f3221ca589c79512292c26318858295f30a5c7fc4ad589b2117a53fca050b3627e2475c8eb14fe2832566c6dd0e0624fa4f6c2b313d92b061f083d70ede0b3ca1c864e956710bc2188a95122e24543cb890c952b16644d94a87873e01ac1e34939936626dc3c089ba871f0e3c49c4a6f94de245a542c3a3004a00448cc8a838d82159a540c9a90b2226ca53fc5991225252e4a289470f2a252a53ec2930d361bd252fca5f140d29be48187991229297e5028799131d29464c089b30f3226da515ca2b142a28343c68992948f244c0d7895e94830f841ef82d3276e0e5a51eca1b142228343cc8992946728cc4f789f30f2a27aa519ca3314221e8450c4a338f361e5c5064a2b94561e443d18a1c945f28bc3c8879d144128be50a8787142128ae4cf8789132d286e50d899b0f2a265a50dc7a30f3a28624fac7a313dd26e61679438930b26cc4a4c4691345247e43b846f1365246e4e0842d134123d60b8827387be09ca475c5950b2e245246fc1eb0b15232636581d8916b156c12348b38da20a2244ec94f0606259a443c9fb121e16844fe487990f20be417e893290f3247c183899a90d321a448f82ff129d21a617c82f71235212e4cb887308da261a41bc6df054e0aac36e88e29053194420d48118a2a4f023f8c39f07851db64cd896305ee25ea3b5c5d917b217e2383c9c113960e841cf846f08d221ec8f189bc839b0484115808681eb104403d84931c89015e01c8fc1226641fc02c805706c603540f180f50fe106f60de81cd004d193614c8f6a8c0b01149b94573945e0bdc1878b188abb01f424790e688471a649cc43eb89060e26097940884e7008c08c832d023d088e222844083a305148ed41cb8ab637c20dad0312331051613980c3242d01d60168389036a1cfc0ae81b500ea1f0432683eb0e7e0e240e5802d0c12051436f8ce319ba051c5aa4145836a))) (q (q (ReplayFast.packedGroup 6 0xe6c14b82cf05020e8c1cf858d11d6161c5024291800202d2134c0dd01a6364c06a816b06de1b740b2839907360a4c1348053085a02dc05a91c10bbd09a606e80d31b2603540b5836f07360b1c4b086bb073e0e8c6628a0500ba0b3c58981e305a2223c47582b107320bd49e781ab04d1059606e816513650a0606e80d31b2603540b5836f07360b1c4b082d1111e01741678b1305620e6417a80df04d32dcc9218257819222fa0b2cd9302ca1e544d7416b943a1e5450a416581ba034c6c981650ede24e20b2c0dd01a605940b5890504ae26cc4d582c3152a000c8448399040e248c16382f5127a037c4a8426189c214ba103d089052e0dbc448416b81ba24e46c9416581aa26ec008801901a64224168806d000610c405b937f2295037606980d505a603740b28bb1211226ea0b2c0d305a61b6c06a83a3073e05945208397053a0a8c1b7836916ee24fc867896512fa162c35886c1060626ec37d816a82cb037406982d301aa0f841eb82f502ca1c9c37d85b30b7a433c37b86b10d2a05ac1b78d1b287219220f2cb65121e23fc0d888fc82d7285448c8a09140225942f782b5035e0d4a0b2c0d513762c6406940dd81a60b4c6c980d501ba50cc0b540dd81a6035443683b501b9034e02e81e502ca079402e8207129e1aec069899313021c9c37d85bd0b1a16cc481898d131e0ad40d781e30bde0aca0f2cd9300ba28f44cb8797131607941ae8a5082d305a473a41e580ba364c4cb87971316081c4a782b904d203544cf84d909c2261c46e81e512ce0c0c13041e581b601744cb86d31b2628f406a899f07460e84387901b22424fc430d8631071e297c1b181e5052220ac8c5898d0d9a260a130c05d1b26265c3cb898b04c24d8c4c1426185ba01746c989970f2e262c1038a1b147a0d2c21884211e59081e02e8383130507861d084b5100905964c58d930f36264c4c181651301071661a88aa83070e845cf416b942a1e6c4fb410986de413206ac05d1b261d5c0e2828116fe0e043c0899701aa364c3c0810906d225841cc839b06460b4410388be8213364c3c089610dfe1b541ef83a300460e7c4bb8361073205ac19c88bf023a060c48a82cf0b622b04a1c839b140a251c1b6862311e604247484183860609a41cf82b50b6e251c0f0826107360db447982e30212202c73a88010306036c44789cb256e27722dbd43904c30b44103c0c9111d05ae6c9878112ee19344b0830306c21aec13486ff0daa0e841cf892f0b6e251c1b582072872281414b82b1059e0b440b58261122a223c3fa861b03c642643b187df098a035c23389dc8b6f364c3c0892f12ee258418183610d761bfc1ef83a300460e7c80c82211016200c3fc885302d60e6c1b688f3023e09e42d88ac1140a188c761876302c63a1213cc92f12c20094008891503a626fa0b5c2b1059e09e40d5891481ab071402e8d9307021e044cb80d5066a0e6206ac2c70b4a364c3c08977117e0e6c326836d227e23cc44780d5030605aa2d2c2c706d20c7c1cb416b8dfe0e841cf830902d61314266845f13b90e064e687571b2607141408b7f006601744cd83810da2164c163839a8b270f841ef82a706d250ea1c1c3a111e10e060e28d930eae0a045bf83810706171c49c43839b2607143ab828116fe0e0c1464381838a364c3ab828116fe0a341c0838392720e7c5d74381922e071450c89630d6e0ae46c9875705022dfc146839f0b1a0e044ff81af127216bc2158a07078a14d4029919b0fca1f9c41388091162154430d85ed0d090e060e28d930eae0a045bf85b912710b86151829707350a063c48783143107166c981c5035a27343c189c8838b071410fc3b503df06b44d041c58eae01746c9899b185a1e0c4c980d39762260202ecd9306fa01743ab8787185a2cd45178bb1136d01761be8d9300ba28840f78a3d1432087c4ff80d30b1a16445848a5e81a701745108d9303de2c5c1be8a19057e087c4ff8a51147a10ac1d0839f01a618dc0e2838f105a1fb41e189cd0b8e23c45378963035e49c2069c05d1442364c0f78b1706fa286415f821f13fe294451e842b07420e7c890897b078a0f0c4e680530b5e171c4788a5f14de034c4b141c5947a186c31b8631071e297c0f281c4843f364c1be81ef043e294212bc5a51611087e0f78d93162e0df451e839f288d07be02e89cd035b0e845c241658b864a22069c59303c60bdc437405d9b261e7c069805d02ca07bc5ab8c0b27e21a5485081ac83df034c02e821f189a364c3ce89c882cb034c02e8d9302ca07bc10f8257145e2ec44dd4257a39626841eb8727176216cc94141ef9b261e7c12b41ad83de06b20b2c0d300ba364c3cf816504af2d5c605926d050206b60d689e504ab095412b42819b26302c0f7c5c3134d06b62a3890d004a00448198b0903b2256431389e682cb034c02e81ef24da034c02e81ef02ca08ac12b831317620a042c685ad035a250c48782bb01be433c4ad41ad8d7217d40d6421f87421b0c10f88c3088506b6482893d13560aec0f081ad056714d48ac428181a607bc0b2822b00ba095c5d8903313520c4c4dd8905127a254458482bb01be164c4d54257a06216dc54241ef80ba364c3ce83a3074228bc4a288ef15aa0d5c4ec86d901b6095c4fd90310d82244c94f901b057607844458975031209ac17e81ef2041) (ReplayFast.packedGroup 6 0x4c7c9cb438586ce133492f43658be619b20f0c36b136e03ec1b287210bda00040f083a30ac2174c12f857b04c50d964db80fb07c20094008801900460bd4498839300da0b1c05a80b712a2000418d8615011a2d3a161c90501f60b0c4db835f84e22682161c37d0dc626bc1d183a10e2e49cc3e988430fba0c444b4901b03c31b344d040fb83c2241407d86b513660b0c3bf87cf0f861edc4c089b713761bfc1af85bb0d0a0d941c2893c8587078448286b5136600cc6c980d3136e0b0c4c0878d13762b3436489a08d6b1f24936468581a61dfc35983a30742214c41189a10d9a110c7fe849d0bda1c7a1c2c35b0dfe034c3bf83a1073e49841c2875c86bf0d6c37f82bf01a61dfc37183a1073e26a454086b51072209c84c835f24c21d7449e8385898a186c22f8f2f1346133447042c38f860e8c1cf85b108620e642998ac10e921a120f0c1ef13660b0c01280110032008c0f08803136e034c3e787b7130226ec1c28b4f13420f9e1d086cd07cd0e161ad86ff01a61dfc35983a3062a0e1440b88152092208c37587210b1a26842f68ffc900710c401987c30d8e18244018d93159a26ec3c68981056650c4917839883c307bc4d989a91342078413889b683c30b0c01280110032008c069877f0f9e1edc93b89811376210c394835b0fba25441c281e1062a2d3a36fc6090b7215822dfc58d07460e7c34d86c70b7e1b7a448c6bf11072b34439c293248d21b613686cb0d5d20b6185891c90570a6c96648138e061afc85a480d8d0e2fb4235480b87460e7c916875d126e186c30e8bb312b9020617b80811e5a3ccc409865724ad20264be82f9126920161ad835512f9200e1d186090ad120064fa898b132e1e844c943b5876a2eec4c547f98d921afc38346b58d6a164437547f58db61b745ee47ef826622aa3f6c29b054e0e4a3f3c7e70f1e1e244f747e796f227aa3f2c6bf159909c61d082708edb1b24566444b874212e422546df87460e843b688870dbe160c36390268fc71e243d089f68b070e8c1cf877b0b05132e26284cb098e23dc2fa89e08fbf15342a78f648f73209c30e88b08f2327342f789c88edf073c3b747858cae37d23b6c8eb1222280c2d08a048b3316643b6477b87c2004400f801907ae008c1cf93cb279219122dfd0350b7d1dbe1d18ba28ec70e8c1d0826d27591c9e27091fe8b33166444e47198db61b743e946fb941a0a0614089d88db327f4442846d13a916fe2df8a030b2227ea2dfca7f0b1e16544fe458b8b7e162a36ac6d51c911b5e1d1839f11bd1b561298f188da70a64154821c88d721ec4de846b13811aee3e587b90d6f1a1c2dac6b70b6a274c23789dc8d6f220c447846910fd1a1e1ef83a107ae0e7c22f8627924e039c27945f587420e7c07384668be30e841cf845e858b0b1415e89968ba3014c1e445b78d761acc4b045b588da11ac4f743658c460d9202ec05d01a6266a06ac0d301aa28822c5c3e10746162c36081c70c2a15822d2c5a5126624ac49645a5968217cc2f889fe840b0b0c1024599861e0bf44a6428f8576169440b8311051e25dc102c205208249ca188c2bb0b310a3e15d828f03c60c4417e89728b4b41243f49273040a078c502459986aa0bf4188459386aa0bf41c2458b87462a0a26dc3e322c909a6150826888570dbc2c943b589f230721d3c5e5271d0e5e1d08cfe871f1b746fb43818626304a110c37d044105ae3c8816a86c71f3c170435d8f0a4cfa1a9c2d111d10b8e202941485671f1c9b842b18d7e0e9a0fac43b0fc5013e205804e81a71c5c069409d813a07d2146c40b26a109e624592bc84d30a649a44261a6ce39da110d3eb27d905ae3288ccc82cb148c5094109827629e206fc3e325dd03761d1839f0b69034e01281650022034c6c980dd021228cc146876f21120b1c0e9839905ea0ac414b836f11220884318816b122a24bc4a3896113de281406f81ab15663bf428f8eb08443364c06e8109051a28cc069836f21120a5c448839905ea0b1c15881650ede0e8c1cf91210b1608840b5c797121a25042cc89e682cb034c6c980dd02120a340018a32821305ac0848165073e10ac103c0690789042606980d5040e225c1cc81090b4a0c8c4b280c9118d042606a80d30212081c44b816b02ca10ac13c815f07be008c4be811f16e2231c130836b287209a414b800104bd098600c83d704c109e61cc815f24860c8413988c716e225f2103c16b01a6000c00c810902be0f5c069816b040e09860528260844325dc4978947044209e2130c011239104260b2816b0856034c08482e306de2da48c2876f0732081c9218323029e098415942e3821205940b5842b01ba034c06a8a1d112e23ec1b6839b06a60b8c946435382e214c2084c0dd01a603540848a1d112e23ec1b6864d02f60b8e26d846d13c509a606a80d307360b3c48c829705360e6406e8a1d02d600cc0b283e107be009400883a1073e46144b29243064624d40e987150356185c83791ad1e061664504410982d6034c134836f230a04243b7864d040e490c75482b3804a00440e988cb119e234c46a909311b109a6069816b021242241cc82c700060d3a0b5c165073e05ac21683c482d7364c134879502d6222c034816482d709a46c980d501ba05ac56a879526450a06236888a84d3034c6c980d501ba05ac1b782691296)) (q (ReplayFast.packedGroup 6 0xf140348aeb10f6272c23789c086bb0c9c38183df06ba1afc3fd8acd0e960d1460d435d9b260c9c36e8703020e02041ae806900d60e1419d834510020d7c8e68c34870b1c0c3a688c904910c9e040839f064e01ac1e2435f917622fc3d188a2864f02041cf83270eda0a8414989d1067e491c57584b30b690d76040835b873e0f1219fc39f040d0c9e040839f040e0e141934337948e27ea193c6dd0e06041c19381e50c1a0f841d1801f07ae0cdc01b90c6866f1b74381810703ca0cdc61a889a866f0d149da43278dba1c0c08382c3168a1c5c1f083a3003e0f5c16a91471fde364c77e8eff0643144c7fd42d5849e340a161c7f101010af6306868885733a5479642b582964efa156c2a7053a451a130c29d085507e61ef83a107ae0e7c0fc41ff87460e8415082ad0e5d07c63f38a1d0fc628520f7c8010fb2364a0e3c2b510dd060e1cd805c820f0e8c1d0886c81f70e8484a40dd8d660afc9ac86ea81971acc15f81ff0dd5032619f8c208103020401980cb0192037407d87b10fca017207dc0c901f6269a06ec981134e26ec06e80fb9366247c4d3839f13424adc4a440dd8f26364c3de89b701ba0bd418786ad12a103763c98d930f7a26dc06e88590fba268407d8387031a0654470936910ed03ee15d82bd120a21dc2e2924481bb49841ae84c5098e23842fa89a2810303244d380cb130226bc3d38d9301ba1f5c3ec86bf13760d6c98d83d708660e8c1d08037228e1cbc35786fd0e121cb44b4808112a2489440640dd819603244d38981135e1e9c6c983e107460e8407d89b70fb603742f686110b161b04482901b057625a417e8593102a208c34589a1093a060a06ec0cb0192269c4c089af0f4e364c07d87db136e0e8c1d080dd0b161b042b08b93120a406c2c685a7034e0aec4b489ab0b26078c925881681bb03ec01b80cb0192269c4c089af0f4e364c3ed89b726360f5c21989a90bde0374482859d020d037607d89b7135e17bc01b80cb0192269c4c087a71b261f6c98d83d7086603744d5858f020f0e8c1d080011e9a3d9472886ed0d5e470c3b38f5e81f700dc06589810192269c4d787a71b261ea44d9931b07460e84566872f0d9616fc4a881f1020d032e06489a70196071c0f789af006e03ea0f7c0330ff22b320e3c0cb0192269c4dd81c70f8a364c3c592671365071e4dd80cb0192269c1eb8433135e1e3c6c987c1136607bc0e3829d126211bc43b41ef80220cf419d873f03c30244a1841c7819626ec06489a7135e071c0f083a3073e186c30e8bb3135507864d7878f1b261f041f083a307420f5c0f0872f235e349a0f0c635123d071e06589bb0192269c4d7878f1b261f041eb843307c20e8c1d0893d0c9618846938f4f228e1cbc0008f691ca64c1c0e381f70dae172c3638ca70ad2084c6c841c7873e098414b82a3072503ee3d78acd1b261afc3d089b2819726dc06980fb0f6a03244d3891f01960e7c95b89a0820f41444b440cb936e034c07d87b50192032a07dc9b701a603244d383df07ae1a1c27689a301f626144d589bb134e131c1f083d70f9610cc4d786450c3a3e6428d8ef081f726ec4d386871346131c1ef83d709da26dc06983e101961f2c21989af0b06169c4d486110bde3e5c28d8eee819726144d340c981f607840f789b30192032c15c895107062682065c9b3135e26ec3c48d93038e009400880190046032c4c087c7059e26dc35986ff0dd620e441d88072132208c43e893d06d60e4c17a87230e4217cc4918321067225a45a78361025e2642065c9b3135e26ec3c48d9306fa0d7c3e940c981f626bc0f081ef1366071c01280110032008c161877f0f5a1eec4db89810d660afc37588391086201c3ee80cb05320a5416482d512a221dc187917f019223845a784e10e4e05ec4b481070e020d544c841c787460e7c2c68595206a26aa065c1ef136603ec4d781e105861eec4c082bf0f5a26dc359877f1342032c2c686eb108220c40e389a90bde0c9a0e3c1ef136603ec4d781e105861eb44db86b30f76260415f877f0b1a1bac41d88231072201c27c83a307421b3480d89690e020bf493d835503f62642065c9b70d6626bc1f083a3073e40d44d585950dd620e44208827104a032c4d486cd1ffa159c0e3861481970e7c1d19035135617bc30f8fad127a069c0654327935e16342e586d70c3619a2161cd930f462604167903683df07bc4dd87b301a622444db41ef83c20b5c0f789b70f7e20620f7c0fb03c203744d789ab0c3a13e438b80d30f061bfc2c587cd135226042f786b90b1e0d6c8c1885310ae208c41887210e3e199c18a83ce83c307840f789b283c3241407d89af004a004437185a103c217544d482c3136e0c9c6c987a30f1226044dd836f066e25440ec91b4864f26bc3bf87ad24ee26ec2c188390f7226aa161c9a901f626bc2d083e10e2e034c3ca92730bde184442187dd05861eec4c087290d1a0c444a8892312d20c9c82842c3935e26ec2c1877b135618747d241e1920a03ec4d7857b058607844c0882f0f8e412493989b68af703ec4d78d9301a61e244db89bb070b1b1c1b2c0371599078607d89af120a168437183df0742008c1cf877f058626043e387bb136e26ec35992730dfe20e441d9099104621f449e836b03c21054292845f13460d94491838511c202843ad81790726) (ReplayFast.packedGroup 6 0x50c4048852b04021af4152836d03f108060648081085a0cfc61a41c58192000c06a8081085a0cfc3e783e10c2218542ac82610d7a07142ad8339050507fe040842d06b50326064808083df0a6450b40c9a3de1a1c235400380060324040842d085607ba0f8c86b10ca06c444241ef80060324040842d085e0e841cf81f103de2b34150892703fe0f049e285b483ff0e841cf82a1124e0f841ef801f040107c60f880030192020421683e107be007c3d7868703fe080690980690b6907fe00180c901020f0421681f10f5e1a1c2da8ba923c207fc49841f180060324040842d085e364c0f8836500060324040842d0855032693386bf1106000c0648107885e0202064c0c91b26000c13883b48193032436d850e8193000c10087bf0f7a1dfc10387fb020e255c37e80c91bce0f7c01182ef023a1afc1eb8433082a0f8440685650b1a16cc3228249057a0b04162861d05590b164cf82fb12f90b064c982fb12e90af64c782fb12e50ab67ac81351d210926463889f11760ab445b40c98d7e000c10087bf07ae1ef42199195020e0f7c10387fb0d0e13b416282ef049203241664249840e1c5c012801103b20d7c0f284eb1e623c2423e84fb0941041e35f8207000608043df83d70f7a10cc16282ef0db600443968249020e0a4c37c85c9262e0af41af81e509d6340215ec6bf04021efc1ef83a107090ade2de8080855b0d8433542018006081c3fd8d93040209c400142078006081c138c42d0101081e103870304e221cc124427184e2364c10386dd000602042178801006e2c9a138c73d040e1ea45f68706840f081c3958271006e0922138c003040e19fc39f8271006e451a138c7ed03dd0956035821c840f000c6c98207010210bc0f842079b26000c100c081085e0b02001c71707be0094008801f07ae02040018201055a081c6c98bdd076a1fd480e85c304aa0bbc0199033057a07640f284eb0d123db48808f0906423cb2103c201000602041ad8069040e1cf440642078102000c10082b7055a07bc1ad806b040e004435f82c5262e09243968270858b0e8c2de8560840f080400182ad056e07bc17782c5040e493c193cde71f5613aa177c26f0e120922162c2ad04020adc98d850e856f02041cf83c50102080403487bd056d0ab6103833d055a0b143e28398855b081c19e808100d60b3c1488399055a0e4a162c207067a0804001808107c20e8c012801107ae0e7c01b83990fda1f048a394310522000404682c505de0e4c14b82c703a60e1c7208efb110e0ea49bb8f0285df069c1c3926903c90b1603481ef07be0e841eb839f054a0db427984670b690b0693383b4840f08041d0820716ce39f215bc0030d6d081e040839f040e0804001880c856711b4457427180d22032100c023058a0adc9ae820106821b2c142829b020e1c24160872d04da451c14a8299000609c42ef82b284e30f7c01182c5056e4d7410083410d9609c4142829b020e1c2408e82c10e5a1fba162c2b726ba080425b86c485830adc9ae820106824b346c982b701024d7410087250d96000c1f083d7052e0a541638a2b057a0b1430685af0002238c51c42018102000c15b820105de008c008827120ba024436583df1456364c16082850536041c384872d023a1fba160c2b700460804040801120ba000c1778a2b1b26024413684f90e2e0f7c1d183a106561d04397811d107a01c416042ef84e241743e18bb1064e364a16ac5c7150d0b161d186de84030adc365844b24ca1f1c4c19265056e1b2c25b83430102000c1cf82c50ade1d4c37e83c3078a14ac029806b098a16343bf86cb08960d0c16a81a7100a379c404875f10aa1fa4100890685ab0d0c9ce42c584da20ac8a342b781020e7c1e28347096e020419f83df07ae008c1cf805300d60f0c5f685330a5616343bf87c30f8e1efc16a8157276a4b24177811f11ce09bc3849147127e0e1c35881e510f6272c48382c5056d0bbe040806b068e12dc1cf83c30a661f0c16a93b525921f1c09084f90e2e0e8c0af82ef09d63cb4127835d0d8e15a42548d2b228d0d7627592c903ca4a6c75942d587460e841a2873f25920e1c31481e505aa1cba1a3c081067e50640e24327939e272c3c68982856732340fc852a84931b6c35f893e83c30cec1cc400380220c9c001835d04920acc0f0424986ba3efc3d68003064e1b7438181070046092417a84eb0ea23eec25b875484930d743d6870300061b7408382490af62da41a3457b86ba1eb4932424986ba1eb46c983270e0647341248f331e5a198c4e444eb90d2259c416894c86bb02041ae806b064e0a421aec4eb0af6364c00186dd0e06041c19392c9070e07941d183a1006e1db41ae457b8dba143e1d183a1006e1cba275c3650d920c9c3fd8706870f0e8c69042498586020401985c30eda0924383435d8e6a270428c850f1e21092636e87ab00660e8c1d082490e6a14ca1a3d2cb068d092600187ab064e00443a884b703c1000e19382c30b1a1b74381810701020094008835d0b8e16bc2dc81d90492000c36e8703020e00cc3b682f5138a254c4c189c309d6241a1afc34518410d761c3832706be1c0c3fb835d0f521eb4383438786be0d743d487ad070e10ae3648706870f1eb4193870307be0e843a98385889212f21afc35d0f521eb436e808107460e841cf872f0e82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267c48c8a09112e0d6406bc1e3031240ba011c0250046035a012c0110006032402e801f0dda3012011c00301a61e4200fc0d30032000c064805d01021f6c3e9824915aa1b640698003019201743e9801901021f6c56a8249003e008c0c185ef13b211b4506402381a6004400c85cd0ada000c064805d0fb613e4012937d01a6000c01183e100321844000907f1ccd0096069800307c20064308839f1e81007e0698003019201743e980810fb62b54124820080230064069802500220e841618023208a07645c280d30586007c1f083df0102484c05680190006184406b8eb71172377a06bc0191385034e06b80d30b86020206bc1070585034e1cf8081085e0f0c1d0839f01a6035c06e845f0102092443d89cb08da26f206ec0d30e0d035e0698707098a034c00180c900ba16343db80190006032402e877f139a260c4e189cb139e1ae415f86eb03024982069c44501020e7c217833f0006032402e867b000219d416a865100320e8406987d509f2148c22f88330db2035c60280110032009436881d908423bf206bc39f0836153c06acf971ef6417c73340d3885e000c064805d0cf60b5400c83df004a00441d087b7097e112436881d9286205440a68fbb064d006606980190b72020200cc0d30032035415b80030192017404087db141a092456a8280803300640698003019201741eb80fb01ae008c2de89de81af0e8c00c86cd0742035480d80d30b1a000c064805d073e020419f83c50b8216f42d480530fb62b5406b80dd051e071c48a40dd8192212a06bc0030401035606980030192017415b87d28033034c00c82b70047000c064805d010210b43ed40198006032402e871901a60e8c1d080810b8216f42d487db0fa6092456a8cad00321b3c3b1901b0dfa008c10380d5132e2454506888f13ba25dc50282bb01ae09ac188835503c615aa06ac76f0bda034c00180810b821634064805d0efe0354481890105fa037206ac6b30ede17b40e786cf0006034c2c680c900ba1dfc84d883b10461c8417a82888047000c064805d01a602042de87d30e3200643b187670046000c1f08615019201743ed80110a5646cca1840238746000c064805d01a602042de87d307420064367901b00461c643b18767073e1d9441987db09f2106479640238192000c43c896712f60c4c48e401980060204064805d01a616f43e985a907460e8406a901b0ab2006408090508033000c064805d0e32034c04085c10b7a1f6c3e9824915aa0b6c06a837504de008c2c68019073e13841e280eb00a60abc37d81df139a272c102890682030dd438783e107ae1df43248101014205fc154825e8203000c064810106a20bcc0a59430820309cc92e40d5800603240d680d5020206bc7964101835a000c0648081020206be1a4834b011a50c2080c0030192017406985bd0fb613e43e98f330006032402e839f250e10649be83ef1a3e3dc206ac1ad00060204064805d01a616f43ed84f90fa61c641d0839f01aa3cb4127906f0ece04020d6c0c90006166206ac00307c218540698081019201742de87db0fa613e438c82450696073405980d507a24a94992800301a6032402e83a1073e093c83781018eca20cc20c40d582aa23d429540d381020b0c0698003019201741f083df0742007c1cf842d085e484c3ed80690d821be414c892708d5034e1d092d6819303240d780d3010210bc06a833f0d75032600180d501920f7c08084bf088904061f080030192087c366861101aa095c0d780d3010206b43e8836f024201c413085a50022009413081db05060e441568de11e2a0794497892900d6085c237810103e10ab600891b308890a0e1cf893103de27442da42618672308210fcc05019106b60d680c8835f0354064800307c20f7c012801107ae27cc1308a190d860b4c10f8a1101024ee455692750f6a1be412b8a07122e1a1c51084ed0c8a16f44b181d9099618744ff81af1e25098600180d513e60e841cf828313c2478c130428381aa000c23489f284c311bc449425787be493425f8844838f218c48440d581920e0c00180c9170602041cf842d07860f14029806b038e092406a80d30b6e1dfc3dd825712ca257c43588ff12c21bfc8d2846d1072255484c93f510160d9c46a4257800603245c18081073e10b41e183c500a601ac0e380d504c209241418257111d0a0e069877f073e10b41e1858d078a01ac12483a1225a40f441d882308921114366849d0a4617c436c83370bde1a2a130c00301922e0c040839f085a0f0c1e2805300d6071c06a824905ea0c6c18c81ef13a20984040842d00060f8445f892f07ce0234308943084c3111425a82b310b903561cf824917060e8450c889308da278456a845f274a03520e3c58d0f9e0d8c2d785b90c9a0e6406980d5140e27fc64782f5122e078c0e3896284af0e8422484450da212d412b89608403278450c846d1125060e44585ef110903260c180c90006273410080d2849310b419f4183800603243da82d306de060a103c003139908063dd8706838b07a432440c9873e0324040842d038a0f0a0fcd2e100e238546ea81091c1907160648003010210b40e281f92862081c100808d1155080606a87cf0401081e0648081038a10b419f887b01e63b4a100c9cd139217cc49241f987be000c09084c1038a0324040842d0022) (ReplayFast.packedGroup 6 0x13fc6aa443386760e9422283c3086603f49a78d788867111426e80a71c1e144421944e18a2e07ea26ec0a71b9d133612090ac8997364c3328f54896b0004727446f96ba2c82235c74925b5119e2478db8889b09049b7444b859a02ca221c5e10ce21912219cc7518f219c429943e184820f821b1c67106c510ae00691d4871b17941c644298bc64cea064c0c927910fb621d845e87d31ba4372869087cf103c27b83e30c9d0f8633891f687bf123411d43d78e561f4a1e8d1d701210ed68e28e4c80370534247938b097e181c00d90ee875f12f425f86c907534dec87743a39bce0e860a39122834317841b3840f0c2e08ec1a18745092206840ed412d825a0b7c836403d807a43020f1c40f03c50cee1d2833a873f103c1b3833f0e9e15d48974367881e0d9a1c6c49304750e1e20893a6870b1c5c8a18d9287070d745904367892617a411d410f8826178433782cd235e043a0dec2bf0001043e08791bd03790d9628f850b1c3d0d8e2f090bc835b178433781ad082646ba1b0c22b236600421afd2af01210d765d08d9286b701e41acc489082208ea1aac74902a213a21a3c25f0c8d0d06279927909d90cfe2078281066d0cee8ec8090866f103c8d78fd504750cae0a081291add02460488ec8837b1d243084003800606f207ac00301e90c9e00192348643000c214431b800623b2188c003252d0bc60018d1081d3000c07442ef80062fc2070c00301c10b560018cbe859b000c7eb42c580060eba161c00321e10b0600184dc857f000c60f42bd80064ec215dc00322110ade00192f48567000c86942ad8006190a147c00324150a0e00188d68503000c3824273800645b2138c00321f909ae00190de84cb000c7e842618006223212bc003089909260018fb68477000c1f441b7800606da013c003004d08e63b4852a83ff139c02e4091812207fc102cbf7010502467698091040a07fc0e38749047626949be865109f24ca210fc24123f908160ff82019bce020c1198ebc83ff02446e541cd845a41e2087c0030cde3f5c8fd81cc812307b420a80b5005207fc7648e35012248fc9f08eb11da63af410c82011da902466f381ed1c6a3b240ff82051da63af476481ed1c6a07fc20a80b5005244ac76a89a50cc6364c048808d26fa13e48e18ecf0912059425e4091a2563b5401e8091247a048473a810f218211ec767840f1a1508166f382051d79085e328865d0c2a081e39e8d92840b000c2f6807900fe0814a098121029a39d48958ed5183e3ec47674205800601e411690791daa307c1024201840208163b08ece84030fb44148f4483ff105476483ed093e10620f9c513229907c638982f083db4d5c0538d7483cb10fc90b41ad800617847eb866f082601e460f81ad23f615d430890bd283e4eea0f1c7690bf5077e0b980d8839f12248ab41cd848e45720e3cdcb035f430c76641ad80061784209807b2626431a0c5c6990935062686a8e0a830b309461e878d187d060e3688bf8830307ac2d5902282ff08ec9944107831606340c481851469040621d843d21ce325207dc6cd1df103ae0008e4c81bb316c62c846918ad036e8aa832b0a6d035e227929881ab000c8908c1f0ff9034e47c80b28193000c0f681f3004d02063d4826480bb000c7cd940f0ef100965ca9023172d008e01181252101008e4278e74803f3d740fe8f0080330cec1c940118472379a001c011000601ac040400383fe00440698003019201741cf80810fb601ac2e483c88023000c064805d0022007c37680d30046036c00c808101aa01a41d0802506b6260c20a83a30fae406c2c6877f139219b441a87dd139a0c444b540d58192000c069805d00321f5c008801f0dda1c641d0839f006e24fc3b3845f004a11aa00cc0230022000c064805d003e1bb41f0801901a618441d083d7073e13e43d980d70886149c2918081000216cc322883308320e7c06a40d78006032402e801f0f6613e406b802300220f8400c80d30c220f5c1cf89c9139e020448d85b3000219144e2861d1ce644cc7c540db80060324008805d003e1bb41d080dc81af004400180c900ba007c37683a101b6035c06ec449120d036e06480251305035e15d80eb01b603741d1800301920174008801f0dda0e8406980d70fae406c04085b300461c643bf8037127e1bf407d826b020e0bf408085930d7249ba080c3590032000c064805d0efe279408089f8820f0d6400180c900ba1dfc50389f3020306341c640fb86b2036c1f080190006034c30880c900ba1dfc4b88973031a13246a2838c81d7004400180c900ba007c1d0839f01ba117c1d186ed01a6035c3eb901b003227644c389e1121227544b68359057636da06ec0c90006034c02e80d70fae057c008801f0dda1c641ef83a107ae0e7c2778767124e0a8449f40d78046004400180c900ba007c376858d07c2006406986110e321dfc1d0839f0f6602042d98249085a0d6c69e8053127e037437e836701ae117c26285230ebe110c42a8907130627143f482bb0c59035e00180c900ba007c3d9801101d602042d98249085a0d6c02980dd06ce16343bf89871212275c06b887e81d709c400180c900ba007c3d983df07ae057c22784f709f2008c00883e10032034c308839f01020d6c2d9824900a603742668f8526fa3e5a06ec0110b1a000c064805d0efe)) (q (ReplayFast.packedGroup 6 0x3cb40a083cf0bc201e47fa847b143d0e2608583891e2208bc70443898252042c1e791870712444c70643898252042c09d838900e237721c4c389098a04a400c85ed0177287c23f84810a2212a407980bb076b09dc0684389825204ec038812902160e2205dc511141e4444a0580bb08ae1b9c372911b10390e268868e0a82533b2c085c0b300f2042c09482bf076904a60858e350712392c0948e2687130b0c8e98e4c821716d41e783890aba02cc03c82bf00524f842f08ff508f60fcc6f391d31d1a0584093810a8b6b0e240598079057e4a9a1c4d2af079e178405980791fea11ec2da8e7507123b322dac2c31d9a4a5476743cf8b1e006405985b50b72024403c85e1057e099472d8e2b0253145409483ce8b77474c79e45b58b6a02cc03c82bf0b7300642dbd1c51e7916d600c929d1e7516ae4088d308b4f0a5c1c942b580520ad21c1c3990a620e0a2d2c1391bcd160e33885e11fea102c28586110e56160c24d843b1dd908be7a38f19045e41d22ccc6c10df1165626f91748b27091c30c458f80323ce227fc4ff21511616960857b0ef217ea020c0410182009a2b7c24125891556140903889931ccc24d44c1891e0b32044c02d00f244f4044805f0505114e3b287d087eb0d9c83790ac866f1e84592428985121b443a184c0862b1b349c2844883130914924416982ce05a2087c555021d031e166848d06c619c42ab855f26f1006619d8ecb067600642f0806f04e63d2482f84530a0e39241fa82cd091e3a2204ac5b31091006619d8f4721860cec00c8f4680af0d9c19b4019862a00642b78095241201cc33785e10c360cec6898d0f1dfa361c02b90d70336103c8578f49226613240639060812b0cec6a88189012a36fa0c4c33b1aa20b0c0c4456f862a15bc19d8585067600a415a8f2d028e0b0c765910d1e91132623e84a30992474218ac33b1e8e0c5419d8ecb06761ffc6c3431586764cac18a8e388033006419d8f468033006419d8ecb0676133c74482c320be3d222c5c22f1e31161676584cf1d1100662f690c3003105b60b6816f1d7e400498792c489cf18dc27392c68a174b04285458389363b1421f80268a173ae424d86990acd137681183a4894301a442444338f5a45c21d2d3ff0c910bee308818b8502062c3a7401980320bec1d280ad1c9638d49458d62874b0cec7244315a546469c73182c31c590c06659842d19310bee6d4801980320bec0548df285f70cec7a6426b86ba3b2a01cc1d90a822cfa00cc26b007202a400c405995ca2b842cd8ae680330b342f0841306760e942198f2d0a16160c05383c7043613742508d87062a01644cc93b515b60ae424c82ed17160bec1808309171e2e1c5ce82c7003112867c784a11b350c5610d807b1b0e016418a860f05021d3c35f8b948b070b342f0841300f6090c053861322e602242af82810a2e1d3a285c43306760e94338850b014e0f1c26e860d062a15ae02c8d86862b086c5ce821b1e5a0e649da8adb062a2e3a2b0c027018b10fc062450b8ce243a41218399014e055c1e382c317a214bc1ae8bdf1dd2510c77044338bc20cec1d2824527b2029c1e384dd005a43a4285928f17c2184c3a283430ca207540ed8433211a15042b08be717c616447c7450b848a029c04493d90bc2104c03d83a50a1646bc8b985fb0af60e3c140877889bb086c5be805909b9142e328833b0ad610ce19d84330a1500e613580390add13ee161877902de3ee400a811686970e6c1a5403989f602ac01c8d4c89f719cc2f083a50b06090419984fb0c221c5c6f690dd059913ee33980ab082617848d78ded09f64a2c6e544fb999e352c1c784fa8b0719cc2f08fd322e6157c2ab81cb0fd6160c409815d06662bdc57a85950b422bcc0c08ad28adf0cec6f5450f8ed2149427940599e9607f477e40398072509402c44eb85260a7c10e9364871f0b3407a858484d709ac19d838f09d600e47208e4f03fa0162275c56f0152376c7e68df089c3143c7a3438f89c213aa135c26b00a608ac19d83a50b1639246d4838f1c7e4a2c737438f80f210143398fd3011217843f5855f0aae15ec11d838f0a2e3e6a2c5c56f015237cc11580a9082601ec1d286731fa617848b9823b0abe155c38b847b0b060ccc2538dec8b07104c3398fd30bc215ec03d823b0fd645cc8a98037071d15ee1519023203d15be19d856b9e8e158619d850e8a2f17848748671237e1cac9ec91af0c26485c24b81568a1f4a2c76544a1a5163b92135c33b0a1e0cec275826b0ca208ac19d83a509ba02a42508df31fa6178416691730abe1fac386874f0ed202ac6a584fba5463552250c22b01520e9405584a084d70cec1d284fb04d6143e2878e611b5a02b46b3450f8a1602a40558d528a17365c0538e0889f713ac115841309ba02a46f986731fa617842fd91730abe4144381874f0f5e0ccc0ae80ab162a2c8c17c8d4e89d739246d480ad1ac5138626e80a90156353226ed32b1b0d09ae115833b074a1374270840509d601e4056922f1ad6048433985e104d513ae2028cd319aa36cc3398fd30bc217ec8b9855f0aae1c0c38b873f0d5e36d431f8daf072e11144e344e19b56399c01693d9056a38e473584e11c59137611583a5086602ac05484a1999e104c6ac86731fa617842fd9173059a157c2ab87170e7e11ec1c78d5d0942) (ReplayFast.packedGroup 6 0x1e400f82bf004203bc26f81fd0a9a44e420d83ef1e6208b478e40ef804202ec03c801f057e364c0948f5c804302ec00f93c304560d8c2a38079057e0e2200fc24f0176006400f8021048a03bc785837f1e06042c94a8f0c86ff4f646018f0e81df02ec01093d9048a093c03c90e701de042c0f640ef803e03bc77f430d8e8a185a077c0bb00424f6400f80ef1e060bee26f8420845f1c4c17640ef8a26145475d40218042007c0118d7e8043007c1d18efe803f03bc05d824f003e0914010810b27b200640488f3b1e7e137c44a41f38e8a1aba077c0ef0046362401180b50176007c010824f01de0914085830c81df093c00f802101760914077810b8bc201e4207823b092219bc8d783f481df02ec00f93d9045e132c07781f318e6042c21040ef899603bc7d0422f81760084161801f27b208bc26f933c845f364c9a18e8e83e7008c05d801f0042178403c840f047612441b38245049e012c9738a7b0afe1abc3a286150c664154272822e82530fbc2848418804304a40108f5323a63b32010c0bb003e4f6403c90e7004207b620585e10cde15e49fd4021a7b23bcc03c90e708f609142f08d930842194433290cb02763b4200fc01f004200640118d848043007c00c8f3b0176093c0f985e100f2103c11d849106ce07b400f801905f619bc8d7906f0c220e7c39b80211c8d0bee0f6801f0032391c6398f3e83e7007c09441ed8032007c0f68de7059a0b0c23d8f3b1d0e04d4a0441ed803e02ec0f680190b7500860f98d92803f008c01082c3003e0bea186c24f004636346ba85150842194418684de85f736241f58d6c8043008401180b48573414492d82ec8043093c01080bb00f2439c025844325ce102c011850b079a013c8f292d91d8a10ec0fa82c50936415434a808b0c664382010c0bb049e008c15c807921ce125c24c92e70816178482d866f0af241bc12e915d0c224eec176808d004213ea15cc8d10a560f342228c74804301e4873808d0ce2178430787370041007e011801f016908be1e69058834705d4973840b0b0218cc0ef401f804602ec03c90e70346012c22182b906fe0ae433880bb00f2439c0d1804b0886102c2f0850b031608bc05d85e1034601e4873804b0886142c20582b90ce2062c30b86510046086c00f83990a5e0bea1bfca7b0c6641542728c0085f708ac306808d0712153417d401f9dea485400f42fb95d22b7c56c8f9f0f3e3bda15cc023017601e487381a30096110c12785e105f605d407a830d200a0f3c1bf822b057233042a6913885f701e4873804b0886142c17d808b22b9110e205857927760ee43868d1c879f184c82392e886ff0e6410d83cf03fa3a3c6f38d931da23c7c1bf808d26710f3e1158399079e151c89c43cf8c221d3c35f808d15ca016456b8ad915ce1e8c794430d817601e4873840b004617843b484430afe015c39b86110d821f4426a8c0085f7012c03c90e708161784285858305f50ae60fe82b8845f185c11583cf0711068e05d81a30ce2194403c90e7092a108420d8f9f1de60fbc77541a38176093c20585e1235e01e487384970932125401181a30a8e41bc11786c70c2a08ac22b422f845e02ec03c90e7081617848d7824f0346432429c807921ce125420585e1092e0e9415484611dd908be05d807921ce126420585e1235e093c24b81a320de151c24a822f0d8e18541158388845f02ec011807921ce126420585e1235e093c24b81a320de34a486441a38176093c117840b0bc246bc03c90e7092a008c308915d04560c340d190c90e6e4ff422b83cf8a9a0ae2186c5e101761844090807921ce1254205824f0046008439b86cb08fe14bc1cc821b057207f426f8b91174a2e241868cf085733d540a38de6845f102c2f091af017601e48738497093211ec1278023045e184c974906f0d8e432429c864904a234a415c90571c9508be05d807921ce1254127802304560f3c2a3822f08af44e40fe913908ae3bd21e7c3cf0176102c2f091af00f2439c24a824f004618440d190c90e6e1b2c9fe821b011a2d4426584df08af4a547ae41a3881615fc2a281a307490f3e05d807921ce125423d840b049e008c2f0808d079e183c01087370d96115c23fd05b0af209747cd93ba88af086c5a884cb1de6128a010c40b235e12643a790c9133215fc2a2883f0c9200840508116879f02ec03c90e70456178424a824f0c22151c1178389a27207f400f91d31da10ae638b84a6851f0dec8b8422f8816178433791af0ab2154c0e3d0c921cd04962f0866f235e08ec14791bd06c5042e28c8e70817702dc011c10b014e071c0118efd0b160ae408580bb0982008c74481c7024a021a0e3c0231bd502ee05d8023045e3bf205dc0230bda00640e382b91bba461c7068e090276443405d42b980463b2a0e3c0230b1d043615f8f0123a63ac2011c10b014e042c08682b9038e01ec03891d30046049415f8e8c838f042c03d92a7057e071a15cc10d021601ec6e582b9057e37b48d38db885734c2c6e5410d8216130408682b91fb650dc04142b9898204246f6412980323cec98a91a0821b042c26081c682170f3c08582b90aba04a40598e8900524f8403c82bf1e5a3d240868f188573042c7a383890052042c22b847f02424efc15c447f879e17841c480791fea11ec50f812888af04a40858389056a))) (q (q (ReplayFast.packedGroup 6 0x7c15b815d066600ac2af940304721be414c81bf25d2074c09492ed0366023c0b588d11e5906fe015855f280606fc16f8256862f102c02283d7005601b482c81bb01d24c3a0d2c01f2806157c205804507ae00cc0e3860b0ce202cc099807b059a0e3c0bb81f10a5e0c140d242398fb608e43e942df881601141eb807d14da071a163c6710731095e03d804b0ac20b32077c0ef058d08b60069304838b43cc16781c483b702ec3e98d92838f01f40e34177808a102c31882570771042e306855503a9008602780208007007c0018177016e019c085860d22f207520bbc003016e019c00f916302ba00ac98b81770266076c022806920b2056407185e10816013c8d783990166146415782cb03aa08ac11641db8006007ca01840b0bc219c48d781db0e6e1cac43a80b7005601140338069262e076490f90590d5e007408041db8bc246da0dbc671003e500c05b802b0371000e0ae8002834701ac6f388cd185e062e5e58bbf05ee2f4a072c24f19c2430c69b40038bc2042c072860d003e000c05b802b041e4b340ed801d1fea01ac205921f0ce200cc0db818b034602ca0dbc0e50816007c00180b7041e0114035921f0c660f5c10480331e0e02ca072c00302160b7c81580b70166011403590590816487c00f820f259a08242f0807b056e14647de927907320ccc41f845d01ca0fd44669171036e0c5c0d2430396462c5417b8b06845b08b45978b2d1662166c27242df8006042c00f94030816178439b872b016e0114035921f20b202cc107840b235e0adc28c86af08b63ef20dcc40b00fa29b40dc40038216102c00f80030ce218340ea9039050207fe005801d03ad000e085800324c6000c00f810b016e00ac022806d088a102c2f081ff20721c0c32283ab0a6621220ffc01f016e00ac0858bad02ee04cc26581d48007007c05b8045005601b40858bad02ee04cc0ff86ad00b24b3414a829920ba102c2f091af0e6e500c39586af20161114059807b000645748668aed088204a4083845902f62b12001c5e1000610fc7fa41ff803e02dc5d6840b0bc246bc085873728061cac357802b02ee402c09981d9003a067c7fa8057087607fc40982b10f7e1be4325829504be02846498ac723da234477191271d3907fe222852b109105dea01840b00fa06e42aa807d0816178421590ef20ee0a0415c811705be07fc0bb864a837317848d787370e56432415c9360821705748b18671016e007c18186ad08da06e41cc810a8373011401587e1037201ac9c99059277a009a085c133088a379c1c4810b1639132e1158389888a0e2459c8b3b0b3e2b72240ca2d163e2c92236d1630ce20e6418186ad22c619c405b840b1b26132c240833301a618dc236448189020ccc23644cb8ce2178413285288613132c52e8c15061230ca181d16301661514199867107320b3429981f105fa3cb479b8ed9060515161998671058614cc22288cd166d147e3d087a718dd146620582df26050c0e5a58b0516220c0c6f3450da0a2496c80241298bc214ac4b78769014204a2284ce2521863e82236c46d271113ee65a84fb19721e8c63244fb8f3a1e6c3ca8c6289cb020c71244cb96662c3c1818b0285fb15cc57f8b0b05fa2c02254cc0f181a3042240c0450901080e56f8b4b16922d345a1820315f9120620586311fba0ee223fc40b08b212441dc863109ed11be7d9846d99162d7c5ad445789264cca221c40b0c6251041dc43f5a14e14a21c1c533073223340d2846f070639fc58843eb98ce4fa465c878718c50f5e37092de834b069479643a388164b9c41b439f984e0bfc6214389810637c21c0c3d7217e1f4a1bfc5190a1a3e82187c30f1876314a187c37f061e0c0c620437f982e0bf4611437da796097c32543778fb61d9485f41b38366379a17cc0850c95071636981c504390b7e1bd83770c9507167de81c4858f384c8618f92845b2cbc58d87a3166107b69e68cb719661e34630405980b207b42d08d2483db2d642ce8b5283672c4457882f9164106967988f370a1211ba0b5c5e1003a015a094c40b0c8a0eac27b4125917a22b4236885a821b0f341d9410b86262cf2047c08f178a0e0461482ff188903be0388e1f252a386205dd3eb0366332c0b5879518e1023e1be8fff1789008693c90fb20b1007e00f80191e7202ec03c85e10816439c07782bf0916008433785792776407c0858124804302ec077807921ce12342f092b1004209140a8874926de008e01182f300460a541b4902506a1008e1a7834d058e4092010c023016a007c77e80ef003e3cb4011856b0436023c9e1802104d60e645bd408f817601e487385e101de4ac40f8801f1e5a008c2b5821b011e1a6c3558d3919ea341c2b3854d05be2e32047c0bb00f2439c2f080ef256207c400f8f2d004615ac10d810d017603bc2f092b1003e008c2b5821b079a012c03c804f241e479456d81a5277a023c013410d879a4b9c20580790bc2483c5c58fef06122e72085c2a1053e2f1a077c023003e361c00f84e0804308b478c401f8032008400f80bb00f20afc2db4021817601e400f82bf049e178420590e70916008433781ed235e0af41b14021804202ec03c810d003d008605d801f0046008403c82bf1b16474c6ba40218176007c01085e1031219449ec8079057e364c20d842107de147c76740218176) (ReplayFast.packedGroup 6 0x439a073c01f0006090402680851d7e102c02283d700564bc42b782af01ce038c82940e7803e013404280030056090497884451d7e102c02283d70ade0abc08083e10a5e2124042801f000609040ea810107c22334297804d00564bc4205804507ae500c2f080e708b606d47d38733251e4b4c069863701de1c54284832905d220f45a14101803e000c120808507c205aa060c5e10e660b9c22b4085809a021400f840b008a0f5c2f080c1036606940628ff4810b007c026800304824f5c20585e1010a040410781bb13720e6c1b7836d0c9e4c0c0598209041e011416a82550765040600f800304824f5c2af8085176a0134015840b0bc20404152829506de0dac3278045088a03fc03683ab01c1040600f800304820134015936527ae157c0428bb50a5e102c02283d70c9a0e6c92082d1003a439c0809217087610dc42441018d4a3fac5dc4085803e000c120804d010a07240dd810102ee425c09441778e660b9c1a44101803e06ec20585e102021ccc304915305f204a2080c01f048206ec0e48349212e06e2062c0790165030653a82b70165021600f800304824f5c2979403009a157c01582df081601141eb85e126ca3f7c0df8085054a03143998609242e407c6c98fed21ce040421b80c0818b007c0018241009a4f5ca01855f00560b7c7ef8085054a06fc297804522e606140bb80c5069105de205801f000609049eb90e7009a45cc0bb82a51fbe00ac9b2804507ae500c2f0837105ce193c90b8101086e038629780c181fe2122042c01f2806157c01582df037e09049b2840b008a0f5c2f080e10e6618248a992172796192c15780c105e606dc04282bb257506de2f080a706f9038600f94030abe00ac16f81bf04824f5c297804522e606dc0c281c1018a03a422280e1109106fe022802b0482102c14a924104f6007416d81b721ce1ccc24d843b20a506e68738713025106160c28d92836f09040e98349003a0bcc38990e6811311740608222809b007c00182412806178402680890c26185c01987450e6606e40db845909223bb47fa821d03fd06e62f0801f0482185c39987450c2600cca01829b0d5e12440a241b58bc246bc30c80e58e8a2ffa044c04d003e022407281b4836f0e8c35741b5836602c2044c01f011202d40d9d2e7071d069624883ac83470b3c2b7418b82aa0d320b5d0331fe20752033c79b0a3d0136026801f000609049eb80b721d2048419e91730ca223346c9842109c2062a026c01f000609049eb852902d6007c00182410bc2019c309861700661ccc02681458bc23fd4166810d80f202c2033c00302d60514033810d0e66069424d410d82d6051403383e5003e000c12080b500960434352843f0576068c1a4410d8006007c120816b028a019c05a804b07ca102c24d871306920aec9de810c834704541794067803e000c12093d702d617847fa807900cd05ae00f80030482500c2f0807d27aa439c1d184970932039486492170619051600f800304824f5c2f0816b0c26185c01987450e6605140d190e7009b126c34f843b079a41640049189009a207c13d90f303cd068e005801d133a075c879917082d7007c001824127ae102c2f0816b0e6601d430484eb235e068c90b90e7034b10ec60080b482d7007c001824127ae45cc0c290e70abe02d40b580ef20661bd41a482950e260bca0d1d2591fd90616005801d036a217a0bdc18502f5062e6cc84ff1b2d06160c28b590f4a2c8a0c2c7a7066d05ee5a48b470f462c820a2d033211a075208ac373260503be46083ea80cf03bca10823f21863722001c01f000643a403382c302ad019e001801f00ce29d4874807921ce00b412194030816178428b8157073214bc16f8499022a157c1e7928f02161b2c0d14067803e019c2af800321d2500c04480b525ce05120b5c63727563e6a0a2c1c702ad019e001807921ce007c12190e9081617849478613050219c4085874f207243cc7f886b1231220fc221806682272f445de82f71791019e2f086130ce20e6400f81a7003217b430d80b502ae044c13290550a5e18cc6f381450316019c6c981850616317a0a2c145118a1e943c58bdb18560bfc6234145828a0e7c1ae8500828b2f5c5e682f71785019e0c58067028a14d42c88551104215c20a2cc4f05fe30da033cc5105fe30e2001c067058e000a094c40b008a0f5c0158a6d004e0794873400380ce17842058b751262007c001855f207e02dc022802b280605741cc81ef072602cc0df8293041e0b4c0e9806d088a04a40b5852b02f641540a287af264219120a2c15d06661f443208b5503f104a600f80b3081601141eb855f280606dc86481d10252114a033c0b7008a007c01580030abe500c03382850532111416f815b026622a4062c2bb018a439a047c0c3028a1d941c04067816e007c01580030abe500c033867105be056c58681a480cf102c05b804507ae007c01580030abe1784199815d016601ec15b8519011e487c82c83170aca019ca1f884d036614cc1bf8b2a8367007ca0182390e56040490b408f8166057419980b70006023c7ef85e10a32007c15b840b008a0f5c015855f28060b7c166838f0a1a3e6c1c1408f816e007c05982b700f60574199802b0006157ca0185e1011e183c0dc900b067e0c142958f2d11a206ca047c0b7000601ac2f080b30a32)) (q (ReplayFast.packedGroup 6 0x38147c0847d09fa052425240398032000c042804d003e032401c90e9067a0e6201cc0190006021402680390e920e640644025804a0a5c06940e1838a2e52069c19f21b1032600f80c9005a044c121810100f20afc00c8003010a0134207838d21d21fcc0ea82c301c2029c0c580d281c3040406485e1081e01e415f801f005a044c87482c3106e034e06981568193040400c8003010a013400f80390e920afc072807b01c249641e1892112fe26c430687a3135900e6080840f022600640018085009a007c2f080b7005602cc03d803f030a082c79f8039019203d416684910412083c042806b02160684074410ba216337c8898cfc81d3077c357902d26750326104820f007e082c0c2807b0056103c2f091af261e05cc0ef806b108e150481a864101d21a5c35184f70e9e09048ae4039881e00e4306810b03aa43341618343019220f45714039967e00e42a081d7048215520d1c6970d461d3a0d0c60d0d2e1d142d880e517c22f9c2c88be283170a6c155821c830b41ac81586bf0ade03d43a74175990a31643c681108227178400c8003010a0134304801f0aae157c080805700f605dc05940ef81ca044c6f340418082485a042c24f1a590136001801f0bc20404207804d010a19c43b48b750bf64f2c322928f06c60f8430c85410b0e1a8c176868f0d7a07640ae802b07960312042c04d003e1784077801f010a01340808175007e0e3c105829b073505d600f804d0202103c00181850bc218541208af909b903be30b824107310136080840f0006178402686710ed217ec308404d8202068403d82bf010a007c0c5817500060b3427385330786364c077804c8343007c2f08175251e02ca0c5c5e10c2205d60808003003e00640ba8d0d071d05d60808175030b1944059801f0abe155c20780030032178403c82bf04760d9c24881a519de34bc2d58cfc82ef178403c805682eb0064001801f0202103c2f091af034a08ec0708fdf10cd0216042801f020205d403d82bf000600640bb8651071e34bc8858d350a2610820bbc01f0abe155c080817500f6178402b4175803e17840ba928f016105d600f8101081e17840588079047620dc0d2416d9bf2430c7b7414584564ed41998059022904a65ca811581063812086c29908ca088a020c02b041e06ec020930e8203000c00c85b71e7103be81983c31fe23f9c87f40e7810637a2072cde71bd208cc78b40e19efe3e242ca8e5e810b007c2f08084818b0c246f34085a51e02da026c111009a4fa4911404d9912321c3c08c84803b3cb47b792951e61000e00f8003003a00dc205857927761c0c33785e1203e46bc2ad9403009a09a43b481dd0b9a433c35f91df1a0a1aba026c66f081617842bc901f277646bc2ad905b280645c42198bc10f5e11c41bb821103ba116c231401d800619bc2f0801f0ab61842001c003003a425c15f401d806e0134001801f003a031c9e1824301650076205801d008a0f5c00f8003280617840428398809b425c02640c1852e0e92044d25309750136044840b003a01141eb801f00061574a0185e11fde3fd4246848b1d36485c1b1928f0c2e07c4298804d0456379c298830f02a60bf473c808306ca374c2828dd88113102c00e804507ae007c00194030bc20216226923f0abe3a6c225401d8006007406082be809b1b44745402196ea0df200ec021009a007c14e82a5018a090c00e869901c1007600e80888043007c02680c50486000c1b185e10aba0084149829f0066093c6708a7d043a184469c812b010a12c402c4021803e013406282430006008436980850916038623083cd23ca02c2042c01f04860212010c01f009a031400185e10486007420580890e8618441e680e121f600840588f2b1fe5038634c829904fa11848ef83b28113007c121800328060222062c01f0006178400e94030816184c30b80331fde030603d810c803b0a9c00e40899d36021616680b0809b007c2af800328060134153829d1d360512026c01f0abe000ca01801d076e051200ec40b0bc20aac973825f2371000e00f9403081617840018241009a00ac02283d7010a0f8497880c50a6600740d1839b06de0db45ba80c1268211fc0f9401d803e0f84299802b04824bc4205804507ae500c00e8773018202243578459246d0226120827f0e8a0d241b99340803b007c1f08533003a083c015824125e23afc205804507ae500c157845d04d203843a287330d5e124404440e1a5a6503430c401d803e00ac12092f11d7e102c02283d70ade43340eb801d01a6102c02283d7016605d40b982af214e117482940d384824bc40d090e8818b178400f8003010a031407281a307c22334297804d00a6102ca1c80e101de0db406940e5a1d20cf494740e183460f8412081a70bc20754866903320ba0c7c19a928f25a6186408e9089107a080a062c003010a013407380e1008a102c035921f20b2039421d90e7059a0312072c01f00560904978840b008a0f5ca0181b50c66039400f802b04824bc4205804507ae178494780b301a605b408a818a81c3007c00180e7010a0a54152810107c20134094844501c104a600f82410056075c00e82a50bc2118421d8ff481cf000c042804d01ce03be00f802b04824bc4205804507ae4c3c10794030bc201ac90f90590042116c0da863301a601e49ea928f0992) (ReplayFast.packedGroup 6 0x125411d41c18af2102c8458ca508c105ae20781d6826b05ac6be8d7302c235a2093c1351b2a35ec0938d70826b04d41958d7680371054148801b23ba07240e081d91ada0534247841500064f843a48245255a4e2c6c8800d001202d48b481190676363405193f51b0a479408d8d22838310541488de7003647740e481d91ada05348748d7f04ee123c14481c11ae9076600d91271ae9072600d8d89082a0724000801b253a358a0e4c01b1b12006c20a8003044e36420ddd1271ad9006e20a801b0521046e1dc85af0765006e00d84150006074c20c850323ae3b3a03ac23b0916112434b86cd218d006e20a80b503b24774244841500060d6c20881bb1daa146c8939111266a3a442278121003605c408d852300ea13da0ddc3f107a207648ee83f101ee475c01b92e707e207246f3841b202a4b8c32d900f1b263b4475881bb04864e8a0ecc41503b200040ee8ecd21d6392a0eec41500024a740ee41d9882a000c0ec8f5907e2475c76641dd821238d20ecc4150006089c0848ed483af1da433a864483a70fc41f78f6083a347146e941c9a5560d520e3c1212669071607b80d0838303f40e041c387320d7454741c18272146c0798a2914e2053425b808d14ee292c189830714d20bac53341bf8c720ee20ddc40d009601ec15e8459019e47920dccaa30f062a920dbd0b3076244d20dac0f91da504d60a081351ce9068624e8415034106ce4448461092e04620d6c4150ca2198c01a41a18a2a127a0adc3f302b505ae0b4816a833f1c440cf40db85da1c4406d419f8e2608ea0cec33b1e75062e12680ee830b4aa4725415b87e2394a087c2531bc500d60878035238a3d3203bc4bf146a01ce3a085a4807708ac91e4035821e50c401a8d93238a01cc7658f47000239248758d87000239241fe803b1d12121c03b8f18807701140148ecb0002392491e822b00763d2c8c38f4f02b63bf483c8f1882b7461c014815b029100ee079816707fa141c6878d130a924d6c8888f4f089e114422a840b25620ee487b8099033211e42eb8f190ada00ec1ab9405033a12141f44073a38a4c9c76540358002043c94a8e4907fa01cc23e803507a906061298f1a82db19840b641739eaa461c7ac416d9be2461c3c24145829a123c8ad8145097d05ae6b081631abd056e91f814d25fe03fc14a928d0de20b4497c90b9107e1f4a0a4c2131b89051639c83a880a30a8414f8051050504ce1df8605243e445c16a412d8fb60dbc3e84129887610f408e4117827247a208ac5cb11be1752089c7d30a61043e7a4810f1ebe3d7495480ea821f3d24767810f1b1643ac075410f9ebe0cec79e91871ec2105c767410d86721f6a085c1370276385a080d43906d63d6a07dd4170eea1c3411d40f5890e04b2077c54b17dd03969e681ed01ca1e943c98cc881cb07b49e68c6d0f1631a2070c0e101ca3d2a074c3e3091a122c90b861081cf326464e87811935039632c8f4e81c3137c32e8f6681b708bc802807d047503563ce8d9281a702ec6c940cba68e1432064c3d927f502c60d6810e813f053c06d40978f32032a047cfdf02d5021637080fa803b420c00e4075a09e0352026c557085100e62a98cf8804b00cc7b6401f8a720e2a00cc3db0c79000e00c8003003e0074904802501ca039a012c01d003e156c266401d803e00e4338801d022601d200ec0390032000c042804d003a1ebc39f8671003e178420989990bf619142a08025005647c41c94025800600e400c8085009a00743d785e10ce2104c00f85fb28020ac439e83c701c23e048618e04803b007c04780190006021401c86710bc2104c026873f003a009439582b92802039404f873d078604548e381c302da05741998096813f009400c8003010a013401c87371fd1025e59683030b362cc2012c01d004a025c00f80390ce2178400c8003010a013439f940101ca1cf408a802b167e15040a281d6812f00640018085009a00e439f85e1003e19c400e940101ca00941e38128811f007c01c8671003a01d62f094010165009600e80190006021402680390e7e19c400f85e10f5200940158075082619142a086ad03b101d600f801d004a00ac00c8003010a013401c87a90ce21cdc82286f903b20a5c14a8541068d01069c18b2c804b00640018085009a00e43d487bf0bc2007c338801d28021cfc39e87170162104c4cc93cb0c8a44ec41f85871bce1ab421582cd078e0094145815b02662c3c58182f71635009675c80a1022e04840128e0121863dd2012cf3b012e430c701401d8032000c042804d00721cfc39e801f003a01e4874802503020104686808f016a017c03a8248811f43a403c86710bc2104c3248075013e092203ac5570ce2023c0ab4041a00e009600f8003007219c400c8085009a01d4307873f008203241e18024819300640018f3e8083000c2f080390ce20064042804d0f5217ec1ec801f0e561b6c90b81e30c1e1cdc39f873d0d5a08b408686f8803b178400180390ce20064042804d0c1e007c395873f003a0724059807b082626648d7883f00820f1c077401d80060f0c00c8003010a013438b80390e7a007c2f0867103c61cfc00e80c900ea183c012801900060214026871700721cf42f0867103c61cfc00e80c90c1e034c151902301ca2f945be859717c5034e30786ad107e03ba064cf791f06)))) (q (q (q (ReplayFast.packedGroup 6 0x65a133d31104ce0a9484e41c98806072213ecde700221c742fe427b812602ba135c2051da5071613b81c484d3096454f842d15690966328842f1531095e288939e84ab3d5c8768f1a8447100c1114177843205da064c3e30191093e2a993c6849302b4001423f830e44ea11ccfd3000508be1718002843319cc00141b580fa04ac6d380790246370c03d81671b4900e601c8fce8207040c6e541aba0de3f3a0c3c4050005046e0c08133023606d494080b501fa053430d80f31b02094c1318a270356059c0c38d8b0a4229920e6c36b0b4d06d608d810883570ffc1298098822f03cc08b411b815a00a408d819d03e207449f081cd0405046e0ce821903a100ee0d5803b1c9e00ec08880ad247e379c6b1811b1ca243a40a691271c4d046e2a4935b02364cda01dc03b036a00ec91f802d0c3604240a6923d21d208ac13180fd1bce03cc09c935b1e42289a084d127250235b201dc0ad007643a40a681fc807700b489381090076075a0fed12703ad06ae0d58e4f1c8208bc05a821b1ac603e40fe854d01fa290c5248239020a29146f386cd0e9209142179390845f02b408841ab845e06ac0dad0eb1b1906ae0d5823f21d60ffc0da93e102a200348938d6d0eaa44646c041b58472379a0d5c23f020a086c0da81ab046343ac6c741b58a9a03f41188d8f036a07f45244231846231cc6c0423fa1d635fa117c22f015a00a49f08203033a08e60798139076908be05681d3005206740f883610357194c3b541339bda060405981ab026602ba0f5c9ad01f632720a4c51d25a104ce6d481eb047207ac11792210aee00ac0a492990782186c03781331f521a942458d82826710044ef8d930a3a01bc2bb861b0a4204cc72a85ad04c6378c2f5825305021c2c25442358a4e48e2117c1eb078237a411a86811b2608bc1fb8dee845f364c28e861b0a42098c6f1825317f907ae0f58da8845b24ec11741eb8056186c116929924420e740f5806f058907ae1de84010762488430d806f03d508b61168de8845f0e7416281eb89121cec17893af052e0a8c0f59311235506ae05780b3030236a40d5822f04730f0433e8e5507fe37bc0b38507046a100494c89df089e364c3ac84d2846b39546f7905f1bd108be1ff81ab078237cc6ed822f08024a6491089df089e15b46c986550a3a153c2ec80f30bee18943c08474845f37a482f8edb1bdd06ae6d4822d035637a40799299089e11cc27c851d07f219fc6c941ab845a37a491083bd0ada37c40828df31bb61f7c07985d90ca62a6c0d58e2118ed08b68348df08453148427441ab8bf230c40d585a2844f03cc112c139141e0344002822505fe08a2111c5211f920c6c27440eb9f9213a4364900d01d500f6764803d1d9d085e6c2905f1b1503ae07584ee8037006c2b5420f803609aa105c01b0da9082600d93308407006c79641ff803638420fcc01b1b9d07c600d8f4c83db006c7a741e780363d1a0f1c01b1a29077e00d8f4883bb006c77441d980363a820ebc01b1d11074e00d8f4a83a3006c78c41ad80363ce20d0c01b1af1067600d8efc82eb006c73441118036392206ec0dd02221e4c0ba41818122060471a8185a50235d20c0c0ad1b9505b600d8d8682b7006c6f541338812122411d411b86320c740e2410980363d2c9ad8f4c81d72ca427640919d96006e07581330236024420a80030036394c084851b06764d347a14133a68a04cc0d79345238a04cc1f880eb1d9e336c20f8d928267006c09980a7003604cc0ad851b02364d34986415b8266006c0538dca82674d140488e3482371054075800302363d9c08d813302b6105407580030212444c7ac415b823604240ad841501d6000c0e991d682b7046c07581330212336c28d82fa8267006c099811b082a03ac00180a71be904ce08d841501d6000c0ee411ba68a075c1f8841a8123024420a80eb00064abc76a4091a55e006c099802b012603ac20a8091008a02cc874824302b6156c109814903aa0b2c8bd80ff23fa4b0c071811a82b70fcc0eb841a821b1cfc0864133a55e04cc081ceb102063af2099c0eb082a06040018133238a3bc2099c01b01d6061420a9175030202440ad83bf0126000c7588ecf0a06098c0998ebd07b6094c5fe852b02da085a0c2c1d1030303ac20a80031daa45d404884090036056c3028459008a03ac12783d70cba3ac475e8d9304a64c740b6c22b2209056e8ba81d70213105407580031da903ae0758109082a00049578e5082133b4c075c0eb082a01fca1840eb82da056c0c08415021203ac0d68a588303006c0538e3482e7123c0ec415b821206b48ba410982b610540ef8185000204242c6801b033a05cc725804508120efc32b8ff30ada060412c415b882a077c0c28001003602448c38ecd1daa056c32b923a830b105400081df034204240ef8415000206147aa41a19d9a068471a8ed107e6198420e41df83be05b419d81e3247e079c20a80010036391c7218e41230e176c25a41e780f209cc00d942b0456175c377801b06be461c9578ed083c701e413985d703c61054000833b0036379c7238e43230e08d437784b483c701e413985d71bce4abc0f141e5a24e3a3a0f1c01b01223af48c3823513b505b620a8001261a36a41f9801b02da106a0efd287082a00040eeced502b6475a0ecc14d097d075e32d8ed08393) (ReplayFast.packedGroup 6 0x8ec1888075218e122c07490db1f522a2a030c8a1036a236a027c093000a08642f087490c22013c032806080df09b41378293053a0d2a032c5e10006101410c91af006e01bc8de823a80c3178410c92490482000c3a48611080a4b042fd857b0ef2149c942806100d201940c78339021a40ec36086f90476159c14c80b4831f12fc2618c81086e112204cc77901920a8c811404f8bc20864924824100061d24308918725320ef4910804f07f24a142bf85670d32460423093f3047d00d604c8133006a02640144035813200d4085c8b9005643ac6ad4035813200d4015810b00e202640158df4806b00d404c8139005601c46fa4141805609f47b04035813200d40a084010806059645c80b8806b0264002802b028200d4290938b117237fa01ac8b90132050401580931bfe02e40a78034828300ac45c81fe813305940c780050bc2000c03e84050476123c23d82c30132050450f4099800a065c04c8d9f12164cd204cc50702ce02620cbc249000902661fe8219013213441288757047d063e002819702ca063c2888de701fa1784001807d080a08ec24784970586086412293d922e603cc296919f1551063e2f0800300fa101411d848f058606ec6c4416582ca0014161818e82cb00142f0800300fa101411d848f058605920cbc0050bc2000c03e84050476123c1618195056a379a0cac165031f09fc8618dee82cb3d4c9d98dec82bf3a647a88f30829304ec0918ea6827f111451840ed82463aba05cc02b0172387206bc0ed032a035a094ceaf1ea23e8a08ec02b0212371c7d88e1c821f05840b38eaa821304dc0918dc6820b10141cc81ef25ee19e43b48525235213c4279843b1e6a41ea081c39925ee206a06bca3f16d6063c56440d19f923b5c11440bf8a4212244f89230816b50bc29e409f885a28ea022c521023500d61de929927ee222488e81b2800b0344002802b00524a046c84029805602b40f64005806a00a400280d101e603f402294290a4219dc9fc8109081e122429088e500de09cc2f38037029a0aac7e48229224a1b240b284391fca108c2b48d93013e0cbc28e8a7114aa2ac480881b11e09011601a802901a201bc0028093021209cc0a68045016a14841534045829a03f42078489016a14847e48229233a1d0436486f3201a312427681bf079100d6014810900520344a1480050126053401a8045080a0eec0e0908b27ee04a49b581b2808b32a480a8216806b00d46f38139032e4cd46c5403584620344002923f020a48fc07e80f328522f6454d842d02e62ac43a081028053034405680d1000a07c401a806f04e6179c2eb8489081e078c014803701e6449c0eb814d247a08ac02281d3230e06b48998aa71f8241fc8e8815f09f209442b6844f25f2046423c83e706ea02fc06186e304c2414410682710e6a4e542e640458a9205241c285fc806b077c283800501e6417c8939111035a075c227840b008a461c95883b903a60524315803481a3024c05788b9000a03440ad8521005637d40ad811b1be203cc0a48d930cf2501c1fc8de881a322e46f7850702b6417c06b91108173417c7034005917200ac0028df5005607b487580ad1b21001645c810f000a4a041574005827e22e4087844504ae144405681fb01e604ec951934b141e128c06881df0e2e1c7405c800508f609d4101814b03a23f1408e8a3106a60b74906822b234504fe45c810f21d604ec2228d8f02da14448d392a309460a241e98266821f37b4079810f0a22056c951934b08e6128c6f7871b089e11ec09f41bba5263d4a09fc525214504ce01590eb1b21046e1e08a0a820714746c940b3a3ce0762015c1330166024c08d818100fe040c940861b012233ec6ba8ecd005604fc76890691d920ef4910929904c63af4129822c827f024433e855b08d60802099c0b3012609ac0c0411b8236186c0498263016612740488ebd04a611140998ec917f60f048348ed0826702441de8bfa82370614059c0b32502024c45c8133023604fc05681ba827f07f408dc0b3012622e40999281055e02cc0498133044e046c0a690e881671444940813f04aa0a4405680b2827f186c0498263093a1114059813f0416094c05680fd01e6298a105c13f01664a040568d80827f089c05980932502082c0e8816d01e6177415a82251bcd043e24e813f088d02ce24e8445021e186c049826301661444603842d17f5043e889810e83f707ec0eb42af9b1202b40f34291a60235b212ad30103ad089e12a82272502363c12bc0ad03e1089e12a8257044e02b412a8257044e127403f8093023601bc94082911b1606ec155c521247e0534153c14504450a4624e807f0126046c91f8de704fb04e40cb4227893a01fc049811b247e379c2ec820b044e074212bc2552502095c13e80ad1b1109f609d85112602095412b84452502421413e80ad051314446c58d6d01fa4f540798de715521c742928751155d09f62ec85112602095c94080ad04cf11146b680fd1afe03cc2a78a31029609f212bc4450c36024c0f38511260204ec0eb82571bce052c131820b15f509560498255093a04cc09b825501261274038813284ab50c4049844504aa04cc6f9851101e609fc6f78267021e301c21885250ac63022133c61b04ce2aa421885250ac62aaa12ad11304a9035e06b8de8850b0f048b7427f8276)) (q (ReplayFast.packedGroup 6 0x242005c003080a08642f0810d0b0a09048b94005801604cc0098035000a048400580710056449c6e34013801600a2002c00b006a00ac0098021015a03f4002814900710016015800b000a004c01a8021015a03cc07e8093003e00b40bc810f144603b428e809f147d0086015912703b1004e002800b006a004c010802d00563d642678e90807303cc09f402d8806122400f852101d5008601a800b00260014015809302f2043c010801f005a19f401c874924c60e641ae8ac316da03b43738130807300b4009803907b2109201cc013005a19f400f8043251200e40158041023a0f942558129021203ec2374043805a004c21884c2807300b400983e30c024b52016c013003e00ac0878039005a015c0208043080212cc02880b880af004c00f802b021e12b408e80518252042428e8ac88087004c25e8427008300ac087823b02122262016c0390216004c308802d0d9a403494c8164805b004c00f802b021e509c9d480fb023a00b409440398026007c015810f282e050408e815f02521d24016c10915962b443c18ace804320f42228ac4803f19fc39e8527097e063c8a84013805602cc0ff400b800a17840018405001601e411d8219235e00d4049801309120e5c222802102ae09149ec8239015a45cc36380fd005a00e4149829d053e1bdc00f825f047d00b610c9173000602b411c85e1080a01e411d91af003a007c322805f005a13ac0d24021800a17840018405001601e411d8013091211141cb8367043246bc01a8093015a03f4010804100a2010c40c86bf05261d3c12281aa8087000c05690e90bc201e41cb8367080a08ec24482190126007c11f93cb0c8a01642bc825f054a41f449380430ba9014600180510083000c10c85e127b247e4292876902d604142d987d88043000c05680fd21d2178420280790476122422283670432010400e8057003e191402f8239048a00841ae90391515017e36385390acd007e26b801e80af000c028c0ad21d203f42f0821922e6184412290db020a0d745454041800602b420282190bc24f648fc85250ed204141e48645032e1f642bf87370df20a4c0bb4013800a17840018405001601e411d8219006a004c020804f02ae09149ec82390a5a03242d4822e809f1784001840500f208ec10c804e8083002c0028003080a004c05680fd0bc201e411d82190126010422280510a5a032405a822f0b660fb44244051812600140058013000602b407e804127b201440058005000602b401a805680a3024c002800b0026000c20280ad01fa01042f08079047611ec0b040418bc2000c2028079047608642458075019202d422f8041062212bc04a822e8083000c0568079043217848b9861101160142009c0050bc2000c202800b00f208ec10c8035008211140098157048a4f6411c80ad22e614b400e80c9021a03f4030401380821114049803502f200142f08003080a002c03c823b043243a4056850b01fa086c11c8611048a0a0424d90430026015e87581268027059c3df92670025010600285e100061014005807904760864020804f896202348b94041800a002c12480fd0bc2000c2028079006a01d400e8041062201941e4822e8083178410c818900ea000c2028079047643a406480cb0c2214e42b390db0d9a130c21680c4803f138c4244013820e288c06b8ac28017024c002804f006a055441e8191032a007c0578003043217841e091870082017c308815910321afc14982150b9e15d402b8013001601b202fc003080a08642f085592052030437b4041800610141e0811b0bc208648d788a504760d9c1cb82c109aa19142ba804100b208e42ea81e100c6017c1098ec709020a0c0f9835c80b317840018405043246bc823860f20de00849964041800610142f08219235e184483782a105260a7403780ff072a0d74240401f84f601a40028093006a06440ca801d009e20f40aa8219003e08e4020822f03c201ac0bd80591d5a133c7d04041800a013c01a8155107a06440498195003a007c11c80690006101410c85e1085a229411d82c109aa08fc9e586452532161c0d1824120e601040f24069800a024c01a8191032a0074027883d02aa08642f08611015e007e2228003080a08642f0801f045e0fe403485fb1092138c092401f880a10b4452823b058213543229299003d065600184050a4a065400191f90a4a1da40cb873f0e6e178410c80af0ed2149420283f91ec6041435487d90df20a644288f76832f000c20285e10432191430887d70fa216a41698598832b0a140574167958a01645d54161812600d40bc8445158a05840b38a1f1d4506460278194824b22a411d410d8bf615ec8b8404f809e09ea028c5e10006101410c91af047601448de40b587760a32032c003080a08642f0823b062203242578061a64208ba027c0050006086401a8093009e011415f852110c201840a9810309d201d4068926306ba04944c4819110e1018600182190bc21d2492490f90c22090418a404f800a17840018405043200d40498179009e054c032807507320d74030823b016a046c1889173116a184205ac48b08be123400184050432178400e80990c2212b425784a1045d026604c85fa80eb000c1b1873d0a4e063a032c153012605e42f08003080a08648d79299077a48841fc93e7250a15fc1cc835d00c2) (ReplayFast.packedGroup 6 0x2bc01dc0b90076003c00240a38d2a4e1a050c299054a0aa41908340813f067c1794097885e0fea049c131060102465ea8101176d022e03d84070475017e02f8d4d117235d202fc10b00be35d2042c235028901e628880f3155101d603d81c90c760e1a02bc4030912015c02c406d8806122402c83bb00af015c022806c80df122420188e51f9210d4892406d924e02fc1528776806b00d40ad406b86d20c8c06d4069810e077200cc40700f60f8c00c805109ed0096203807b004a12ea02fc0a9010d013e80b800f015d010652a8a5308d2296a01cc14f01b500ae203849502e2143a011c40700f603ea00dc01b03ae000c00780a70046024407880cc804701a40d0402180a603f200dc04100060534874811b0121000e0018038801b10441c640038006179435186950d4e1a9434e800f00f21234159835b080e080c12291b302a20034015809100d6077a001c00f00f200e40108203048a46cc91f81510e920034004801b000601b49d0805e80370f641ed92c30056008a001c0390042080c12291b30012003400780a70e92054491f92290006013c01692fd271645543aa85e3217202849fa801b0bfe1b342b3806f00ea1a4c8008085019e0f12042d0e5012205b43ff81ac80eb1d2414d839104f241ba037c74902a248fc12283510d42044a00dc2030e92000c30c806f06a21a840c186d1050e0a5c29892b300360f349d78b81171e45dc5ce8097173501be3e78530809f080c3a4804f240e017e02f834f069a1b445b1405fa4ba0bcc1b980a4809f080c3a4802280730084020402b8476028c08c40218152003e00785e1030e008401c8265005a00ac0598f31254603b2015c02b001e061c2f08039005a099404692a3021900ae00785e10072061c03c823b092e12640168219235e021404f806f0196051c01580748073008400780790bc2021401c827300be013c062405f81ae02cc94580ec809f02140858105001e008401c80790bc209cc0ab90e904b603aa01cc021010a017c027803921d2436c07581791bce04e413b8abf01fa47ac09a403980be013c0bc8021001e08642f080850472500405a80fd01d6045c06b81071e6203c401c404f8042003c027815680bf008473a80b3011603d40494021801e178410c8245031245cc38b802100be038400782190bc20624945810c8043003c10c824522e61d1411c818700f2178411d91af04ca29cc8648539004103860078245043245cc38b85e10312061c03c823b08f6021406580e10276129a02fc05f013d003e00780b8810b003c0568084816b08642f0824504864e7486d8610810b000c05a4075838a01d203fc07900f6030202fce75090604bc73a400f80c204fc03e8401023a0314084803700fe01e40a0810d27c205443a4805f0012003c09e867d077632f41278619010a0eca0a0c0c502664a2c085413f818a04cc3ff810a823b379c0628139012b04cc99a810a80ff04cc1228061018a042c03f809500fa10041dd813f023a043209fc3bb0802042c06289df01fa03e41ae83991511025608587ff018901fe085807f01fe02540cd822b285901fe12180ea80770184099810b018a4a2c008c133021601fc0c0810d007604fc00880ea827f03e491f8133027e10041dd89df07320d7407e8a88827f4d5403e413d80760432008c07f030204342ec813d1b26149c00893530e2e05cc09f4011802208d409fd127020904f62a7865523760252099c0ad00c10476288811c825f04bc2534131885e10c464241298432458a093d28924c643e2092c401023b03e4239844f1cf600c41d9411b810e014c07e80f905ea067409c91eb116628c2043c8b902da0184053815a800f0734003406982da01a40ad813d010e010e021815a822301ec1ac410f80020182002c0051ca104360028e4a821700146b14109800a33b2083c0051c5104160028e268207001471740ff800a393a076c0051cad03ae0028e4081c300146b340d7800a3592065c0051ac103160028e34818300146d440b9800a394a05ac00502e902ce0028e36813f001471d4095800a390a049c0051c6502360028e4c8117001471e407d800a391a03ac0051c6101be0028ce880db1224967406b8352075a034c0a700c101960728d9280c7038400181d30cbe07c2030c00502210106002804080b3016411d405f8d3a1a9434a86a30bca1cc467582b280b3136c02884ec80af1a9424980510c4e13b2028c4930e1608ea022c6a90bd60e5a021c23303a100d601a81f0808304440f38041014e056c88980908083024402080fd016e03cc09d84451462449c0a581d6808300f40ad80a704060e840b6403d9172024201cc12302c6288a01ac23703a100ae90b940080531eac27640218006101410c85e10c8a407c8a940138d32423a002c013000a0612009c013015a00a48618021000a3b32010d2810042001400980ad1ae9008601580051daa024c01080ae805b01f4247823a804300840098039005a08640108013000a024c01480350a4206541fc801d04320afc29085e10126203c76d81031fda3b7a01ac035077a4a1400e809302f200147688ecf1b2605a43738b6e807301148c38035800a00f473a402d804200a40028ed31d7a04ac11b8086805300146e54021800a004c247840500fa08ec2f08dcb000a09aa00fcbe917a203545f24013800a))) (q (q (ReplayFast.packedGroup 6 0x12742628009049a009c07c804080f7004c03d810182a608a203dc01300f612e406840ff94aa29340c98a2481fb00240c540fb804203ca07ac0c50c0e0752014c0e70a42054c068802909b5004e00980f381d6021c0fc4013802602da057c2d12521026603c93e280a70004009814f00f900be029802e80bf014c10e403f807e017a03ac3d90131013e3bf80ae804f009c087400f80ea003a008c011009d035603881ca819f01bc4ef40cb80de45ba064c07509d9014603a805080c71dfc03140a380ea2392049c079231901c601d801a8097012c03883b880e7004402f803b01e201ac6f88ded0776144403940778146453c224407380da03c409280ee80db03bc0368de70076473c6e5406d81e203bc0358ed1077602cc2bb803b00a601bc036916f0cfa01cc76687490a42087c01780aa80e703bc24e801880db03bc769803b040a372a035c06d00d606bc036806b224603bc07b81430256379c11a8d930dce11e423b84f90a0a113c05a8ece80db01ac09b912280d7448c077803b1b9603cc077803b1b9601ac6f7850701f2163407880a700de00dc0398d930dce024c328806d0cb237cc6fa801d017a178406780d5019236e402e857f02c6032c110819880e703bc01d8dcb00d637bc28380f922460484029852701fa048c233807680d703bc01d8dcb22460484114807301de148401d8dcb01f216340298d93024e01aa049c0ef1b2614740498fe704d103ce09b844681e34d540778ec9007622e46f440ef821e00f600d803d02b503b604380b780a602da075c01100bd023e1dd808e814308648b940238a4e452439e8b98800b008c002400f801e0282045c08b0009039e0888004801b003c0068004804b00940024051801e0142070c00f044503661c3800481af003c07d40d58a320012058c0b10009031e0638004819f1304002405d801e0172066c28b0009032e0078fee818b003c19340c1801e0c4205fc00f05dd02f616680048173405c00240b5a28a0012059d2d9000902b600782be815715f400240a9a3ca0012053d2e70009027604e8004814b4bcc002409fa0aa001204ad2b90009023e90c8004811b05bc0024085814a0012024c0490009011e0238004807f00fc002407982e2001203ac411000901c6206800480df101c002404b80960012036c65f1be1007e007920d003d0166002800f080e1484244805880d7147437380fd156d019e14c910680c3003c3be870b07bd015635286990e9a2204684403981ce00e46518789193d00e63c18795194100c627d806700621e7c3cb8c688063019c63587a5198d00ae79287da803f027c1a440198076004c45c81ae802f001424a808b02e210448a284f70032149489092ea8027001422280ab01fa017c9ba842d1bda01e46e54009847a2f3c6f94001801e001400080ab0056002400b801302e21254208808b0032443c08f93a1006203f4035806d055a0a2c317842d003d00c607c805e803f2a2454f80d51545005e0078005092a005c96c842d055a0a2a00bc00500963df403a4013801e0014004825d000202ac161849502e2104404582ad00320a2c88793a1023e036c0a5832d00fe10b407e805f01ee293a004c00502e21044052801527420004054803902ba00142088f2302e2029400a93a100d600040548031002e0024055805f00560b0c24a88e7017a0b94196833101fa0364009801f1e2a01fc919808f132a07dc07c8054803f0014000817108224514218842d1e46029400a93a100d600ac00f4013800a05c405e8411092a239c79182e501b20004052801527420cc4196808b0bce01ac0548049002e002482a802b0586004c145842d0862191c2c392331e2a007a009c00f000a05c420880a5008e4154493869913a202f424a88e71e460b9406c801527420cc4196800100d604840548031002e0024055802b05861364130806124663c54009806f010a01c46eb408581fa017c07b8a5680df03f402f80f900dd018602f86f300c239ec03fced317ee372a037ca55146e06345264039801e001424a80bd02e21044290923104e645144bc82ad0bce3c8c01c806e80030014161800080db0cc4862406181fa03ba02bc00f000a012c24a838708620bc4749828a808b1d2433e821e8053001429084110912054c11480d10051009e030803b000a011408880a3089243e47e4802702a5011600786a50089009e002800f00fa0444290841105021d041a18345067a17ac26d80570a7614fc2a193bd0156012c96c802700da049c017868303aa43cc3bb806480fb001400785210822122411480d10e820162030c0051d9a3b3c030807d0152372a03ec00f037a001203dc1531f91018600782bf04d500ee0548004802302ac002400f80f60016002810d0282430c0604005818a12740308005017222e4060800f0021001601d805f01e2001445c80c100fe0184046850725f6444403e844f08f202146c986e701fe0eec845408580c2149c042407f80fe06a4082407fa24e040a01dc13311720302002c0c500c222e406080ad000a1ffc02f40059172030409980a700c2148400293f900f9001607f88b90182003c002858d0912018420188b900fe030400785210a9200ec04a81330242017c07e8fc90452034407883dd0d92073c27686f304c22af455d85a100b502be05d886700b900460088004814f) (ReplayFast.packedGroup 6 0x1c5278507085a2952007c00501de000407384890a4203847e480d1214601da002c005001b00040284005802a03bc01d806d000a001c01d807a800f449c6e1400581de00ec00a806d000a039c290807d01a2014c31c804b224e36f2002d3550029000e01a80b68003000410c8033007a19fc0018431000a122402c800f014627440124005807a00042188003000a1b8493f83ed00490016000803d0cfe19f4002821900de035c2188015000617440be8d9318924a4432680dc800b00540108001043200f433f80150cfa000c2e8806f01ae0a6423282970b123e1c07b8259154a298454b8a9d0c46131c6c9851d1de1000e000803d085e02a40598001007a19f4001867f00de01c410c800501ce122400680570c06180431d93af011200a404f82a305c2007a002c0a90166000401e867d0006029c10c8005013e07d49008024800b464c89490d0800710c4000c0ef000a03ac29380b900e603bc000800701d6000c235806b01a9000e07780eb00020bd4001800700da03e4a11805a800b364c07780010e92005403680f90a3a001400880b923de2a3455c879d1569004600a80ef085a004c005c0a901e10016002877f01de002c7fb842d002d00160778001002a01b428e80f90efe1d24002864d015e002c2168ab9156a1e5455b40058efe03bc0008749006202ec29080110009004e0778e5500160044037801308ca3a0c02391290109004e077801500021d24005877f1caa01bc00880d701760bd400180b3003601142bb8012803750749ef817c80231dfc077803700021d2403f801d007d002e0778e550efe00dc000864d0036004405e807f0016122c23080a8802303bc008801b27a21dfc72a806f00021d2406b8038803703bc3bf8e5500021d24308861902520f8ca0b9243282200e200bc0010e9216f416993b925b9005607580ee800f001c3bf80ef00021d240bf880f09f214842f09417085a03bc0008749007203ac07880a9008203dc0dc8268800f03bc00087491b26149c0bf4001805e000400d80ec8003000401d80150a4202b40068e550452010c03c8153014a005c06c80cd000e4fba00ac00100920054011802b004e4a2437a86c125b9009e015801500020e64013402b805e0054216835d073203ac010809b01d5008e00a8049007600dc037800105360a5c14a805d004610b4075804d01d202f404593af005501361cc85931fbe076a011c29b009200ec01b8001017203ac026802325d1013614b8299017a022c25d93af2162013200ac03b006e01bc0008527002a1f4409680610142031c12340158002012401d8015009d013602585d0802b149c7528037018e03a4045804d0bca0052027c593048e1b049c8404d9d4a03a49ee84ba809300ec01b806f000201e436d80490a4e033c37886ed0b7a16cc2e486110b260e9c96e804d07c6438c21c84bf0d5a054c8ef809d26124454042404980f200dc03f919701d600040178d9300420d741cc80f903862a443c18a928087148487c82291e4a02d40a9403f80de013c05d837b06f200143b8809f0bc202f403a8128805f00bc077402381d2091a00ac29505a642ea000c0ef00021d0c39e806f00220e64103801500f2008c05280bf010a2ca4056828e802b0004075873d24c632ec07840018e7a364c01f8001095a02f425b87430e7a03bc037808b018a0e642f18607002a20649318297052a0b5c06d8067013e10b49504001896e1cf429080e70732083c00d82030c0e010c000820915dd00fe25680bd096e1cf41288049007e3e1c9af8078809312b405e84b70e7a03bc037808b018a0e643038f8726be005201fc4ad017a1cf429080e7041e006c10180630c0e010c04840158e7a42cc11c80d7002a12dc032401580f2005401f873d216608e43a1873100be012404090f5010901267c3804880bf035c0344049a56a07a402f403f809200fc8c4881f0592017a040c0790e7a08e430990b301ae00542f1915d0e860214033808104063cdc075802301ca12cc9668021151603d41ae8faf108e3b72040d2cd0609019e14d80df00cd005639e90b30472035c03290b322ba1cc425b8de7273a0c1480582ed218a43bc0468015010901a603480eb0a6101a607280eb00d101e603c80ef00de00dc07580cb0076033c72a807f073202041f185e3010612cc0628607096e175408a81b70152116c27a8013073208449668a8b06ba01b2041c07901de033c01b807f1caa00141cc81da810300dc03f800500de0304069407f817a46c4058407981de03ac039c3bb01e1014e24480c880a3020c004c009006b00ec0774009801222e403f400980fe00240398034801301fc01a800900f237bc029805080f337cc01a80090a0e01e46c9823500f706a46dc4079898a01bc3bf80eb00d603c46f8808f077637d406b87590caa025c0f54051a24e36e2020c0e305b24a42017c06d01d500ae05980f0804f00c43ed8d92804710bc21680e4802700bc055400181e6004c24a8079000202dc01380990126047c91885210042005402880950eee005c06c8007004612e404080fc8047001c073807721f1001e29080230e7a19fc003802a804f02dc00c8013016e01e48289230802703cc05b807b0026009c08084890a42032402087fa804f004c29080fb01e60404013804181ce122429080c90e1602f439e84da804f)) (q (ReplayFast.packedGroup 2 0x1a4c03b84b31546002c4da86cd0d861b4454d8aa114d6166c3ca903c801710d4005400d800a03bc11a8015004201b407c848f0002002429b84bd0e8e11240618fe500aa0c9407f4007802a0084002848f00020024077803b049a293c21683ae800b000400480ef007600540108005049a00bc007800d01ee) (q (ReplayFast.packedGroup 1 0x600c802f002a071c00a80ef00da03e40108007001a10b49ba80ef007600040048015004210b4527824b034e13e4134800705ea01bc002802d006e) (ReplayFast.packedGroup 0 0xbc0008003010d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29753 : (runProg 6 (evenMask 217) (s29753,get4 s29753 0) p29753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h34 h36 h38 h44 h72 h74 h80 h85 h88 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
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
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s29753 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1012 u24 24),Z4692,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1985 101),(R Z5546 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2781,Z7001,Z2781,Z2781⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4094,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1354 u74 74),Z4995,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2284 37),(R Z5765 u36 36),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2902,Z7312,Z2902,Z2902⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4268,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1506,Z5116,Z1506,Z1506⟩,⟨Z2439,Z6358,Z2439,Z2439⟩,⟨(R u57 Z3112 57),(R (R Z7507 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z776,(R Z4516 u36 36),Z776,Z776⟩,⟨Z1625,(R Z5330 u36 36),Z1625,Z1625⟩,⟨Z2639,(R (R (R Z6806 u24 24) u85 85) u88 88),Z2639,Z2639⟩,⟨Z3265,Z7783,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z4732,Z1044,Z1044⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R Z5599 u42 42),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2815,Z7031,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z334 72),Z4146,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1385 91),(R Z5018 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R Z5787 u36 36),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2938 121),Z7375,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,(R Z4330 u36 36),Z671,Z671⟩,⟨Z1528,Z5141,Z1528,Z1528⟩,⟨Z2463,(R (R Z6485 u24 24) u88 88),Z2463,Z2463⟩,⟨Z3180,(R (R (R Z7575 u24 24) u85 85) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4556 u36 36) u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5390,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2665,Z6870,Z2665,Z2665⟩,⟨Z3281,Z7839,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z4940,Z1139,Z1139⟩,⟨Z2112,Z5656,Z2112,Z2112⟩,⟨Z2850,(R (R Z7083 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z4182,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1402 27),Z5061,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2380 u102 102),Z5854,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2974 121),(R (R Z7420 u80 80) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z687,Z4396,Z687,Z687⟩,⟨Z1544,Z5171,Z1544,Z1544⟩,⟨(R u121 Z2529 121),Z6658,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3200,(R (R Z7657 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z918,(R Z4596 u42 42),Z918,Z918⟩,⟨Z1863,Z5437,Z1863,Z1863⟩,⟨Z2689,Z6926,Z2689,Z2689⟩,Z3303⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4058,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4969 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),Z5734,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2871,Z7146,Z2871,Z2871⟩⟩,⟨⟨(R u91 Z546 91),(R Z4216 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1469,Z5082,Z1469,Z1469⟩,⟨Z2418,Z6070,Z2418,Z2418⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7462 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z726,Z4460,Z726,Z726⟩,⟨(R u27 Z1566 27),Z5201,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u98 98),(R Z6733 u80 80),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3236,(R (R Z7680 u24 24) u88 88),Z3236,Z3236⟩⟩,⟨⟨(R u27 Z941 27),Z4644,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),(R Z5467 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),Z6956,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z4708,Z1018,Z1018⟩,⟨(R u101 Z1995 101),(R Z5555 u42 42),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2790,Z7010,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z284 72),Z4106,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1358 u74 74),(R Z5002 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2304 101),(R Z5773 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2911 u88 88),(R (R Z7335 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z621,Z4284,Z621,Z621⟩,⟨Z1510,Z5124,Z1510,Z1510⟩,⟨Z2443,(R (R Z6450 u24 24) u88 88),Z2443,Z2443⟩,⟨(R u121 Z3138 121),Z7516,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4526,Z783,Z783⟩,⟨(R Z1630 u24 24),Z5348,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,(R (R Z6823 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3269,Z7793,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1068 u149 149),Z4908,(R Z1068 u149 149),(R Z1068 u149 149)⟩,⟨(R u72 Z2047 72),Z5606,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R Z2830 u183 183),Z7057,(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4154 u42 42),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1390 91),(R Z5022 u42 42),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z5799 u42 42),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2942 121),Z7388,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z675,Z4344,Z675,Z675⟩,⟨Z1532,(R Z5149 u36 36),Z1532,Z1532⟩,⟨(R Z2482 u108 108),(R (R Z6490 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3184,(R Z7629 u85 85),Z3184,Z3184⟩⟩,⟨⟨Z885,(R Z4568 u36 36),Z885,Z885⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z5403,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2676,(R (R Z6889 u24 24) u88 88),Z2676,Z2676⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4946,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5670 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2855,(R (R Z7110 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z471 10),Z4190,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1422 91),Z5066,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z5870,Z2389,Z2389⟩,⟨(R u121 Z2978 121),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z691,Z4414,Z691,Z691⟩,⟨Z1548,Z5175,Z1548,Z1548⟩,⟨(R u34 Z2553 34),Z6700,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3204,(R (R Z7662 u24 24) u88 88),Z3204,Z3204⟩⟩,⟨⟨Z924,(R Z4608 u42 42),Z924,Z924⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5444 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2693,Z6931,Z2693,Z2693⟩,Z3307⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4068,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4980,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z5747,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2881 u24 24),Z7150,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u91 Z558 91),Z4230,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1483,Z5086,Z1483,Z1483⟩,⟨Z2427,(R Z6110 u80 80),Z2427,Z2427⟩,⟨(R u44 Z3072 44),(R Z7467 u80 80),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z739,(R Z4476 u36 36),Z739,Z739⟩,⟨(R u91 Z1580 91),Z5244,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2592 u98 98),Z6743,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3245,(R (R Z7685 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z967 91),Z4658,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5471 u36 36),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2740 101),(R (R Z6973 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z4716,Z1030,Z1030⟩,⟨(R u101 Z1999 101),Z5571,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2800 u102 102),Z7014,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z298 u102 102),Z4114,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u27 Z1377 27),Z5010,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),(R Z5778 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2929 57),(R (R Z7341 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨Z1514,Z5131,Z1514,Z1514⟩,⟨(R u44 Z2448 44),(R (R Z6462 u24 24) u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 Z3149 121),Z7540,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z790,Z4538,Z790,Z790⟩,⟨Z1645,Z5369,Z1645,Z1645⟩,⟨Z2649,(R (R Z6827 u24 24) u88 88),Z2649,Z2649⟩,⟨Z3273,Z7806,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z1102,(R Z4912 u42 42),Z1102,Z1102⟩,⟨(R u72 Z2057 72),(R Z5611 u36 36),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2837,(R Z7068 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4162,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1394,Z5036,Z1394,Z1394⟩,⟨Z2365,Z5844,Z2365,Z2365⟩,⟨Z2946,(R (R (R Z7399 u24 24) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z679,Z4362,Z679,Z679⟩,⟨Z1536,(R Z5154 u36 36),Z1536,Z1536⟩,⟨(R (R Z2486 u80 80) u108 108),Z6580,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3192,(R (R Z7638 u24 24) u88 88),Z3192,Z3192⟩⟩,⟨⟨Z901,(R Z4578 u36 36),Z901,Z901⟩,⟨Z1812,Z5409,Z1812,Z1812⟩,⟨Z2680,Z6897,Z2680,Z2680⟩,Z3295⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1148,(R Z4957 u42 42),Z1148,Z1148⟩,⟨(R u44 Z2171 44),Z5690,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2859,(R (R Z7115 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z4198,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1426 91),Z5072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2406 u175 175),(R (R Z5982 u24 24) u88 88),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u121 Z2982 121),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z717,(R Z4432 u36 36),Z717,Z717⟩,⟨Z1552,Z5179,Z1552,Z1552⟩,⟨Z2563,Z6723,Z2563,Z2563⟩,⟨Z3208,(R (R Z7666 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z929,Z4622,Z929,Z929⟩,⟨(R u37 Z1880 37),(R Z5454 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2697,(R Z6940 u80 80),Z2697,Z2697⟩,Z3311⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4078,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4984,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z5751,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨Z2887,Z7162,Z2887,Z2887⟩⟩,⟨⟨(R u10 Z576 10),Z4242,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1498 u85 85),Z5095,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,Z6136,Z2431,Z2431⟩,⟨Z3096,(R Z7481 u80 80),Z3096,Z3096⟩⟩,⟨⟨Z765,Z4488,Z765,Z765⟩,⟨(R u91 Z1590 91),(R Z5276 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2615,Z6773,Z2615,Z2615⟩,⟨Z3252,Z7703,Z3252,Z3252⟩⟩,⟨⟨(R u91 Z980 91),Z4666,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),(R Z5475 u42 42),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2766,(R (R Z6978 u24 24) u88 88),Z2766,Z2766⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u88 88),Z4724,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z5593,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2805 u102 102),Z7026,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z4122,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R u91 Z1381 91),(R Z5014 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R Z5783 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2933 121),Z7351,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z666,Z4312,Z666,Z666⟩,⟨Z1518,Z5136,Z1518,Z1518⟩,⟨(R u44 Z2452 44),(R (R Z6472 u24 24) u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3166,(R (R (R Z7570 u24 24) u85 85) u88 88),Z3166,Z3166⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z4546,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5378 u36 36),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2656,Z6858,Z2656,Z2656⟩,⟨Z3277,Z7810,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,Z4924,Z1113,Z1113⟩,⟨(R u121 Z2100 121),Z5635,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2843,(R Z7074 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z406,Z4174,Z406,Z406⟩,⟨(R u27 Z1398 27),Z5040,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,Z5850,Z2374,Z2374⟩,⟨(R u57 Z2951 57),(R Z7408 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4380,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1540,(R Z5159 u42 42),Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z6614,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3196,(R (R Z7652 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z911,(R Z4586 u36 36),Z911,Z911⟩,⟨Z1817,Z5431,Z1817,Z1817⟩,⟨Z2685,(R (R Z6920 u24 24) u88 88),Z2685,Z2685⟩,Z3299⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3886,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1173 u24 24),Z4962,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2207,(R Z5710 u36 36),Z2207,Z2207⟩,⟨Z2864,Z7124,Z2864,Z2864⟩⟩,⟨⟨(R u27 Z529 27),Z4208,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1430 91),Z5077,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R Z6044 u80 80),Z2414,Z2414⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7438 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4444,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1559 27),Z5187,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2578,Z6728,Z2578,Z2578⟩,⟨Z3219,(R (R Z7676 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨Z933,Z4636,Z933,Z933⟩,⟨(R u101 Z1895 101),Z5462,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),(R Z6945 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3315⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4086 u42 42),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1329,Z4990,Z1329,Z1329⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R Z5757 u36 36) u42 42),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨Z2893,(R Z7299 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u44 Z583 44),Z4250,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1502,Z5103,Z1502,Z1502⟩,⟨Z2435,(R (R (R Z6302 u24 24) u80 80) u88 88),Z2435,Z2435⟩,⟨(R Z3102 u108 108),(R (R (R Z7489 u24 24) u85 85) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z772 u80 80),Z4506,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1597 91),Z5304,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,(R Z6785 u80 80),Z2626,Z2626⟩,⟨Z3260,Z7772,Z3260,Z3260⟩⟩,⟨⟨Z992,Z4676,Z992,Z992⟩,⟨(R u37 Z1971 37),Z5509,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2776 u38 38) u182 182),Z6983,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1013,Z4696,Z1013,Z1013⟩,⟨(R u101 Z1986 101),(R Z5548 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2783,Z7004,Z2783,Z2783⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z4096,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1355,Z4997,Z1355,Z1355⟩,⟨(R u37 Z2285 37),(R Z5767 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2907 u88 88),(R (R (R Z7320 u24 24) u85 85) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4272,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1507,(R Z5117 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2440 44),Z6370,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3132 121),(R (R Z7508 u24 24) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z778,(R Z4520 u42 42),Z778,Z778⟩,⟨(R Z1627 u24 24),Z5334,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2641,(R (R Z6818 u24 24) u88 88),Z2641,Z2641⟩,⟨Z3266,Z7787,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z4904,Z1051,Z1051⟩,⟨(R u72 Z2044 72),Z5601,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2824,Z7032,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z335 72),Z4148,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1387 91),(R Z5019 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R Z5788 u36 36),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2939 121),Z7383,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4332 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1529,Z5144,Z1529,Z1529⟩,⟨Z2464,(R (R Z6486 u24 24) u88 88),Z2464,Z2464⟩,⟨Z3181,(R (R (R Z7576 u24 24) u85 85) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z872 65),(R Z4560 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5398,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2670 u36 36) u180 180),Z6873,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3282,Z7848,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R Z4942 u36 36),Z1140,Z1140⟩,⟨(R (R Z2164 u98 98) u108 108),Z5660,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2852,(R (R (R Z7095 u24 24) u85 85) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z450 65),Z4184,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),Z5062,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2381 u102 102),Z5857,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2975 121),(R (R Z7421 u80 80) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4400,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1545,Z5172,Z1545,Z1545⟩,⟨(R u121 Z2532 121),Z6659,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3201,(R (R Z7658 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z920,(R Z4600 u42 42),Z920,Z920⟩,⟨(R (R Z1865 u98 98) u108 108),Z5440,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2690,Z6927,Z2690,Z2690⟩,Z3304⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4060,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4970 u42 42),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z5735,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2873,Z7147,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z548 91),(R Z4218 u42 42),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,Z5083,Z1470,Z1470⟩,⟨Z2420,Z6080,Z2420,Z2420⟩,⟨Z3052,(R Z7463 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z728,Z4464,Z728,Z728⟩,⟨(R u27 Z1570 27),Z5205,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2589,(R (R Z6736 u24 24) u88 88),Z2589,Z2589⟩,⟨Z3237,(R (R Z7681 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R Z5468 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z6959 u24 24) u85 85) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,Z4710,Z1019,Z1019⟩,⟨(R u101 Z1996 101),Z5567,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,Z7011,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z285 72),Z4108,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1363 27),(R Z5003 u42 42),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),(R Z5774 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2915 57),(R (R Z7337 u24 24) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z640 u141 141),Z4286,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1511,Z5125,Z1511,Z1511⟩,⟨Z2444,(R (R Z6458 u24 24) u88 88),Z2444,Z2444⟩,⟨(R u121 Z3142 121),Z7533,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z784,Z4528,Z784,Z784⟩,⟨(R Z1631 u24 24),(R Z5353 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2646,(R (R Z6824 u24 24) u88 88),Z2646,Z2646⟩,⟨Z3270,Z7794,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z4909,Z1095,Z1095⟩,⟨Z2054,Z5607,Z2054,Z2054⟩,⟨Z2833,Z7059,Z2833,Z2833⟩⟩,⟨⟨(R u72 Z386 72),(R Z4156 u42 42),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1391 91),(R Z5025 u42 42),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,Z5817,Z2356,Z2356⟩,⟨(R u121 Z2943 121),Z7390,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4348,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1533,(R Z5150 u36 36),Z1533,Z1533⟩,⟨(R (R Z2483 u80 80) u108 108),Z6512,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3186,(R (R Z7634 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z894,(R Z4572 u36 36),Z894,Z894⟩,⟨Z1799,Z5404,Z1799,Z1799⟩,⟨Z2677,Z6893,Z2677,Z2677⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4953,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5671 u36 36),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2856,(R (R Z7112 u24 24) u88 88),Z2856,Z2856⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4192,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u91 Z1423 91),Z5069,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z5871,Z2392,Z2392⟩,⟨(R u121 Z2979 121),(R (R (R Z7426 u24 24) u80 80) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,Z4416,Z705,Z705⟩,⟨Z1549,Z5176,Z1549,Z1549⟩,⟨Z2554,(R Z6716 u80 80),Z2554,Z2554⟩,⟨Z3205,(R (R Z7663 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z925,(R Z4612 u42 42),Z925,Z925⟩,⟨(R Z1869 u108 108),Z5447,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2694,(R (R (R Z6934 u24 24) u80 80) u88 88),Z2694,Z2694⟩,Z3308⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4072,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4981 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z5748,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2884 u24 24),Z7151,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z560,Z4232,Z560,Z560⟩,⟨(R Z1494 u85 85),Z5089,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2428,(R (R Z6122 u24 24) u88 88),Z2428,Z2428⟩,⟨Z3074,(R Z7474 u80 80),Z3074,Z3074⟩⟩,⟨⟨Z747,(R Z4480 u42 42),Z747,Z747⟩,⟨(R u91 Z1584 91),Z5261,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2593 u98 98),Z6745,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3246,(R (R Z7686 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z971 91),Z4660,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,(R Z5472 u36 36),Z1958,Z1958⟩,⟨(R Z2748 u85 85),(R (R Z6974 u24 24) u88 88),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z4718,Z1031,Z1031⟩,⟨(R u101 Z2000 101),Z5587,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2802 u102 102),Z7015,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨(R u91 Z1378 91),Z5011,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),(R Z5779 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2930 121),(R (R Z7342 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z648,Z4300,Z648,Z648⟩,⟨Z1515,Z5133,Z1515,Z1515⟩,⟨Z2449,(R (R Z6463 u24 24) u88 88),Z2449,Z2449⟩,⟨(R u121 Z3150 121),Z7559,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z793,Z4540,Z793,Z793⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5373 u36 36) u42 42),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2651,(R (R Z6828 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3274,Z7807,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1103,Z4913,Z1103,Z1103⟩,⟨(R Z2058 u102 102),(R Z5615 u36 36),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2839,(R (R Z7069 u80 80) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4164,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u27 Z1395 27),Z5037,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z5847,Z2367,Z2367⟩,⟨(R u57 Z2947 57),(R Z7400 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,Z4364,Z680,Z680⟩,⟨Z1537,(R Z5155 u36 36),Z1537,Z1537⟩,⟨(R (R Z2487 u80 80) u108 108),Z6587,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3193,(R (R Z7640 u24 24) u88 88),Z3193,Z3193⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z4580 u36 36),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1813,Z5412,Z1813,Z1813⟩,⟨Z2681,Z6898,Z2681,Z2681⟩,Z3296⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1164,Z4958,Z1164,Z1164⟩,⟨(R u44 Z2175 44),Z5691,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2860,(R (R Z7116 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z512,Z4200,Z512,Z512⟩,⟨(R u91 Z1427 91),Z5073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2407 u175 175),Z6030,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4436 u42 42),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1553,Z5180,Z1553,Z1553⟩,⟨Z2568,Z6725,Z2568,Z2568⟩,⟨Z3209,(R (R Z7673 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z930,Z4624,Z930,Z930⟩,⟨(R u37 Z1885 37),Z5457,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2698,(R Z6941 u80 80),Z2698,Z2698⟩,Z3312⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4080,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4987,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z5752,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨Z2888,Z7170,Z2888,Z2888⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4244,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1499 u85 85),Z5097,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,(R (R Z6246 u24 24) u88 88),Z2432,Z2432⟩,⟨(R Z3099 u108 108),(R Z7482 u80 80),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z768,Z4496,Z768,Z768⟩,⟨(R u91 Z1591 91),Z5292,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2616,Z6774,Z2616,Z2616⟩,⟨Z3257,Z7719,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z982 91),Z4668,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),(R Z5478 u42 42),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2768,(R (R Z6979 u24 24) u88 88),Z2768,Z2768⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),Z4726,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z5595,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2806,Z7027,Z2806,Z2806⟩⟩,⟨⟨(R Z326 u135 135),Z4128,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u91 Z1382 91),(R Z5015 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,(R Z5784 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2934 121),Z7371,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z668,Z4320,Z668,Z668⟩,⟨Z1519,(R Z5138 u36 36),Z1519,Z1519⟩,⟨(R u44 Z2453 44),(R (R Z6474 u24 24) u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3172,(R (R (R Z7572 u24 24) u85 85) u88 88),Z3172,Z3172⟩⟩,⟨⟨(R u1 Z836 1),Z4548,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5379 u36 36),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2658,Z6859,Z2658,Z2658⟩,⟨Z3278,Z7811,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z4927 u36 36),Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z5636,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2845,(R Z7076 u80 80),Z2845,Z2845⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4176,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1399 27),Z5043,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2376 u102 102),Z5851,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2953 57),(R Z7410 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4382 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1541,(R Z5162 u42 42),Z1541,Z1541⟩,⟨(R u121 Z2519 121),Z6616,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3197,(R (R Z7654 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z913,(R Z4588 u36 36),Z913,Z913⟩,⟨Z1850,Z5432,Z1850,Z1850⟩,⟨Z2686,Z6921,Z2686,Z2686⟩,Z3300⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4050,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1193,Z4963,Z1193,Z1193⟩,⟨Z2211,(R Z5714 u36 36),Z2211,Z2211⟩,⟨Z2865,Z7139,Z2865,Z2865⟩⟩,⟨⟨(R u27 Z531 27),Z4210,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1446,(R Z5078 u36 36),Z1446,Z1446⟩,⟨Z2415,(R (R Z6054 u24 24) u88 88),Z2415,Z2415⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7439 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4448,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1560 27),Z5190,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2580,Z6729,Z2580,Z2580⟩,⟨Z3232,(R (R Z7677 u24 24) u88 88),Z3232,Z3232⟩⟩,⟨⟨Z934,Z4638,Z934,Z934⟩,⟨(R u101 Z1896 101),Z5463,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2710 37),(R (R Z6947 u24 24) u88 88),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3316⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4088 u42 42),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1344,Z4991,Z1344,Z1344⟩,⟨Z2276,(R (R Z5758 u36 36) u42 42),Z2276,Z2276⟩,⟨Z2896,(R Z7301 u80 80),Z2896,Z2896⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4252,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1503,(R Z5106 u42 42),Z1503,Z1503⟩,⟨(R u44 Z2436 44),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3103 u108 108),(R (R Z7503 u24 24) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z773 u80 80),Z4508,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1598 91),Z5316,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,(R Z6787 u80 80),Z2627,Z2627⟩,⟨Z3262,Z7773,Z3262,Z3262⟩⟩,⟨⟨Z1003,Z4680,Z1003,Z1003⟩,⟨(R u37 Z1972 37),(R (R Z5542 u36 36) u42 42),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2777 u38 38) u182 182),Z6986,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1014 u24 24),Z4700,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1987 101),(R Z5550 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2784,Z7005,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),Z4100,(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨(R Z1356 u74 74),Z4999,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2290 37),(R Z5771 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z2909 u88 88),(R Z7330 u85 85),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z4276 u36 36),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1508,Z5120,Z1508,Z1508⟩,⟨(R u44 Z2441 44),(R (R (R Z6402 u24 24) u85 85) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3136 121),(R (R Z7509 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z780,Z4522,Z780,Z780⟩,⟨(R Z1628 u24 24),Z5340,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2642,(R (R Z6820 u24 24) u88 88),Z2642,Z2642⟩,⟨Z3267,Z7788,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1065 u149 149),Z4906,(R Z1065 u149 149),(R Z1065 u149 149)⟩,⟨Z2045,Z5602,Z2045,Z2045⟩,⟨(R Z2827 u183 183),Z7033,(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨Z352,(R Z4150 u36 36),Z352,Z352⟩,⟨(R u91 Z1388 91),(R Z5020 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2353 u38 38) u174 174),(R Z5789 u42 42),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u121 Z2940 121),Z7384,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z673,(R Z4336 u42 42),Z673,Z673⟩,⟨Z1530,Z5145,Z1530,Z1530⟩,⟨Z2469,(R (R Z6487 u24 24) u88 88),Z2469,Z2469⟩,⟨Z3182,(R (R (R Z7577 u24 24) u85 85) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z878 u85 85),(R Z4562 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,Z5399,Z1765,Z1765⟩,⟨Z2674,Z6885,Z2674,Z2674⟩,⟨Z3283,Z7849,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R Z4943 u42 42),Z1141,Z1141⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5661,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2853,(R (R Z7107 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R Z455 u74 74),Z4186,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1404 27),(R Z5064 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z5863,Z2382,Z2382⟩,⟨(R u121 Z2976 121),(R (R Z7422 u80 80) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4408,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1546,Z5173,Z1546,Z1546⟩,⟨Z2537,Z6677,Z2537,Z2537⟩,⟨Z3202,(R (R Z7659 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z921,(R Z4604 u42 42),Z921,Z921⟩,⟨(R (R Z1866 u98 98) u108 108),Z5441,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2691,Z6928,Z2691,Z2691⟩,Z3305⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4064,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4972,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),Z5736,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2876,Z7148,Z2876,Z2876⟩⟩,⟨⟨(R u91 Z554 91),Z4222,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1476,Z5084,Z1476,Z1476⟩,⟨Z2421,Z6086,Z2421,Z2421⟩,⟨(R u44 Z3066 44),(R Z7464 u80 80),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z729,Z4468,Z729,Z729⟩,⟨(R u27 Z1571 27),Z5235,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u98 98),Z6737,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3239,(R (R Z7682 u24 24) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u27 Z954 27),Z4652,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),(R Z5469 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2734 101),(R Z6960 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z4712,Z1025,Z1025⟩,⟨(R u101 Z1997 101),Z5569,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2794,Z7012,Z2794,Z2794⟩⟩,⟨⟨(R u72 Z287 72),Z4110,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1364 27),Z5005,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),(R Z5775 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2923 57),(R (R Z7338 u24 24) u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z642 u141 141),Z4288,(R Z642 u141 141),(R Z642 u141 141)⟩,⟨Z1512,Z5127,Z1512,Z1512⟩,⟨(R u44 Z2446 44),(R (R Z6460 u24 24) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3143 121),Z7534,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z787,Z4532,Z787,Z787⟩,⟨(R Z1632 u24 24),Z5357,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2647,(R (R Z6825 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3271,Z7803,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,Z4910,Z1100,Z1100⟩,⟨(R u72 Z2055 72),(R (R Z5608 u36 36) u42 42),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2834,Z7060,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z392 72),Z4158,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1392 91),(R Z5026 u42 42),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,Z5829,Z2358,Z2358⟩,⟨(R u121 Z2944 121),Z7394,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4356,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1534,(R Z5151 u36 36),Z1534,Z1534⟩,⟨(R (R Z2484 u80 80) u108 108),Z6570,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3187,(R (R Z7635 u24 24) u88 88),Z3187,Z3187⟩⟩,⟨⟨Z896,(R Z4574 u36 36),Z896,Z896⟩,⟨Z1808,Z5405,Z1808,Z1808⟩,⟨Z2678,Z6895,Z2678,Z2678⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4955,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5680,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2857,(R (R Z7113 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4194,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1424 91),Z5070,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z5872,Z2401,Z2401⟩,⟨(R u121 Z2980 121),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z706,Z4424,Z706,Z706⟩,⟨Z1550,Z5177,Z1550,Z1550⟩,⟨(R u34 Z2557 34),(R (R Z6719 u24 24) u88 88),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3206,(R (R Z7664 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z926,(R Z4616 u42 42),Z926,Z926⟩,⟨(R (R Z1870 u98 98) u108 108),Z5451,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2695,(R Z6935 u80 80),Z2695,Z2695⟩,Z3309⟩⟩,⟨⟨⟨Z191,Z4074,Z191,Z191⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4982 u42 42),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),Z5749,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2885 u24 24),Z7159,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z565,Z4238,Z565,Z565⟩,⟨(R Z1495 u85 85),Z5090,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,(R (R Z6124 u24 24) u88 88),Z2429,Z2429⟩,⟨Z3089,(R Z7475 u80 80),Z3089,Z3089⟩⟩,⟨⟨Z761,Z4484,Z761,Z761⟩,⟨(R u91 Z1585 91),Z5265,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R (R Z6767 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3247,(R (R Z7687 u24 24) u88 88),Z3247,Z3247⟩⟩,⟨⟨(R u91 Z977 91),Z4662,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1959 37),(R Z5473 u42 42),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2753,(R (R Z6976 u24 24) u88 88),Z2753,Z2753⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,Z4720,Z1035,Z1035⟩,⟨Z2011,(R Z5588 u36 36),Z2011,Z2011⟩,⟨(R Z2803 u102 102),Z7023,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z4118,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u91 Z1379 91),(R (R Z5012 u36 36) u42 42),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),(R Z5780 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2931 121),Z7347,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z654,Z4304,Z654,Z654⟩,⟨Z1516,Z5134,Z1516,Z1516⟩,⟨Z2450,(R (R Z6464 u24 24) u88 88),Z2450,Z2450⟩,⟨Z3155,(R (R (R Z7567 u24 24) u85 85) u88 88),Z3155,Z3155⟩⟩,⟨⟨Z796,Z4542,Z796,Z796⟩,⟨(R Z1654 u88 88),(R Z5376 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2652,Z6833,Z2652,Z2652⟩,⟨Z3275,Z7808,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1104,Z4914,Z1104,Z1104⟩,⟨(R u121 Z2093 121),(R Z5616 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2840,(R (R (R Z7070 u24 24) u80 80) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4168,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u27 Z1396 27),Z5038,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,Z5848,Z2368,Z2368⟩,⟨(R u57 Z2948 57),(R Z7403 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z681,Z4368,Z681,Z681⟩,⟨Z1538,(R Z5156 u36 36),Z1538,Z1538⟩,⟨(R u57 Z2490 57),Z6600,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3194,(R (R Z7641 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z4582 u36 36),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1814,(R Z5421 u36 36),Z1814,Z1814⟩,⟨Z2682,Z6900,Z2682,Z2682⟩,Z3297⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3883,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R Z1169 u24 24),Z4959,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2177 44),(R (R Z5708 u36 36) u42 42),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2861,(R (R Z7117 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z518 27),Z4204,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z5074,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,Z6032,Z2409,Z2409⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4440,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u27 Z1554 27),Z5183,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2571,Z6726,Z2571,Z2571⟩,⟨Z3210,(R (R Z7674 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z931,Z4628,Z931,Z931⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z5460,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2699,(R Z6942 u80 80),Z2699,Z2699⟩,Z3313⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4082 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1307,Z4988,Z1307,Z1307⟩,⟨(R (R u44 (R Z2246 u42 42) 44) u172 172),(R (R Z5754 u36 36) u42 42),(R (R u44 (R Z2246 u42 42) 44) u172 172),(R (R u44 (R Z2246 u42 42) 44) u172 172)⟩,⟨Z2890,(R (R (R Z7295 u24 24) u80 80) u88 88),Z2890,Z2890⟩⟩,⟨⟨(R u10 Z579 10),Z4246,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1500,Z5098,Z1500,Z1500⟩,⟨Z2433,Z6262,Z2433,Z2433⟩,⟨Z3100,(R Z7483 u80 80),Z3100,Z3100⟩⟩,⟨⟨Z770,Z4500,Z770,Z770⟩,⟨(R u91 Z1592 91),Z5293,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2621,Z2621⟩,⟨Z3258,Z7770,Z3258,Z3258⟩⟩,⟨⟨Z985,Z4670,Z985,Z985⟩,⟨(R u37 Z1969 37),Z5494,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2771,(R (R Z6980 u24 24) u88 88),Z2771,Z2771⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),Z4728,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z5596,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2811,Z7029,Z2811,Z2811⟩⟩,⟨⟨(R u72 Z331 72),Z4140,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1383 91),(R Z5016 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,(R Z5785 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2935 121),Z7372,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z669,Z4324,Z669,Z669⟩,⟨Z1520,(R Z5139 u42 42),Z1520,Z1520⟩,⟨(R u44 Z2454 44),(R (R Z6478 u24 24) u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3178,(R (R (R Z7573 u24 24) u85 85) u88 88),Z3178,Z3178⟩⟩,⟨⟨(R u1 Z849 1),Z4550,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5380 u36 36),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2660,Z6862,Z2660,Z2660⟩,⟨Z3279,Z7833,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1115,Z4929,Z1115,Z1115⟩,⟨(R u121 Z2106 121),Z5640,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2847,(R Z7077 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4178,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1400 27),Z5044,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2377 u102 102),Z5852,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2955 57),(R (R (R (R Z7411 u24 24) u80 80) u85 85) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z685,(R Z4384 u36 36),Z685,Z685⟩,⟨Z1542,(R Z5163 u42 42),Z1542,Z1542⟩,⟨(R u121 Z2523 121),Z6618,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3198,(R (R Z7655 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z914,(R Z4592 u42 42),Z914,Z914⟩,⟨Z1851,(R Z5433 u36 36),Z1851,Z1851⟩,⟨Z2687,Z6923,Z2687,Z2687⟩,Z3301⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4052,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1194,Z4964,Z1194,Z1194⟩,⟨Z2214,(R Z5716 u36 36),Z2214,Z2214⟩,⟨Z2867,Z7141,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z541 91),Z4212,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,(R Z5079 u42 42),Z1447,Z1447⟩,⟨Z2416,Z6060,Z2416,Z2416⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7440 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4452,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u27 Z1564 27),Z5191,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2582,Z6730,Z2582,Z2582⟩,⟨Z3233,(R (R Z7678 u24 24) u88 88),Z3233,Z3233⟩⟩,⟨⟨Z935,Z4640,Z935,Z935⟩,⟨(R u101 Z1897 101),(R (R Z5464 u36 36) u42 42),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2716 37),Z6951,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3339⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4090,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1348,(R Z4992 u36 36),Z1348,Z1348⟩,⟨(R u37 Z2278 37),(R (R Z5760 u36 36) u42 42),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2897,(R Z7303 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4256,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1504,Z5108,Z1504,Z1504⟩,⟨Z2437,(R Z6316 u80 80),Z2437,Z2437⟩,⟨Z3105,(R (R Z7504 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z774 u80 80),Z4512,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z5317 u36 36),Z1606,Z1606⟩,⟨Z2630,(R Z6788 u80 80),Z2630,Z2630⟩,⟨Z3263,Z7774,Z3263,Z3263⟩⟩,⟨⟨Z1005,Z4684,Z1005,Z1005⟩,⟨(R u37 Z1973 37),(R Z5544 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2778 u38 38) u182 182),Z6988,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z3589,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨(R Z1015 u24 24),Z4704,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1988 101),(R Z5552 u42 42),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2788,Z7007,Z2788,Z2788⟩⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4104,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R Z1357 u74 74),Z5000,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),(R Z5772 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2910 u88 88),(R (R Z7334 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z618,(R Z4280 u42 42),Z618,Z618⟩,⟨Z1509,Z5123,Z1509,Z1509⟩,⟨(R u44 Z2442 44),(R Z6418 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3137 121),(R (R Z7510 u24 24) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z781,Z4524,Z781,Z781⟩,⟨Z1629,(R Z5342 u36 36),Z1629,Z1629⟩,⟨Z2644,(R (R Z6821 u24 24) u88 88),Z2644,Z2644⟩,⟨Z3268,Z7789,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1067 u149 149),Z4907,(R Z1067 u149 149),(R Z1067 u149 149)⟩,⟨(R u72 Z2046 72),Z5605,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2829 u183 183),(R (R Z7056 u24 24) u88 88),(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4152 u36 36),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1389 91),(R Z5021 u42 42),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),(R Z5793 u42 42),(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2941 121),Z7386,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z674,Z4342,Z674,Z674⟩,⟨Z1531,Z5146,Z1531,Z1531⟩,⟨Z2475,(R (R Z6488 u24 24) u88 88),Z2475,Z2475⟩,⟨Z3183,(R Z7606 u85 85),Z3183,Z3183⟩⟩,⟨⟨Z883,(R Z4564 u36 36),Z883,Z883⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z5400,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2675,(R Z6886 u80 80),Z2675,Z2675⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4945,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5662,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2854,(R (R Z7109 u24 24) u88 88),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z460 10),Z4188,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1421 91),Z5065,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z5869,Z2388,Z2388⟩,⟨(R u121 Z2977 121),(R (R (R Z7423 u24 24) u80 80) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4412,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1547,Z5174,Z1547,Z1547⟩,⟨Z2541,Z6696,Z2541,Z2541⟩,⟨Z3203,(R (R Z7661 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z922,(R Z4606 u42 42),Z922,Z922⟩,⟨(R Z1867 u98 98),Z5443,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2692,Z6930,Z2692,Z2692⟩,Z3306⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4066,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1199 u88 88),Z4979,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2222,Z5737,Z2222,Z2222⟩,⟨Z2880,Z7149,Z2880,Z2880⟩⟩,⟨⟨(R u91 Z557 91),Z4226,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1477,Z5085,Z1477,Z1477⟩,⟨Z2424,Z6088,Z2424,Z2424⟩,⟨(R u44 Z3069 44),(R Z7465 u80 80),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z733,Z4472,Z733,Z733⟩,⟨(R u27 Z1572 27),Z5240,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u98 98),Z6742,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3240,(R (R Z7683 u24 24) u88 88),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z964 91),Z4656,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),(R Z5470 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2738 101),(R (R Z6971 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,Z4714,Z1029,Z1029⟩,⟨(R u101 Z1998 101),Z5570,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,Z7013,Z2797,Z2797⟩⟩,⟨⟨Z290,Z4112,Z290,Z290⟩,⟨(R u27 Z1371 27),Z5008,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2311 101),(R Z5776 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2925 57),(R (R Z7339 u24 24) u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z643 u141 141),Z4292,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1513,(R Z5128 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2447 44),(R (R Z6461 u24 24) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 Z3144 121),Z7538,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4536,Z789,Z789⟩,⟨Z1636,(R Z5363 u36 36),Z1636,Z1636⟩,⟨Z2648,(R (R Z6826 u24 24) u88 88),Z2648,Z2648⟩,⟨Z3272,Z7804,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3828,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1101,(R Z4911 u36 36),Z1101,Z1101⟩,⟨(R u72 Z2056 72),(R Z5610 u36 36),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2836,Z7063,Z2836,Z2836⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4160,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1393 91),(R Z5027 u42 42),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,Z5840,Z2361,Z2361⟩,⟨(R u121 Z2945 121),Z7397,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4360,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1535,(R Z5153 u36 36),Z1535,Z1535⟩,⟨(R Z2485 u80 80),Z6572,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3188,(R (R Z7637 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z898,(R Z4576 u36 36),Z898,Z898⟩,⟨Z1811,Z5408,Z1811,Z1811⟩,⟨Z2679,Z6896,Z2679,Z2679⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),(R Z4956 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z5688,Z2170,Z2170⟩,⟨Z2858,(R (R Z7114 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4196,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1425 91),Z5071,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2404 u175 175),Z5954,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R u121 Z2981 121),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,Z4428,Z707,Z707⟩,⟨Z1551,Z5178,Z1551,Z1551⟩,⟨(R u34 Z2560 34),Z6720,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3207,(R (R Z7665 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z927,(R Z4620 u42 42),Z927,Z927⟩,⟨(R u37 Z1879 37),Z5452,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2696,(R Z6938 u80 80),Z2696,Z2696⟩,Z3310⟩⟩,⟨⟨⟨Z194,Z4076,Z194,Z194⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4983,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2242 44),Z5750,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2886,Z7160,Z2886,Z2886⟩⟩,⟨⟨Z570,Z4240,Z570,Z570⟩,⟨Z1496,Z5091,Z1496,Z1496⟩,⟨Z2430,Z6134,Z2430,Z2430⟩,⟨Z3093,(R Z7480 u80 80),Z3093,Z3093⟩⟩,⟨⟨Z764,Z4486,Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z5274 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2600,Z6768,Z2600,Z2600⟩,⟨Z3251,Z7699,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z979 91),Z4664,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),(R Z5474 u42 42),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2764,(R (R Z6977 u24 24) u88 88),Z2764,Z2764⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),Z4722,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z5591,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨(R Z2804 u102 102),Z7025,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z4120,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u91 Z1380 91),(R Z5013 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z5782 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2932 121),Z7349,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z665,Z4308,Z665,Z665⟩,⟨Z1517,Z5135,Z1517,Z1517⟩,⟨Z2451,(R (R Z6470 u24 24) u88 88),Z2451,Z2451⟩,⟨Z3158,(R (R (R Z7569 u24 24) u85 85) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z4544,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R Z1655 u80 80),(R Z5377 u36 36),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2654,Z6857,Z2654,Z2654⟩,⟨Z3276,Z7809,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,Z4922,Z1105,Z1105⟩,⟨(R u121 Z2096 121),Z5633,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2841,(R Z7071 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4172,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u27 Z1397 27),Z5039,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,Z5849,Z2371,Z2371⟩,⟨(R u57 Z2950 57),(R Z7407 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4372,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1539,(R Z5158 u42 42),Z1539,Z1539⟩,⟨(R (R Z2511 u33 33) u177 177),Z6606,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,⟨Z3195,(R (R Z7642 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z910,(R Z4584 u36 36),Z910,Z910⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨Z2684,(R Z6917 u80 80),Z2684,Z2684⟩,Z3298⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3884,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1170 u24 24),Z4960,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2196,(R Z5709 u36 36),Z2196,Z2196⟩,⟨Z2862,Z7122,Z2862,Z2862⟩⟩,⟨⟨(R u27 Z522 27),Z4206,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z5076,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,Z6040,Z2411,Z2411⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7433 u24 24) u80 80) u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4442,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u27 Z1558 27),Z5184,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,Z6727,Z2574,Z2574⟩,⟨Z3211,(R (R Z7675 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z932,Z4632,Z932,Z932⟩,⟨(R u101 Z1894 101),Z5461,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,(R Z6943 u80 80),Z2700,Z2700⟩,Z3314⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4084 u36 36),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u10 Z1324 10),Z4989,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R Z5755 u36 36) u42 42),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨Z2891,(R Z7296 u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4248,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1501,Z5099,Z1501,Z1501⟩,⟨Z2434,(R (R (R Z6301 u24 24) u80 80) u88 88),Z2434,Z2434⟩,⟨(R Z3101 u108 108),(R Z7485 u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z771 u80 80),Z4504,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1596 91),Z5300,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R Z6782 u80 80),Z2623,Z2623⟩,⟨Z3259,Z7771,Z3259,Z3259⟩⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R u37 Z1970 37),Z5495,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2774 u38 38) u182 182),(R (R Z6981 u24 24) u88 88),(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),Z4730,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),(R Z5598 u36 36),(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨Z2813,Z7030,Z2813,Z2813⟩⟩,⟨⟨(R u72 Z332 72),Z4144,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1384 91),(R Z5017 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,(R Z5786 u36 36),Z2345,Z2345⟩,⟨(R u121 Z2937 121),Z7374,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,Z4328,Z670,Z670⟩,⟨Z1527,Z5140,Z1527,Z1527⟩,⟨Z2455,(R (R Z6482 u24 24) u88 88),Z2455,Z2455⟩,⟨Z3179,(R (R (R Z7574 u24 24) u85 85) u88 88),Z3179,Z3179⟩⟩,⟨⟨(R u65 Z859 65),Z4552,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5381 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2662,Z6869,Z2662,Z2662⟩,⟨Z3280,Z7836,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z4930,Z1138,Z1138⟩,⟨(R u121 Z2109 121),Z5642,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2849,(R Z7079 u80 80),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z443 65),Z4180,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),Z5060,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2379 u102 102),Z5853,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2973 121),(R (R Z7419 u80 80) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z686,Z4394,Z686,Z686⟩,⟨Z1543,Z5165,Z1543,Z1543⟩,⟨(R u121 Z2525 121),Z6657,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3199,(R (R Z7656 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z916,(R Z4594 u42 42),Z916,Z916⟩,⟨Z1854,Z5436,Z1854,Z1854⟩,⟨Z2688,Z6924,Z2688,Z2688⟩,Z3302⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4054,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4967,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z5732,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2870,Z7144,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z544 91),(R Z4214 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1455,Z5081,Z1455,Z1455⟩,⟨Z2417,Z6068,Z2417,Z2417⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7460 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z724,Z4456,Z724,Z724⟩,⟨(R u27 Z1565 27),Z5192,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,Z6732,Z2585,Z2585⟩,⟨Z3234,(R (R Z7679 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨Z936,Z4642,Z936,Z936⟩,⟨(R u101 Z1898 101),(R Z5466 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2719 37),Z6955,(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3341⟩⟩,⟨⟨⟨Z247,Z4092,Z247,Z247⟩,⟨Z1351,Z4994,Z1351,Z1351⟩,⟨(R u37 Z2281 37),(R Z5761 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2899,(R Z7306 u80 80),Z2899,Z2899⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4264,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1505,Z5115,Z1505,Z1505⟩,⟨Z2438,(R (R Z6354 u24 24) u88 88),Z2438,Z2438⟩,⟨(R u57 Z3106 57),(R (R Z7506 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4514 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1622,Z5321,Z1622,Z1622⟩,⟨Z2632,(R (R Z6794 u24 24) u88 88),Z2632,Z2632⟩,⟨Z3264,Z7775,Z3264,Z3264⟩⟩,⟨⟨(R Z1011 u24 24),Z4688,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1974 37),(R Z5545 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2780,Z6990,Z2780,Z2780⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29753 ok29753)
