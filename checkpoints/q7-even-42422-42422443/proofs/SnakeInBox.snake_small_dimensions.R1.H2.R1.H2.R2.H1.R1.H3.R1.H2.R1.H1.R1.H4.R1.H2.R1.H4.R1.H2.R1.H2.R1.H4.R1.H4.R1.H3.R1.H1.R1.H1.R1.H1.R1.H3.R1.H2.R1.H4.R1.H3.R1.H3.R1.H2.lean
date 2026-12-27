import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s30358 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 1135017067730141212) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 990866690986557448) (lf 876623) (lf 876623)) (node (lf 8523735087) (lf 8191246184813662093372) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745222791) (lf 878296496611885096) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 7084387492795500675124) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 8707709957593427836942) (lf 1761367) (lf 1761367)) (lf 974951)) (node (node (lf 8043492070650799079562) (lf 954870336271843392) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 806232304564568090) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 8117504225823265783834) (lf 69825364418591) (lf 69825364418591)) (lf 16980582593)) (node (node (lf 35736342749213) (lf 8486258962213521129496) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 130853897093188) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 846766893926006820) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408193))) (node (node (node (lf 1597587) (lf 109964250251288) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 6641602578033813061672) (lf 7046766601) (lf 7046766601)) (node (lf 5436465223) (lf 1062924286098440200) (lf 5436465223) (lf 5436465223)) (node (lf 7449944145) (lf 1044943972181000260) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403111059) (lf 878300894926897196) (lf 10403111059) (lf 10403111059)) (node (lf 532525) (lf 8486511185782886891584) (lf 532525) (lf 532525)) (node (lf 8120967253) (lf 8560226076996030562318) (lf 8120967253) (lf 8120967253)) (lf 17114833147)) (node (node (lf 4093911069) (lf 126457260564582) (lf 4093911069) (lf 4093911069)) (node (lf 855787295844221082) (lf 1112497970349654048) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371950412022486253726) (lf 8117306070738196004896) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326217)) (node (node (lf 123705863954589) (lf 1144024266716463128) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325167) (lf 1071971067906097203) (lf 17114325167) (lf 17114325167)) (node (lf 9076870067985174806694) (lf 1071946878650187812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260747))) (node (node (node (lf 11208302727) (lf 810733704162213916) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318609451) (lf 7896161319033439420456) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13893165199) (lf 8707908112678497615880) (lf 13893165199) (lf 13893165199)) (node (lf 2023635) (lf 1071984262045827140) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 109964250431534) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460773) (lf 1144040762612105318) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853147) (lf 7305631313796454940698) (lf 14832853147) (lf 14832853147)) (lf 14020088509751603462204)) (node (node (lf 120958896808090) (lf 1026938375871692886) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221977645) (lf 1071946878650048548) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025113761) (lf 8191201133424225517600) (lf 123710025113761) (lf 123710025113761)) (lf 3162395)) (node (node (lf 2886000675) (lf 6420223628153316507676) (lf 2886000675) (lf 2886000675)) (node (lf 581699) (lf 6936615357632695353352) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 114354578554922) (lf 136904835899593) (lf 136904835899593)) (lf 3342685))) (node (node (node (lf 11342651529) (lf 1116978478823964700) (lf 11342651529) (lf 11342651529)) (node (lf 499757) (lf 1026930677746794540) (lf 499757) (lf 499757)) (node (lf 14698569875) (lf 738668407033200654) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 8781641085360360095824) (lf 8389566517) (lf 8389566517))) (node (node (lf 828750302635278472) (lf 1026919680415924276) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564839) (lf 1112503466297262088) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 1062934181702877210) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 14093884496544902529086)) (node (node (lf 122606352326807) (lf 1144039659006836836) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 1112511166368432188) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 8781541979780278698016) (lf 57731139018789) (lf 57731139018789)) (lf 3244331)) (node (node (lf 125906229436579) (lf 6862999529118679597084) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 8707556831907562078216) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943843) (lf 1044956066809085994) (lf 16040943843) (lf 16040943843)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 9371909845535072895004) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 1071931485487185928) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773452495) (lf 8191345264005464424508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026924169) (lf 878307491728326696) (lf 14026924169) (lf 14026924169)) (node (lf 104465350049934) (lf 954873084245606452) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609976533143) (lf 999877188910612494) (lf 122609976533143) (lf 122609976533143)) (lf 2023639)) (node (node (lf 1286173) (lf 1026926277485690944) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 936847139119169562) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 8781587012478017601562) (lf 140202833862875) (lf 140202833862875)) (lf 139654890193088)) (node (node (lf 53330676293663) (lf 8264916047727113371672) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 1112503470458011718) (lf 4228341791) (lf 4228341791)) (node (lf 61029808365607) (lf 1044925280483098660) (lf 61029808365607) (lf 61029808365607)) (lf 3178821))) (node (node (node (lf 11006967941) (lf 1008913529116033048) (lf 11006967941) (lf 11006967941)) (node (lf 128104447402121) (lf 900818892795314216) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 8117504215927661133832) (lf 6375989319) (lf 6375989319)) (node (lf 893009) (lf 999913472794427460) (lf 893009) (lf 893009))) (node (node (lf 5704687635) (lf 954870334929666092) (lf 5704687635) (lf 5704687635)) (node (lf 483379) (lf 1144030867007455316) (lf 483379) (lf 483379)) (node (lf 1549304248956272724) (lf 8560280120191559106574) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17114816747)) (node (node (lf 51131384602653) (lf 139651399639166) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004372998078618) (lf 999897534305124384) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051105) (lf 846764694902751264) (lf 53332690051105) (lf 53332690051105)) (lf 3260685)) (node (node (lf 12953329823) (lf 8265105198911463276568) (lf 12953329823) (lf 12953329823)) (node (lf 4362575929) (lf 1062970470351863900) (lf 4362575929) (lf 4362575929)) (node (lf 8121032807) (lf 8191291207615796346916) (lf 8121032807) (lf 8121032807)) (lf 3211601))) (node (node (node (lf 13355835527) (lf 864776899690758172) (lf 13355835527) (lf 13355835527)) (node (lf 4094009387) (lf 9150611973642008690728) (lf 4094009387) (lf 4094009387)) (node (lf 1712209) (lf 7305604285601620901902) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 8560226107782356140102) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 1008913530592428078) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 9150548947436481200212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569883) (lf 8560009910810986151962) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 52229017165851) (lf 1144031966183538774) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311917) (lf 114361222430762) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101304993) (lf 891800691847757856) (lf 15101304993) (lf 15101304993)) (lf 3326235)) (node (node (lf 1351717) (lf 8412471988117571960860) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 8117206978352254140424) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425608) (lf 129749620391978) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3318163))) (node (node (node (lf 7379454317793297612932) (lf 878294296917508126) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315234853) (lf 8265096202707324796972) (lf 7315234853) (lf 7315234853)) (node (lf 6241820741) (lf 8117306060842591354894) (lf 6241820741) (lf 6241820741)) (node (lf 16980582645) (lf 8707908152260916215888) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278472) (lf 1135014320561684532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023591) (lf 1112516660436992008) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 8781496940485470027802) (lf 139103322218653) (lf 139103322218653)) (lf 17114718431)) (node (node (lf 87421577519247) (lf 1135043458626453624) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 135802974158916) (lf 106115557073053) (lf 106115557073053)) (node (lf 107598678058756990325784612) (lf 8707800039481580060704) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391797)) (node (node (lf 125906229469349) (lf 9297969746852769595420) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 8560009900915381501960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 1071978764487606314) (lf 7315693613) (lf 7315693613)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 878288798956634136) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 6420223629252828135454) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 8560136001704948105224) (lf 1695883) (lf 1695883)) (node (lf 1144045712696983726) (lf 8707863105269526151228) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114359947870344) (lf 1008913530189774888) (lf 114359947870344) (lf 114359947870344)) (node (lf 1071961176664227982) (lf 9298023806540972556346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 7674737325460087685134) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114361)) (node (node (lf 51129505521691) (lf 1135014321366990912) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 806234503990509600) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 8560289133987883630618) (lf 140202833862815) (lf 140202833862815)) (lf 138555109933248)) (node (node (lf 10625612834976808796184) (lf 7822284261949826400280) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 1112511167039520838) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 8117414159328276348964) (lf 131407277777095) (lf 131407277777095)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 954873083440300072) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989263) (lf 8781587002582412951560) (lf 6375989263) (lf 6375989263)) (node (lf 1007715) (lf 999920069864292420) (lf 1007715) (lf 1007715))) (node (node (lf 5704687645) (lf 1026927928967725100) (lf 5704687645) (lf 5704687645)) (node (lf 1532083) (lf 1117010368754810966) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 8781650056275731136526) (lf 6376104027) (lf 6376104027)) (lf 16846119099)) (node (node (lf 6241624093) (lf 1026937272601968724) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 846775147242684452) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321745) (lf 990879885126090784) (lf 6510321745) (lf 6510321745)) (lf 3211535)) (node (node (lf 12953329821) (lf 6346391615862070296604) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421857) (lf 1112516666208354398) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500738601) (lf 103358656905258) (lf 66527500738601) (lf 66527500738601)) (lf 3162451))) (node (node (node (lf 145137145552902) (lf 954848892238331932) (lf 145137145552902) (lf 145137145552902)) (node (lf 3020251173) (lf 900818893063749676) (lf 3020251173) (lf 3020251173)) (node (lf 123159329751240) (lf 8707556835206096961550) (lf 123159329751240) (lf 123159329751240)) (node (lf 9224480056518695862450) (lf 8560280150977884684358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910025) (lf 1135002772938129454) (lf 1677910025) (lf 1677910025)) (node (lf 1515699) (lf 9150621013826612281444) (lf 1515699) (lf 1515699)) (node (lf 53332555817045) (lf 738675005847797786) (lf 53332555817045) (lf 53332555817045)) (lf 16980484317)) (node (node (lf 86440483642843358226989070) (lf 1117015865977405536) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723570810909) (lf 130849266098218) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181492323) (lf 1044923081460056096) (lf 7181492323) (lf 7181492323)) (lf 3211553)) (node (node (lf 55528894341157) (lf 6641602571436743295004) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 5903651732698609958920) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 1062958370958917674) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457381))) (node (node (node (lf 2195500) (lf 864777999202385950) (lf 2195500) (lf 2195500)) (node (lf 15839109284) (lf 9150593961442522431532) (lf 15839109284) (lf 15839109284)) (node (lf 696389) (lf 936826793187688462) (lf 696389) (lf 696389)) (node (lf 16980549861) (lf 8707863122861712195676) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404224882845128286226) (lf 109964250529850) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 98415820701710) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 999883785980379162) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9408965512754617893054)) (node (node (lf 7010483411371519295630) (lf 8264843990133075312664) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971885) (lf 135804450734148) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081112293) (lf 8707854082677108604960) (lf 134706081112293) (lf 134706081112293)) (lf 3359031)) (node (node (lf 125905692565637) (lf 9297996768450533867548) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 738665110243147784) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554371817700) (lf 891816085010546748) (lf 138554371817700) (lf 138554371817700)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 878300893584719896) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 9371720695450234617886) (lf 2751782921) (lf 2751782921)) (node (lf 1794187) (lf 936823494653018120) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 8781713131959281877052) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 13959954568) (lf 1116999921246863400) (lf 13959954568) (lf 13959954568)) (node (lf 385065) (lf 954873085050912832) (lf 385065) (lf 385065)) (node (lf 5839167513) (lf 8707754993589701623822) (lf 5839167513) (lf 5839167513)) (lf 2056315)) (node (node (lf 4093878299) (lf 117661167542358) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 98417028661280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 8781713113267584204826) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178761)) (node (node (lf 10625756967207516209176) (lf 954873082366558232) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 990906279244038224) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 990882084149559332) (lf 131407143297191) (lf 131407143297191)) (lf 3227975))) (node (node (node (lf 4764917767) (lf 756690508633669660) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279962468488) (lf 1035937876733116456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040730831) (lf 8781641045777941495816) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 1044957166320730180) (lf 2007267) (lf 2007267))) (node (node (lf 1243039680132513810) (lf 1144021519279570988) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 4094074917) (lf 1035953272043389028) (lf 4094074917) (lf 4094074917)) (node (lf 6376087579) (lf 6051252716781923729434) (lf 6376087579) (lf 6376087579)) (lf 14020088513050675347548)) (node (node (lf 121508719763613) (lf 1135023667417153620) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 936847139790258212) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212113) (lf 1071944679626719264) (lf 123710025212113) (lf 123710025212113)) (lf 3195157)) (node (node (lf 15101075617) (lf 8264852999531353325596) (lf 15101075617) (lf 15101075617)) (node (lf 12953526433) (lf 1071986461069115443) (lf 12953526433) (lf 12953526433)) (node (lf 128108608659625) (lf 999902477677985834) (lf 128108608659625) (lf 128108608659625)) (lf 3178845))) (node (node (node (lf 10268778631) (lf 1008913529384468508) (lf 10268778631) (lf 10268778631)) (node (lf 7315234859) (lf 9297996777246626889772) (lf 7315234859) (lf 7315234859)) (node (lf 14698586323) (lf 7305631307199385174030) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 8707863110767084290118) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214797321) (lf 878307492533633076) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 98415418048520) (lf 2023609) (lf 2023609)) (node (lf 68725718556701) (lf 846761396367867930) (lf 68725718556701) (lf 68725718556701)) (lf 139104127525053)) (node (node (lf 88521357615247) (lf 1117018061242564708) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 1112497972228702268) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 8117459193125526880288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162407)) (node (node (lf 95119098552483) (lf 8264916049926136627228) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736550504384708614) (lf 7674539163777948139528) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960491) (lf 1044949469739221034) (lf 7449960491) (lf 7449960491)) (lf 3285391))) (node (node (node (lf 1216014782356905990) (lf 1008893187278503966) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1433647) (lf 8265096203806836424750) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 846754799835119630) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 8707908159957497610334) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501148690) (lf 1035935129162006586) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639513) (lf 990890333842407438) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034775) (lf 7674737332057157451802) (lf 53332690034775) (lf 53332690034775)) (lf 17114800353)) (node (node (lf 8191210140627843072142) (lf 6346436649659320827928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401632412) (lf 135805256138820) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611234) (lf 8781650066171335786528) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 954873082634993692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747592) (lf 846751500763217928) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138554371768492) (lf 1044938474622844988) (lf 138554371768492) (lf 138554371768492)) (lf 3391869))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 1144024266984898588) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 999873890375516168) (lf 745539) (lf 745539)) (node (lf 69826438291503) (lf 8560181066288524214332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745353871) (lf 878300894658461736) (lf 11745353871) (lf 11745353871)) (node (lf 61026049810447) (lf 900822192135553076) (lf 61026049810447) (lf 61026049810447)) (node (lf 6376054855) (lf 891790796243107854) (lf 6376054855) (lf 6376054855)) (lf 2040055)) (node (node (lf 8043618172539944263818) (lf 963877535526600768) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 1112477079225761818) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 8191291202118238208026) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980385985)) (node (node (lf 53328528793629) (lf 9150341748868272947224) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592303) (lf 130849870561348) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611172) (lf 90164517224484) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3440961))) (node (node (node (lf 1597603) (lf 954870333587488792) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 6862963506918730334248) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6376005711) (lf 1071931485487398920) (lf 6376005711) (lf 6376005711)) (node (lf 909417) (lf 1062958370958917700) (lf 909417) (lf 909417))) (node (node (lf 14161207443) (lf 878304193461829676) (lf 14161207443) (lf 14161207443)) (node (lf 532521) (lf 963886881912307796) (lf 532521) (lf 532521)) (node (lf 6510256153) (lf 8707800029585975410702) (lf 6510256153) (lf 6510256153)) (lf 16980599019)) (node (node (lf 6241394717) (lf 136352864755832) (lf 6241394717) (lf 6241394717)) (node (lf 1126004373065261234) (lf 936836691409895456) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 8191093047033168429088) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 10805829785) (lf 7896161310237346398232) (lf 10805829785) (lf 10805829785)) (node (lf 17114325151) (lf 1071971072536854608) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 7674737337554715590692) (lf 1908841) (lf 1908841)) (lf 3293515))) (node (node (node (lf 13355786375) (lf 878300893853155356) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380184383522) (lf 8265096200508301541416) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 16040845519) (lf 8781713103371979554824) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1071986461069115460) (lf 2023603) (lf 2023603))) (node (node (lf 10268893319) (lf 963865987097739310) (lf 10268893319) (lf 10268893319)) (node (lf 846777897163571364) (lf 1144050658216755320) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070931) (lf 7674566195271317061658) (lf 14967070931) (lf 14967070931)) (lf 16980599021)) (node (node (lf 120958896832669) (lf 1035945575126450262) (lf 120958896832669) (lf 120958896832669)) (node (lf 35738221977629) (lf 1071955128611618852) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321377) (lf 8560136014899087638560) (lf 15101321377) (lf 15101321377)) (lf 3195163)) (node (node (lf 11208532131) (lf 7084306414808068325404) (lf 11208532131) (lf 11208532131)) (node (lf 680003) (lf 639585918440816648) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 120952453627946) (lf 136904835899561) (lf 136904835899561)) (lf 3162463))) (node (node (node (lf 13490135177) (lf 1116999920441557020) (lf 13490135177) (lf 13490135177)) (node (lf 7315365933) (lf 1035937877001551916) (lf 7315365933) (lf 7315365933)) (node (lf 8043744303020015894674) (lf 738668408778031118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 8560289163674697580624) (lf 7852564565) (lf 7852564565))) (node (node (lf 87971199107208) (lf 1026927929504596020) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564823) (lf 990890333439754248) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 1071941381091835930) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 14093884496544902398014)) (node (node (lf 105014166282383) (lf 1117019164512288870) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 1071960072789655603) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162274341) (lf 8117504229121800667168) (lf 59930162274341) (lf 59930162274341)) (lf 3309867)) (node (node (lf 99517413531813) (lf 7084360458003596869660) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 6936696422425988169736) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846282987) (lf 1062970465587003434) (lf 16846282987) (lf 16846282987)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 702645109250031640) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 9371954881531346681884) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 846751501300236296) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 8560280145480326545468) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027071631) (lf 109964250382376) (lf 14027071631) (lf 14027071631)) (node (lf 130854635823270) (lf 1008916279774150708) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951430) (lf 1044913185855406094) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121032761)) (node (node (lf 2214830107) (lf 1026927930309902400) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 1112503467505221658) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 8191345245313766752282) (lf 140202833862871) (lf 140202833862871)) (lf 1144052860462039232)) (node (node (lf 35736342732825) (lf 9150359763266782461976) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 990900781685899334) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 1062939679261016100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205))) (node (node (node (lf 1105927) (lf 1026904287253135384) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 900822191330246696) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 8191291192222633558024) (lf 7449731143) (lf 7449731143)) (node (lf 860241) (lf 1044949469739221060) (lf 860241) (lf 860241))) (node (node (lf 3557007385) (lf 963877534184423468) (lf 3557007385) (lf 3557007385)) (node (lf 417827) (lf 1008923977697722454) (lf 417827) (lf 417827)) (node (lf 1549291054145634328) (lf 8707854072781503954958) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17114816731)) (node (node (lf 499741) (lf 139651400097918) (lf 499741) (lf 499741)) (node (lf 1548349) (lf 1112511164489383968) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 87965493968928) (lf 6510338129) (lf 6510338129)) (lf 3293453)) (node (node (lf 15100813471) (lf 9150548914451132366872) (lf 15100813471) (lf 15100813471)) (node (lf 4362575905) (lf 1071977664975962163) (lf 4362575905) (lf 4362575905)) (node (lf 7047274537) (lf 8707800041680603316260) (lf 7047274537) (lf 7047274537)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 878307490923020316) (lf 13355901063) (lf 13355901063)) (node (lf 368683) (lf 9150620980841263448104) (lf 368683) (lf 368683)) (node (lf 184724396580942) (lf 7674539167076483022862) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 8707800060372300988486) (lf 1859795) (lf 1859795))) (node (node (lf 14429642887) (lf 1026916381881040942) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675319574692) (lf 9150593983432754987092) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846119067) (lf 8707583863400931000346) (lf 16846119067) (lf 16846119067)) (lf 16980549869)) (node (node (lf 18144022421519) (lf 1026943869671735392) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311901) (lf 120958292295722) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206689) (lf 936836688792551456) (lf 15101206689) (lf 15101206689)) (lf 3359007)) (node (node (lf 29140078370853) (lf 8486258964412544385052) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221260487139394) (lf 8190993954647226564616) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117020816129425576) (lf 130849266237482) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375461))) (node (node (node (lf 1171595) (lf 783713205909569566) (lf 1171595) (lf 1171595)) (node (lf 7315365933) (lf 9150539918246993887276) (lf 7315365933) (lf 7315365933)) (node (lf 7852499029) (lf 8707601871202370748430) (lf 7852499029) (lf 7852499029)) (node (lf 16712114405) (lf 8781695128555888640080) (lf 16712114405) (lf 16712114405))) (node (node (lf 101165808427144) (lf 1144021519816441908) (lf 101165808427144) (lf 101165808427144)) (node (lf 2023575) (lf 1062947927477813256) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 891797393312874522) (lf 139103053717661) (lf 139103053717661)) (lf 17114718399)) (node (node (lf 105014032031887) (lf 5829873772398985314328) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 114361222430788) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132963) (lf 8781587015776552484896) (lf 130307766132963) (lf 130307766132963)) (lf 3424565)) (node (node (lf 125905424130181) (lf 7084387479601361141788) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 8707583853505326350344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389500973) (lf 1062977062656868394) (lf 8389500973) (lf 8389500973)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 878294296514854936) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 7084306415907579953182) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 8707709954294892953608) (lf 1794243) (lf 1794243)) (node (lf 1076488969238724782) (lf 8781650081564498575420) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13959807112) (lf 1026913083346157608) (lf 13959807112) (lf 13959807112)) (node (lf 3154485289) (lf 1135017069743407162) (lf 3154485289) (lf 3154485289)) (node (lf 9076798001593970114710) (lf 8117459183229922230286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238713)) (node (node (lf 237595) (lf 1144021520621748288) (lf 237595) (lf 237595)) (node (lf 34638710399019) (lf 98417028448288) (lf 34638710399019) (lf 34638710399019)) (node (lf 140202699612375) (lf 8707863086577828479002) (lf 140202699612375) (lf 140202699612375)) (lf 3252619)) (node (node (lf 10625756950164884652056) (lf 8265006119719660945432) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 1044943977214443590) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 8191201135623248773156) (lf 131407277777063) (lf 131407277777063)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 1135014318682636312) (lf 4764803079) (lf 4764803079)) (node (lf 828755251310133384) (lf 963880282695057448) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731087) (lf 8191345235418162102280) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 1044956066809086020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243022086335823890) (lf 1035935128222482476) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1466531) (lf 1144031966519083094) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 8707908115977032499214) (lf 6241869907) (lf 6241869907)) (lf 9372081034554964132026)) (node (node (lf 103914654638235) (lf 1026937276360065108) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311931) (lf 98417297096740) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321697) (lf 999887084515049504) (lf 6510321697) (lf 6510321697)) (lf 3244303)) (node (node (lf 15100813469) (lf 900806797361922076) (lf 15100813469) (lf 15100813469)) (node (lf 12953575585) (lf 1071978769118249054) (lf 12953575585) (lf 12953575585)) (node (lf 8121032745) (lf 891816085010481194) (lf 8121032745) (lf 8121032745)) (lf 3211609))) (node (node (node (lf 145138219294726) (lf 954870333855924252) (lf 145138219294726) (lf 145138219294726)) (node (lf 59926403964965) (lf 9297969755648862617644) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839167571) (lf 8781343811501069385742) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8707854103567829532742) (lf 2007157) (lf 2007157))) (node (node (lf 2214797321) (lf 1144021519413788718) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 639585917299965960) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 7674584209669826576410) (lf 68725987057749) (lf 68725987057749)) (lf 16980484285)) (node (node (lf 86441664369572614550765582) (lf 1135030264486920288) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570745373) (lf 130853897093162) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 1062937480237973536) (lf 15504023779) (lf 15504023779)) (lf 3277089)) (node (node (lf 10773132750418941878306) (lf 6862963500321660567580) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12027736550504854511682) (lf 693629112224530440) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 1071965570347876394) (lf 1925227) (lf 1925227)) (lf 3359079))) (node (node (node (lf 17985536028) (lf 878307491057238046) (lf 17985536028) (lf 17985536028)) (node (lf 15839232173) (lf 9371954890327439704108) (lf 15839232173) (lf 15839232173)) (node (lf 6241820741) (lf 990869989521440782) (lf 6241820741) (lf 6241820741)) (node (lf 16980549845) (lf 8781650099156684619868) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404368998033204142098) (lf 954870335869190202) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543129) (lf 936826793187762190) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 1044919782925172762) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17114833145)) (node (node (lf 8191075032088930599054) (lf 6420178589958019465240) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971869) (lf 122057803939908) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132901) (lf 8781641058972081029152) (lf 130307766132901) (lf 130307766132901)) (lf 3424567)) (node (node (lf 125906229436549) (lf 900825489059872796) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035209) (lf 7674584199774221926408) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 936852081955340348) (lf 130307833233580) (lf 130307833233580)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 878304192119652376) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 7084333437505344225310) (lf 2751766537) (lf 2751766537)) (node (lf 1925259) (lf 990866690986770440) (lf 1925259) (lf 1925259)) (node (lf 7449976937) (lf 936857579513495620) (lf 7449976937) (lf 7449976937))) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 532527) (lf 1144024269400817728) (lf 532527) (lf 532527)) (node (lf 8120967255) (lf 8781541969884674048014) (lf 8120967255) (lf 8120967255)) (lf 8523849851)) (node (node (lf 6241361947) (lf 123158725681248) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559963) (lf 87968916733984) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 738678302637850656) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211529)) (node (node (lf 88521357631641) (lf 963880281621315608) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 999913478498795600) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 999889283538518052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 878294296783290396) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962452104) (lf 1117002670025932840) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027448463) (lf 8560289124092278980616) (lf 14027448463) (lf 14027448463)) (node (lf 2007251) (lf 1062971565098647620) (lf 2007251) (lf 2007251))) (node (node (lf 1243039680132513816) (lf 810743599766863918) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 7852171301) (lf 1117018065336205412) (lf 7852171301) (lf 7852171301)) (node (lf 14967087323) (lf 720660605593452570) (lf 14967087323) (lf 14967087323)) (lf 14020088513050675347516)) (node (node (lf 103364831715482) (lf 1144030866671910996) (lf 103364831715482) (lf 103364831715482)) (node (lf 33539064438813) (lf 990890335318802468) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321437) (lf 846764695439769632) (lf 15101321437) (lf 15101321437)) (lf 3227925)) (node (node (lf 8265006124671624773784) (lf 9150296715071022415900) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 869299194305118368) (lf 1071986465699643500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835915977) (lf 1062952873400696874) (lf 136904835915977) (lf 136904835915977)) (lf 3195229))) (node (node (node (lf 13490004103) (lf 1026906486276390940) (lf 13490004103) (lf 13490004103)) (node (lf 4094009381) (lf 900825490133614636) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 7674566188674247294990) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 8781650087062056714310) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410057) (lf 109964250480692) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 135798813392904) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 84666959085594) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9335178535360133824700)) (node (node (lf 105014166282395) (lf 1117018065000661092) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 990895284127760444) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 8191246169420499304480) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 125905424130211) (lf 9297933718055750565916) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 8117261021547782684680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1062963868517138474) (lf 16040960235) (lf 16040960235)) (lf 3309935))) (node (node (node (lf 1216014783430647814) (lf 1008913529518686238) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3154468879) (lf 9298113871936450363438) (lf 3154468879) (lf 3154468879)) (node (lf 16376307922) (lf 8117414147233648443406) (lf 16376307922) (lf 16376307922)) (node (lf 16443416757) (lf 8781695136252470034526) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 1135009370007896122) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 1062947927880466446) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 8117459189826991996954) (lf 69825498701911) (lf 69825498701911)) (lf 17114800321)) (node (node (lf 8191210140077751713934) (lf 7822176175558769311768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 129754385449028) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041039229092) (lf 8707908125872637149216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 1008916278163537948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839325832) (lf 74771354435592) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 1062952873400762428) (lf 1957999) (lf 1957999)) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 8265096193911231774748) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 1044909887320309768) (lf 876611) (lf 876611)) (node (lf 110621361574202983892762670) (lf 8707755018878469062716) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7600842271574514024582) (lf 878304193193394216) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 9297996781644673400884) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631495) (lf 936826793187901454) (lf 122609976631495) (lf 122609976631495)) (lf 2089207)) (node (node (lf 8043618171440365453450) (lf 1008911878976176192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 98416626008090) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 8560226083593100328986) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16711950529)) (node (node (lf 35736342749209) (lf 6420241640352802766872) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 135805658841156) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 936838887815594020) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 963877532842246168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 7084324435803647606824) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747535) (lf 7674737322161552801800) (lf 7449747535) (lf 7449747535)) (node (lf 909393) (lf 1071965570347876420) (lf 909393) (lf 909393))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474180087848) (lf 1008922878186094676) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8120868889) (lf 8781587005880947834894) (lf 8120868889) (lf 8120868889)) (lf 16980599003)) (node (node (lf 4093911069) (lf 136352865214584) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029082) (lf 990890335050367008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 8560027928508030550048) (lf 6510338141) (lf 6510338141)) (lf 3195149)) (node (node (lf 106113677910169) (lf 8265096191712208519192) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 999920075568562268) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 8117459195324550135844) (lf 7047274597) (lf 7047274597)) (lf 3342667))) (node (node (node (lf 10134610055) (lf 837755301926486044) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8265105207707556298792) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 5903651735997144842254) (lf 14966972559) (lf 14966972559)) (node (lf 2056419) (lf 8117504250012521594950) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 963877534318641198) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 1144052857240010876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 8117288053041151606810) (lf 16846151899) (lf 16846151899)) (lf 16980599005)) (node (node (lf 1302559) (lf 1117010368419266646) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 103366105989162) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101305041) (lf 8707709967489032486944) (lf 15101305041) (lf 15101305041)) (lf 3277083)) (node (node (lf 15235063971) (lf 900812294920142876) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 7305550239107557474312) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 122052099473450) (lf 128108474212521) (lf 128108474212521)) (lf 3211615))) (node (node (node (lf 13490266249) (lf 1134992877333479452) (lf 13490266249) (lf 13490266249)) (node (lf 892973) (lf 1117002670294368300) (lf 892973) (lf 892973)) (node (lf 1744981) (lf 7305649321597894688782) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 8707863116264642429008) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165808427158) (lf 1035935128759353396) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023615) (lf 999897532694511624) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 846761396904886298) (lf 139103322218709) (lf 139103322218709)) (lf 17114816751)) (node (node (lf 122606352326799) (lf 1135033563021803622) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138589) (lf 1071960077420576828) (lf 106115557138589) (lf 106115557138589)) (node (lf 107598678076773038304280644) (lf 8191291205416773091360) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873)) (node (node (lf 95119098552453) (lf 900818891990007836) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489772093634) (lf 720650711733633032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 1071977664975962154) (lf 1941613) (lf 1941613)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 878287699444989976) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 9150611967044938924060) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 8117414143935113560072) (lf 1794255) (lf 1794255)) (node (lf 140203773255855) (lf 8707854098070271393852) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14027071625) (lf 954870334661230632) (lf 14027071625) (lf 14027071625)) (node (lf 130853629116558) (lf 1135017069340753972) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108007568553951382) (lf 1062927584633323534) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 13872496543863466164280)) (node (node (lf 2214830107) (lf 1035935129564659776) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 1071941381091909658) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 8560280126788628873242) (lf 123710025162911) (lf 123710025162911)) (lf 139654889996480)) (node (node (lf 53330676293661) (lf 7822203197156533583896) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 1112510067527876678) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777123) (lf 846766894463025188) (lf 131407277777123) (lf 131407277777123)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 1026927927625547800) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160357) (lf 900825489865179176) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 8560226073697495678984) (lf 5302181903) (lf 5302181903)) (node (lf 1657385143260479568) (lf 1062963868517138500) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5704491033) (lf 1008913530458210348) (lf 5704491033) (lf 5704491033)) (node (lf 417811) (lf 1026938376207237206) (lf 417811) (lf 417811)) (node (lf 12691900407449786155032) (lf 8781641049076476379150) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 17114816699)) (node (node (lf 761885) (lf 963886881576763476) (lf 761885) (lf 761885)) (node (lf 35738222026805) (lf 1071944679626792992) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338081) (lf 891800691847544864) (lf 6510338081) (lf 6510338081)) (lf 3326221)) (node (node (lf 10805813401) (lf 9150593950447406153752) (lf 10805813401) (lf 10805813401)) (node (lf 4362543137) (lf 1071977669606621276) (lf 4362543137) (lf 4362543137)) (node (lf 8121032805) (lf 8781587017975575740452) (lf 8121032805) (lf 8121032805)) (lf 3260753))) (node (node (node (lf 13356032135) (lf 109961632899100) (lf 13356032135) (lf 13356032135)) (node (lf 7315234859) (lf 6862999537914772619308) (lf 7315234859) (lf 7315234859)) (node (lf 14027448521) (lf 8117261024846317568014) (lf 14027448521) (lf 14027448521)) (node (lf 1859763) (lf 8781587036667273412678) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 1035935128356700206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417831) (lf 9371954912317672259668) (lf 417831) (lf 417831)) (node (lf 9224371956933029675162) (lf 8781370839695903424538) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549853)) (node (node (lf 52229017165839) (lf 1026943873429831776) (lf 52229017165839) (lf 52229017165839)) (node (lf 33538661785629) (lf 127555362160682) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714698912) (lf 990879885126303776) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440927)) (node (node (lf 55528357437477) (lf 9150341751067296202780) (lf 55528357437477) (lf 55528357437477)) (node (lf 178126521409602) (lf 8707502788712033533960) (lf 178126521409602) (lf 178126521409602)) (node (lf 1049465172316979368) (lf 936857579513495594) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391845))) (node (node (node (lf 1269899) (lf 878297595452440606) (lf 1269899) (lf 1269899)) (node (lf 130304812884133) (lf 8265105209906579554348) (lf 130304812884133) (lf 130304812884133)) (node (lf 761941) (lf 846754799298101262) (lf 761941) (lf 761941)) (node (lf 16712114389) (lf 8781713142954398154832) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 864793392365174842) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1071955126732570632) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520916) (lf 936833390257668122) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114587327)) (node (node (lf 122606218076303) (lf 7084252369413516525592) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 135803645329476) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108474425509) (lf 8191345248612301635616) (lf 128108474425509) (lf 128108474425509)) (lf 3473717)) (node (node (lf 99517413499013) (lf 900822190524940316) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 8781370829800298774536) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639781) (lf 1071984262045827114) (lf 139104127639781) (lf 139104127639781)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 878296495538143256) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 7895981169550786134046) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 8781496930589865377800) (lf 1925315) (lf 1925315)) (node (lf 1144045712696787118) (lf 8707908141265799938108) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 13959954574) (lf 1026927928699289640) (lf 13959954574) (lf 13959954574)) (node (lf 385069) (lf 1144024268998164538) (lf 385069) (lf 385069)) (node (lf 6510272597) (lf 8191246159524894654478) (lf 6510272597) (lf 6510272597)) (lf 16712016057)) (node (node (lf 4093878299) (lf 116561655455828) (lf 4093878299) (lf 4093878299)) (node (lf 33539064422427) (lf 1112492472791433248) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 8781650062872800903194) (lf 140202699579551) (lf 140202699579551)) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 8412580072309605793816) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 1112516664597741638) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 891802890871013412) (lf 128108608413863) (lf 128108608413863)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 1144021517937393688) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468516) (lf 1008916278968844328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027448519) (lf 8560280116893024223240) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 1062970465587003460) (lf 2023669) (lf 2023669))) (node (node (lf 1243039678521868306) (lf 1116999921515298860) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1466515) (lf 1117015866312949856) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 8781695092272004923406) (lf 8255152219) (lf 8255152219)) (lf 2072701)) (node (node (lf 121506840682651) (lf 1035944475614822484) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504365) (lf 135800692441124) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 1044923081459843104) (lf 53332555735073) (lf 53332555735073)) (lf 3260687)) (node (node (lf 12953329817) (lf 7822131141761518780444) (lf 12953329817) (lf 12953329817)) (node (lf 12953559225) (lf 1062977067421630568) (lf 12953559225) (lf 12953559225)) (node (lf 136904835916005) (lf 936852081955274794) (lf 136904835916005) (lf 136904835916005)) (lf 3227993))) (node (node (node (lf 1188972293469052934) (lf 963877533110681628) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4094009387) (lf 7084387488397454164012) (lf 4094009387) (lf 4094009387)) (node (lf 102157552558725185994768402) (lf 6936696425724523053070) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389599349) (lf 8781641079862801956934) (lf 8389599349) (lf 8389599349))) (node (node (lf 270361) (lf 837768496066019380) (lf 270361) (lf 270361)) (node (lf 1515687) (lf 639585921863368712) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 8191093043734633545754) (lf 53332555767837) (lf 53332555767837)) (lf 16980353213)) (node (node (lf 86441664369572064459407374) (lf 1144037463741677664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187757) (lf 103366106054716) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 1071944679626932256) (lf 15369789603) (lf 15369789603)) (lf 3227941)) (node (node (lf 10773348923201055662114) (lf 7084324429206577840156) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12027664488512300269574) (lf 6936669400828223897608) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 990906273405468714) (lf 7449976939) (lf 7449976939)) (lf 3408231))) (node (node (node (lf 17985536028) (lf 109964250300446) (lf 17985536028) (lf 17985536028)) (node (lf 129754989961380) (lf 7822284274044454305838) (lf 129754989961380) (lf 129754989961380)) (node (lf 134155184283858) (lf 1062927584633110542) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549813) (lf 8781695135152958406748) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501156891) (lf 1026922978950807610) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120705081) (lf 936847138313863182) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 1062934181703090202) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17114833121)) (node (node (lf 8191210140627843104918) (lf 7084261376612771282968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905906333) (lf 135804584968260) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644005) (lf 8560289137286418513952) (lf 134705812644005) (lf 134705812644005)) (lf 3522871)) (node (node (lf 6641602578041397330052) (lf 8265006121918684200988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557309112518) (lf 8117306057544056471560) (lf 127557309112518) (lf 127557309112518)) (node (lf 138554371817644) (lf 990895278289092668) (lf 138554371817644) (lf 138554371817644)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 864774700667502616) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 8265006123018195828766) (lf 7046766629) (lf 7046766629)) (node (lf 1053962173398139018) (lf 999873890375729160) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 7449976913) (lf 990900775847247940) (lf 7449976913) (lf 7449976913))) (node (node (lf 188435) (lf 1144021519011135528) (lf 188435) (lf 188435)) (node (lf 4362444841) (lf 8486457142587358347328) (lf 4362444841) (lf 4362444841)) (node (lf 6510272537) (lf 8117504219226196017166) (lf 6510272537) (lf 6510272537)) (lf 8389615675)) (node (node (lf 51131384569883) (lf 125357748478052) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 135800424005664) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 738678304382681120) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227913)) (node (node (lf 10805829789) (lf 1008916277895102488) (lf 10805829789) (lf 10805829789)) (node (lf 17114325179) (lf 1044949474772582480) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 1044925280483311652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 774704907143184412) (lf 9597689991) (lf 9597689991)) (node (lf 10994520702001000833058) (lf 1135017068535447592) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14966972615) (lf 8707863076682223829000) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 1071978764487606340) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 878300895061114926) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 1144039663100477540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 6936696432321592819738) (lf 14832853203) (lf 14832853203)) (lf 14020088513050675216444)) (node (node (lf 120957017759898) (lf 1008923977362178134) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570860077) (lf 1044933530847346724) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212065) (lf 7305757417884556427296) (lf 123710025212065) (lf 123710025212065)) (lf 3277077)) (node (node (lf 1335331) (lf 9371657643955939688476) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1112519965682810988) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 1071960072789655594) (lf 136904835915945) (lf 136904835915945)) (lf 3244381))) (node (node (node (lf 10268778629) (lf 1026927927893983260) (lf 10268778629) (lf 10268778629)) (node (lf 368677) (lf 9298023798844391161900) (lf 368677) (lf 368677)) (node (lf 14698602707) (lf 8117288046444081840142) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 8560280156475442823248) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954929289) (lf 954870335466537012) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 891811141637423112) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 936833390257455130) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2089087)) (node (node (lf 122606352326811) (lf 1135032459752079460) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 1112510066856788028) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971973) (lf 8560181050895361425440) (lf 59930430971973) (lf 59930430971973)) (lf 3162411)) (node (node (lf 99517413499043) (lf 9371720694350722990108) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 8191047997842755108872) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726115) (lf 1071971067906097194) (lf 15906726115) (lf 15906726115)) (lf 3457393))) (node (node (node (lf 1216014783430770703) (lf 1026907585788018718) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7449468971) (lf 8265105211006091182126) (lf 7449468971) (lf 7449468971)) (node (lf 134155184283858) (lf 8191201123528620867598) (lf 134155184283858) (lf 134155184283858)) (node (lf 991351) (lf 8781713150650979549278) (lf 991351) (lf 991351))) (node (node (lf 120409073901723) (lf 1135014320964337722) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 1112518859862933518) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 8560181047596826542106) (lf 53332690001951) (lf 53332690001951)) (lf 17114603713)) (node (node (lf 1318945) (lf 7895963151853741735960) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 135805524607044) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1062977070778040484) (lf 8781695102167609573408) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 1026930676673052700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112456) (lf 891787497708011528) (lf 127557309112456) (lf 127557309112456)) (node (lf 8523735143) (lf 1071960072789721148) (lf 8523735143) (lf 8523735143)) (lf 3441021))))) (node (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 8265105201110486532124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 876635) (lf 1062924286098227208) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 8781541995173441486908) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805698697) (lf 864783496760524840) (lf 10805698697) (lf 10805698697)) (node (lf 131404458745999) (lf 9298023803242437673012) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 990869989521653774) (lf 118211661586583) (lf 118211661586583)) (lf 2023655)) (node (node (lf 8043618172539877081226) (lf 1008913531800387648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 135800021352474) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186910) (lf 8707800036183045177370) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 139654890193120)) (node (node (lf 53328528793625) (lf 7822194189957278826520) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 936857586157355078) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 990882084149346340) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 1008889888743620632) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 900814494748737576) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465167) (lf 8117459179931387346952) (lf 5436465167) (lf 5436465167)) (node (lf 893033) (lf 990906273405468740) (lf 893033) (lf 893033))) (node (node (lf 945853788618670227) (lf 109964250415148) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 434227) (lf 1117009269243183188) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 8191345238716696985614) (lf 8120967193) (lf 8120967193)) (lf 16980598971)) (node (node (lf 6241394717) (lf 138551888470140) (lf 6241394717) (lf 6241394717)) (node (lf 1126003273486450842) (lf 1112510064977739808) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 8707601881097975398432) (lf 53332690051153) (lf 53332690051153)) (lf 3244301)) (node (node (lf 123705863954585) (lf 9150539907251877609496) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592317) (lf 1044956071842349148) (lf 4362592317) (lf 4362592317)) (node (lf 57731273498665) (lf 8117504231320823922724) (lf 57731273498665) (lf 57731273498665)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 878304192388087836) (lf 11208351879) (lf 11208351879)) (node (lf 3020251173) (lf 8486529186987256873000) (lf 3020251173) (lf 3020251173)) (node (lf 16040714383) (lf 693632412504244238) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 8191291226307494019142) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1008901983371526190) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925874) (lf 8265105231896812109908) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070875) (lf 8191075029336124031002) (lf 14967070875) (lf 14967070875)) (lf 16980598973)) (node (node (lf 18144022454287) (lf 1135024766928781398) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221912093) (lf 12013043754) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890896033) (lf 8781496943784004911136) (lf 123709890896033) (lf 123709890896033)) (lf 3293467)) (node (node (lf 1017911383462019235) (lf 8264898035527627112476) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1728707) (lf 7674485120582419595272) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 127550328700970) (lf 136904835670185) (lf 136904835670185)) (lf 3244383))) (node (node (node (lf 110512261243017) (lf 1135014318951071772) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 1144024268058640428) (lf 4094009381) (lf 4094009381)) (node (lf 5704933445) (lf 7674584203072756809742) (lf 5704933445) (lf 5704933445)) (node (lf 7852433461) (lf 8781650092559614853200) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338640520) (lf 1116999922052169780) (lf 101165338640520) (lf 101165338640520)) (node (lf 1368215) (lf 1044933528968298504) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 8117414153830718210074) (lf 123709890928797) (lf 123709890928797)) (lf 17114816735)) (node (node (lf 122608365609119) (lf 1144040762276560998) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 108863664209988) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304280612) (lf 8560226086891635212320) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413)) (node (node (lf 125905692598437) (lf 8264952078723155656732) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 7674566185375712411656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 1062971565098647594) (lf 8389501029) (lf 8389501029)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 711652313336627224) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9150620974244193681436) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 8191201120230085984264) (lf 1925327) (lf 1925327)) (node (lf 1144045712696983758) (lf 8560289152679581302844) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10738581640) (lf 963877533915988008) (lf 10738581640) (lf 10738581640)) (node (lf 130854635823246) (lf 1144024268595511348) (lf 130854635823246) (lf 130854635823246)) (node (lf 1108003719927611542) (lf 1071934784022282254) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114409)) (node (node (lf 33537319477275) (lf 1116999922857476160) (lf 33537319477275) (lf 33537319477275)) (node (lf 9150449853405299277976) (lf 1071955127940530202) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862863) (lf 8707854079378573721626) (lf 140202833862863) (lf 140202833862863)) (lf 139654621561024)) (node (node (lf 53330676293657) (lf 7084360455804573614104) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 999907980940656710) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643271) (lf 7305757420083579682852) (lf 128108608643271) (lf 128108608643271)) (lf 3260741))) (node (node (node (lf 1543577607) (lf 1035935126880305176) (lf 1543577607) (lf 1543577607)) (node (lf 128104447385737) (lf 7822284270745919422504) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 8707800026287440527368) (lf 7449862223) (lf 7449862223)) (node (lf 1007733) (lf 1071971067906097220) (lf 1007733) (lf 1007733))) (node (node (lf 5704687641) (lf 1026915282369413164) (lf 5704687641) (lf 5704687641)) (node (lf 1482931) (lf 1035945575461994582) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 8707863079980758712334) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 6241624093) (lf 1008922877850550356) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026797) (lf 98417296883748) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689952801) (lf 936836688792338464) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 123705863938201) (lf 9150620972045170425880) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806208975238779568160) (lf 1044957171353976926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258153) (lf 8191345250811324891172) (lf 7047258153) (lf 7047258153)) (lf 3342673))) (node (node (node (lf 1122313) (lf 109964250284060) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 7084360466799689891884) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206729) (lf 8559982882616152113166) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 8191345269503022563398) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1116988374428614702) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 9150593984532266614870) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 738675004102967322) (lf 1810525) (lf 1810525)) (lf 16980549821)) (node (node (lf 52228882915343) (lf 1035951072684589152) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 129754385449002) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 999887084515262496) (lf 6913040483) (lf 6913040483)) (lf 3178785)) (node (node (lf 55528894308389) (lf 6420241642551826022428) (lf 55528894308389) (lf 55528894308389)) (node (lf 178127595151426) (lf 8781289765007005958152) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117020816129196200) (lf 990900775847247914) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424613))) (node (node (node (lf 2195484) (lf 878300893987373086) (lf 2195484) (lf 2195484)) (node (lf 12617883812) (lf 9371909854331165917228) (lf 12617883812) (lf 12617883812)) (node (lf 7852433477) (lf 78069889318926) (lf 7852433477) (lf 7852433477)) (node (lf 16712114357) (lf 8560289170271767347292) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 878307492936286266) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 1112477078420455438) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 990876586591420442) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 140203773386943)) (node (node (lf 122608365592719) (lf 7822122132363240767512) (lf 122608365592719) (lf 122608365592719)) (node (lf 103915996946589) (lf 120958292295748) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681061) (lf 8560280130087163756576) (lf 130307497681061) (lf 130307497681061)) (lf 3522869)) (node (node (lf 125906229502117) (lf 8264979100320919928860) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 738665108498317320) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590573) (lf 1071986461069115434) (lf 139104127590573) (lf 139104127590573)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 783709907374686232) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 8264916051025648255006) (lf 2751782949) (lf 2751782949)) (node (lf 1925339) (lf 891787497708224520) (lf 1925339) (lf 1925339)) (node (lf 1144045712428351662) (lf 8781695117560772362300) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 114359947870344) (lf 1035935127954047016) (lf 114359947870344) (lf 114359947870344)) (node (lf 4362461225) (lf 8265096210403906191418) (lf 4362461225) (lf 4362461225)) (node (lf 8120885333) (lf 8560181040999756775438) (lf 8120885333) (lf 8120885333)) (lf 1121531563521933496)) (node (node (lf 6241361947) (lf 116561655914580) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124558541550665770) (lf 87965494042656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161194702) (lf 8781695098869074690074) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3547567)) (node (node (lf 10625756967207516225560) (lf 9298023787849274884120) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 1062958375723958342) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 936838887815807012) (lf 131407143526599) (lf 131407143526599)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 711654512359882780) (lf 4764852231) (lf 4764852231)) (node (lf 1044928033423917192) (lf 1026930677478359080) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966989007) (lf 8707854069482969071624) (lf 14966989007) (lf 14966989007)) (node (lf 2056437) (lf 1071977664975962180) (lf 2056437) (lf 2056437))) (node (node (lf 1243039680132481042) (lf 1135014320024813612) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1482805) (lf 1144037464077221984) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 8781713106670514438158) (lf 6241869851) (lf 6241869851)) (lf 68726792364093)) (node (node (lf 121508719730843) (lf 1117009268907638868) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 891811143516471332) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510223393) (lf 1062937480237760544) (lf 6510223393) (lf 6510223393)) (lf 3326223)) (node (node (lf 15100813465) (lf 7895918118056491204636) (lf 15100813465) (lf 15100813465)) (node (lf 12953559201) (lf 1071984262045827123) (lf 12953559201) (lf 12953559201)) (node (lf 128108608659657) (lf 990895278289027114) (lf 128108608659657) (lf 128108608659657)) (lf 3277145))) (node (node (node (lf 145138219417609) (lf 1008892087766876188) (lf 145138219417609) (lf 145138219417609)) (node (lf 59927477723179) (lf 900822191598682156) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430150867) (lf 720654010268516366) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 8560289158177139441734) (lf 8121131109) (lf 8121131109))) (node (node (lf 204809) (lf 878304193998700596) (lf 204809) (lf 204809)) (node (lf 1515671) (lf 98415417835528) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 8707601877799440515098) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 88521357615255) (lf 1035953271707844708) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 135802303053884) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007331) (lf 7674737335355692335136) (lf 15504007331) (lf 15504007331)) (lf 3309861)) (node (node (lf 10773348927599370608674) (lf 900814493943431196) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736546106338197510) (lf 693629113969360904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 999913472794427434) (lf 7315742763) (lf 7315742763)) (lf 3424615))) (node (node (node (lf 1171471) (lf 963877533244899358) (lf 1171471) (lf 1171471)) (node (lf 129754989961380) (lf 1144024268192858158) (lf 129754989961380) (lf 129754989961380)) (node (lf 14765695186) (lf 1071934784022069262) (lf 14765695186) (lf 14765695186)) (node (lf 16443547861) (lf 8781713149551467921500) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426366930962) (lf 1026927929907249210) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 936826795805245454) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 1071941381092048922) (lf 1826911) (lf 1826911)) (lf 17114833089)) (node (node (lf 8191210140627843104910) (lf 8264852997332330070040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697948) (lf 127555362160708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079461) (lf 8707863089876363362336) (lf 134706081079461) (lf 134706081079461)) (lf 3359035)) (node (node (lf 8412526040113757855906) (lf 9298023790048298139676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362699792520) (lf 8781388844198808289288) (lf 114362699792520) (lf 114362699792520)) (node (lf 1135037413930598572) (lf 999902477678051388) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 878307490654584856) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 1144024267119116318) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 1044909887320522760) (lf 1695823) (lf 1695823)) (node (lf 909421) (lf 999907975236206660) (lf 909421) (lf 909421))) (node (node (lf 221203) (lf 878297596391964716) (lf 221203) (lf 221203)) (node (lf 368681) (lf 8486466149786613104704) (lf 368681) (lf 368681)) (node (lf 8120885273) (lf 8191291195521168441358) (lf 8120885273) (lf 8120885273)) (lf 8523833403)) (node (node (lf 270365) (lf 125357748936804) (lf 270365) (lf 270365)) (node (lf 138001528610971) (lf 891811143248035872) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918370892693662) (lf 7674584212968361459744) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260681)) (node (node (lf 106113677910173) (lf 1117002668952191000) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226783) (lf 1062963873282097232) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 1062939679261229092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195211))) (node (node (node (lf 10134560903) (lf 878296495806578716) (lf 10134560903) (lf 10134560903)) (node (lf 10994736874783114616866) (lf 1144024267790204968) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 16040714439) (lf 8781650052977196253192) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 1062977062656868420) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 878307492130979886) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 1117019164847833190) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846135515) (lf 720660607338283034) (lf 16846135515) (lf 16846135515)) (lf 14020088513050138345532)) (node (node (lf 990895282853224602) (lf 1026938372113596502) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860061) (lf 1062947929356861476) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321425) (lf 8117414157129253093408) (lf 15101321425) (lf 15101321425)) (lf 3326229)) (node (node (lf 2885984291) (lf 6346436651858344083484) (lf 2885984291) (lf 2885984291)) (node (lf 565315) (lf 5682236760618164142088) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 108856349327402) (lf 128108608430249) (lf 128108608430249)) (lf 3277149))) (node (node (node (lf 13490004101) (lf 1035935127148740636) (lf 13490004101) (lf 13490004101)) (node (lf 7315234853) (lf 954873083708735532) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 8707583856803861233678) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 8707854109065387671632) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 963877534721294388) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466519) (lf 936847137911209992) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 990876586591207450) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14093884496544902529118)) (node (node (lf 88521357582479) (lf 1135032463510175844) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 999902483382517820) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930430971941) (lf 8707755003485306273824) (lf 59930430971941) (lf 59930430971941)) (lf 3195179)) (node (node (lf 125905692565667) (lf 7084333436405832597532) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520135) (lf 8559982879317617229832) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846266603) (lf 999920069864292394) (lf 16846266603) (lf 16846266603)) (lf 3482023))) (node (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 7449468943) (lf 9298167915131978907694) (lf 7449468943) (lf 7449468943)) (node (lf 16376365269) (lf 8560136005003482988558) (lf 16376365269) (lf 16376365269)) (node (lf 1040503) (lf 8781713156148537688168) (lf 1040503) (lf 1040503))) (node (node (lf 6862900449933387776138) (lf 109964250579008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 1071934784022142990) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 8781541976481743814682) (lf 69825498701855) (lf 69825498701855)) (lf 16980582625)) (node (node (lf 18144022470681) (lf 8264898033328603856920) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 130849266237491) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 8781713116566119088160) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3375425)) (node (node (lf 8412526040113757855876) (lf 1117002669220626460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 936823494652805128) (lf 745551) (lf 745551)) (node (lf 7449927727) (lf 8117459208518689669180) (lf 7449927727) (lf 7449927727)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p30358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8633886da8f7f1efc3ec8fdf8e5201ca0b4c16905d93f7625e86509fb7090c7ecc00501ed3e0e7c184290856399a7ebcf8d0c1d08c611882ec9fab1c543a34775859e1e1c3ba47438fea1d0a7e9c121025e358a7e8c30307753f3e013822f03fd32f665e810d024e339a65ecd3f023632f27e6c22100ad3f2e38d8fc98fea1c9211bc1e7046d3f1e1e3841c9f8b09941258dba9f8700cc7da4e9385623a4a7e0c7bf0fb21e3a7dfc4bb09dd3ef625184e09f770b4c1454fb98dd60a1c30a4fab872a3eac0bc432585620e6c1924fb78e4a1fd438d8fb581b201427d9c125026204646624fb19102229414b889e9f5f123c28d4fad85620c927d5c2d707751f5e3f687d69f53115c32847e18fc218ca7d3c01703f11c4e2ae87129f4b11b426e4fa38a6613727d0c2211f3f036402b4f9d803210727cdc0b50e361ce63fa87388e3b1f9c38e80569f3311a47864f9785c60eea785c6891e153e5606a80b48e771f9c39d4f9384120a2a7c8c2211f1f035c02b432385620c8a3a0c7410fe61d3a79dc4bb1e753c263448f089f1b178c2f086509f1705943674f89875606527c3cf5705da1a543884f8584e627527c1cf811c9a10bc7234f81884a108c72d4f7f88d213827bec02108391b3e2a186ce8ddf1bbc28e4f7b8dd218527bcc6a706453cfe1e486508ebb3cfc3ae4f77860a0eea7b8c4011ee13dd63ec87bf08da1382396c77d0e593c561ff8f148ea71f643a947bb8fea1eea7b9c4490131123e344848e9ee30c541204f6f897614727b6c03d01313da625d86e91ed13dae25d8f698a7614727b3c12500e53d9634486850a413d8e34486850a2d3d8616e864d0b393d7e03787230e4a1fcc3fa87410e3603cc00080528d271a4c3284f5d856e07ea78bc10d1e2e3d3a3a2c7d90e893d6e29885371a991b3e374851c8d8f1b1c36786509eb326842538ac29eaf0ecc1dc82ec9eab0ad415980249ea714c429b8d6c8ecb1f243b24f5182ca14623d7c7af0f82112c1ff84dc9e9f047c037415f82be058c1764f4d84063a0a28fc30901d1146e28f840d0a353d2e063848c9e930c2c11c4f478d3619fc30086e09e8b0abc17f82c686430ac41904f43837e3a627a0c0510e5f1cbc79fc7f30e313cf616b82d302f53cee29e84f09e7300b40388f378e4a1fd438d80508f4b1e942044f35877e112c1e68f338f161ea2798c0711e5f112c796c72d0efa1eba190c39b06413cae0358ef89e5301c439380531e4b1f9c38e49058832104428e881d0a2d21e60608f2501c921c61738288904f1044228806b00c6023a40ec06d00d60e540648170901f203c4828879104d203e438880f103921c60c788709e4f0304072431985520c62792c06d00d63c8e16b82d302e13c8616980e49e3f1dfc400c80310013c760fd82709e3701ac04a4f198972053c0794f178e461fcc3a08f15813e03ca789cf0300e11e2e3fa878a9e2319b47684f0f81e63a7c3914f0d877e3c16782806e9e170324784c457091d3c1e1df80711e0b0f34781c72d0efa1e4a780c7990fce1cca77fc06501251dae3f6876a8eef200c3bb480f8312203a43cc185031e21e277ec39f05113bee105859e9df30e4c77a4ef78ad6194277ac20905113bb61d0861288ff0b3c23f874c8edf0e7477647178e2e1dba772c11f1dc93bce157836705f619d4163475b8fbe1d6a778c2d505113bbe2888edc9ddb01b415886ad065121c60c3887085970abc1654eeb855e0bec16341778ed21faa0b9c17305c605da772c12d1dc93ba60c98ee78e4a1fd43a847858e2e1e12772c06d02263312771cd0d021a35ba770c5530b3d1da63fd87688fa7200c3e947dd8fbe1f72324c64905d93b7e33c82c89dbb0334176428f85620a3a76dc2b10d0a1ab432842c5855e0b12164c2af05913a5600d800d03f607e41b88272862f0aa418b428f8d5a3a52146c28d05c20a3a76bc3091dad3b6605f80e69317262c25089869daf03140734ed58386084a769c78f0e7b1f6439e4ed188ae11ea767c4c102010b0e15782c29d9b0ac435383269d971a0c33589aa9d930ac41904997932a179c4cb45838ce61b6a2bec6831d9103ae2be86390b05038e07582d701c53b1e33b8578935b0c2411c478d8fce1e323d9c78b0fea1eca23fc7ed0ee50fa61e283e888ef11dc31d847e84771ba429f8615082e145a11bc23705aa08ea4d5c30b0d2d269e76389a7135612544d64ec9861a1a5a763c9a31352125c4d249a3893612844d14ec58fe61d72761c3bf0aba0f3a389c0710e4e1c4c3c683ce9d8301cc26f8ebf8e523af63ec87be8ec70efc2b183ce8e2b1c543b14ebb8bb610723c8c7910eaf1f243ab4eb98986194275bc5db0be51d7e3fa875e9d6b09fc03d4e9b9d361d7a759c4c708393a6674c80709d63086c757c03300a53ab62ec827d047d3aae3f987948ee30b3c3b388030ee13aa63ae87f30e453a9e01b807a9d4b01ec200823e9d471c8c750c7f30e5d037606e82ec9d3f1fcc3a04e9d8e863a6e3fa87309d33075439387558fce1d5274bc68704160bb274ac39d06513a4e1ce86ad06493a4622380849d1f076c0f580249d0b0c24062848f1d0a039c21e804300ce0fa2746c305036a03a2745c6850c163a2610785a0949716942d78a4a8acf16942a785669d0f06b40a14e85818a1232741c54f0b153a060ec81e50049) (ReplayFast.packedGroup 6 0xa1414382eca20712640c9510188be123a06fc52901bd43fe7e58fc2a1fb12ec27650fb828a0212864d0c91f8543e60f080249e2f052425c8f16a1ef052487ac4b901e543ce2ec823ea00310ac800416982d605a2878c4b7028e03cc3a08192a1df00b47db4f0587823c1200bc01703f543b62368f94a18b0f1486250eb829a14b487090e983261d4c39a50e788e23e52872c04d05d9438621890e09e2b051c78a8078a1c7027c05a50e1829a01e286fc39b0645437603b80949d4700dc2168147021a01e4751806ea1b70f0482b50d98136041a86bc11f100543562ed8eb380da3aca869c39b0fa1434606c8ffea19f1574866d0af00dd4326864871aa1971cc4864cfc91e9d1fee21f87faa18f09ec0df8ea4a18b176c7ee50c39e064022860c73d0e5142fe12e8070a17b053c78750bb9f023a9a85cc431029e01f285bc54909e142d6215858707a542ce12e8561216301c4857cf03079d42b62ef85dd0ca142ae2fa841d0d6a12bc27050a98cf20b2a853c15d02013c6604f81131e3142960fa81f90aee0b1a851c3d704f21614309501384a2404a850c48307a9404e2ec81bf2025427e12585d900e21e9639687a4a13b092c038509b8fb619442ef841ca13301ac22390898bb615cc84450978ab60f3a84ac4311f1541ce1df9072a127176c7fc5071886241c2848c01f03f1423e83a8eaea11b0c041634df387ae3c047534db59be636d4845d05f00e142262b686d6a0fb097483e47258e4a01c2843c731210b1e2c7fe5083a08601c2840c159010941fe2f6841c9f8f132432846d78be21b2636b86c90fb63f1c328507d84363ca283dc3990fa141e60198f37825a035c79b806e9f973f2c037507784ba3ac483acfcb00e141ce0968f0588e63c12838c14f00f141be06b80510e323a8480c506d8d961942835c6d10be11fce39587230e2a3a843f95069800601ea833c1bf20cb01d4831cea91d59418603a905f8e4e1e347fe505d8e62416e7e4807280ab086c06b8054a0b31bc4386505788e23c1282ac0750e463a8482350538e221c3c828c6a10de1413e0ce8084a09b0e7435686f0a097176c8254ef78ae23bda825d03f079d412603b8092a08f09ec7535045844201d4821c7271e4a3e3a820c457091940662199018a07f156c2f9503d8cf63d1281dc4b701ed037e25884dc81bb037c06e50238962408a81cc72d00dd40de1e690359d561e22819c561079d3eb61cc8fac9b6b092c6da50318d9e1ba480b502f8e2a08fa816c6e90a2d40ae04f9029822e03ca192c6b10649409e33b847ca04b06fc11f43e58b220f92811c52509b93ace2218eb2a043010c012501f882e1b3a80ec55b03a9406e13d901b0e6201ea80dc75f0bae09ec3ce8009047d40660168eb4a02f105c307456d838a15b280ac04f0125404e141823ea0231c8c03943db8c32146c2c2848107b5403e23483cca01b070c012477b8ef62022805c4c70d9d402623983ca8af7154c2bd50078dd21c32802c12d00e5400e25b809f01ed40062c383d69fff00b40284ffd88e20f327fdc4830ff13fe621f85910c253fde25c8f0e9feb00b403c4ff384ca01c27dcc43f07cd15b62b6858d0ab13e2e016807a9f07110402480849f031cc47bccfc900e13da62eb8f4d84f60902742c6ad073a0c8a741c27f1d4d268e0a78f19000201e2401c4711e191fee2c883e88ff300dc1ea47f5805a1c8c750807a8fe701ec001823e8fdb115c7424713877e1c4a11dc44304751f9e2238fb88fcb110c7bd46cf88861b3a3f1c4471f151bbe22186ee8fc31a047a647df8cf611ea3ecc4a713451a363408e828b171a042c543cd877e0f321e5c3bf07950f3e1df83ce8cfb19f434646e38cfe1b8a36fc67f0dbd1b8633f86e087b70f041ed43d387820f4a1ecc3c107b10f5e1e083d6857b0a9c15e43d587820f523e8c2b11ef11f3e7c184211f011e1e2218f688ef71e1c3bd479f8fda1e7a167c7ed059d1df63f687ce8e931df43a4473f8efa1cfa39bc77d0e6d1e763fa879c8f9b1f7c3e847c38ff61f823dbc7fb0ff11ed63fd87cc8ef31fec3bc474b90061d2a3d8c7d90f6d1e8e3f387b48f331f9c3cc44558fe611523acc7f30eb1081e3f982068f431fcc3e146338fca18ca3cfc7e30c6511563d8845488131e84204479d8f3e10223b9c7a308111d663ce8408859f1dcc16742078eb2081a7f8c06d00d605ca753c42d1d4d3d1e1c68f469df71a1c77d4f4b88be3d2a770c6871dc13b3e0368ece93571a0c4d5410380da040a07fc06d01fd04160368104820f01b408343eb878a0faa1f2c3c507c93a460358e90810b01ac042432985620ca2193c2b1064d1bc634286f0820301b40804463878e118a34bc6830d2d029e15a80a6858f0abc163459f8d0e167a744c6871d11168634385a08b371a1c2cd459d8d0e16721f3c3c507cd15661e48558838f0acc0e3448b8d12122a249c68909251236344848c89231a242484f618c863d82765c5c31d953fbe23284ee9e1f044c04f8f0f00e93fb61df80d708e201441e68feb8f161c6a7eec43f08391f6e25f8fdc8f931f243ed4f51888a12ec29e8f509fd300fc7f447958f2a1fcc38c8fe69fd3010417647218efa1c82392c7250fea1c6c7f3c0d700a13f9635b84de9fc70ffc78b41ff854606620fbc22d05d900460ff801103ed273e4ea829b139d)) (q (ReplayFast.packedGroup 6 0xfbc8ccc04307d1404e2a9859a9d5309448098ea920091d1e0678056880b092c6e44403a3321cc2003c403000e101491783150e8e1c54121522f862a047407b522d8142055c080522b85fa0b0a094c1291f1148a602487faa44f08940e181f4a44b09ec03d52238aee15bc32850a3884a108c71e4f7d87fa10d41fd431d80da132c18e8f7c8ff310b43fc47738db2151c09c85f709e215dc2b787da8e8b00dc7508eab214601ea204c5d704ae0c5420487730e8a1c54910c0f7000a4672870cffb006e43843cd51c3825214a42588fe48ff33aac75080370ff201e424091c2a43f128c02843d780660f5a7f7c1091fdd43fe09390fe9f830f347e084daa43b15cc2fc503989be1f0681c87c0a437131c2429219814a118a90bc53f08a1485608d8f98a427086c02b47bd8f7a48463c683caa41f1b4c2fc520d897614ec8a751bfa37e01ca36fc69b0dbd439602590e48a3f018428f520b93461c8a904c16d020d096e15c825b13a1481e07187d89a8b435c6a252058256047c6a25203836a480603180e293df04644d149e793de27d419689e6a3ff00cc0284a7194e212945345147889609148a347ad8f5a112a797cf2f00dd415e1df812b20ad47f60168fe69fbb0f147ee51fb821a01ba8fcc04908820f9a1f2c43f07c947de062848ea3eb0b8c16980e88f6b1ed43f54f7d9efa041200bc00b002d47ce08290df020147c621091ef8a6e112a8f6c01f03f547ae297844aa3d310b43fc51e788e202e28f2c42708951c7638e87269feb053c7fa51e3825647861338074a39f12343ec4a658386104c20c802700820092526c347069a0cec54049d5949a293c4e8832d13a9293e5268331066e293a51cd1cf147616a451c4a6194c216b453251d9884614ac2254cfd813e267c07b4a558b22184c1448049091a0faa526c9d3149a0d0c52a4a5d85620abc8ec4a5982720de2529ccfd14ba294c1968a5899fb33f452a8339149d33f619983451499325e64b814f19f9030e06180bf0049477e799844aa3bb046482e4f41805a3d0403d51db82721b5427a51d982720edc36a837693473a7c75084311345475e3a287aca3ab15ac3ed505da0ba42e27efc0c700492ad62cb83ea9557189c3158e2c933f1d147ef46198d0e1a1430c42c98cf60b224cec6cd0cee13d24cdc99b1556267424d899e9557127c24e8ab493372aac4cd84a71561474e168869695270d4419b8a92a243196c89051d18e2e1ffa3fbc7770fed473e2d985ab157d2b3e6798c8b217a38e2565c417081a2b2634386850c1d2b1e0168052934f3a8475347d9934e1f64563849d09322b2a563cac909462b3a3ecc4a50fb2127c5634b9795f63a9c5cb51cd9fd201a28e5d1cb0b5e16cc55d51cb947616b451b51c98e4601c28e3c43908a1471623691c0a387051428c51c1825a465c8dfcebf09b946ee8dd9150a37b1ea48d851bb8f5246e63c5900ea36f1c9c7e4878d0f520f3422584650a4613d28dac03707ad46ce1cf828aa36314c42254f1582163c528d7c10d04ca01ca8d6c1351d9d46ae263815d0a31400e80180b906721382815c4b7205546a62369022a34f3f0427047498e921f028d2c429090603ca8d1c3cd1f8213728d0c02d1f160a4c029519f8e5601c28cec5d70485466e7e48ff2a3333f248cbc12d00dd465601983d4a32714c42348f34a323046c03742038406169c111518f8b8e26aa8c6c4c70205462e35186a5083946260d1808302f10e361c686e0a30f09f4120518587e2010c3fd51838d3e0c628c0c69b0dc145fe1c383aea2fb0e141d746418c6a190423d517b86e63d128bcc6751e8945de2ed85f4a2eb12ec221841ca297049c8a59150a2e70e8c3785171862209028b7c5db0be145b625d9148a2d7105c2f951698da21c428b3c53b20591ebe39687aea2cb049c0375163898204128b0c0331fcd40b6221902ca2bf102475e84daa2bb1a0c2e550a7898e429a8adc113013e01bc39187271d561cec1ea9111093a02d28acc6d10a9213c47aec4170be102de7ae80b6a2af01c48a9cfc922a61ea4225515380661c8c3938eab1e4a454a8aac0d70169454e028849d07a9454629a844a9c1b38647088e0d0dd2110c25d85169e8709447a1514f8da213b20eac1bf03a945363cc87aaa2973cb40375149888a14628a3cf2d00e1451629d84f0a2873a848995141802a01a289fc5db0c2944be33c912ea27b075489dc00300a543ee13c90faa273120c28247918f22075289bc4691f463f041e65135896e3e8a899c037085a01e2898c4071f45438639b90e0a25f07bc162510f81b2443a896c6e90c1d44ae13f807ca25309ec11e51278bae093411f512584f6448e2eb823ea1a7041486981009d6b10cc75a512185e219f288fc2e70515447604f8ed2a233446405a511b89e213bc33986a30ca144660008050a1ef027c87b4feb805a3ed47f5900e873713040bc839b0209445e3db86baa22b05140c95113806e40043cd87371d053c560168fb50e361c643a18ea11e29444624a83d4a21f00b48754fa388d23e8a0e3c20d0aae071a3e3c0c909211ece06a84710a5a120c118c3cd0f6612aa114c22904611f16217875881e7043425c81490a0a1f143e387430f3203cc00083d49da711c48738ed30799443685780748e7f1cfc3e0510b87320c8a884c11f21b5441e0938f04a20b) (ReplayFast.packedGroup 6 0x2ee412c8b508557431c15582a721422ee47a68bb71682097485f872b0eae40fc0eb4bb7a1ee18ac5db50f7a1422ee47a690c70ae617ca7a6c2a90ba62d4412590f71e993fbe1e68fef00dd42865a88265214143de38a919ea1c7151422850c7848a2d44850d0a10e2a1cac84e50a185520aac894508588420f5a837c4c1026e13ca806c15d098e04cc0804ff180021d4439c80b49fb3402478190049e7f1ea479f4fb384de3ada79fc42723613cae21a83e69e3f335c8eb89589dff18946da4ef5887a1072772c46920453a963c487931d421c848d04e958846149c2254cd7884647aa667c4b109bd32f60938f9892c30f1c79f410b821644724aed0850f51256608590f69297034c49fc10b21c524c63148db4923b10848ab4909878212c4214875891eb00cc3bf47ad89ba108c75e87ac91c3035c88c47af8a62465c096846d0f5d232e7e491bc864b1e243c98ea10e4201ec14c805281fb03f419247918f220f3a457c42722a1224e38c8ea10e361d7c863487d84f63a9243cc02d1fd9216e08f910e905700b4837482788ae122a40ec4b10f891ffe0d9814286c30d8483d477b887a110c2cd461787161a7c18b877b0dc1184630b840f0c2105de942817722411e0e1e2804d20191dfe21490a08ef304b40958c0c8c1b031407246078c0e183420e476f8d3a1af23b3c65d0d3a179c35d4717840a17fc34642758cae16c4134c2f70cf903be064817a80cf207403388f501de1dbc4b08f1f12ba1a6c139827106560d541ad81c9121223841c382ef0cc20af43b3871710021ffc8c0861f0d7503be45780ef115e01ac15089091df209d2033c0671212207420c806b04d209cc1db836b06d2025442d8ee50a8a13c2134c067121222bc1348275852a232a134cf2b01df0a7c4494067903a03bc03388e10ef209a441582750366209a13ac06b04ea062c0c2885b10fa49bc92f42698ef2006c00680ef00ce07f4457881d036e21e413a887d00da01ac134877f04b2335c0a38c6a8eff01b40358c61028e333a134c06d00d609a41288c75028e33823bcc0ef115e0cbc033894b0ef20e0447082ef02fa0ebc3bf87770f061dac12e82bd0c5e092c18b48278156216a3bcc06701de207413a8189031e21f443c882a84eb22bc93e927a80cf03bc4578067053a224a033c06b00ce252c48e844f1dfd019e48e8067127e171c4ac40ef903a09cc40e80ef0ef209d43c1876b0622209a482c6550b6619f2413c82704e11de61958333065a257447086f50de645e44a5928712b109d61c0831100360034035827304e209d43bc836f03f60a6c46583a11de909d6138827306e209d4470817d05de0eba413c1c9104e0dc437988e112b20bbc9424827839225743bc836f11c20bbc33082bc8ef30e941bb82a303c6224a13ac06b011e02542088e950dea019422840ef87020e9440e841100d6258465e88050ef21edc482827510b60cc48c180ef012a023c138887d1fe214fc386845100ca3a5213ac3a50622207413a894b104e09cc1b79258904f0dd4274882684eb0e9440e85230e1a0dd413a88271fb213ac8bc8931094620aa482c961197a20243c288050ef20e947d9885b0366252c386837512093ece0be838106623eca40ec41b00da17c42f986d31d9a1b4447a881d12b21c0437986ff121225844a58381104e05f4482885b066232f440288090ef21e147d9d183075e03bc179887d034620aa65ec69f070201ac93b86e1119617ec146490582fa01b476688f50d3e0e040d6819d105621f417984ff0dc620243c283af05460cb493f889303c6238240ec06d083617c43698ecd11ea1b4440e8909104e241442d81b3035a4a22482c82700da0cc4482812d19cd2416077887d0356068c944482780da04fc42d833119792076036841b0be21b4c368806b0e061bdc4a58961251604fc482881d012a216c43e88271f6613fc41581871a814a2e0da928992964a1e253882aa50b196c15e528385f64a0633a82c4a4ff0cb44708675065a0b2c470527b8036003445781fd24f5496647a832b11c201b44ae83770cc21a7492c527d84d2094469b527b9a4e096468d5279827249a293bc6010d3e0e3293ac69b0dc549ce1cc8328927f019c4ac866f1355019e24d84a7127e20ac0338ed6a4e30e6430a4fd98036003413981fc9e3f01b41b08ecc91f73c7c8be48ed8b76183a46ac8d511d921ae0a7886a91ab23541a288fa9d8b3b1474f8241047a101c7ec526f8a7e0252814c4b7133e40a240ec06d00d605cc20c8411103a1c0c37b8516a4db13cc2ad926b88ca0f2a934c6d509e1499e34f86e29f9700b47e58052a4cb156c86652638b5e4332930c3ed0ff5496e337925aa4bf01b4035819d02e5203e0be8ff1101d497604f80b8a4b70c0434b5259827a133c35e5257860219bc1624745885a1d1292ac1e304dd494e33d8eeaa4a31b642fa505584964152927c3c5078e47da926c66d0af9492e1058234a27312c489c5249824e01ca923c1bf1d5948fe25d8437247d49163128e429f231c9c7928f90a48701240125241a13a372291fc5390a3948f609580749feb10c47fa523b8ca23e341e49174a47348946e451878bb2461a91bc2e70465484e13d8dc885870bfc161414b81a6484a03cc0d5032500d601a814b00f148d66e482551bf53e9e0058fa6a46710ac1eb5231886a))) (q (q (ReplayFast.packedGroup 6 0x3c1c79c8427267547be3d491eea6bf43bc0375035a06a3fea932c10924c93efe29c8fbe9a1f0434687535d9ae2046c665535b87e20f9a2fbc6d90bed4d661288bfea6af0c340725355872e18529a9c49523d14d4634386830b9d4d3e15782b303e94d360a29132a69741cc6d34f2d9e5a45929a4c105014a19429a3c11f00e94d161f69343886a438a9a0d2ff1ae946760df919ca12f1e3484b533f9d561c8a94bc047252d4cf618a919d000a03c299dc4a31e614ce629b8f30a56b18d431f868525692ba609881191a011d063a0900e95cf2ba457382eca66f439424483eaa66b151c2785333825636d2998c6850c214cbe25884daa65b044c625532b86ba0412994c46917e94c9e25d87f8a64b01c421380370e463cc47838eab22214c8e323847aa6430f743ec531f8d061a14387531d88660a0c3f9c7f300e14c6e7e38106a0d301c439587230e2a3a848349122a63349ec6da53178e661e647fd53158fa23a143865313a3d630a2988c4691ba932b62348cac8e831d043c4530f862a404608c8ec520214c3616a80e6a61715148e3530989da13c423281091e054c1e260813709e14c168e18b8ca1fb14e487e5303856e07d2977d2ef1e0d4ae608992e12021440e10d871d217d42be85790bea0bf125488140b7800a06f405b4747a5ce1d1c977908a999f14a4667503184ba422a6f3c16520611d1e82f8de72116098412582650c4a0a7c70c8747254239f23a3c3b7010e05942a192b926060f34786879302121c843a381baa6071194234900b1bc5379e973908b0496379c96b87e11bc648546705301862a3b126f3d2a11bcd00562638014a5ff108c97ec52b1e61417e82f92e784ca422a82fd05f25cd4bee29b84211e614be609a8102a5ef0edc09981ba86b30e441ac87d0a5eb04d4260927ea4a710a492952f38c3e189c73552f18982041a977c24b1bb54bb63388580a5d704e427a4dd184963742974c55b21614b9e84e8f4f1a6d4b9612e824b1b154b8e2c283d2a5c310bc92952df81ae045c05a52dd8a7a12ec37746938aea1a4a96dc315230d4b66222816501091d2630585ca89bb13743a4902a89bb12dc239811709b949de2b0824724ed4b5e0b287868d270bb40fb86930b9546b60ac91aca5ab082411a52a192ba4762917c39305151d0675588f4821f043c9178741254117562ea842b0eb144ee3b1856304be086c3c987910e4244ea969c471127d4b462418918a59f0eac06a9298a4771b14366923aa59b00cc7f652cb9f460ffc8c952c98d5e0c9a963c3e707d616441fe52c58b320faa917c315245d47fe3d4878b079a1eac79287a71d5610848cad195093247fa961c42123254b060df82b903a54afe0e28558a57b12bc28e52bb9fda000476951458976451295cc62518854ade04186108fab16441f547c387a600ec3e545a78f861f542d342318a6e08c23e5c5670d1a1f4c3e552b58db61c227c4c3ab021e3e2425181908463035411852b386de07ea958c4910fb1447e171911ea55f0e541b483ba9a4b158c2ae8d249f770b547dd52ad868a05da955c0a100494aa615782b303f508c62388230a54f0b9c16a80e4a54b08ac11282eca547030417652a182923e22129c5d704a64092204c4b7023a102273fc6250c5639fa94fc39905154a7600f81f49f13043c7c4416f82de4a0e1438f82a38711049414111896e044426e47b98f72470a76ac16901063b520fbc22703ed4a6e0508106a53304840cc52978b263b5294ac1490972141206fc12308e6037a081c4c102054a4e1ca83baa52301ac01e80271ea94a3e01e804907f54a36089811f025a331287cc1f321f142460079090a5170abc15981fca51309541338d84a50f12dc08d84dea1e7369c73090f31ba900560b68e91002a041a942c4170be94a0e343868900920faa93fc159020549f6096812b1a7d49ee09590609e0701d478183cca4ef06fc3c8526f825a35ba933c68707d543ce0df90f2a4bf049c06f52598be2105c276525389721d623e2c4b10bb21f12917c4b9029203d2913c2b50562041290bcd21023632e28f5c4691e0d479e33b847a9f8f132c7e351db9e0642728ebc423232546f620b85f6a36b04ac86651a18db213ca8cfc675058d46261fe83e8a307004c01181f4a2f718dc322857ea2f31a2406482eca2bb1a1c8ae51578db204e479d5129822603c288ec6710afd43c609390cc9e670f3c7998e94a1c3044487840f3885203ca449c247112540a608d9028949f10b48704a4d949a293a887c42122a142f625c90bc99fb044c67e50678496419a818c44320611fb634487ec82ef0bc40bb50f7896e48ba003c009000d3fee2168ffa88ab0e7c8c443c3878611527b4c24d1ed11c5e2d28716a18f0bc494250c3804e489a850c42d236941be1c59266a07f10dc90b4ab5887e2ad2805c54923b51f860ae900a8b4f169c3f04f4d86ca494a1b3c36725050b2617f82c89e9719d48bd456d8bc215b257fc6891e950aae1558afe9ddb103c2fa4bb98bb2090a5d5c2c700212e861e2841c96ff130409a84f096c714dc8f24b418db241ba596c4b10a092c3633c8578855b3bb430742ab96fe0aac03787270e760ab415391e6855704245bf82ab174204b408f812b02262eac5968b63161a151c26084ef08ca3c1c26084f10db22d025dbc42723252d4686191969683) (ReplayFast.packedGroup 6 0x224e03584471f3a3a421f2c62b15d62bec1f28893211609149078b449127156c2b983cf23b62d323fdc47b09d90f9648a8a3305a20b7411984490c4a0f941fe8f7b0ff64a845d947fb971e3c1c9c08469175919360168893158d0f9631586250c9e0b7c32687fb1686176c1f2843f0b2244b424647fb8c4a086c514855b079e1e4c3908053000600ac3c887fb048e2d4a514c2b114560abc51489850c7a193c2e885cd0b2228b45b28a5d08ea2eb42348a30945b0cb419c8a2d0e0228f2326c64d0c7a15fc51b8b3c94670b4416e82330892193431e864f05be0fdc2478add0afe1a5c8e58b3d1726086c21091ff146628ec24d844a95bb193c16f848f05a20b741198b8f1eda3c1c39187271d561e341e7855b0b9a16148428b37278e440c24c8a32946f086c1578a37145207445dd491595da18ac5738add0842176c224863d0c9e11ec1fb919308e24a845718917122a45d45724ae785a20b7c16d82dd15ce3dee2ed843f27813db65c780709e37087493b437b84da0dea74dc24b26392eee78380af22052e5e03582b3056a0f149214afb95f6009c5cb4bb5826a4efa5d7c5db22e92d3e043898495f72bac57d8b4f172f2e3c8454b4f85660abc13689f503fa156c1e787930e5a42745cb4b1384aa422a57dcb4521152bae5bd84490e8e2bec21382dd05b60b4416f8baf162601c4391862b1d422ed45758bbb263a2d3a5d7c27b169d2e5e3158b4c86f70ac415786d902720dea5c7c25d04962cba587c0d7220526162248985161e1d1c3148b7a95d72bec5cb8f8b230a2baa589c24b169d2c3e2248094930b112497d8f1b130a4f0c58785db171e133c3158b13279a3fe48578b47160a2d9c5788ba5821a41525c7c2db05be111c5c586150dd205d2587cf1b130a4f0c3128e9b16262c3c08680731f921ea48dd8b8095f31bc438349858c4a2c4c4c287291d7a2be45d68b81024e4b2a57cc62b25f6176c57c841f0846108430a86e9175e3fe45c74af9930a3f243d48b1322a22be25c5cf6d1d212be659d85db130a3f243d4862b25f62c4c5a58ba71ff22e2c82a844b15f214bc2238f7b17492cee08f8b12930b3c6c74d8073217e042459d826d13094bee9e592fb16de3c6c16e82db0516176c31593cb279a3c6c16e82db0516176c97d925104da0a242238b1327822d9c599842123df47bc85f52fb9e360b7416d828b0bb618ac9e593cd0512111c74d8b13278242bc97d8b8aa15f3c6c36985db1d3649442f8826d0ab642bc21093cfa19a01c408491b6a15f42bc59b53cd8c9a18f45d386d324a217c4136857ea7973a6c58993cd27961ea47e49248a79b18ac74d8421279a47ac5bb53cd85ba0b6c14585db0512111c9e091eb16cd4f0616e82db0c9e0b7c9e053cba2a22c4a8ddccd727022eca78dd1bb1e3609bc16d82d1077611247b9809516260eac15982b1055e009c94888d911de0ce448885ef03f6019447f53c9805a489278dcf1b23754f062c8912d14a946ee74d908b16a93c6e2248b131d360b6c16883bb07563c6c45280992782296a74dce9b168b092c1308b44a34714d48dd84731f9f0ffc8d14e9b848a2614084824b168e01bc393878d0c4a0f3c5a9855b0bb617dc8078b4a96272c4c125908b163127d613685731f9d264e2f78580930b0ac415786d306f525e674d8252830725e414c898482ff060c0c3817f13e9060e4c9818312d92cfe575821b167d4f1e56e821b166d075e0df81d6a287450c39153c58f5e2dba810c2b3056a0f1481049f793ee0ce44f553c3826e4efa9e0c05b00be3d529dfc4c1244d4ef6368814295db1894576509b8ae2426a9ddc3151b814ee6388870d0d2a1bb417653b78cf219429dac7291d7a14cc27153b3828a0cb40c853b1824a4ebe8f78072a3ab15c48ea53ad84b22fea9d5c6b50e0d4ea60b68084a423484439353a780661c928a4c4c702da45229d2c53b08ed4e8e29193a18da249629cfc55b24b14dde0df8d2ea1b34ddc27a4ff782923fda7dbc311028a43627b3cfb71ecd4e7633a82caa73711b44b75399a15a17da8f8cfc90f5247c29cbcfc90f52335a9cac12d200a4e1e9c38728a72716bc0e953919142073c458538f818a12429c6c35502094e2e12c8d82a7134e2413382551b054e266c682511b61075e15c81d6a3df3f248f7533d84ae4cf29c3cebd235144761e484150bea44742f952178bea17e42ee857e99cf044c67351a58a5a4692687c1271a1d3b4e0939216977b047c7694bbb97762ef4176538589060f4a9b8c78b26e14e0e812840126714e0625d853b26f5443e796910ea6ff1c9c84bd0970be144a604f9128a6fb041c080813306454c1e36c9306a6f71b4498453798a1a1232324c6d5260d18fe31f8648a6ef130409d5375860a039259dcb11024e2cea5eac12b02262f5207ac64b0afd03c607880f5000a101c1214fefa64e14e439187891fdd4cae008909126550c6e0ad831b25f10d5e1ab8106a6e741cc6544f2b80860fbc7955371879e156c2fc5289a51236d286fd0df1d9d4dbe210844aa06b40d47fe536d81ae11c44cc536b8da2152492c4be3823e04ac5f1526582623e627bec5f9250a49942784ba19efa2e841fd5369868a2792993c4370a724c9a7edc3ff08023f6a9b3c3111771454e2109152a6cb105c2795363884a32c29b0d35323c94c762ec931ca677)) (q (ReplayFast.packedGroup 6 0x26f296cc2c70c6e0c8a965c6290c3e38ba957c3dd091d48d61329234a36708248d952378612147c0309236a3d311b496f514da29a47a294bce9f0e9e01e2929c4211e5d14d629a81271f9d456e1ff91c49f7b12dc7de92869fe305348758ff100f13bd68ad8ef4a48f10b48f4879d0902105c8164fef89763fba27cc037085a13e2895c14d22550d4e0f183528aab1554012521f89ca11da8fec7c715fe122c22e81069f9f11a47e79192a37f12ec368920d09e2059e23281668f8b0efc3e2512d84120a4275dc06b088e3aea88dc5490da213d288cc6ed073e147288bc65b2242440688b87eaa1df087410d8c349a4b23d46ac4aa19b8e0c54679450d8a1a1f1a322c64b0c8a133254fc3070d2d157e692855f1af51ef623487bd09c52a765508a9d092a2a7a524c5ab149141461e29050a13705340a38d10948f16cc2d485ad148d157e2af8d270ac2354a828c4350839157e2ae855f1a393fd62de8efa87c72bfc01283e30196124278cc04f01d1059e0848f0c82c305840b392a48f731854307820f0b3d175625885d50f713a7678c8e9d1fe9406e8b287270e763c94069811f08da44627e2c46d13493e963fc84170e893cfe0a680789dff14e473fc43708a138663398ed0950b109c0378f0d1e5e2a065fc8722850f0a1c7484a7388b6116408247f78e4e1afe792873b223118be34e86bb0fee0c621a9c2fd25010d3e35f862f0d810d361d0905086770cec19a834f069a27c219dc33b13c20d4c542433b867a0cec4f44a6f869e0cf45404a6d83720eea50cc43b08a1285e2a38450942b28545368a170a0229ca50aca6f142a13ec50c4a6f89fa13fc5374e15865e0d241a08a849c27012496c80989c23086c1108b928ac7158c5c94aeb84c23f12179c2f315d5089e11392969c1f0f049294e0d8c524bca704c6291cfd38160cf92ae9c03091c92341c58ade07126fdc16725b9241617b890488ab030422a4df7819244b2063c0c722012e7e1ea8b9e94ab10fc52a43db88860f6a6f9c3f321c51dce13687729a8b105c88d4c81849a406a609c533237d13466fd8d451be63204268887918251346268808d1b6937ce268808b1b6936ee87791649b7314c47d244d189a237ea6c9c6e50c1d31f68a9806e89a31344609844918f92fe6755935292bb25745b144d189a218943158e0517f23862268c4490e8e32043128e19084e134422587a71d42411c6dd44d189a2109c3ce852b0ab11e7601b86e9088613e630a860f04f216146f944d18a4600dc1e085fb084e174c6dd92250e621ccc3c5879d0f320f3426891e9090213e47064d898dd240b4221901698fb36d43a38c811b12109c225802d18fa1cc4399878b1e4a487c1e64c7d884e31f26c4c02d084e1e9c7508c7da44a36ea607c4271b1117561e085d497f3461470a4bbb9f923cfa573c24b17f115666fb8ae71b6a18ac5dd8e130ab22b9c6da8e0f230a38042108db91e623c1c03890b10c52148c2328fc90ab638449d087a925f52eee5738efe96c318ac6da4b5f8ad6426a2acc5591b7201c22accae71b6a303c9728c7d259638445b08b5f0e4e3f243c687a91776364c2ac930d1c1237dc1e683cf08ca156c9c38e13213247f29c3c4252746112a986c7270f1a403c6fb51fd8442383a2acc7271e4a3e3c60741c5838a165c2ac4bbba3fa37dc607930d00061cac3ab821b1776074a986c7271e4a015460752fba3623822972cae720914b2e5738930a5670ab414451b9a03246e439851db87da476a93bc54b238d49be20785f0a48711a409393b522c9484608988029b73092c6dc51ff87da471a895c433225546ee12c8f3895cf46ec57351fd84a236e28edc43508a1012e02580a107ce032476751bb811a303c0458c7d10f237da896c50d208144a61698288a16f09949724f019e0247a2782c12d1e09374672984691ba23c1a857c26523d541a63c583cea00f4acc0fc4c9784ba47aa552cc971cad2a8e5528aa309362a9a7fcc2df0c9e12327ced21100e901e629680789ef7465c09693868f2b00cc3ca88f49edb1c847f34f0b896214ac8e24ef582263cba758cf2523f9367608f8ee91e9d3626295844b229a3fea6a0c6d1216d2ed618891869767099413d9068975b1d1c0494b9787de11425c9cd9d1b122e3e125908a96cb050c8c64b53898e01b41e28ef4969f3a8475a4b4d8cda1a5a5a1c16d0a392cf62a19006966f1b4c8bb4afb8a7e471a578c5332389155e10685570b3d2bb60a3913295d706148be45a78d02153c2d34a4d8c9e18f423a49eb88e211b46fa49d593aa29344f589e1065e278a4f5c341066a27aa573cd4121ae37da2acc5dd0ab12b96173930c95bb12ec8168f0b0f0d143e08f926e8a13143c284841c947b1b448bb4a37823228ce1308074945b117c06380a69457092c92449158bb6372a326c04908820fa21f2c21b0c990f561f283d51127092c5a343d587ca2bac03887231f921ea448a8af1084e47944498ad90c4a18ac5c08b770bb646145b38eab1d4200dc3a283d52266110c27e8b7291272bac1f2891515e201c44498b330e4e3c94514c21b158d24564498b3300e21c9c7928b4f15b200a45cb8eb116cd224e3128b810bb62d1c03887231d3e3a843958715130a4f145da8b0502260dec5aa8315261e3f6c67e912904f2101c25781450486224c001922515e1) (ReplayFast.packedGroup 6 0x2c2436c8c4f26ca10745af85f0a6cb4d942328f0719d93e3e1108f8f0e363f249fbc071189f092c66e4c49811600cc62480d7189e088402b871b0f163ff46234c498a8e022c8ed8c489a03338408f811307d204b4680808b189a00b47f68cee99c3338466f53f58c520f5298ec7a925d309149b84ce1823e044c1f4812b19c2189467b92e91ffa0c9462952e9889233a467b87472542455c68a4ce181ae044c6708f3900e2422c3938f2500ae2c3c1108b0719a2311c5828cf321324b1e3148cf499c3044c095824504ca092c6708cd90bb6494266fc113025a337c125908b19dd49e616b82d302f1068616982d7034203ec0ba4b5f897a10642068b5ea37f12ec29d8add09d944ee2649222a10b0bec18181faa0eb1e4c3969003933201c278dc8671b27179c42e4d39882a0f241e3840b0aea16dc6c986509a531b0c3658960999b086c9ff4cc9813e12dc239900f0f121e3c74f873d1d7a400a663c2e105a608e2662c6d924a217c412292e8998715840ea4603840a180c3464cc186520dda65fc4bb24f132ee26381008f5b149c25887ac9973010c1f88068864b00b42138324988b1ba42ac4bd18ca2029498d4999849609944cc8d3695df2bbc8e18b20960310dc261841c9453117491149999332092c12e8d1b145215cc69a86231a7128a612589990ab634ac1308d29048a176c9288b511a612666130824b048a483c69447918a7646fa1f4c3e919751666027847101ae038c23d899887d3092c1f48a2919862c04622859919821e4466684390bb647223c8cb01188a16646608791222633222ccc791199242145808c451972331c2188791199232fc5e88221005a2b1c38c8ea10b3132fe5148cc3197e0fbc78384692616331265cca29198632e45e88ccb87de40fa65ccb01188a1e446648b03844241d45634b018f22332465f8cbb1e3632e45148cc3087601ac89d8b031602332c5e88221211e3c1c6608623199a176c0e286d708d23312665ca290112330a1f4c3e9199544ee9748cbea10b188c6664599a44a32ea1f4c7910c4e3322026c04d0b320fa2514c7910c5633224bcc4b120460d2c26d47918f2232fa3e5c6250f9642123c8c79117a225e49668cc08f231e4465c8979198228a46658573197632fc03887230e4e3f24750878d0f52411c6228089198610841e6936f08ca148c9d093f6945301c43918ea127f625e46608089188a411c65d497992f246146668a2901124c746224a2992f2461489d8ccc92f34ff404c479192f2332ca018ccd0bb61e4466184391452330484983ed0b220fa491482ad009a0a22514d403199a1e44661843912f2332c2ed8a29011231148e4c745239128a683b8bd08f2342fc3938f250892500c666897919964b1c66083c5230a2f445148c450f223aea963c9791996500c66685db08423cc429893f5280a33123c8d403199a10fc4bc8ccb0bb6164430786ab230a2f4410d8cbf00924b1c65d845d0a2606fc2668791280b156c83554039976500670087150e5642fa9fed3fd197d4ffe0168ac70e5e3ad29fec43507da3c1c23490e3198944ee3128cc292f325e45e8913b197d25e64bc861f199925e64bc93fb8c52330a4bcd18519820224622897919754c7698e8cbaa7f314c479853f7a32633129fad0b1197d1dc62ed87e50a990a9e15383850ee22eaa0d2c1a51e4d4fce0c0917ca5470e7c9514bab8cc20d1415e430186022eaa9f8c309246e018428f81c905ce05dc2d18238a7df0dbc3ff508d874a1c227efc185017a0542337c66f21190c8607d83208197032c7ef53ed8afa19a4386476d8f9a1db29f5c249230d2e5e21a8b96a7d3156c78953e789ce11d29f2c4e508e9438604f90e0934b14cc4d253e385061fce12887f2a7c311c449953dfa3d62e629eec4b72389482615882b5098e48229edc4b10a4e40e29ecd1910e4e1cec8f4c09f23d14f1e0168f36965f4f1c2588b9a849b09345975189809211048c44f6f888a14f40b28f6e8feb1fd40384b2d8a522cb29ebc06504714f5601392a8a7a700dc5a753d185620abc1db8376a79b1d1c5b553cb9ff20faa9e3c2b1056a12bc25b920916114f1657a827b169125e613d8979208d27164ff85b313894f0e08f8d529e273c4c1e553c1878e13c423e53bf8d66258290bd21701d54ed62fa8580a74709741258d86a6bb1aac75c4d0f825a047c6a64a7f9a1e4d7253dc7470129136621e83f889af135c53f84d514f5135e26c84d714f14e1e20c841300494d4e2e88e970b914c3e26084bd014d430612e92fe9dc73b8c86081271991430608d8ee2871b04b48cb90c101750bde426884f0049088e300838c84030bdc1008222957316cc1344a479572291a7a9c52b1ea5218612a930e90af215c43052c5809a10fc962485790a2128442b530d836a018c07052fb824a046465f52f3882613ba5d5c66f1756495a673c12b025a339a978c12d1be94b9617f81b501c94b7e34186850e0d4b762b985d095a3332469a8d43157f0c5412a89d2941f1e0c2ce49cb941e16cc2d489ca941f27342d58a0e9577146c4db8558957316942d68abe9497018c7464a0b8ab616b45054a4982864bc409d4a47957616a455c4a0b913216bc4ad4a09948e292c5248ad0940f136426b892e937b0e4419149b7936e26f45038501141526f627f84fd141126de4dc89b709f6)))) (q (q (q (ReplayFast.packedGroup 6 0x19c430692228a131ba4284459d87aa16745b545098bda07ac2b785730ce21a8c3798a390a111a8e3428013001a3d843bd935d0839142637686f70da21b4c2f68013001a142435085730ab61a3498a81f3001e17bc4ea81410286131c0ae937c8d1b37e45a88e0a8c1b1a84342800f0392183437991730de2413436986d10dee4c6c1ca814119ce28e4351460d804e004c00681c90c1a1b4c36886eb0dee1bcc34686090fa21074264814119ce27fc4ea89e5138a05da346c1c914721a3430384c902823a4c67386a393fe27540bb89e48d1b184c22380928c1b10e437a84508b630b7402782d104720ac4157859d168e2ddc1258221144628843698b5502560cb44df8a2503624ef22ced0b104962d149288b51169515ee5a48b6b049642c22aacba720e62dda28fc6890d4a28a223cca3b1462128451a43e1879215521d7caad1dc22aba1cac2e10dd61672033c0670b5a248a1c1c0430422167a1bfc43109623202166c54f0fae1e7c166868c86bb0b4c16a808324f20a4427b85fb0dbd0d1e1ca819f07750c861c982c9836a3dda161c98b0946129c53542bd823e49f201fc06d007e4aaa101c4c7088a2d0a100c6771da106be2518f0683370d3c8e882bc831b0af43b6856682a3134c1a740c381924de2060c0c102a2030c56280e186ea0382061c18d03362a3c0a880c315862a6c95681c9035e2a541af826e835f4ab40e4869d222e069e2f28270831b2a6c561818d2119066e0a880c115862a6c8468f4b280626820a8ca9b211a280c06180c115862a6c17a818d035e2aa40a8819b151e448405587f113421e140d393f3143d06be0588a8f0337502c0cd418d8b5a06343388abc82a32a6c56180c301820bd4272867302a22a3c0c6912101561fc44d0878527e6287c7938309033506362d185b30b5a16a451f8abd1582079c2f7857a82a32b0c495892928160dc481e8a3f134216cc0c58d430b9e174424f912f02e22acc16b86470d461a9424783e10839030e0608a9b1586054450180c3158a0cc454a836114ee0d0c547940b052e28fa0b8c5ef1fc105465618a9b065603040618ac501c313a43ff40c386560bd41a583450666280c5478a95018626840709255147d038619580e1157a19e40f782ca81c30cac13a87e90e96038416a82d3052e29dc1908a1f1d920e1405e818501da054403b828881c34ff4195839925b1030e157892b125206bc17f82c3225e49540e481ed03ba2af451f80c304ea16c407087ef009e1d6c1018201158229dc1cc92c6818305c453380c1151e0b245618ab70e160dc481e837e82e30b2456180c1151e05c43f8878515362adc17a870b068e0bfc1578f4b140606349f983af143e0e0c1c0829d14ee2a5451f8c4f06ba068c58a434786920d1c5628f4b14050c861b08321158a0d2c50142c99eb22ada0b8cab728122a6c55b8171147e0b2414e8a6682e3126c0b88ab281832b0c55b80c106ff1284554417180c23b5a060cac315362adc25389a10182126c5599121281a196c17a837f0ed21e040b8818d140611e4385437f8b4624ac15e81c9043a28fc184924b0fd905c654d84a71342503417a917d075e287c1bf838314ee068c0418ef10c1903065618a9b156e129c4d0940d05ea1fc43c2817114064fcc50f80c10346147c0cd417195860bd4a0687f10f0a129c4d0817102fa4fc40cdc2a3147d05c68be83af143e0dfc1c183810336030453b8a9501f6020c0b8540d86860d1450184791589160e275858288f31284554849b09d619cc23c42c9894209d45548abd03de0b22a01c4a5155219ec2739402a8170dc41a9432186be0c82a04c4a71341501e2d681d102ed500e24f847988f2115c559460d894e126c4d0860d15654ff614b8a76a7f70bec1b183baa7ef12ec27853e9836206a44db50e5a1ca0faa9ccc4a310194d9605880ad1031217641d8843039e2172996cb8b01294b1e343820f05d94a4e7919292a4d3183c1078614a377155c2cf83c9004945662ed860ea02b1cbc5634f8f8d8617c279dc437086a387a2b1c55d0ac5344e13d827f1b95274619c89d099c3176c2238ac912c21f6c75d4cd996be3aea627c20925452f8613685f897ab09b49cc4bbf8a9249a23b9cbd51a81044e3b98bbf022633b40898bbf0ee62f82624c1b909e12f867fe87930e5a4fda5dfc11f02260fa45df8be10256337c97384d10daa0edc9508d130c4a2cf468c4be1977e044c9634bdb876e2cf25ead1d522b12efe66f811f02260fa40958bbf19ca04ac089811f07d2337c5df915719e22f5484e8cda97ab3f243d491d897a711949f44bbf977e422c1258cd8977f455c58592a10c4a3452585c5db19891dce3b9811f02260fa40968b0b011a2f6a585cbbf023e044c1f4877302122f845ea8b0b0daa3cec5ee843117662f4a5f0c11f022602341f44bbf823e044c1f4808d023e044c1f485470ee604245ea8be10db24cd49758417097a479c2f84b0b81162efa583cea124491dce680811f02260fa40958109161600b47f68c490ee633441f28cda8ee700b47f680d7160a2c1c6728cdb0ee646ec67a47738db21dcc20b9334989301dc80a4b0b823e044c1f48b0b18923fb40458c4698932c2c67081131fda33b2585cd0119c2047c08983e9025604240198c49265a36d467c8f8f1a0a2c2c3a38cec961711041e2806b1616) (ReplayFast.packedGroup 6 0x213e41084a712490e5642c844f109d063e2098394830f061c43d818f10e5236677b85f08b4316a42d5889886a7082c2d041ed91de212c0f6833706a62362485c5e7121524a646c833911dd229644a85b312b50cf619e832f066622da19ec8a5067a2442491c923114a0cd446c4923865e0cb44504187830e061448347ff921e207c24f89028fdb0a7c45247d7879a3c1c3c48295134d074e08990da80ab440c02a8003015e074a3dec24b1f0248923c0c3c507e91dee48888e9065a23f23bcc91b092a128c3adc919249e208208ac11519911c2e24e849b10611a8e49789370d1b0f1c1e284a70936208c8fb892c8bdb120c292893c8b3b042420a824506ea4dfc03a457b8a52251424c88308a53125c252882483db212c477833f122107760ee81ed0049147e021935a8a1327dc196834513e1136630f8e1681cf0b7c16880e688f301b426090c4889b12dc08b8db8872b0084080835f020d07ce23b8462826704cc0ae918c83d71b9435941578bb610e430a40fda3e602c615a80a52445024616a82c7218500360ab929a801715cc01380b108f2002c04583fc801715cc01380b108f2142404885290da61b441ca81eb002600342b785ed0bde0af40a1809900de113c3948ebd215611940058701139615ec1ee920680171b443698143001a17b40098573004e02c423c8509083a1134294839503e6002c2f784d9227e021407e89d50c4637f226cc0b1004e026422786d10da6050c15e800d0bda004c2b984790a12107422686c3072a07cc2f78083221627545aa851f157511e623c844d012214a436980b10da207cc01381eb002600342f685ef0b3a1364098806f0e4e1ca47928ebd215608841308057015e288226cd2f118f208847e54479889a024436986d1004e1ad456c8adb0ef2465c3948ebd08f21c2c60e8ccf17ca1b4c0138c0b15b62b6405880930b3a113c38587bd1839113683980918da602c43688027002600342b985ed0bde13645b78b711bea04ac0488509083a1a8c7668dc302822afc67740918da21b4c26c8df502562dbc3618b712446009c0588013001a17b404880930b3a2c0422787bd1c6102463688c87004e306c5b88b6f0162004c00685ed012235342268f15083a1a8c67744d98ab643342ad85ef0bda15cc36884d90d861b4c007812b16ba1db491145298da61b442b9855b0a52382c095875a8a531b4c05885730d6a156c096877b0f0241cc6fc8e390d1a12c4715844d089e40e42948d5116ee1ef600685ed0026107436186d30da20e540f985ef2446132422e8ecd02824fa44ea4781825a43345bc477b8da215cc2ad84790aaa2d445bc870a8eb74334719470b802600342f6870a8d471a9489d457b8d46166a23cc0b1004e15cc1fe40b183d611e436f80b10da2003c2ad86d30d861bfc3ad854b0af6488c3b681b313891db60848ce70992434a3adc143057a2712351c4390b3349a4770860e88f302c429186d10ae61ad42ad84790b321a347198e6f079e108c8ef459988f21b44013800f0ae6156c3b6447981621b44009800d0ae617b435a855b08f21a8c2cc470b960210dc8c592228d47148c3518e2b025a1ef2351c523086e150420e850f095e40e22ccc47901621b440138013001a15cc2f686711cba38cc61a8b010a82166223cc0b10da2009c2b986b50ab611e4385875b174e39bc35187951ca11a8e006800b0bda414421a86a28eb7148c5a88e39096204b481c40b18da2009c2b9855b01621d6c3bd44799cba38ac731812d08e612c423c477b8e161dec50c8451083e10d421c87d71c661e0465447d796a239046458e21232e4f4c3914781879e3a94858477b9cba2d44715475b81621b44013800f0ae6156c3ad876d8e161ebc71990cd0212143c8538d008eb71ad43468e33219a04ac3a5c6d31c151a365a8868d1c711c2e61a8b51183d1b7e343868314711a3609693da8c1b110c3074479a34e4022058c6d1072a07cc01385730bda17bc338847701621a0c34b870127da0b5c16886d30d86488c31584791b6a1a34306846d1c4d1836234860c8d1b297c5448341153118369b68c2888f3004c006800f08a22c0420684350922118a058c6d108ee07cc0f585730bca28e4306847907aa1a34238846d0dbe38c42958423151602c479746df8d0e004c006856f0ae617b43bd841d2316130c91146a38a3e0f9a23cc47708f21a8a346c68d146111e623c84710d191a8e23b8e2708f211b4346c5b3154d183622884350872404a2d8cd13191d15ee2f283d50af5167622680928a1310ec22083f8872b15cc2f685ef0ab60e54368802709b216c456c44d9804e16c456b860d15c50e5628486a10d0a07cc01381eb002600342b785730bda17bc338855b244613641ca868d095e132435a86d30da21bdc0a08ce71d2627542ac859d19ca37d46058e9d27b640e42948c791b6a022c69d468d883a3f7421c83f8872b1a84342800f0de645cc378904d0da61b4437b931b072a050467389d513961a346fc44d98d0a4d7458084d908391a3636886d30d421a140079173209a4c6c2cecce721991426350868503e607ac007856f0ae617bc338855b0a121b4c36886f50dee1bcc2ce905322e6413416d8395263628e40a089d50d1918361258fd88b3b1bd42f685ef0ab617948e3859d0a121a8434281f303d615bc2b985ed0bde)) (q (ReplayFast.packedGroup 6 0x3d1c460839307760cac35e86bb0bd6229c1aa836911e20bdc1c58117063105c6492892b0ace0f241e383a50e1219643f487eb0fe21f4c3bb88010ed21e140d0832b05e623c415886a702e2236c33a865105ca1f420b8c2f311e21a9c195892b082a008c0098019081600841a1834105ee229c274836102e21854460891f06a6180c49042f3865a0cbc46d940b114d06861c3917f05360a8446088a728160d8446d88f1218e1a7c837831706321b847008fd512b102ae1ae862d124a159c01180130032008437a86fd124e23fc32a82f50cfa1fa43f887770f0a0d2c26e82d705a60bf418488db10420d1417980ab10ea0bdc28881a102ea23c4076869d07020c621a5c0230026006401081b303560bdc43a834b27e5159e1e483c50b4616a477d892089bb0d7437e88ff09ba01842b387171359159e2b384dc8e2f08243ee456786ba18b437e88ff100a159c15088a68acf079c91b44dd8c5a24941ae86fd11fe0bd437a8821100e245c2b388050c5a249437a89270caa1bf447f82f50b4619f43f887850fd61edc3f487770a460f241e386771db623c434e83330ede0e0418c82f309b9159e4938655082a0f241e28efb124216a433e87e90fde1f4c3e68567123e19dc763857f03ce17d22b3c3c507923bec49085e70e2e159c46081c925a9201e41084a5124920161e483c50b923a2c3eec29b118118b631686f9125518b631686ff124d18b61ae8ad7124217f429186b50d36170c382891f11fe179c32e85a5070e460440288070f6e1f7435d86b90c5a0d2c7e7435d91160d744928705054623fa1aec88b08260f1c01083c522fa23fc0dc87030dfa249c4958655120a1a6c3f487eb10021edc7a388c10726463429f848b12320a7c45391a710ea020c1ae817314da38149c651a7871e140493a518d8726249c0dc918d0d76179453d518d8372004c00c832b059201a404c517d8546222a32cc67d0cb228ec48b513b878e19dc9f3475b892e12943ad459f87920f142cf512f855e43b633a8650a1570d044514a5f94be1a8a853c2d9233d42360648aa71049238e4818495120122f61e483c504461b8445e85fb0bfa3a2447245e98bd2238a455c8b51152125c45544a1925a1a8c92784a094bf254424a89448943128452f4913920613ec4894ea59d4a2272829cce710a540f616c82e5077528ee1e38a3aa01319cc2754ff58ce6287a275c3c709d611f27f0c3c9078a3d2c2cd45ff8c0217fa752cea509fe21a2706c2e905ba34a2704ce091c1a39a27efc94f0936250a752c4f709f63a944474f8f8bce24e27c0c1ef151d364e20a85f1225e17d247bc5e71b260cfc47b431d882a104c1e483c708160084082831d06aa3c5432842c186d210542fa82c09253168444b85b312c51dee494877a9ec33d640e785e711d13d662f3889a9e971054009801d0032102c01083c524d246ec307495b87920f142f3895b11c605dc2d18efb14413cbe2d488b4951f0f245474c8187920f1c15793b68c5f0e0431741a18a220682494cc8112513c5634186850e113bc64ad882d093e2502510ca2113ef16942d4895a8b87170c4fb4ed784fe09f4638435387920f141a9459f841616fc2cf4d1385ae0b9c11c492d8d4624b425284a312a124b6414868d1061209649688251a26208a496c92d1a261274497492d927a128c4964ed581923b4e7698e17127a129c4a24ed3905220c424d88248193104c1e3840b078a122c24780c90a393a961e383c50192124a74ec3c7078a122a749c6610caa239a70bc49f093a2542689c499092a20a2680c02108260414011801300324a3417b49f7882a0f244fb866b03ce17d42bc48b1999222c445b4cc98bd617a44af4cbf89fa25222ffc5ff12cd23362fe88cc99030d1419988d692af16ac4ab49f7879227da5a5c2df16950e461cb8390951719ac545468d89421a32627c5df1f1d2efe12492da975704e45df4b01878e2c025d3c53b197d29be1c28fde860b0d24537428581aa4b4a0d2c3050349089e1428226809b10fc0264b71a63e4ee25aec07f1da91e76216879c96970b5c99b4b43824643b256ec53b15b92c362678ed295c71a0c95a4ad787920f147fa4ac580c60fda04bc747012d074605588628397072c44a888303a22202561c14f07d12b0624f881e815b2b0440c8843015a2372560caad10a602bc4064859837206c442c4abf90c602ac4184abd894a20ca1c8c41508260b941c893be956f0f1c3ef4ab38546226a557c3c70cf611f2556d36511ba02ac4114aa9878e11ea279c10908260f1c66f87df09e52a9e33983c708e92a6e1e48b0c9533129440f450b878e0f142854a95a716367a547c6790b012a2e1e485790b02170c8c14a898cda11ea202c2650809282e1c993549163179c45848a594162292160c3c90046004c0758579058207d253bc67308f529ae02783f6839b36d49dd8cec83974e440e581cd11c5299e20a83c90bea17c413689f694bf125c49e4a3f8046004c2b981fa947719cc9f245b18b62344c13e8c6e946b370c13d8c8694630f545b54a29893e204a512c0871915288e82a8dc68a17142c2454a2192c616b44ab4a1f8d0a1a844b04a0385de2eaa269c4d310b1161e1e28b690b0e2e124fbc66b0afd27c62918f30938b092c13d90ba934310b45d940f1862a03c24c5c3f308a121ce492849b1231) (ReplayFast.packedGroup 6 0x72c34f8b3086eb19a437f8413078e18021b8c5c101550a760fe829d089e02aa149cfb105260a84444429d853a1a8434282f507920f1c37b86d10d963b6c55383710d3e11c4301834312010dc6368829d0d0a1bcc3698d29154e2d6c23486a2853b1b0c365829d0db60b4434b86c3053a1a0c17a81fd0816114436984150b8e170451f836d84de17ca074c2d105be03a4846429d83fa102c22886d307021b4420983c70e1e0a741f980c9154e145c1b68d2905d63a348e7436d954e1ddc0d884e909d50a760fe8e0d0816114436986d11fc20a7469482d127ae24a42aa429d9fc21c3c205845108261a2416c8f6327ae24a45d88341035240f20fec29d094e02ac33e806303fa1b4484641fd8156129c14e836d0e1e19f403281fd002619a410292a90db61b141b84205879217042bc41fd853a129c1b6870f049a07f492b820504ee1a7a126c2b10d4e1b6a0fec36d053a4c7c253870f0ede02ac1e4802300260f1c1ba83730da61b1c54581fd05b60b745cf8747175a0a240328fb1039609321b6c76f06da06c481e878507021ddc69447858ede06c4380829d094e02ac04b80631da917a62f488a08f0307242c1836703951dde16883ba8edf0a741e3876f14ee4bca3b7c0ab078a2b1414e84a721191da624f885489d3104c0109227020a040435381a90db61c3a1b8c06321190a7620980210ede19d451d86ff053a0dc427482c705b20bd435386c5020a13ae238905289d31dbc37f829d09d24fba14ec0ab0ede0a74010862d147619d420984eb058e0b6417a86a70d8a04148298ce7101a129443144eb8ede28ec27582af07920f1c3638689054222aa275c76f015618b47798675055e0f241e383c50dfe243c56089030d12123c36382d7058d0a763b78675015618b427587030dfe1da4381876f09d20dcc05583c5053a2b8c1fa83f700ca1d1c01182af00261ddc0fc8d39051a0a847d8477786e64e7214ec2af214e34a2149c29d052622fa3b7c0ab078a0fdc3b784e901560194553870308e22404151888c8edf02ac316921f01591da64808a99121d1c5e1e283f507ee01942e546db8d0619a44b046bd837229ea34fc92311de42ac46b458387924bb2272c37504e5129e2728bad0d3e139425386a10b061bcc37a86bd01551a7e25386f30dea02ac1e2869f0ce60fdc35ec06312590d0e1a188430662235a1a1c343065a211a34fc6f509ca1a8420983c70db6180623d84ee894f1bcc37a868501560f241e383c50d8e1b541fb8063149a11c44118937094e24ba272c0ab078a139403283f689cb02ac1e286011fea0b7c784862d0de629342728ed28cfb0f141fb462d878a2b12300c0ab078a2b142f286850d420bd4300862d02e217bc1ea8b49048e196645488a10c6302bc40a462d8c021b4434286a105ea072c3018aad10b9180e342841300420dd40a08143033a041c1588d288c031a1435082f50bd628fc2f28d2907aa2ce22f5c7810155173e14486128b87104c20586e70a2d162e55989108acf15cc62744dd8cc2280c8e886ba872303ac54d918287170a8c3f6438790760a8c425438185ca0b6c694436185b60e42178c2f112d10d7614c889e86ab0f241e382df05d61b1a1a9c27f21750d2e0e58b9286830cbc4aa8cbf10fd0cbe197887b09f621da197c4ff0a0224f218cc4130816032428b43178ba20d4c2e442f79eb22252114c2290ba10bd61e483c7225d0bce1e3902685e317ac45a42238826088a160c8dd094a206211ac65505ea440433e42238cee4f020d0c36f04e505c63388a1e815705c447f80ab1236105420581a10e1a24ac387838705460a6c150888b1182229c56b82c106c2502c30788f111b646cc34f82f305de21d4370818911f506860d0822302e202ac47f8711263e102c228841507920f1c151829b111623042e183a10be21d1c89686e50ca219b43bc8916844705c405588ff0e22249c2058451082a0a8c44585c3123e17c42f38b9e834306840b888ff01564c7c205845107920f1c50f8d290d8e19d446d82f7065a081649884d0834305c447f86f3124a0f241e282af05620b4416e863d11b623c4151829b05420cb444588c1114e159c7458177039208d44c985c882e305c437b817112561c0449284150816068446086150c020a6414a888b114e159c1a9940b1242236c10291210fd21f4c400858b0c62088a0d0c171081602ac228891b05e21c040d042f18da60edc53d42c187920f142fd85fd1d1224820d0c321109d05c60b881a1078e0f1416086e909150b06055891b0342102c228817105e2230418b83b70df624941e283c91d1624842d483970d0a10541e3828b05ce0b7410484930b9e1b9c70486510be217d4160899d06aa340218bc6fb072e0b2442742f183421bec055891b109e102c055845105e20a6444542f79d0a23c20b8c1a10df602ac0b842f180c206d404c41a18156104c20580c90a2e24640d089211256246c27d84150816114430785fd1cce127429b8821036a35e20d0c92b1236032448c84fb0826102c28b8927082a05c42288fe10b6a247c2f885e71cca127429b8821036a35da0b8c873123502ae1ae862d124a02ac0b882f505f20bc447f882111b62adc9728917018a125c48c4171924a24ac2b3802300260064010817111fe06e43818303124e195434d867d0fd21fac3bb88010f6e))) (q (q (ReplayFast.packedGroup 6 0xb2c0c7868f15510bde2aa80aa85e70bcc17b817902ce242a17bc2a302f203a417b42f381d2059c2c5418f82f203a40b380ab0e221c242aa850b1de20bcc2f382cb02f2172c2c280ab01d2059c38887090a1615542918349031e0cf49b7418f815603a40b387110e12142c2aa818f082a05e42f88747194615ec81b90a0869302ac07481670e221c2428585550a46063c20a81790be20f1472587471932479419ec7a90f1615ec1e642f381d2059c38480ab0e22142c2aa860085e30e042d285af112d0b2e0bc802300260f1c2f5818f24b607ec54485eb003a105420980ab17420234227817901d217c41e284ed0596157c2b191091ba10b2e0bc93e083fb35a47328e4b149e328a0bcc17903fa102c17982cb031e170487142cb859607f40748167015618b42e285c10e22142c17882a3069e2262178c1670ffd0b2e0fe80e902ce0dc4384417983fa05e41b8818e84d30a8c480418f81d2059c055844f0e2105e607481671e2a07f41e483c7015617142e087110e1215540bc867919023b6c34c818f09b209a448782a3113109a67c085e503fa02ac2e285a302ce09a44448885066608d2134c6551f0217940f7867903fa168c13487eb0f6e1aec19582ca831f03a40b381fd01561704384817907920f1c33c8edb0e22063c1bc81b301d210542fa8a7a831f0f24074816703fa02ac2e08709078e05e433c8edb031e10542fa8f1519021b9c1e286e50f9e1c4428585550a46156c6da84d108960bc43d4878b0a520f2a0c7c16701d20cf447788fd0692228a0bcc0e90156059c0fe85c10e221c242db83c9078e167476d8571031e05e4742418f81d2059c78a81fd015617142db85c10e221c242aa850b061e16741ce851109d21ab40c78e84873b0e7415884150046006420580210c26084c777904c82f30e74356841508161bc430986bd0356020c43881788d7b03a40b3818f0ede0df20c7c18f24e5167607480ab02ce07f42e087110d7a16743b487771b691da635e80e902ce07f405585c10e221da43bbc3770edf06cc53d476981d2059c0fe85c10e22148c384855b09a21da41e2861d08964dbc2118c451c0d167635e80e90156059c0fe85c10e22148c3848f150ab60f1c1e285e50b3a36d41ea8ef70dce1b943e7844b0ed341a43d446bd82ce03a43bd459d81d210542fa81670b3a0dda351c4150bea0e420fec0ab0bd607f40748167082a104c1e3801d078a113c5d0871100c619ac34b82d7091e20920fec3c723cd074633b84150792008c00985f5276a3b1c2e281f482cf03a40e881fd0826059c278847682cf059c0fe46a19e123b4a33dc36904e5180e1e383c50a2a122a273c4131e9a13c4557434f9452223a0e8c1fd156e03a40fe870501560f1422783f700ca15543018e930dfa074447588191106239c34d8ab9093e1fa446f88011bee22f41c7886e83a303a40fe87050156180c2738555069e0744418434f878a113c1fa85a30aaa0f1c89087eb0f6e11ec23b8677099e14ec74e8ef10bce0d3a273c0e903fa1c1405583c50c0615540dc832b06a2128478484e70156113c074841510c644ec2f88a7a89cf11dc27387691019180e1e285550e0a0f1c4b48833093e251c9d2848a83a30f1c23d84770cf6139c0e888e68c03251c4b4849f106515e61b481428a2f3e3c499450f8bce20b20fec51703fa143c28b80ab06aa1556227862c8a2f1bec0fe44d981d213644b4450f8dfa24b21a5d18301d60d2a269c2090c250d861b0893910ce13544a94361940e134c42941fd878a07f4055844f06c20fd2275c50f21990d860fe80ab06c2113c35e44e988e222a414f888c89b32af449c436183fa03a438280ab089e18b40dc84150be217d42b8836127f6136455684a689b315cc1b4826e872b02ac227867c83fb02ac0fe862d0729129e431880d094a214a1cac0e9082613b40fe83951259128616b8f96872b0f141ca84a10d1e0fd2250c0e9060e0d841dd8a7b082a299c1dec5c10be10e562098021076e06c40d4810119ce414c9cc88588703255c44a41fd81d2104c27681fd2402032441241fd882600840da83b7036206a40808ce720a62034251839483430f241e28a211df62292074c1fd01d202ac22781a10ce60d561e383c509421a8c4968951092a47dc4a241a183fa03a4055844f078e0f140d0870f143e0b7c247835507e6039c7694355878e0f1416f848f082a104c00e8354834307f407480ab089e1054209801d0dee03240d083559742018c769429da012128452f41a183fa03a405583f30342113c37b80c91da6292c8fa83551eed06860fe80e90156113c37b80c9036a3b4a074c7010de606843348683053a07f420a83c900260f1c20586ff0daa1b1c22882d105b60b74102918f0d2e4aa41f985bb01d2183c045829104e242dc7d843758c4e13620d0c1fd0dfe102c22886f30cd2104c064851706ea463c0d083810ab20ef448982a31d490ef648382a311210e061268669081611448c78aa701920e1c180833105462212180c8e3120d068633481fd0dfe102c228918f06ea104c14e86f30192145c102824d070206841804381853a1ad41de802300260f140fd84e503961a7c6c084d11b1e15646c885d7085211a4258852522bd0dd6334829d03fa1bfc2058451040a093434180130d8a1b6c17a82d10d2e171c954837509ca) (ReplayFast.packedGroup 6 0x155420a85f10e22088c0da81e30131069e1e283f501d105e655f88e682ef05dc07483c502f2171403283fa82f305dc2c280e901561054205817907020d3c307836b25960b2c22781a717020a721a7c0ab078e0f140b886f705be2d9c30f848f17021ba45b98483069d0dae07480ab082a102c30792cb089e1c3c064836b07260b24769438182ee17940bc81fd0b0a03a40558415081622d41c081710c1e22e496585fd089e069c45682ab0d1905e60bb85e50b0a03a405584150792102c0bc8581151e18d431e867703c64b2c307861306aa155437e850b061e07b4253809489d30e2c44044a7882600842a481ab0366040466f8386868719f407441ed8032008488280830199078e074844f06a905e62d081770bca07f407480ab02f222d4351888123060e0430f838b034e34e4965844f115a139c346417981d202ac20a840b03c605e49658ac91a720d0a0f1c0e9089e1c440f183b706d248040f641e381d2113c3838711072e0f1416481e3094207b43508275882613b42bc41ed81d2113c111892c83c703a42278413004206a40d881010226088c25341778b0a02ac011801313ee05dc0f688b109d2172c6fc81e30e0e1c441cb8e850a1e07240fd827527f606c447b450f8bca09da274c0e90e2e22c42f280e90826008422787070e220e5c33d8fd1035204040898f1a84eb27dc055896912be226c32b827489b302ac71385491a9511f633a8a1f0e1d07b630f81ec860303a420a8413003a0c021a1c0ab0c5238aa0f6c58513ee05dc0f680e90e2e03a40d3844f053b0aac1aa41ed81d202ac20a8013078e102c1e282af05620b7c16882dd16ee05e45c08b550b96113c1f9860f0466123c37b928b053a0d0c0f6417781d20f241e381770daa187c0d386c702f211be227835b949a0d520d3c0ab082a102c5648b8482ef05dc0e481a71161078e074844f0e2d05de19589f70b0a03a405588b103c62e4c2e5817706c61c4422786291b2d078e458832b13ee07f42c2835b0b96078c0bbc95b12d205dc474435b916203a405583c51c420d6c10a8065211e307a1adc4130046004c01081fb200e0d8c1ad810509e60e1a0fec24503fa0e5418b425f8156097c1318d8c88cf02ac12f8a9488a702ac1e483c71666363459a86c684eb09d42a787b50ad10e7605583c9078e2de45bb8e3f0d8e098c6fc4395882a17ca0fec29f03f90e061e480130c7a4d3c2c041fd83fa0c5e055840483fb0c5c12280e9015610542fa81fd0b8a2ddc5bc8d2883fb105412285f50692004c0fe934f070107f62c280ab082a102c0b88d290c1e07f444e438181562ccc1278b46869302ac3698b5516ae34a218bc245062e0cf62d180ab082a0f241e3840b0b4217d488e86710da607a419e8ac91e9634a437b8edb0d3e2d5219ec0ab1c1a168c07485871a520b449eb43178b4609140748415082600741c8830180ca2e820c3c3c7078a180c8fb8187102220a40c4881e85ef06b427842f3882613c415592f2859b34747008d2a859717fc46688d281d303a448b82cb01d2245c3bc870511fe0b34765917c859b1bfc49386f90e0a23fc20a85f1123e179c1668ad722f90b3649580ab082a102c490860f0bfa390a165c75b12490aae1e3867308fa1b144b040e9878e03a423d42a98a1e20ca074c6770cda03a2134ce23090638ea0fec5fd170905e6055816681d311dc13480ab01d207f40d08b7902f109a620590e283fb03a423b840b0b92438c34381798156247c2f389270ce61b144b08167a7ea2daa074c4770156105483583c7078a388c492891f0b5a38fc18b8add09164b4471d40ab82f203a403280aa81d30e540bc80e902ce0f140558711031f01942e383fa82f3059c0fe83c5078e05e48fb833d06020a8c154417982ce03a40fe870d01560aa417982cb031e1a3c20a81790be23c5400983c7078a0aac1f9826925522cfa155c16701d207f438682f30596063c347841502f217c478a83c7078a2e7c134c9610dce122c19e882483fb0bcc16580e9031e1a3c20a81790be20f1c20583c50a461be4134846508ea151429d854901561d1c2dd860f0f9e3cd41e281fc84d30bdc074818f0df20aa4165841502f217c42058269104220cc41a882d104616ec227869b0cbe119c307882f0e8e0aaa134c167055209a424c82cc85530d241e2886905521434447833d111a02ac2aa849910250aa6074889b02f2225432e834910d2059c44482cb031e1a3c1e483c701561c342dd8edb0c06225c442888f0d02153c154869d06661d9c3fe879f08a60e721a4c2cb031e1a3c1e3834907020e7623d888c87030d241658167031e1a3c1e3847b04d10dc6373848f05be25821a4c34906e20b36074818f0df2148c179841502f217c41e383c508d20b34245853f0a761d1c7298e5f195645349b742cd88de119c23482f3031e0b2c2d1817901d2251c4a089490cfe1a6c05586b90b761ff44a185fd05990dc61a4846505e60b2c0748167031e1a3c20a81790be23c5420983c7078a1c34276846917522584373848b069f240c151888e869311a42298465028a0bcc16580e902ce063c347841502f217c478a840b06921be405585bb0aaa113c3078747173e258434c849908de204c4178835105a0aae2fe82ab0b4d0d2624082f301d210540bc85f10826102c1e284ed0a32394c2418e70867b)) (q (ReplayFast.packedGroup 6 0xd4419c885f11f206c476d829d04e90546054896301560384057817111ca44843f587b712ca1bf44a784150be203ac2fa85e502a237e449a8369044503ae07085e5015203a41e483c70b4615c42db8edb12c6259447288f90d3a0ce488b40af81c2179420a80eb0b4617d42f8870702e202bc0f1417185f610542fa83631b2503ae0d380e9089e1c1a070c0a901d203ac070859f062e22ca070c0eb02e202a407080e90b6e225c07485b7053e22ca0b8c0e101d603a4055841508260f240118013078e102c01083c522ba172c0fc817911622dec7118d9f039605c417d81d10e0e15540dc81a11d120e4c27c8a6d191a0d9404181ed0202122c85b853b14fe20fa0d0c0ab034107460558d9f07920f1474581a19b92091c1ae888082e303ac0bc80e10b960f241e281710e1105e60758013004607e4070915d01560f241e3817916f6367c363878109a2372412784e882f303ac070915d0026008c0fc83c9078e05e4157867506ce1b1c16281d105fe28ec23388151152129445a417981d603848ae85cb02f2004c01181f90b4602ac1e281cb0bd236542298b330342258434c86a70d8a1a7c6cc84671b0622d445c88a322420cdc18987e9107e20040d886e30dc2175468e41a181d6004c01181f90396114c19585e90ce6097c44088a905320e2c44f83210c6105e61e483c50dee05c6745829281c303ac05583c9078a0c041c888a501c205c45bc834b1162166c7f086e505e905c605480eb11660684070839d199103ae07483c902e2113c07583f300c605e4763892c82f305c4075808901d20fcc03280ab078a22940708e21191626846e34177876e1c42075c0a902e203ac074844f082a0f1c20583c502f207fc0bb89630c1e1ba42458fde82ef02ac1e28177046b189c710417781d2167c0b8844f0046004c2db81771e3907fe05583c503fb187c7124179815205c40758245015605e40fe861f184507f61228171015205e405584150826102c01081fd178642843a2879b0e461cdc039913302120514080811283fb09140b880a902f202ac0ff8c1d03fa022c5f2811f00e61c8c755938483ff03a422780ab082a104c205879d0dd214743f28083178507f6074844f01561054209840b085610b42148c2317863074374851d01061f920bcc0e9089e02a401980710e461c9c7558f2507b2385c02840eb81d2113c12280ab08260f147118c21006603ac1eb923307b210a47218481205a38ea0b8c0e9078a0fdc0fe8171048a042431480e900c602a405583c51c46108403987231f923aac3d483d30e16112a0b8c0e900c607f40b8824501560f140bc8b7b16fa388c21080ad08ee27c4179417982e203a403183c7078a02b40bc847b08ee19cc33b914509160aa424f8ef10bce251a0fec0a901d202ac0fe8d4b0686018c0ff811f01aa20320ffc0e9078a0fd405580a91c5a0d0c03181fd1a960354074882f0b6e139415441fd848a0f140558e1b0686021c64280eb214105c60748f8102e21c5c2cf817703fa05f40dc81b309b204b41c341fd815605c41e280e91f020fdc0bb852300c61c5c2cf82451a9601c43948753023e03540ff881283a30abc23e871082e318a40b84177878e1f7c1aa4171848a02a407480ab078a388c716842107ee018c07583d3090227c476940eb9ef21e5a070c0ab034238fa054c0eb01c202a4074844f0e22139c1aa40eb82e203ac0558177015216140748e2d0e2e02ac71f8b7d055e03a45478d39248905c607084150bea02a420a80e10be207bc85480a9082a03842f881ef02e2320434c8679067a0abc195836306de0c7427980e102ee218c425823510cd05c620a85f105b23b7a070c0a9055e161405580e1067a1b4c69482d916f24a042b981710729038605482af0cea287c0bb81fd0b0a02ac20a840b01d6183c71f8e4301c23e040b8d40b0b9503862fe88b8815305c419e80a902ee105420983c701c217c42fa80af0e2206c42bc91e709d902be89d80e90aaa02bc16088e6815f06cc05789371272196c89087eb0f6e07440a18579027a0cac1af890101da18bc47941d1899e1b0435c83450d36240437e893a815f03a42aa83c7078a199c057883303a24834245857a83a306cc0748555028615e409e832b06be207c076862f1035038605481fd01d240240e8855501c219620e8c0a902e21b4c36586d108260f241e38021028605040d8819d0e1e3b6c0834171815204240bb858501562dec5be80eb1c7e129c2e581d10a1e1444338817112c21c3c36281b10af114461e3871103620da413b82750aea11ea287c3c50156388c0748523089e494c71641d18b0a05dc05580eb1c7e129c2e581fd01d222d48c188a10b06367c89082b903a222dc3f588a90f6e02bc0a888150aaa22b2253c17701560f1471180a9021207f4074821500ca30841c0c03306d7014c82d871a81d707f42d189f70b4203ac0f38f2e867b27dc2d180e9067a16841a7c065046d02a60bb80e90156104c1e483c700420f140f18b7b16fa388c1a780cf0aaa018c1798c211c6a00cc028871b0e8611dc1b086c709a204bc42188530152372486990f719e90d3e0bb80ab03c62df45bd8585015a11dc07483c705e6113c23d86770e2d078e1e381e3015a11ec14ec4150ce619dc2f841e381d2155403181e30d861b2c0739203263e25820f1c0e900c6) (ReplayFast.packedGroup 6 0x1a1c99842138a4603aa108c6e90b3108360988d3a841710848d842058976459a0ffc26f22d507b60d380eb133227c20f1c7471aa507463128d7e839f08643e541cb8dd218320d3c6251aa906860988fe4831f1ebc6ac41898026176c223806b19b21b5a0c3c14502da40ac1f441858d8641b20c0c6251ac105fe3148d5e82f3182c1a641719d0a1c3a0a8c20b0b723b82075c6d11efa091498493cf082e5012074c0e914260a6450d40e985460a6c50840e182fe06240c2818112e1032622e845f218a283a056c6771f5102ae3158b928153120479540418026083410880248047472c7708a388043044c03a401d8082084a00cc34509b9004e01080130ca603a405480190bca08141e3847b002600744af866312710076009865f0045006605580a9003a1be400c80210026194c34180e9082a02b45b98e3b12c217c437285c11c7a02be3118e38815b004c32980e0803b006401080130ca602a434180e901560f1c1e2801d089e28c41fa89610b82313c71d853b08ea38d4235893900471974499401d803200840098653015203a405584150e1a0c641838e3b077a1a5a00cc0a901d21054205801d00321bcc4768f4a8033007420a80190026194c054868301d2105420583c50b82166437291d312c100760108023003a105400cc5f1078a02ac71184f700260f1c24584830032251a00ec0e9089e13dc0098653015202ac20a8413078e00741e285c109162e8434b808d011249e414685b110da232427e88c48047004c32980a90d0602ac518896109ee03a41e2802309060fd471185c1189d008e00980a901d20f1c1e2802109160fd44a385c1003319744a04013815203a40558415078e102c1e280210026113c37c83f50b8216ec2f8860f004613dc24580191c46390c24189430bfa252200cc023015602a400984150df2102c07483c5089e0fd42dd860f0032120c712861d1c35008e05580a90026105437c840b01d20f1422783f50b76183c34783c7015a008c23a853b1c7a18747144023804602a400980e9078a113c1fa85c10042155405682a90932145a056c023090202ac0548013082a1be420580e9078a113c1fa85bb0c1e00842e085f10a46104c7118e3b1c8638b42158521059617fc22580830f4e269c6464023815602a400984150df2102c07483c5089e0fd42dd860f004217042f885230032388c71d8e431c5a10ac29d8543089638d47968d52803302ac0548013082a1be420580e9078a113c1fa85bb0c1e1a3c010868308260f1c00c80230a1a122c2478f6b0a860b7c17389610d664a7c16580851c4a35546478e2f1c6e45344574023815203a41e28013089e0fd42e0802102f1004e0a88021015203a40558415015e170434785f101920384009802302e238ec0bc8021015a0f1c24a87df1f1e03aa0b8c415015203a405780210b8217c40558413078a05c42418e23015a1274292852d0552387417b8d4882e302ac05480af0d1e1a0c07485c10192038400989610d3216ec2d18021128e24f44a089430a4a179c2a786b90aca1df43fe401382a202ac00983c5055e2d9c9548b731666120c0b840e1819202a434180ab082640b42e1896101c22e02064c0a90d060f1c1e2848b06e20322057c151015203a4055841508260f241e3801d078a0fd45d0808d015e122c064848f0dd21bec16b859b030e1a5c6a8866b05e102be05480af078e2a244124151815203a41e2818e80470084054868301d202ac20a802300260f142e0868f0be207ec4b085c302a2367c6ca8d9b090605e64a385e71281054605486830d1e25842e180e90b820f1c0b8847b02a105c646f8941039e223a0a8c415004217c405583c501d63d8413440eb929a125449940e1804202a407480ab082a0b4431e86970b8217c430f8b7a804302a407480ab082a102c37986ff0632032407085bb0c1e008416d82dd17022dcc165834101060a42010c0a901d203842dd8669231e02ac37f86f301920c6412687010d06104c1e483c700421b6c36382ab0d8a209407582cb08aa0d040838e3119e2156408e8e87070d03ae05580a9082a1bcc20580e901c216ec30786ff01920c641e28e371c4a17b471e40e181521bfc37980c90cd21a0c0578697104a0b4415540af81d21054209801d00c62e82056c9530bce2532054c0e9082a0f1407080af015202b422785f10b6e0fd2056c0af015a1c42054c0af015a1c4405480e90aaa20bc4b180ad015e1c24285849f128502be05680e101520d24057890d01d60abc15888e5065a23e2075c0a9015e03ac4a780e101561b2c209840b1a52287c3448f6312ce250c27d8b7481d702a4057896301c202ac2f280e9089e28ec51889351a521a2424b8942815f038405586d10bca03a43438d2908de28c2056c0e1015a1c0c36880af0d0e03aa057c0ad0dee02a44b380e10da61b4438180af01d70d6c69440af8156104c20586891ec640f45ba81a9065d02b607080e9082a02bc2fa85f102e203ac0a880ad069e24a2056c0af082a03842f8817101d617d437e868501d20f24009801d003200841e2859b23761b9417382dd05aa258414e8179261a02b20a8c0af082a038405585f102e203ac2fa86fd0d0a104c1e483c516ee05442cd86e512c20a742768e3306c205e60d8827482a303840578171082a17d437e80a907920f1c4b288e502a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c6db41d3868a08bc2b9826d13ea08f48b583732656074a087c4d9021e0cbe3158e3e821f136426283d5068a0f443158e41021e322c26e817f09ca37e4130832e89cb455c27244dd87a20d140878c8b09ba13966078e3889bb0c5c6798ba51b8d043e2ed8b7900d6021c18e831302fe12fc25e84c11c72488c297847d021d136626284d9044618ac4e28dea89b3131422482230c561362262c4dd098a18ac719812d1445137626284dd138a4b0c6f144dd8c564c941228a850fae098414a8ea70e623a843c587a7079e4dbc2ad84d50e9617e2262c3d1098a13740bf44df849637b226ec62b144a18ac0439372898b18ac26244d9869e38fa262c421221e37841259338894f443c84e8de4893f42746e144978db22f82245d22308fb09b42fb4475896a1372237c6cb067911ae293932e88cf003c8f643678bbe0d9a22ac5dd257d10763c38205028a120478091328827303c71843458c560d12204c4bf05890f6e06e8edc878f0ae409580ba868b0f1c2109193078e0d14209840927463c1c99481cf80e21c9c79287231d563c1c85886630c52073c75743c9a67205fa1a2c345078e104c21083c8868b0f1c3128413083a1084314844907a23cc4992834507b601c43918eab08a9117e4308558883b1084314825d264a42fc798841d0e463aac1e883db264a11567838453010e063e78384211e6211a497f8495194e0f4c22186e9031d114e0438cac883b10842248415a3260d6a209c3c70812104c111c6d10445104e3148449068a27146c54409a0620f1a1edc53702fd0f268c993a2878f18941e4825d20ee0f1c21083d11846104c20486291e6238f47218537097605fc6a08087026a323c1ed8cf688270f2412e83c708424fe471b43e38d861c221edc0371de90f261e386251b410f1e21083d1078e0f6c83b825d082a104c60f83e30c520f2220ac3db04ba41dc1e38421082a3cc40438f5a882b10849fc8c1a87b70f1c5c983db07c618a46cf43db9b3214c421083da88273cc429b840b810e05fa1e3c3c708420f44631825d0c523cc42048c8d0a62322464386d1237d102621092fc87c717941ea81fe87b73cc41ebc24b1b050f266cf907718410cbe607832f1c710f1e1e3862907a2303c1e4817f07ae2d8c3d487a71f923a8485f8aed1b3e0c5c66843d7884247bc6cd43c9879212ec221853d0ff21c8c85f82691b3d0f266078d9b1c7642fc2ed87231d42411c1b643c78f5e00dc03b84211b3242fc3918ea1146a01ea1e2c5db0fc90ef65dd90be873b407c3f24395876e09ba0eec0371d423aac03d81dd22650e463d487ab1f923c94038829f00a50e2e315862919650d6e1ad8caa870f0294083427584ea3a521b8c6d125be1dca1b7c6291c690846221821086db1e746e2436188860d821b3c4c505890d9622293a886c7271c14f89d886c313142f182c486bf09b4907435d81aa26a21adc7471c690d5e3128c2283ff111c2ed831d159207fa19bc06b06261d1a0ffc1ff23aa0cda1aac6e9256e1e1a1a8c5db20d50d3e3a38cb2821f38e46e38df9021e33ca1a6c2890c210d2e65b87471c850d266e4874718e90d1663587471b3d0d0e2218acb1ec50d060079140867b110c17a818883af140c1e986dd0b0a183a0c7c58522b106262218ac91d720b120c0c6251c6d05fe0eb817f18b2109c0c081d7031e26646a492ff0f22356a0c0cd5f176634b20bfc62b03ae35740bf806b03ae2c844c28181088e176c0c79089031207fc2b583378db217c20c7c1d7031d06060eb8180865f110c21080711e621c8c2918fa483bb051413c83da8027004c0ee403f802600fa190c01320fd032e00980ca863b004c75d431980260f8a18bc01321a90c4e0098bae8603004c87c42ff80264a4217dc0130c0d0bde0098f5485eb004c8c542f3802645d2178c0131d650b2e0098e8e858b004c20e42b180263a02012c01300490aae374854c83af18a40eb41ed898e0d5c65d41e3897a12fc91191bc83af108422481d71aa626640f190031e0e3cc45408c5e83af07b40098421130a075c36c8223163a069c2ed862b24a217c46a8826d16be34ac68e8ebb217e315c3918037160d088e2108223048a3c1c79893cf08ca148c9cf4223a6e21ea49b785231ef9075e21082231332075a11ec26d2439088e15882aa83db07b411e8d531a76004c3128d55058a315c16592fb026201b46a68baf04450b2e82a8d2a858b2c744c282c51a9a426414e42c5933204c4105c0731f921ea4105423d889208f43a38c5f13324c9211ec23d0562176c4cc940521610b063d78d6e8563266499282b10f5e3172158d0030e463aac4cc8f0708423cc422384211ea61ba424a92e322b108f611e82ab8c4a0aa63d78d7283db07b46a982ab04de0aa2155c1ed0f5e35320f6c42108920ac40f68747240a2a1462f41ed8582108415581ed0bb60b148f187270f1a0f3c2ad836c858b261458a8d43133207fc9928c54858349f440142b19a4e26648398f31042634820ffc0131d762d7c0ff42aba0661e4c39691e300e218846a3824514790aa651e81a6847b10840f641d79eb63cc20a7d39303ad03e613d83150972053c85c87310e861d7c11e80f8853b18ac6a8429380023ad213ac9a30f4d09a62ed879c847b001411e425f8962149c26f4007800e1022126c4612445088e6078d4e8433) (ReplayFast.packedGroup 6 0x161c2cdc62b1915161e8c2858308fb18ac71943bd81da176c1de85871c3633142ed847d2631161e2c383bd01da166c2ed8cc501da169412e82611b1d169603887270f1a09bc825459b9906365485f87230b4a166c70f45a58bb60bc46758dbf04f621848ab8df08b372da42f283d50ee6042409a89a319d5161e076859b077a03b42c380ab217e1c9c3c685a1879e167e2ad8350877b03b41de8da30b17162c70d459d84de17e22c5c0ed04ba47ac72243bd81da0ef42c580ed077a03b42ce8c9704ba4bfc2b58e4e8b3b03b42ed825d192e37fc97f8e4f0fc21f9467d827910c2373a1decc831b2a0ef470e459b9b4639248598e1a8b1731945db8da48b0f18ac7104583884e4fe22c0c26f22ed15ee77086108af3108c2138c948aeb0d4451e855b048a4432235c7a90f7611aa1d7c1310ae10ae655885a90b5a0eba127cfe9014600920a7c1bf049e0ae40a745718ac244322b5c6d317b5097e75f825e8ad3103486985f08acb130418e45638dca1c1a2afc75300f103d633b80f508f5145e3238a73014a437a15dc14d158503b607682bb0a2d15564ce84bd08f513f601b84fc8a2f043c2aa8517190915562ed810f0a9f422c23ec24504c211f2294c5f117a613b228bc9c51b810aee28b80870575145e04a8517021e352c07685170a520c74260810f090614b40798cec8a53176c03582f3021e38a228bc09520620aec076810f063a0cdc260851705fe143a28bcd1f1b5246946694511a13207fa287c31d097e0d442b7857719c114362ed86d904da17d226ec26f147911f69288db4878f046c7de42bb88fa09740e480ed021e137483b807105761c9c3c69033185a07fc1e344dd821e137460c447d821e1374076847d021e13741e3447d97e62b7c57085db17fe0c7412584af097a130425f922317b211f467e83151b6913760198fed09b913a618a8cfc89bb00cc076810f1fce1c6c7e48093063a3704260824b004111d61308db4878f2f1c4e28bfe857741dc56f40ed821e03b4713810f01da0aec2748c9c8577043c07682bb259a30a215dc10f01da021c26e40ed821e03b4782812d20aa3702076cf0501da465c3938f25021e458460c40eda32e1c9c39d810f1e0a32140768ced013e021c5a18d4a81db465c3948ebd0ea61c9c39d872b0e2a04b42f2810f01da021c6a5847504ba11b406a85331686139c1e3838d0332138c0028407057618bc1218dc088eb021c6a591970e523af43a9812d0bca3704125846d01aa14cc273838d03324b3c23a84e283130d840c444cb8992132c77b450ba26208fa27ed31720e113ee7bd8e6289f33a1489f44f38a4a25e2274c9c51ba9139e0938c1289cb4c4c60c44dda212358a26cc25d0496361226acc852166319a262d17b0c8a133431d857e88a71914162442180c61f6220ad2b30c250e4670883911859104e0fd85571411102e4e485ad13990e46708821d17e50dce77080810c250dbe01280a788c2029a1a2c6e90a7e1472111c2e11dc20ab20e7c26d1d6d043e0879153039e01c41118261213a36c20e7c0710446073c1228625213a101448a925084474b34087c10f08924124111810f068a18a46104345821e088c0e7834506de088c087835686df2f0c56d8ad9213209a63158c1e844711241118077021e024a111c10f0446112431484128447088c0e7420b84c22b9a0e7c1cf06e6082c1c8836f039e0dcc105839104d206021c8c0370fae0e44992936f053e2fe438c8eae8417082c1b9c1cf06e6043c4e28c0086e7073c08792c3025a41545fd420b825a31f20e7c10f0816073c1058df51836098448e420b825a31f40e7840b021e306c60582610415073e20a840b25860d140e4862b06e6073a20ac803081618a4087834508421054606826100e23c1c79890b10e463aac229441582622b9c20a44538cc6072421086250c56444424a87c288271d1c5e6440b8c52104c229840a894f1c6c24fcfc9093d102e1a2812d1c6a09b4315840b1c65114e1a2844925860d6c1368453241e00cc2ad83cf1eda1e4a229c34504da043c600824b2162156c90744159e0e13547984413900631f40878345184209b43158c1f081715cc90743b18c5630d20eec41703b9043e314810e869304e41d881ba821f1894087418fa6021c8a087c18f0692043c721840b191a303c20e8e3a881710841e8808702fe021c20293c3275d043e1a4818f021e102c01b842108261ef46e5441388260d12205c34508420f441b68413191e37f426c93b10815104e2b9835086db15cc24b434988a60db40c783490793415c2684349884211241e883490daa092c84e91b702720f221b6c223031f063c1b68e3508420f442098c8d025a41546e44413810e05fc8a887a91f921014924436d821e063c20a836d1c6e372c096905486db043c0c7841506da09a6134841286db176c607812d20aa0db220ac42107a210540bf8087190e31bc12584c518f204c44658072882b1084262841506e64ec46fa4415a2a21ea47e49249145609846d8418f88a611240c784210829063e0c78453a64a1f5c14a8ea70e663a843cc87a726c1063e087818f07a21314253817f08a61366130824b1b79114e2298f06894f47c425344c5868a074e2b9835e831f043c21083d103a613140bf808723260dcc03887231d56063a262c1d30842443c99c837384c2)) (q (ReplayFast.packedGroup 6 0x36d406f8c251b9a0974038872b0eae086c96041ff8ab63d0c6e6405581be024c02a80ab01be07fc12e84e50436420c27241ff8b2210fc035804903fe0c4c9e542679f8e43120eac5970c1d053e02490810131015602a80ab04ba01c439587571c56053c2ed80ab00aa037c1c8825d00e21cac3ab856b0ab61b4c2f8414f9b6a053c6e041af8e4e3c94563405581be06bc06f80ab217e1c9c3c68f250e561d5c12e839100aa0f320d7c0ab185a15841e787930e5a4d6403840ab8bca0f540d78267015606bc2f283d501be0ebc0ea80df04d206bc2ed825d2162156c6628fb2875f07fc049426783fe099a178c0d71e71075606f809304ba06bc2f283d503fe384484141af8f5e0bc40d787af01da369421f8daf0c560ebc5c941af81be07543d781af0802168c1d84401880243046194401887e0ebc61a41afa18206ba178d3a325fd06be0d7802d20f906be31580df03aa1ebc0d78c871c62384c13c93a300e21cac3b282f10a4610020d7c0df03aa1ebc0d782f0880310fc37491590406164468690ef1bc221841528e0b074a1b4c38641af84ba06bc88142f1887e0bc420083af1951100621f8e1304f20a746f083af8b221ba48ac42f19cde424c13c829d1bbd0b0608d84b71ebd0a760df825100e23cc43958401205d099e06f809283ab075407680df161e309a0ead07304ce14c406f81d501da42fc395871504ba086c7988f290802000c70f83c504f208fc6df42678a4e108c2d241d581da325c60b40df853a099c17880df0aca075416085870ae90b060ea90bf0e4e1e342d080de83ab037c160826700d60c4c2b282f1230a0a746768e291b2e38ac086814904ba087403a872b0e461d5c74f90f5000a40741a840df85e205f414e81d501be0ebc6d38cd3161a160a1d7c29d058207548c283af03aa0bc414e82c101be42fc3948ebd230a049c25691351a0912b6093825d0ae1037e17881d505820a74133934b230a037c1d7c3af1cb9037e85f87291d7a1cac38a825d02fa461409380df075e398c0b68dd9171606fc26e40dfa17e1ca475e80de83ab0a746cb825d05e207540be829d251a01d4393873b19da027c5a18e2683ab0bc4160829d04ce389c6cb8447230a38ac10e825d024e01d439587270f461d5c2858e29098e05b43748dc10a420754299846d01aa12042d684ac8a1709749ca42f1853a099c17880871a3d0bc61609185053a099c178825d010e359c10e93770ac23a6219bc11b19b90bc6133829d010e352a160c29d04ce01ac0768da304ba0b042b2831319f2391c2dc8ff71aad0b0614e80ed04ce39140438d5722ca049c3948ebd05e233e425b82c085e303b42ed833705e2391a26ec2790a150cde0768e45010e355c8b287291d7a049c25882c19f46386a14ec29d0582461405542c181da0a742f283d504ce18ac5c981ff1b4a365404385a6853b099c26e8337053a0b040be918500d642fc12e872b0e4e3f2438a878d0f5240cc2cd83131dc6468c99c8401078a09e48128de08b37335c8f590b10b3e39ba160c29d04ce0cdc26e918500d642fc3948fc91d7a1ea43158cf319ae38e4189844d1c650a7619b918504ce01ac14e859b010e0c4c85f87270f1a40cc160459b853a099c19b90bf04ba1c9c3c69033230a021c9a0429d866e4614133808705390cde13380ed0b7205fc2ea859b066e178c85f872b0e2a097499c8401078a09e42e145e38baa16e42d3c53502fd166e13385b902fe17542f283d501da42fc12e87270f1a40cc29a859b03fe169a2eac2670b72137403580ed0baa0c4c70e80ed02fe42fc3948ebd024e33ac25b8db88bab03b426e85b902fe42fc3918e9f0b8b33ac4ac8e1e8b73021c133459ba5fe395a26ec26701da021c2b2859b09ba16e40b68b8b04f217148c28535274601c439587270e2a1e3481993831bc1171613c856504ba42fc3958715267247ac20085c3a04a373a2dcc4dd0b36099c2b285b9230a18ac29a8e6f084647ba2dcc2670aca166c26e825d01da14d42d3ce4f08464ce226ec5db05e2166c13385650b4e46143158e3909ba38ca2d3c56501da387c26e8e1c8b4b0974798459b84ce1594043817f230a18ac1604587821a334a2c1c4b7226d15ae0ea8dc0877b1ca475e87530e461e84093814d08620ef492f44fba41601ba26ec42322950f5e090807887970b541dd426784ce02521ded05f165903e66418df11b7e33ac07c8e1e875f087412e90bf0e561c9c3ab878d0ac2330c98883ca84cf0ef48c2804304ce161c26e826784ce0f5c1de83af0ad64d2c8c290b309f639721d7c3d71c4e099c2b5859a84cf0f5c1de91851b6a160c6338ca1193a321413383ae8b070f5c2c1459b9ef638a22c1c58325124c622c1cdb51b2e3704713813123c21c8c3948ebd0b0633b44d188611c5209e41e245838fc246a471443d7877a0f5c8c280430b06161e36c813922ae11e41a88549076e267438687110afe15f43758ab501de06ea2c1c4dd07ad11f6335869687af0ef41eb91850b3616e48c290730b350f5e2c383bd07ae46145db862b1726097497f856b1cdd0f5e1de918508fa160c12e83d68b0f0ef48c285a70b0e170c2d245878b0e044c4014587a712161a2d3c3bd0b4a169c8c285c3a0e616e663490b31951169e8c287e1176e169c31592ff1cdd169e12e82611b2116961de91852712) (ReplayFast.packedGroup 6 0x29c2bb80c9003615f403181b7009a3ee4272870f1ff21bac06e401b80aa038401380a70aee071400d806584ce050200dc0e10192021c0218055014e156c14380ff060a006c0328ecb05963ee42728afe81ff01b4673883d0542212200dc055218611dc21f80430ad6009c2bb855b038a176c034800f03ea105400d83dd020a1b0c19e80ff064e339c4ea8db50ab212b413a92a11be9041621f85db250a0414231858703d50a1e0708055004e029c2bb855b038a10fc2ed82450bde099c59e8ce70b0e0a1c6da83030b050c162f283d514622e645a28fd8819310fc07080430ad6015401380a70aee176c04a806b05fe0e7c18291991f720c7c2be8055038a0aac36180c924450c16070806500aa025417f806b02860af401380a70aee07142ed83050bde03fc766833d13aa15346da8f5306c50c1607080a700ca176c04a839f00aa0bfc0a182bd004e15dc0e282ab0d2e0b5c190928503ea11ac98a8363060a12947a98db48643009c2bb81c503be099c0ff431f887e010c2b5802700d23ee40ed80cb25490c0e295853109b90aae38882ab0e11099e21f80430ad601b4810826683ff01ac024836f06390386053843f00aa07142ed8ac901c215dc0ff82670281003e007929c83d707ac91142f5998e0c0c1d141ff89f201540538099012601ac02480e1063e0bd40ff830085eb015405384f90132024c070831f19ce176c21f8587009201ac564850b0a120c8417a922307fa11741f34509a50a0cec0dc87e30a11142e02a80a709f2026404980e1063e339c1fe89f30542275a18fc06b087e176c5648577038a3f1c0ac927f064248b40808e85063e003c00f850b0cde3bac384450b83ea0c2c181870889f3176c21f8055038a029c2bb8ac90bca156c122838704ce07c40ef809300d6012401281ff945a07fa133c06d04cd0e1e8588a30863f0e44356831f24d218fa0d1c4a126e9029e0538055038a10fc2ed8ac9022a45bc36586c31e8a068c013804300c2018c95481fb23323ee4328801b0191068e8b786c30d9610fc2ed8ac900aa071404c809301c206dc0d1806b00923e0c328857d0e1e3f74305845d07d5062602a81c50132009c07f4115859206d43f38094814f029c0a0806d028606cc0ce81b122de01540e285db263e1b2c36187e1022a009c0218087031201948108fb91f8e2bfc27c4189838a10fc2ed93d51f8e19441c88386822b050c0d981b1263e06740a08055038a176c049839f262a2f44070c5e507aa28c48398b98814f03848b78055038a10fc2ed86cb0d86029c013804304560194112919f23323ee407f8ce7145a045404a81890de61c0437f86151dfa06ea0c4c5db087e1b0c02a80270722010c7dc82250d962b240e2884d20420ac432884871eae27540c44115845610fc56482ff073e19442438e9681ff10fc03690210b3d029e8b7843f0bb6038402a81c50bca02640498cc71a2601243e880ff19ce029c08a83a305fa0c0c4ea830b07fa06264f289d713fa501c4ff40a780d6029c15840ff8b3e056415a80fe81c301548b7857127aa168421f81890cde467c77982d505a6038404384e51e7a0a240dd86f5227d038602a85710086009c034916f27aa168467381890cde102c8cf82d305ae3bcc21f85db15921b2c0e286c30ca23b3423b809500d6142c8b5909115a2118c23580e1090a05d419a450b8bb6004c2308fdc831301542b893d5087e176c564916f0d9607143618651004e16847668ce7002207ec122801b03863f740c484af08ba142c37987010dfe1a5c30a82d30512021c0418abb136e279c7a98d651a06042c714450b99ce11dc205850b0fb215340438471159d16860e2843f0b3f176c56486cb0d863f1c1c893488ae3024c04c916f087e176c02a81c515920e7c3e8857107fa01ac21f82f50bb63f7402a8049159207142f28fb9022a1174836457182b249fc07f84c90d4a0ad48768466867f15c45498a83067e2a3227cc43f0f06041c74283910c2a0c7c1444105887e040408287831dfa13e21cfc43f073e4a0a2cdc2890b17162c14d82991385162e4e082a313bd161e74292711d91160e6da85590846112c82d87a888d7176c2a687710dd2020c23540a7814e0c722baca0126d227ca2b8ca0113da0ce44f2450987fa36d42ac852b13f504561ea8a31161236d408a8b98850f14244f089e90666278a0b5c16b050d15ae34492668acb0f8c836870887b7010c21f8ac9082a0f741ed40efa2f203bc28a92688ac349a414486148a431c44372906c8a17102c2698f0d1c55134e7868e390f5a38ca239cae91b690e8e689847304710e7e1d1839f0c2911ce74b84d284eb09d43d6847319c90cee19d89db13a2274a272c6e90a861c3a205c40b0b6616bc50644a58bb6006c0c4446b887e183c1ee8520866b25ac4da84a513750c162358a53060a2a1c19a8a9089bb433471844ad98f62d4463c446b874a38545294401805a10c4563872f00f50f3e3588322876311cc2358e94875f1b2c7e343919d0a49c4191426985aa165c20a41ff87fa3ee206fc2e7091a4b12055d2e900e1015605580551b2e07fc58580de83ff02ac07680551b46037c23c8cd31b6a04642ba8d9681bf02ac02a8d9700aa02ac9a540558156037c07685db00aa30941c882690db217c410d81fe872302ac02a80ed0b1509a602a80ab01da))) (q (q (ReplayFast.packedGroup 6 0x1540a886c3072205ec36886b5037601940f281d903860fe40358a471df6192c06583f90132266c0d981f503d327f42d689fe82f7331c68986f306163d2474b82090c21011e0a8817b03d2093402a85e501da006c03480410da607ac368822b010e009c5048557008e07e2126c0ed0036179403480410da605440f5817b0da20fe412641e983d205ec127c4e5012907a62f280ed003601a4020815102f61b4c36886b50376070c1fa91ca82f705442f280ed003601a402086d300aa176c379817b004e07a4223860f0aae19bc0fd41e980aa05440bd80270bca03b400d806900821bcc365925b0d2e07ec16a82d30aae0d320edc62b1c8d05ee2f280ed003601a402086f30dfe176c36986d101261f9c3e881bb0cde0fe40bd82030282339c0cdc9ed13ca0cb44f9417b83b618ac70d90731c8905462ed801b0bca03b403480410bde015436186d3049e07a40a8806b088e1f9c56487d1022a0fe403241518036093c0a8805503d2176c10885e501da01a402085ef0ab61b0c36986d1033605ec7658093044a099c20881150dd61c3c308839913aa06cc04a42678bb61052127c01b07ea03b400d85e500d2010435a86d100aa176c108855b0da605ec0e1800b0bde008c076801b0bca01a402086b50da2176c108855b0da605ec0e185ef049e0b8477081eb144e16ac531424f8bde19bc3e880648387392472b8e510962149c09890388047008c16a81c2846f0bd48e541c3838642920edce491cae3c2c728406583d601940dd418996d246d45ac411583b6488a034c3d5170d010602084430036176c37485990be101062ed80410be1011e1228143057a102c115404180aa010401391770036176c2b7857703be011c0358447007a143c18e8025159201a42cc409185c20e5c1c9857a808f025402a91770082079c023801b04da0fd400d80ed01221b7c5ca409187720ecc02a80270bb604548e64047a2ee01540ef85770ade0104013801b0bb63c54023806b088e00f4287831d0b320094034c6ab1f8e11842664047812a006c1fa80ed003601548bb8f15048a09b40dd81e703de15dc2b7855b0082009c2ed80470e1a1bac3728e8524460cfc08481ad033a4734034834126360b5c16a838305121054074840d154a1244231862b08ca386c98480911e0e386a023c1bb0a9206cc0c481f50ae901068bb85db008208dc2f840418bb617c40238055003645dc07685db0ab615bc2bb81f107f2024c03584470a1e0c74564859903121aac7e384cd08c21bec51c80410045011e023916e849b472c115ce5123d63882053c49103e5011e0498447014e015478a801b0bb61664372922322ee07c40ef846101264e1c023837283b7009c11581db049e4a920ffc1311c3907d6315933283d709841258db283c3118432841bb96c2380a0dcc1410375066e5b48b89171a3ccc5c841899c92394472b8f331c41032e065849282f736d46ff85591e6637c200dc0550bb6179421f801b21261644156817b03120b7c32782dd07aa28c452a8289169201ac125831327bd062621f85db0b220ab48ac8ac90ae6424c0e286f50de61bdc3a48521045a07dc24390e482f7006c2ed810580aa15cc2f840ff8b2210fc024822707d62bfc15885cb0d2a1a3c17684870ca1006e00d86d100360414189806b00aa11e426781c90bca03fc15782d105b60b7431e83d516124f145a482890d2e2e7446888cf1176218432a868b0335041602a8105004e006c23c85e503120b7c16d82dd07aa0bfc8108b9b16122bd49e2817b051221aa0c4c01b0da203fe00d805501fe143c04a40ff803603fc0c481b7836231220c4c5db0036015425f843f020a010c2b5818881ff006c36881b700d6025400d805506a228f40f782450ab6176c21f80ff08f206dc2c384190a923504276810908ca06e446a8f9d154218ac0e641b99b6a14a43158df8836f10fc08280430ad6015400d81c50bb61b247ee81a9897e062625e92230be105d65058560820b04141a8801a820b01542bb801b038a041417282db0fb6029a082c0ff00aa15dc2ad801b038a17940ba80a7020a1f6a0bac43f0bb60ba48e182890c3104165a2838681ff0154286801a81fb29c44c440e181c232246a7814719e1038615d8c570292311a064c45d016311643ec404d887e010c2b5804d01ba01a200dc055003609b459b40a7863a024a048c62b09a5019652d8a51065a295a00dc01b00aa029c2bb8a9f00aa029c070801b0bb610fc50582c900ca06e42bb8eeb010e06a40488ce70362156c1dc80b1044a4f5c182884d063d02c602180270bb601a406490210162430c00783da8163077c2f785630161032623b8856816310fc021856b004e4084012824d218902460138577038a099a032c01b0bb610fc50582c900aa029c2bb8eeb01c2010c013855b038a050c25083bb012a0c84168822b060e07d4034847700ca3b24252854d02ea3e0c04886f72642183a048c143057a0cec383860b139613ac6fc406580aa025421f80430ad615dc0e281891f8e03f4235856280370384053801b019201540138577038a0194043805503d2010c2bb82c703de024433782af087e15ac07f830100aa0b4c0e280b119ce166a058c0a501621b942b240c980aa0384053801b004e15dc16382d703c219bc04a8143055606240ff401b887e0384021856b00aa) (ReplayFast.packedGroup 6 0x3f606480950e8e38ea078c6251cf903b61b48710819318a4058c0b11c521d1c64f80f11cca0324714874701da327a078c879185503b68c28e47210e411c6eb40cd8e7e1382064c61f1ccd02fe7c88ff2816339943138e628147456c5d9409184aa03c2034d0cb00f90196038806f048a04242fc928524d901560699298808f3a6c6eb40418bb24ae2011c2c301f9006e20b81a8801b0f3c764806d0589002e2f285db00aa006c00580ed0ada01a4006806b002611bc04840138016003400d85e501da01a42ed8447159201542b685730026282c1af80910d961b0c38187010ca2008c7bb80c90639008e00d85e501da01a404886c30016176c0068447159201542b686cb0ca2004c11383b91eae057c02280a3036a033422e831c8027002c006801b0bca03b403485db088e2b2428880550ada15cc04886cb0d861944009803d045e021c2a680230de61d2496e808500c61f1c058831c8047002c006801b0bca03b403485db088e2b242888055002608bc2b980870a9a009c04886cb0ada1b0c328835f07221f9c1139159227e1c3c34a85bb239a4b1c951938f017e3d14743876d1576279c4db8f531c8d004e00d85e501da01a404886cb0016176c0068447159201542b686c30ca215cc1af87e70a22004c3798023063a1184020402383d602643798227088e15b4011822d03ee057c022808507ee3a2c2e440238de6111c8488fa70e92413c3b689ce8027006c2f280ed00d20244365800b0bb600342238ac900aa15b436186510ae60d7c1c887e70a22456489f8023063a118422e80130083056c03581f7008a0ac2009c1eb00d61a542dd8065258e01140098099010603340d6876d0335008e0058055003617940768069001a15cc1af81eb088e176c04886c307222b2428880230e1e02641fb806514b6295c0d9833113ad008e005800d088e456402a801b01da15cc1af81eb0b7a16ec52d82a3144d003600580550ae6176c83585db0046110c00686e902e9008e00580550ae60034048835f003603b40f585db06b21bdc0ba85e500d2008c365856d0d861944020840d014a041c023856882b70fdc96e4151a592161a08ac165030d04162b981ce815b1a2405640f9887a2d2a065c56f08a9030696f8f86814f19940c6406785de0a9a020c04101f1011e0cf8faa80470ba4023400d80aa002c2b9835100160154049822f0bb6003422186e90ac2093c1e2844300aa002c2b9915d0ada1794076801b00d21a3c01186ff0d863ae488c4023967a0252006c0ed0036015400580930ae60d7c0f5822f22ba15b42f2806900461b94742800d0d6a1b2c0608651008247f47e380ca808304540f580a723d639142958e4e801b015400580930ae60d7c0118e850dca1bac11780670b96164c8ae856d0bca03b400d80690e223d74155852301ba04148fe800d05da11dc18782bf0081041608a80a6804703b400d8115001601542b98093045e019c1af915d0ada179403485db0e120f8c38785650d96148c2a68023020a029c052815b263504562bc8e4708623242082c0ed0036176c2b0841f081a029c8fe80cb814a07ca053c1eb00e23cc43918e47192233e423989a280cf002c02a85730126176c03385bb014e1bcc2f840a780161a3c076801b00aa15cc1af822f22ba15b42f2806922b2184420685670ca2032c17180a681970a2417380a78922032a033c00b0d1e1a5402a8573012608bc1af915d0ada1794076801b00d217342c980a705c6124404886c30ca2019c7e380ca80cf03b400d800b00aa15cc1af809103d61ad406080710e461ca475e8105095e339c7bf8066820b03b400d800b00aa024c117857306be1794034915d0d2a17342c980a705c61244048856d0d1e1b0c32880cb8cde11dc23384628183386c70e8df11c3e07fc12f8072814f08bc01391cd01ba0252048c5db020a002a033ce4f19f6268c64940659be247ac6ff404785ca0a2410c4041a4321942011c7d107223b34171840d014a029a005c5e501da006c03480410da61b440058e211ca24994701400b80aa03b400d85e500d2010402387010e06032c1fa800b0bb6024c01386f70182019c52382251df21a1c2ab809502ea0f1418c81b11eae10340ed93e9245a044a005c0ed0036032c1fa85e500d2010402386f70e021b0c36986d10d6a01542ed85ef0016084404885990822024c03280231c92388472883b11cad032e2f280ed003601a402080470dee1b4c02a85db088e1f9c2cc860f0aae032c0138087210a0eea065c01b0bca03b40348041008e1bdc2ed84470b321c0436883f9046e38848398e508183015401380ed003617940348041008e1c04779841280cb156c2f2806903120452023c0470bca03b400d806900ca021c02086d302a207ac06586d107ea08ac0a182bd03d1011e065824f01da006c2f2806900821b4c02a815103d6032c0238065044a009c36886b50376070c0ed817b0dea0fd42a68067148e29840d581b30aae0c6406082b90a0207d44d9417b81da006c2f2806900821b442ed805502a21b4c35a81bb0386032c0328027008e4c7c38786eb254a0fd40338a470aae3bec304803f08a5032e02385e501da006c03480410d9626aa032c0470bca03b400d8069008205ec03284e50131019600d83f9008e176c66385e501da01a4049844707460c2417e80410da6)) (q (ReplayFast.packedGroup 6 0x38ba026c0870c3e03fa010c0130a86110c1a186e9031200845cf8e5f0f0e08146fd84bb00ca46142428e691c5a42cc6d5802702c201341ee860f083648ec5d38aeb261101963c38145010e328c7258add2266402c3988db503ba3f2451940218312004c0328021076e2cf436a81d88043004c0c48065230a09943f080871b6a00846258ca1023207dc6424021802609943f0819f0e5600820cfc189002601946da81bb0e2a004c3f0819e84330f7430741bba30a099400987e1037604643898d048377099403887231d3e1cac38a918500261f848678e5d1a0a1e1c0a2933d1bb1019604381bb076e2cf436a8064837709943f080871b6a07740dd8c9d18961e1c0a2923d0e561c8c38a8e9f267a31c20fbc55d221906ee6da8265037601ca0eec7e1022506ee3918e9f0e561c5413287e103ba391467c8787028a4cf46e6418980261f840c491850376341c90a8e2c837709948f581ba833f37040e68f6883131f8404381891946392c683811b033d06263f0826503120edc59e86b5043207dc67c84b7023601cc7ba8728843309943f080871896046c642821188d23c0a0fbc2650fc2268419b81dc8313099426787e1010e36d423981f7192233e4039872b0e2a06246e6827b1ee107de6da84cf0fc211cc132808703ba312c25b84e918e107763748543085a02c403981450e460774367415f99463a6c6ed40ff9cda393465289a11bb9019672f8e45193a10b40af40479f1a1582009c087008e01a400985e507aa019410881f70c4a2e142a486d10ee62dfc09c80ff04c237f2108c04700d20194009815903ef01a400981f70a9203ac213936283f3152407541f780d2071e211852b25fe112c12287a90da24dc2032c04700d2004c03281c7191238f474d8dc4838f18947398bb7196101960238069002601943128f7b1c6d066e6318da11d36360a0acc6250c563902032d2a1008f021c034801300ca05642a486d125be2dfc0238c8515ea329464f8c4b077e1dcc08481391b6a11c41308f9d2572156c2e9906a808f152436892df0336011c13f85490da22dfc96f85e5038e28c46768773021204e423a905c838f09fc2a486d116fe3a6c0e3823d243a33746da824523b9071e2a486d116fe153c20b8d4109b23374084905c833715243688b7f0026399c5d18d090ee6042427d4065802605642a486d125be066c0328c8515ea328426a801b18e2092c9844065808e09fc2a486d116fe188c6828e2b21721cc47e4878b00c9066e7178e6b174642cc7be8dad048a006c9844159802605640cd8c9d190a327c23483cd0f121f14638419b80260564023801302b23dec0c6ce9b1ba905667308f7b1ccd053e1ca871081ff323c71e90bd19ed03060e78af88163450c039406981620634034819b1c5a03046a9852f0846101479840c1829e1b54716810f1c462df45cf854902720edc38680c103ee18943158e431c7e03fc8c280928183402c09c85490daa38b40878e23173e1304916831b208218943158e431c7e4b14060414f9c5a134491a814f1aa604949cb8072829f48d4268814f19ea12e42748dc8829f152491a8e2d021e388c21181350982372413981f5184201c43918ea127923234220814f02b249fc742907b142a13d4788870680ab0eac02a419b8c52066a0e1c12b1be1066e0e180b1031a01a404c81c704ca01c43918b6b16da07e41088ced043237042eb8e0f1c364b2c07fc6d50a920edc386813900d61bac3728329033629641bb856d03de03fa10ccced0972099403887231d3e1cac38a8db5023237040e69220842315240e381350982056493f91ad043209946da812b04e63a144d889d909fe27720fcc549038e0994038872b0e2a0844112813903f108966cb82651b8207348ce42119832365c10d8549026a05648d68211043305dc97b830d1db108466da82770256096c91589be84132ecc6df41c38c5201a4058818d038632140438209259609946a58dc10bae189c71591851c360f04214821119da12e43d291ae842304dc08f93470a5a035439587290e2a1d4c03c8199028a0a6c8b88102841309946a58db5024a07fe03987290ea614b496741c3816210c40e1806980d24a8405841f98daa0edc38681f784e20a3c1bc406981624b9c0fb80688353157c39a40698e8e328c6b4814d0862328c6b481a900d107de973818d20ae1344805846525dd07961178cb882e326f40b8418d816206340f28e351c5a108c8d887a91f9249020fac10f03e7388c3128e43230a0cba0f5cf7b1c6907960c680b103ca4a8472f41e9864a3ff20f2c0b1254202c40c68ddb213a1ca475e812d1dc9076e21f87d483b3189c30f8e5d230a39820e7c711072e1c1a0c6c629031906ee3138e2a831b02c40dd81c71fe61c9c3c6900f0319071e642843103872ecc6e041bb81621d1c7bd8e26836709847bc41ab8e2205e438741a984f6376a0d0d2cf20b61d420cfd0551bb5066e388870d24b61b94660418d993a10c40af41878262061a0c4ce4519f2001c6e641878f7e06820bbc5490daa05da0bdc4b109cd057e64e8bb31ba9056e2188bb281fb410c7f940f197663712064c1c7063102c605880f1019218ac73c40f182b603f405880c91c761d1c65780f1187a0c941e6846520161564130933a82b702c40648e711c761d1c5db8cae81e3043c72c918501e1) (ReplayFast.packedGroup 6 0x5fc0c081d50a6e0794224800b0c4a043c712802107e219342ca844101aa36740a28f83051614ec88c41d588920084009862502fe002c4cc81d51aa90796224817f00160084312862b1c82004c6be81e50a6a39d20f2c1e50c561894224817f0016137a0f2c44902fe002c312862b1c823c1c97f8465241a39ea0edc24b1bc9069e74d8d3481db1b4c07640f9889205fc00580f9034e18944cc82a903ab11240bf800b25fe1e446bc41a7889205fc00581a683a3188c6a8417f8c52008422481d50e8e043c0bf8c9903a24614312834a83a318a422481d502fe18ac1a7417f83aa257431480210892004c0bf862b1af646140e841d58c5207d401041b393f2018c4b7419b88d212aa0c6ce25006e323a0b0c46d01aa05842264189802643720c0c0210892025203dc28100f505be0028b4282bf1b442a484ec812b004c04a415985262d0a07fcd23031234ca07cc0210892004a010c6290041011e7cd8056804303e4023810f0042388a07cc4490016011c08780210c4a3892077c4c7058903ae3118c1e815b188c61a40218042011c61084490016011c1ab40a58dd21f94308841707ba40b2010c4490126008402383d5014a18947218049238601ac1ea84491556063471f816f0dd215b42c8822703b603e41b081e5090a1a4a052c4490016011c3128dcb213a3f243d480a50892026422480470016470c05687af030100860238021089203ac0058dc91b3e0f9464640eb83361894647809787ca372a010c04700420cbc023844900160562010c04707aa00846e48d9f217e086c39587271f921c5479287a91c02390c2c88f9f23b2354c6f38e3a8043011c224800b012e18948518da10042169204bc4490016470c04b80ad0131025e22480471c2609e431280971b420a746e540978a620602023c629012e03ac0778beb12ba011a077c0eb031a03fc5d380ee81ff03ac1e440ef8c5203ac04b8c37176e011a04bc1e9008f03ac22480970c5203ac2248747008e4a84657404781d61124312815f06b61d1c08780ff196e14f421f8afd08922e7c0238787040a1ba4805848501dd057e2248747196e057c3f081b282bf11243a38cb7021e03fc0af81b3096e11243a38afd173e0e2c2c886e90a8636240f284690a621a3c9d58fc0838f3a6c5fe40eb81d6112400581f90c4a2fb40e381d5182a1b641098c3f084614bc075914703ed084e224800b01d61894112821283ab112400580eb0c4a07e45f6826100e23f243d481d504274e040e341bb83762f2a0fcc0eb0892002c31281c70426455c61f842303f108961258c088427112400580eb0c4a30541308212838f18940758449001607ca0ddce9b180503ae0e381bb0892002c11287cf01d508963c881c78376043c224800b0c4a071c107c24b1ba5071e0dd8625021e112400591eb1ca906ee224800b03761894107908a83773dcc1128625238606ec2f283d5089202b412584490016071c6f4422588920264109cf0708ca42c42ad936b0375083e1258c77084e0a5414f90151f1506ee31284490bca41cc845824b037507de224800b26e21ea466b8c3f084a084c22541f3a0e630e20eaccd7187d02b67b780ad1ea103be07786cd0d8a0752077c4f50e0e1c341838346808f081422b84bb0a92110c7b186e90f0e37ec07786cd008d03be22b87e10dd2110c59e8707077219b47c680ee83cb110c24285911fad02b625d844500d60b142ee83670016384c24283a1215a3e4c145920d041e19b405685cb231103ae36880eb0a46112c98e8f3083bb0c5412b8fda83b3042495d41d58ca23e340ea41bb9bc6002c6f241b3a3ae32ba0cfceb10e4d05760ae92f882032bfc24684c9020106362248068831317649f1400d86461abc006418784d6061a088c11102c31cfc49f415f98a6002c62840ff9936002c64c400784ae001a06ec16d16c902968ec8e3c80871cdc9a640218a5638f200fc2651e2500769628aff0f05004e0098021003a17941ea80a5003e002c06e401f808610f42b58543003d03760ac808701fe189406e40ff8f2218943158bb71ce903763158cb4814b007408780210016004c04380dd19061ebc05240dd884e18940878e2523261e4472a40a58f22324a010c01d0026008408781f308e2422c786824b022618943f08dee804318a400e401f87e2147c07f9198803b0084009815f003a455c999401d82be008400993330da6150c1db870d0dda1c4496f80a50226042436993d1076e150c0058087201a057400f92f708ee0a3406e8061003a165492d837d048a09b4038872b0e4e1c543c681611dae135c87941619ffa38ba052c6d30a860edc38686ed0e2204249e892df0016021c089900d098e0574916801f014a4bdc146848f01ba018400e91ab24de16d4809415f8042004c0af808722ae1b4429e8b7f1b6a0984005938119da37040e685b11d8a1c8c51b415f8042002c043815f193a0634730415f810e11b40af8f0d1909057e005846d02be3a6c7cc8dc082bf3c3471740ff891212142c785951eae06145b8404d8b7a1592010c021009a39b4043815e80cb3a0c0d98730809b004c010804d00ca187c5d38e60809b36d4095804d00ca099430f80730e4e1e3439d8e6101fe342404f8e2f219e11c43b18e6b016a36b40678103804e079207fc43d02ba04d40818e851ed5019630f826523d6)))) (q (q (q (ReplayFast.packedGroup 6 0x40c1b992dc86a702bc0328352835302bc03289991d3647ac695415999aa42cc68840af815e047c0378bbd0e4600045a740af85c6019403b8159011e02bc21b853913160d840d486231c4106a6171807700ca056408f808f015e10dc29c898b2226288a057c07700ca0b8c0ac811f0352023c057811f1b8a415479d8df282b30564171882b00ca343c60d81a91c620e843118e32878b16c403e4159a32e1c8c3938ea10e7605621d9c46d02460e7e06a8ff085c7019486e4291a54e0a441718f2081df10dc077434f851a263213fc077011d082e03b8065011d06ee08f8f4f029a157c39441a788e23872056c47119dd019613f887900ca3dec03b80ad034e02340dd40ad84fe004c05641f780260c2a0e1c7c12045019603288790386043c74d8c008387070c43c80648387070c2a3810f00ca0d3c2388f0d1e0e044c983820a8387043c03280ad90f20e7a032c1f7021e01dc21985fb078a16c41e580650766306a032c17d00ee02b41a785730bf616c42a3849723b6019484a87310e663f243cc88f5038628cc6f84065982e019460543cb8bf601dc08785b108660ecc07543c5821e069c4158c1c83ef043c0fb412f825e45520d3c27f20e609fc41581a71d36150408783c523b630047f78bfc878b043c1e5434f84fe043c43c8e9b0c3e301a13fc27f021e10cc74d83b317f5069e08783c51d36069c8dc8286834f043c0d38e9b069e0984198915705010d3e74d827f08661fd414341a79d3609fc21981a7069d0f1674d8274872f002c0344393885244e2048c11901210dc62a48370870f0e1c8ac415782ae002a141d1c7001502ae7e480aa83ef0c2c21983b3050609d20e3c0130125069e3fa8265064503fe0e380ad034e0e4c7bd843301fd069e05681f7038e069c1cb839307420d641e243c9a0ea0f321e2cccd17c90e861f9903e87273a6c6984359933247aa1a9c61f1d3634da1a6cd6f216635320d3c1a7015b07dc0e380ad07260d3474d8353077e11a48dc808d06b2097485f861f1e261c8c394855b1d7a06ec2588525103a136c2e986b50be2301a1acc35323720e821a9ce9b04fe10cc0468d8304ba1fd45fd434d869a09746668353011a0d64613434d9b5e0d346d283598a96476a056c1f7038e1504056808d06b23a6c1e291b9192e2fba1e2ce9b1b0e0974666835323b6309a1acc27f08660d641e2825d217e1fd43918ea123b63a0c60b43c597e2100c80c435986b236621c9c08d07260f1474d8ccd216630121e2c25d04fe10cc31187f5183d0e4e1e2839320e62fc2056c1f7011a02b41e48ccd011a0f2e74d862318090f2604693c7074102b60e383c5199a02b21e2c39317e90ee66d78d99206a36921d9c0d71e8107de0e381f703f20b0c754825e83ef071c00981f7232e1c8c75083b320323aa400982868767406410741f783ee333411543b18d6e0f1c0284395825a3e6413a43918c3e3082113c61f1aa5071e4158227072a0e440e383a387162f920e3c3a10a8e0e8c8ed81c6874709741a943a19d362fba113c395044e0e421cfce9b050d089e1cf81f9199a089a1cfc82b041e0cdc19e861f064e0e661cc833102721dca1ccc12b20ce0a1a1cac391072a0fcc046934313323a6c1a98d2c872f3a6c68d439580263a6c12f43918722188c5c98ccd17d20a742a3827f04ba187c62083951822455c9838c3b022641745ef43958256419c60243939c224ffa1c8c10f034f188c0d3438b9332422a1c3c43900150df61c983ca86f3088402341a9829a06a48954373818a4d5a1b7c8c3118e127440b43638a8a19221b0c3ef1dfd02de06a80b686b714e49fb4359999a306a1abc61f06410d3e30f8326869b4c5c741402180423b5a0e6c02103990d2e0108b2e868f00849e6434380424cca19fc0211fa50cf60108ade86770084735433780422b82198c0211b690cbe0108d6a865b008457b432980422c8a193c021185d0c960108daa864700846ed4321804235a218fc0211cbd0c6e0108d64861f0084615430b80423062182c0211c590c0e0108e1a8603008471342ff804238a217ec0211c550bd60108d4a85df008464242ed80422db2170c0211c5d0b6e0108e668597008461842c980423982163c0211a090b0e0108d62857f008467642bb8042337215cc02118950ac60108d06855b008468442ab8042334a154c0211a050a9e0108bd8853b008461642938042398a147c0211acd0a1e0108bfe850300846ea42778042373213ac0211b8109ae0108dd684cf00846ec425f804234ba12dc02118e1093e0108ddc849b008472642378042391a118c0211b4508b60108b8884570084614422780422f9a112c0211b2d084e0108da8841f00845f941f98042347a0fbc0211b4d07d60108ca483d3008462d41e58042327a0eac021193906060108af282ff00845e341618042328a087c08d002503e601086231acd008607c90d703ca11240bf800b0c4a03e40878e2500420fc40c0864d0b2a075471b85371e9e471406a81610e4e12bc6ce8cf70e7605145a1809b03e907560fb8181004207941f891f9090207a411881d483ef043c312844902fe002c0fb8e5b041e4bfa0fbc1e90f2205fa0f4c18100420794224817f001618940878e2507e247e40f48aff1c7a075429b864d0b2a3c7c06a8cf71b3a13040a281f59f064a7c08341e98976) (ReplayFast.packedGroup 6 0x2a609d805e81471084141405f80160d44368854500f9016e00f800b00b610e46f9405b8bb64944136800b0db217c421c85452616016c031805f00fa0da4076880f0cd61a5c162857f05ae0b8a03ec4f10aaa13d2025c251001500d603e8065006a012c86b8e371b76308a025c06500fa00d400f804b00da028c0778539260e047c4018c23122a37f401682551ecd028e03290d71c7a216c611404b803e019417082cb1fd643449af82c90e36049405586d9066100d600f807d0096028c03680650152131c07785d3015e38dc5c18d0f122a14cc8cb80d5006a1cac0fd8726815f01f40258065023e0d4c78640a980ca02a471b83b31c7902a6032811f06a60e7c7399165177a1cac391800500021c5475081011bd1028e03282e1197a0b22050c06500ee03540508e3d031a43aa050c06508e244241cf8e5a8097012c03e80a101460d8403281210152372c82a8e248153048440140a380ca028c71e8de9177a3d3c12a800500021cac39187151d4221f2051c431029a01dc06a812107ae43ac3a8874f00021ce475090e707890286195806505c20d0c401404b80fa012c2078065014210d421b81bb1c7a442472d40a180ca0b8488481bb049a2d4c16d404b80fa007c03280a1009614e498390d71bf9012e03e80a100ca01dc0dd85591c7a04dc08f90db0096396a050c06521ae0b8203ec27f003e176c005806d08720b1426084af062e2bc402ec05d21ae38c202ec01f0016047c06a8431029a14b479f820b0e9e1e841cf85050152069a00fc077011e017405080a300ba007c86e80af00ca01dc09d8fbf08ca047c03e83ab019e042c68c80d5028e25ac949896c821702bc86e801f01462bac03284bb0215033e09d81a3046901f667484d101aa3fcc393873b127d017600f80af00ca033c03e805c828714cc9248ee7259d017615e814301aa017203ec01f00ca02bc575807d00ca007c05790dd01462bac263810b886e047c08583ab00e61ca43a9853901aa06440a2851906e606946f986271c81069608f80730e521d4c06a8191028a48fc5de809b1d0a2922085cdf306e9028e0578065014639f406a852d0215028e00f80af00ca028c296855904c649ec71e40a3803e2bac06a80a2819f007c05780770522068c0678143057a01842c540cfa1ba018c77f806321ba033c0578065021614b471e91092686396a085c01f15d6028e08f810b00e6053439485590ea64b3a03ec4d124f6390a00fc07d003e0286057805980ca01dc06a805880bb11dc1a9896e80b3044c09e808f08ee0d4c0d9401f803e01f4057806500ee016408f80d508ee0d4c4b78369130e0a541a74059815e01f400f80d500ca01dc23b835313220a6c1a7401f80ca02bc86e807d0146038c03b82910142131c21b806d08ee0d4c02e806300b2018417b81ed1eca069429185330a3a146473b8e370dda03141328713003e039473a855b061a08a20d2c06506a606920f6c0e300c2018c23b8077015e0a4486e8f27061a06942918aa30a2a1c3a0d2c3bd0a7e29e414b8a42814306949ba80a103d9028e057807d023e01941d08353073e019473e8e73014637a21deca2f053229d21d0c52d0a6639ca1a9c46d08e238da03ed0dd015e019403e83631a32027c5de8e4280fb0d4c1d090dd015e035408f83bd1e9e1cac39187270e2a3a8439d83cb028e3f8c14d807c8797099403286d521fa119405a8005224a338a1dec065015e06ec68a809f177a38f21d0c35321ba02bc032807701aa047c1d08437011e3d3c39487530322051c6f986271a2d0e8608f839b0322466c3a8439b828e053468a435386c6437218fc43909424a4c374853f15f6146c28e845d255e405a11acaeb1f09062e5278dfe8247377c5278dce8163049c0588ea31c3d02c603b80e1016233aa07dc977143a062c4dc40f1877a4922057c0af06a603c411a90d71c6a14cc06a90e108da048c032847719ea47148cb83ff0e461c9c3948ea10e761d4c05a92cf0002489407d40af86a608d406a831f0a664384158801988da048c29980d5238a0e348cb80af096a1ca40e487531d7a066400c84e286a701dc1a9808e81f7131c221853f0dd2281428e8acd01f6185c54b4353a1ae08d407890dd1a1e0d4c299844301aa10148e2810b028a14fc37492bc86a70d4c70e89a11b850d4e8c286271c6503c61a9823521ae06ec7188533238a0ffc07843739f7e38641ad423584fe437411a90d706e614e49e18dc9172e41547114373846a0d4e86b81bb1c750b8e98783e0846b437486b8235230a090c1714235a1ba435c1a98361083a08d21a9d0dd21ae0944171c2e3149e0c964d08dc485c706ec70f425187de4c2a121c53903510406125887c80970fbc795804b15fe0e6c08040438dd214fc021420ba1d244ca021c79d248e105c3cd80430a3907ee12881bf0e2a1cec08582431f6e2d0a0e8cdbb17b906a61f991c682173ba403940ff82160ab203dd3b3020d00d608f80d50a6611b48cb91c5071a1c8c393872907fe3a8439d87531d7a00d45a181930332138c000807b00cd02be192811f01aa14cc8cb91c50e561c9c3948323080e12bc38a873b0ea609440df8b4303263edc121406580ca02bc1c58353015e01dc0d480ff04160b8c0328d4d03a2009c4cc8573045e0fcc96e84971a5619bc69d81fb025606f48324103845e)) (q (ReplayFast.packedGroup 6 0x1dc8bb826f0016176c2f89277011a0fec2a58439076e1c44335857f04d21a5a00ec05f0056007c03b8477001610e42ed854b24ee023400e856d0ace15cc08285f10d9603b406780e90589033e56480cd0282033a076c6f30b760e1a067cac9019a339c266845d0fb22b940da8415035616fc2c5401d8016023493b854b08ee0fec0e2801d0d961b0c369800b011a152c21c85db01be033c86280e980da05046738856819f2b240668141019d037e365800b0872176c379869702ae49a489440cf9592033467384cd08ba4b143ec8415036a26b40d5858a819b3f1c26482df01ce473a00ec1c508ee002c21c85db22ee17c4051826d0aee07c40f781df1d0a1b9400e806d0282339c43288451082214419c89ea803b2b24162801d082a0f7c01282f703c102a600584390bb609bc75b80a90afe105432580de80bf007c015800b0872285c04685db0a8e2b2403b805f06a21b4451e8139036206b4051826f0e221b9437585730aee079c34b83fb05a20b5400d92230512057c862845706de0a6c14c8886818b12dc23680cd23d102c63ca830280fb092c822404380260c3a016c01f021e4122015c01f009602c401580ad005a308403e8e350a821f8467a811b1cfe010c7e58e2304420fb471f402d816202b4025802b018a03a400f85410fc247fc067802d1fe61c9c3948f251d7a3ffc0218ceb078e0ec435a8bdb1be103a606280b1015a00ac07482651fe61ca475e87271e4a00b400f87e11e7202ac67983c707621ad45ed8df881d3189c60f40c5818a02c4056804b003e00ac2a091ff080a0bc4067cc1713422fea062c0ad016201f460d80ab1c6501f6015804b003e00de3c38205033a0dca015c0b1005600dc0628e3a806f00dc03e8ffb23361e5a01bce23086200dc7fd879b0e6e48e2062c3251c3d01f62188208805702c402580c500fa498401580cf03d638ea067d18501d23cdc03b8e3104ca10c451a87f480fb01f40678c1f1c7e38e4719802d06fe371a067c07d019e01f407640cf9842033c71d40ed815603a660e80e19ef6306a062c0b10096007c2a3808d23fe03146108e3b1c7e033e110921308010316025801f0a8e47fc04680b1018a02ac6e3815b1c71031660e815b17f502c643c80ad25ce2e3c60340af99ce162a056c04b00fb023400f404b809601f4182819f1fe501f643c804b803e004c193801f25ce07da00fc065003e012c03e40ab9fe608840d740438872010a02dc21d1e85012e00f807700b6012c6a880ab230a023a055cd2b138a3522025c01f00b626640258b0317c9012e00f805b009634ac0558d491a1e4152055d0dd07de40fc025801f1a9a3dec6a7405b80ee023c02d804b003e0d646b791850159016e02d8077011e168c83990dd0872176c564804b003e2c9469880ad069a266413d90b1246234842ad85971d6e17c41368d3f10c20fa403683af20a1016e03b808f21ba012c00f80ab00b646140568469003e0f22056cd31138a356202dcd7b1a6a016c5d983ef08622bec6ba40ab803e0d64025801f0c4e35c2025c065003e012c03ec07d1aa9012e03b804b011d016603684c10589012e055805921ba01dc02e801f07d2012c6a7801f09fa09446a4404b8bb610e400f83e9009626648018cc523921c8c6ad89ef1a7902ae02c90dd0156090c8c2801f07d202b400f8d3309fa34b2056d0030e463a8413d89c52172356a055c01f00fa354c050c6271aa101f600f838a80b34374260843900da0b142ed825100b1016e6bd8d351342357202cc01f1332422c6958d531342352201ac5130431007e13f8035003e042402d80ab00b2332c032807d013e3a8c5de8e2480fb33dc86d8cfe80b3016c01a801f015601941cd807702e6042406a80a11e560a3402c89730b622ef40dd809f1a290166062937501ca0c24074401f803e016c01a80ab00b21b442a284f100fa3d72055c06501fe0b82054c6710aa615fa02dc077003e00d402d805d801610e429f805d001640fc29f86e901461b4c36585db011e1ba429f8439172e1ee418f864b0e1e1a5c16b8f231f5d028e00584390bb6183c2f8870d0e0e16dc183847c80bb262c047405b80ee023c00f80a90d861ad405180ab00ee00d40b9805b08ee4a3409e800b03520fcc8c286ff0e061bd40ab8fad00ba02b42e8822f246e0cd40a3814d01c2490c68540ad8ae617bc85489d480bb016c2ac805d0962062a02ec05b0ab20ecc02e40a9803e176c2f880ab014615cc2c040a380ee00d40b9805b08ee4a3409e801f001610e42ed80a90d6a02bc05182c510a220dc0a380e1248602b2051c6c3001610e42ed8645099a117479587b90dea1bcc05140af80ee00d40b9928d027a038c057833512d626d437f8701094603ea057c147029a074468540a980ee00d402d801f0016176c8bb85f1015207c42b781e703be02c4057808e816301dc01a8173251a04f441b883901c2498c84d40af88720b14057859904461b942668461004a29941c185ce815f3cac18c9230815701dc00f85db166e1b4c122826d0be2156c054808f00b64614055812300ba09ec1ff84070fe60ee2055c03501e243c405840a980ee00d40b9805b251a04f400f800b0872176c26282c5106e051c0a6815901c1016e13f801f001600d402d82430152002c2ed86d924a243f42f8826d01e9016e00f803500b6) (ReplayFast.packedGroup 6 0x2e602080af0212040c09b8275017201bc393873b050a0aea057c0e906620984057834320c103a6020827501fe013c83980e881ff02543a380ff00822d0415d40ff808203fc05c91fb0e463a7c4ac826a81ff007405780950e8e006425d91a08173004c12f40af808209d2048c86121f6024204bd3030171010604a809702060104260824b00261b445a084ed06620d0c29180af04960682020c10302164834125801301fe0bd419783e906360efc02040ff8496043c07f824b00e2044639587151d5a00145de410f857e3fdc17f410b812e0252082c22520ce0b82081c01d003104061378eec81f70a3c311832e81eb4a5c4ac40f18bca01a2077c01d04b503a601082c881cf4454767402b80561c9a036c01d01ce01b419340e78bca01a400e8019003a08ac236800b064e05fc09691970e523af404c87e3095e138435a86b717b60cc2067c01d00db002c00c406180421514228840d172e023477f861f0bf601b404e80c9019a0184413914e819b007462b40c9803a3222030cb970152120c03040a9803a320a030c52d06ba0a440308a7d0532291204ec01d191901b600e806d1932442462f406d8da2103c2068eed048a14a2010c61f015201b400e802103aa321c5cb8c93003a0754046910918b90086010806d811200742fd8018804300740ea8cab190e023429f8c5d0042009c634811f20ce31ca010c01d194e10bc3118ca903aa023400e8ca718ba075408f87b30042324c626809d24623cac03680c88153306c845824b1801028e32586390ade2f5204ec3ef02063caa032c01d19650086296814900de1c8c39487a10ea64a5482f8f0c803300640ea832d030207d4236812d00ca07a429980d5232e3dec8e28111071a1c8c3938729096612d439d87531d7a2d0c0c9819909c60014000809d070a05541d686610e9a1dac167879f0042280c10b8589040d01960ea812d08da004c0bf80d70151013623b8fc48033019400c82c3023e200c180401980ca028c0268099019e00f400c80cd1fe63dec395872705b6093c38a873b06ca2d0c13c8005224d0336032804d019e028c30f801881470134067853301464f7415640a3809a033c30f853327ba0ac2026c099007a03b40938533019a2bc420384b1096e03bc02682e1049e0ab48cb8bbd04960d94395800504f240ba026c0ed009a32f431182fc809b03340e980cd01da14cc0938af109620264077834b096e12bc20383ff01ce11dc037872b0f9203a402680f1220e028a078c27720ce08c2026c03d06ca447c13c816d24360fc432685850b2a163c302922f05164a7c36e82d3020e0394026834081d303a415d40ef88ee153416d826b05fe092c8338471042609b453440ed86b20bd2074d0670555039e17691c3220e08b206fd2cb0609033e1ab832e819b0cc4130833f00e61ca43a980cd24ca0bd2066c533259d02be93d82f480cb019418084711e0e092c14040ad8e2a2ed2032c01300ca0b2c055c0d708da04b4054c7f7232d01960328013015207dc236812d050e092c78140a981520e542ec827d0012092c84e872b0e4e1c543c68241201e0c4409982fe81534f6483982be814708948338274812f1d1c17087470c3e0c12032c33100ca09841a180750e4e1e347fe830080cb0cc409880651f320b8203bc46511c101961988065066209848f581f680cb04c413080711f321cac39382750e2a1cec2368ead000a04ba016c27d10c100ae10d8f250eaa44f2011c21b1c021d747574009849610bc258909f213a0024831401f80160c12003c1dd000d007601593c70056007c43c801d00ca025c6d0401f803a019403b80a31c6e16c4016801f0a8e00ac011801d00ca017c6fe82610256411403a8e410e46476c7508ea71c49028e43c802b81460074032802b20e6308a051c0a3003a01940158c2320622fda051c01d00ca028c71b847103b63c1a051c02d0046007400f806500be00ac61190571829017e2a386d904da0dec09c92eb266a19040f1404b8a8239fa015c01f011a0622011c0ad00ca0074011802b00be308a015c065003a21e40f94023803a019402580ad0056390c0118e251fe61c8c75593271ff638f2011c0ad00ca0074025802b0046308a015d2e700ca0074015405fa78e38da011c435003e285c1f68022805721e46214023803a019472180ab1c810076015800b0bb6007c03b801d0a8239fc011805f0b76072a02fc00b1cfe1ba406f80a2804700ac00f801d00ee002c2ed84390dd205d4272401d8056002c2ed801f24ee02a400e85c101da17c200ec02b0bb6033475b85f10da609bc03b801f0056176c0058439003a133c2a580a923b6008c06685f10dee1b4c372817100be1f1c9c791fd0371017e054801f0056002c93b80770872176c00e84cf08ee152c04691db00be033420a85bf0ada17c436586d300461b9456487d901ce3d143288467015e118a066c01d099e11dc015800b003e152c04680a923b6017c03b85db087249dc2db841480bf0b9c57292b0804705d4387401d803a017c23b802b0016007c2a59277011a02a406786d301da008c7d940af8dee16fc2c68179019a050405740238056002c2ed843900ee17bc2db93a3082a2b9401140cf8016152c93b85db22ee17c42e0814e8153007400f802b0016023493b807707f6033c36986cb0151033e00f802b003a))) (q (q (ReplayFast.packedGroup 6 0x4cc06e8c2104ca022c1d18021184610ec924872b0e461ba429f87151d562fec2eb80830a3a39fc28d8417006a12043f2860f182e09e42c2823f00060f62041c30b0266008461180dd1842022c1d180ff17ae099492487231d5614fc3748145010640a411d8611000212042c28afb014a0f6460b409186560374610802118460c2c099843b17f6095c0758bd702a20c54045827307461ba409291af133e274c395813f0e2a024403f923e81d70084611830b01fe04ca06ec021184604cc18b831d17ae12bc06e8c0b04c213a45fd40dd861604cc04583a30042308c035831318362fec2998021184604cc035831318360c2c04583a3062e2f5c2ed843b06ce2b6c56c8a2b0e523af494386b5022245dc2f88c1f04da031e2ad805b17e10086185813301160e8c06e8261018e050c01040dd8722031c010830b0266022c1d1812718161b4c06e80ea818f0c2c099808b07220c2c3118c1f0a8a1b4406340dd847a2fec8338bf0818f0e8c00791db020e305c06e8021018e3074296848301e62f5c9838c0b17c602ba063c0dd00420e8c00781070266476c1ad810917f6419c1258bf100ea08f43958c0b02761c549f5914902da0c440638a4881bb0e8c0078107026610ec8ed8c1708560f040358adb15b2133c093810f183a0d9c08885d317f628ac833824b0e561c8c5f887150eb2074c8c384b7062203745eb411196022362087c533001e04cc21d806b15b62b6424180f317ae043c2e982c5099617c2087c4b107821d643919164820f0e8c0828cbd004104167be824500e24c243938417212d003609b800c81ff10ec263816d0689039e25d8539261100e601c900e81c7092c08740dfa0ee084a05dc747025d02de04681328137013c071406f804230e201dc00b029d00e6241842908d2149425887890f1e3aac3d087b11d7a1dfc1e983930a0612a40cd84db000200e401d838f0d36195417c890907861dd42a88632804f187c09e401988da042a007c019012a05f4007800b0081003e00c8095004e0cc40be81030176003c0028747260e148c08f80d500de2ef4394809b0ea6039a007c17d022600640078465016d02ee00c800f021211940be80b79e1a0012059c26504960c8a04bc58d0395009e01380ff02fa00143a3800b05960a1c1248125022201ba03dc623053901ce1be922e80831d1c002402784c204940be800f08ca3c0c002401f899e040a002c005049609d2002c2f5023e009c185801f05c200fc232817f00ea1cac39387150e763e544a5809b000a0afc020830102f60bfc263816d020e0c4403d4041804e0c2c17a811f00ea1c9c069803f08ca1cec7ca80bb12960afc002809b0e521d4c3958715003e0b842608041066201cc03dcbb904e901ce188807a808304dc13a936722c5009e17a80b3044a009c00f82e1007e119408f80df0bca01cc020833104c201d4311872b0e4e0bf438a873b0ae608bc13a85d9016e08fa020c5e508ca09b413a8073023e009c12585d900ea1cac39387650e2a1cec020823f042a00140de809681bf037c00fc03f08ca007c04c82f5001609d4202817f1fe61c9c39d872b0e2a047c01e8f95000a027c89182bf04f20d9403440b3839200fc23282f502fe09d40df8247023e041403a801f0e561c9c38a8f250e76449c13c814b061600f406a817f127e0afc1b28396807f003c04c8167007e402c081403f82ce00fc05982ff0662150c0bf816b04063a140ae810282cf00fc05982ff003e09947f9872b0e2a1f8413a816f039a1ba40bf844502ca1b3c20b860f0986007c1768167076e2cf4363858d0c4e0bf201fc0b305fe05fc13c827504fa0b8401f8165073900fe01f82f4816713dc13a80f1003e02cc13e82e0816709d400f830505c20024059830082df461c12082e10bae007a0b5c32b04ea092c15f81cd202102ce01f82f50496402c88d8331021204d403a818f057d01e690681028083007c170830500e60a94311804105f901ce00f82e104fa09d2020c57307560d7c198403f801e00660be8098801f0254009801900161d1c17a8041001e0afc005830504ca01cc39487530e4e1cec3918e9f013e256406a8b4305fe24fc180853b0f0e1ba40a281911f120e9419886d50e19003e04a801900161d1c182826500260bd402080730e521d4c393873b0e561c5401e800f060200fc03c8279224609d201fc01302de0bd2007c0950032002c3a3830504ca004c17a804100e61ca43a9803d01aa01e413c809500161d1c182826500e61c9c39d872b0e2a0bb41a382750bae409411f8241044a00140de831101660adc013803d02d601ac012803f220a4a940078273026e1b541da837680f33a441b2814500f20bfa00ec01d14dd062e00e8aee831300745e64181803a2f3a0a9c01d02a505fe00e82ee82f300746234175803a0ae20b9c01d18d905c600e8c6e82c30074639415f803a2f120adc01d1791056600e8bc082af007456a4155803a31820a7c01d03e9053600e8c7e828f007463c4141803a317209ec01d191d04ce00e8bc2825f00740f24123803a2f2a090c01d1915043e00e8c748217007464340ff803a05fa074c01d02c102e600e8ad28083025400c800b0e8e004c08f82f4803300740208018815f09840ff4041802602bc084804101720cc4130825f01d207fc13540e9812a010413a920d0e8d) (ReplayFast.packedGroup 6 0x4c010803701bd01e62a2914f0da2436200cc079003103ce1b2801881d7144400c40e98a1e0062071c115003100ee01d8b0081c3482400c40dd863a006206dd14900310356326801881a300ec18940cda5ea0062064d1f90031031e982801881871d1c00c40bf96ba006205dd28f003102e67c18018816f48a400c40afa2da0062042c085003102060408018808b011400c40a9888e006201ec03d0031009601d802480ff01fc00c40a582c60062051c4410031027621d80188093012400c407d80fa02745218499148901f603e897e813b128c24e8a4080fb01f44bd409592fa260c24d897e8127286400c409180761bc43548408811f2c4c12f408d80ea4594106408b8a4a12c47604089811226042d48982811316ac2d989ae810f3c4438840678382019a03ec49512f901ee15082a30e3a01d2036c0190a7e4522020c47108da353200ac01901fe0102006c03b0032131c904816d088a14e491f82f322921bbc17d85e1002a0034070404180320c5c01b804080d700dc90883e880c7013402ec05d00c30e2c02fc08b0031017600580ba809b00dc1c5404b8112006201dc06b0031009e21484831d561e840eb40198076009c00c803700f500ee01d8019025a00dc7cc80cc8077406c01080870096113c031853301aa00ea025c087207e006201dc0270099006600c90730032009c23883cd0f261cb484e81608033009c08580c90a4a12c40138019238100d6089807c804f00d401d808700ba03240668547004e476c054808d0f2a0082013c05d010e00d4066808d00ba04840438035019a151c013809d00be008402585db208a09141309251028d012e02e804a80bf044c0959307028d009e02e8027006a01741328087019a151c02f85a3011a471c07e802080bf021c0468121017e008202ec05d21160994071405da116092c12e8261006a01b4043817300be055201ad0d70069012e0908623027900d601d80c9023e021c01a8179015e0d8c0a3403b806e024401d804b013a023c04385390352024a025c03b062e00dc02e403b8076013c0488087099e04f402583f300c1012e0488121009604f401d8087012a0fbc05480d5023e021c29c84bb086e028c03a87230e4e1ca4755873b0ea642d480084810002146405a814520bd028e1258170812b3bfc04340938c4e0482025c09109ee012a048c03721ae01b2043c095012501b6238806c80f7050486b810a803311c400c406f8c9618e423d406d87920332025c0cd006e0322010c02108e23c1c025824b04ca301a025c06d0746012c007406d80f6012c036800b059601bc198407b809601ec0368337067a083c36c813904da028c6a0900b0fb619dc8de407b80f6021c025806d066e003c19e82cb07320e8a043c04b001501ee025800b00f60b2a037c5490da22dfc153802d050d012e025802101160194839815a80cb15143688104807300e41f68065245249dc04740658072476c2a58039010e023c1f6864d0b1e16548fc8ff90746476c2918065014a0514061864722e602dc037812722ca1ca404887531d7a05a409481950d2a0e9438486b50da6333c2ac40b7a68a00e2052caff1ff23e0c88f929f091a18ec98d8090810f00e429f91da80f301ac21d82c480cb0bac16c82e505d2190c341935126a615cc119403980ca012c01b808b0a8e048c05c815702be008401c815a80cb012c01b808b024602e40ab815f004200e40ad81050db20192025c04b0041019682b81588097435c1d1403b811e00de0258087007600dc04680dc806f01e40258037010e15040324053a3221c9c79287231d3e046c1108fcd00a60b0406d80d1000200c481d838908fe03aa032c0d7232e41e439380a91e4a476c7e68120809741cc01b403b809600ec01b812d00f20994043803700ca048482280b680cb0994108403b80f200ec01b404b80f200dc025803b813a00ec7cc404b8b46021c03c826500ca023402580fd0149019685780368097012c043403b825a00de01d80f3174e2bac03c810700ca03a401b80f500f2031c30d8180818f0234074406581d200dc07a803b01e62e9c575843700f20194063812124f60532063cdf3018d01960328df3031103d601d80f3174e2bac03c80f5020f134493d809c81eb3fcc393878d01ea00ec07980e9174e2bac21b80791ffa438c07ec12107da4e9c0544037806e03ca07ac03b01e62e9c11080fd15d61344077c12b208903a603c803b01d20994845817e807703cc25d80791a82455c09a80f502ea00ec198802d01dd03d607984bb1a821b449068543086e06c40ce87111e221462079c07901e6092c0b040f380f2422c08540eb817a054a070c4bb086e3d8c7df84571a89021e0e38079811601e4070808702063b4478886730976150c0db871080f3021c01f80790e8d03862a1816522da021c0458102810f4b5c045800b0e8e0c043f184c7057e021c9ec806c818f187c0c040918226200c0104035829203d2010c035183a038404880a50042308c099831d0bb62b6c56c85110db2307c2f8801b018e2fea052c30b026603ac61093ad006a30740528ff717ad03ae04583a2814b2fec6108259006a307405293951835029604883630615024601a8c1d061604cc605808b0746020e09280ae806b0c2c0998021184602446058035183608141aa930b0daa0f748df40358616)) (q (ReplayFast.packedGroup 6 0x13bc320806f1a8a0d8c28b40238036005c01081130026026c00280a900ea1c8c3938eab1e4a1cec011802b07d234ac6a78d5301ae3f3447a85d7101635446a492e1016e3552015c0170226004c04d80d90056006c296854512e100ae0098005015201d43938f25003638ec7e18fa10c3e387c71c80b71c79009635f80128047006c089801300ee3efa010c0050049006e00b80990025005e02f800500d1004e00280f5018601fa002c00500be004c36c8017003634ac2a281048037005c00280130db2435c2a2836301ea336c086801b048a09749428d8309da0db4232809f01a60de46e3401b800a004c1b18cdb021a03d400d8d8306da41146e3401b800a03d4009836319b6043403a87271e4a052a00bc0170036092c0028011002615141b180f500ca0084011836d00c6476c6d08cf71c4a086c08683808047001403280f500260d8c00886d91c8233cc8b780e9021a156c5c9802b00e90086002801301ea0d8c01a401b802e001402f801100261b642a292df00ca3554075916f01d201142ad805b1a39005e00b800500be004c36c854501ea0194311804506da476c68e80231a91005e1258005023e01d439587270e2a3c9475680031f6a03d2002c00b00261b6400b8005006e05dc09c900b175629742a48371249a12fc38680a30de1001600986d90016006c2ad801904be0cbc002802103f208f407c40219c02419c3b081130f1a49ac5a0401b8032004c24b801b03f1005e00983b7002e266400d81f9092e156c85880048037002c197940104bd005e00983b70031004e009817d002e006604c800e802f004c0be86d1002e034477f835b0092008409d80bb00da01e40794017802202743688545002e1c1c0e7809122ee03a413740178da2005c01c854525be0044074801b003200b42ef807c80731674137866b242d00b696f801b169a13b200bc011013a004c0be86d100421a0c2a2804b0d2a1a3c2e085bb0b8e17c42ce8c4f24b2032c20b90ad08b613c4337813b002e02fc98d910b0109004e009805f005a00e436880430a7243f41ad8201007d010e02f805c8027004c01c833100e600dc02140738016004c07d402d802600e436885f922de09140398331005a03ea039c6d10bf209148b780130072017c02e853901ce0114035c6231aa9004e01c86d10042004c02f804900bb01746a740498a7243f41ad8f11007f036c09d40138da2004c2fc824522de00e4198806b005b00dc16d826b025600b403a82a90e5602b40664013804200e42e085730b6a0354025803f006e004c11b403f801607e4197834320ce097a01cc03f0a8a00e201fc0390a920cc4047800480731b44039802100720cc4130803f0b8216ec2f89259082e3c44984804914d601fa01fc105007e01fc78880c9016100e602f803923b604143ca8d4880e71b4403980810022017c0828b1d0c46355406e9177003609ba040c4f700161b4404080890c6e15dc06093a10d222d32044c00b0112025454f80c0812b191c25f87fa81134b7c00587110e1a1a5c16882d300361bc499184ec8103002c2ce917b018219ac34b807d85a60c1c82c40738da201140058331051e0cec5bf82c7005a099a022c05f020a3542021c043052609840774021808a0cc4010854900d7026482b807e80430114368870722d2073c0058021018202442b381008043002c01b93f7013201cc09d802101e5011604e801100be018c2a286d1039e45a438383bb01223eec906835b008a03cc09d406381ba2b2c075405d809a151402f8011165601746bb806b07d2018c6bc807d003212fc25e80810916348ca008d328103017c2a2805d1aee01ac0318d7907d226642ac811900ea1cac38a8bbf1a6501f64cc8417261234cc36c827d08bd01ae4cc84c126f5017602e805f0c3e35e201ec0b71a4900a602f83c8804b02a4845401180be0044070802500d62c62012c01101c20b4402f82df018a03d478c8093004a0fb486b8b67160a3f0c086871b1f92224c03a402581b218f416e82d10c9e0b7c01e869721ae2ddc1108089255e0252008c0b3018a024c168863d01be1a5c1f685c100be03d4327847b274202a40088b19165202bc58f40118166031407a8ff905a2017c16f8f19012618f406f918f0c9e1a5c2e083ed08f64e841578025002209cc03e821f0daa13d41b4832b039216ec06c82a3132a2a744cb80a7131d009605482d105be3c6415982b500520394138802501b202040c140e5963e41dc58840df80be031407a82d105be3c6432791cf0c7a193c23d40c58a8a02ce0598109018a037c7868b6f038614fc5b940df818a03d402f80b302123c3416882df1e3229345b78b1901b22692059c05f01650316238846d16dd02ce07a82df05a22934059847101ca035c59d896e81670b4416f8a4d01ca2dbc68780d7273502be21480de80d300dc03440a9816603d405984051ffa1e4c390805f13320a7c7cf40879aa6187c6aa40798a7200dc03c86d100e6021a027c037013100a602780288133013c04c403d809e08e2010c03d0041009e054802680f3017c03c40a5822e0312003c11d000d028e0528348809702748714039809600e2021c037008501fe0fb80048093012405183ea808b14e402480451e1201fc05740f58096008205bc3ed016d025e2f0809681bf01c478387230e4e3aac79291948027) (q (ReplayFast.packedGroup 5 0x4005831b058600144cc90050e463a7c07187291d7a1c9c39d872b0e2a04b41908329001a005499683e904be09e423684b7013e3c3c129912309c2497405a80bd00cd002e00182c313324e52000c0f5000226641c580710e561c8c38a8eab002e002c00d8d4911ea40fc6a7401b816e355411381d30599002e1c5800b1aa1005e001838b01ea35340058d5107da0072005c999006a03d2003c0031a4a35b2000c001000e13dc004c3970019001e001800700020c6c08180030586005c005801506420fa435b80a48003000c00f80031a9a006c29f8d4f000235540048d2a8003000c00d8523000e005c0308d4d0a7e353c2588999030e02346a987230e4e1ca42ed8e9f0f42009c7928ebd1a920004015401f808200a200dc003000e006c0308d4d00d635448ed801da0f2352200dc06100060e9400b8007003e176c4cc801b0022353404687230e4e1ca474f8eab0f423c9475e80011aa202dc6a488f51a9e1ba401d8097030a1c32000c0031a9a04c458b8b1b01ba12bc2fd8999074e0ea4110836b00ae000401780310eea0b3c404874d003a353c0298022803b04c4279808b0a4a126419991810a0e03dc00e401f9332005c03887270e523c9475e801f0042354c30f8d550142354c35b8131016e3524019808b0762353c011c01507d100861ac801f8006266403887270f1a1c8c7558d711a9a004c7618d6d1ade187c01e8d7280374c7c0018b2703162c7429f87411655001e07a80170036266419080030586401439587230e2a3a7c30f832f01e200541f4800704bd006e00180f50016007c1614017800634ec1ac8d3e8027000c0268d4c801b000c0814005819e000e01080130006076401140038042004c011810900360014001800d246a01d43938f251f863e8471193451c7d003601080130036001400180d90046042409b8cf51e2e027c71d86d521fa11944a580470e7a088438f8e3f1f864d1471140038026000c7f987271e4a1c8c74f80211f863e84009801b0046035c09b802102121b54012846521fa00349a285c4801b33cc4ac8e388007008c00b813b00263fcc3938f250042000c01c801b0042004c7f987271e4a3f0c0418e1f001a07f201ccfc31be1000e009801b01ae3fcc3938f250042000c7d093451bf1000e00d80131fe61ca43a987271e4a1cac38a8021004604241d580550322148c30f8627028a024c05c83ed04f2014472080030a5a1e1c8938dc48043008400b8999002600e49d38d488073005c010801b000a00e46a880b7010d00e600b8013133200d67c88070805b163c06a402380361514011402b816e3542011c01b013a008c02c84c10022) (ReplayFast.packedGroup 3 0x407a80048003001400180070156031c0058e1d00be35340008e33094e3e82000c0050006017c6a680d907da02dc01691db207e035406485230b2a003405c80010012000c57f8e311a9a036488f8fbb245e4a7c2468f190c7625d498d814919dd003600080050006017c6a68145032e127c3a8400b800a000c02f90d7003d001e002805f000e43fc01989990e49001e1e890c90026400c99f800680130044002c003001200dc002800f01da0b0a002c04f00110006000817d0032001486b8000800b000c000817d01ea0364687807a8003000402f80010006033c03440018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30358 : (runProg 6 (evenMask 217) (s30358,get4 s30358 0) p30358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h98 h102 h108 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s30358 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),(R Z5155 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),(R Z6812 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2815 56),Z7700,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4256,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1160,Z5587,Z1160,Z1160⟩,⟨Z2170,Z7125,Z2170,Z2170⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z666,Z4520,Z666,Z666⟩,⟨(R u91 Z1424 91),Z6234,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z7371,Z2401,Z2401⟩,(R u128 Z3303 128)⟩,⟨⟨Z780,Z4947,Z780,Z780⟩,⟨(R u27 Z1554 27),(R Z6562 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),(R Z7490 u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4084 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1008 24),Z5314,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1959 37),(R Z6845 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2865 56),(R Z7737 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4320,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5733,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2235 44),Z7148,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z683 10),(R Z4572 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1494 u85 85),Z6316,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2434,Z7405,Z2434,Z2434⟩,Z3359⟩,⟨⟨Z807,(R Z5020 u36 36),Z807,Z807⟩,⟨(R u91 Z1597 91),Z6621,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,(R Z7529 u98 98),Z2646,Z2646⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1066 u5 5),Z5382,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u101 Z1997 101),Z6878,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2937 121),(R Z7764 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4384 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1351,(R Z5782 u36 36),Z1351,Z1351⟩,⟨(R u101 Z2311 101),Z7298,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4628,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1511,Z6393,Z1511,Z1511⟩,⟨Z2470,Z7439,Z2470,Z2470⟩,Z3441⟩,⟨⟨(R u1 Z842 1),Z5074,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2687,(R (R Z7589 u85 85) u98 98),Z2687,Z2687⟩,Z3749⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4178,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R u6 Z1109 6) 24),(R Z5467 u36 36),(R u24 (R u6 Z1109 6) 24),(R u24 (R u6 Z1109 6) 24)⟩,⟨(R u121 Z2109 121),(R Z7082 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2953 57),Z7806,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4446,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1387 91),Z6000,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),(R Z7329 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3233 u64 64)⟩,⟨⟨Z757,Z4690,Z757,Z757⟩,⟨Z1535,Z6516,Z1535,Z1535⟩,⟨Z2557,Z7459,Z2557,Z2557⟩,Z3521⟩,⟨⟨Z918,Z5115,Z918,Z918⟩,⟨Z1808,Z6776,Z1808,Z1808⟩,⟨(R u101 Z2738 101),(R Z7619 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z5171,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6816 u85 85),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2849,Z7718,Z2849,Z2849⟩⟩,⟨⟨(R u72 Z386 72),Z4272,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5608 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2214,(R Z7132 u98 98),Z2214,Z2214⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z671,Z4530,Z671,Z671⟩,⟨(R u91 Z1428 91),Z6262,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,Z7375,Z2411,Z2411⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨Z787,Z4959,Z787,Z787⟩,⟨(R u27 Z1565 27),Z6572,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2607,(R Z7497 u85 85),Z2607,Z2607⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z4096,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨Z1025,(R Z5342 u36 36),Z1025,Z1025⟩,⟨(R u37 Z1969 37),Z6857,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z7743 u98 98),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u10 Z469 10),Z4336,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5760 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7159,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z687,(R Z4586 u36 36),Z687,Z687⟩,⟨(R Z1499 u85 85),Z6330,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2439,(R Z7412 u85 85),Z2439,Z2439⟩,Z3376⟩,⟨⟨(R u72 Z811 72),Z5029,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u24 Z1617 24),Z6662,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u56 Z2652 56),Z7541,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1097 24),Z5405,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2011,Z7059,Z2011,Z2011⟩,⟨(R u121 Z2941 121),Z7772,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4396,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1357 u74 74),Z5793,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2320 101),Z7303,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨Z728,Z4648,Z728,Z728⟩,⟨Z1515,(R Z6418 u85 85),Z1515,Z1515⟩,⟨(R u128 Z2477 128),(R Z7444 u98 98),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3449⟩,⟨⟨Z883,Z5082,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6742,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2694 u120 120),(R (R Z7594 u85 85) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨Z191,Z4192,Z191,Z191⟩,⟨(R u6 Z1114 6),Z5474,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u44 Z2128 44),Z7089,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2973 121),Z7812,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4464,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1391 91),Z6016,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,Z7351,Z2371,Z2371⟩,(R u128 Z3245 128)⟩,⟨⟨Z761,Z4724,Z761,Z761⟩,⟨Z1540,(R Z6536 u98 98),Z1540,Z1540⟩,⟨Z2565,Z7465,Z2565,Z2565⟩,Z3564⟩,⟨⟨Z924,Z5125,Z924,Z924⟩,⟨Z1814,Z6789,Z1814,Z1814⟩,⟨(R u56 Z2766 56),(R Z7625 u85 85),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z5194,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),Z6835,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2854 u120 120),Z7724,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z4288,(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R Z1199 u88 88),Z5661,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2221 u108 108),Z7137,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u128 Z3091 128)⟩,⟨⟨Z675,Z4548,Z675,Z675⟩,⟨Z1447,Z6294,Z1447,Z1447⟩,⟨Z2418,Z7388,Z2418,Z2418⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R Z798 u8 8),Z5003,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),Z6584,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z7516,Z2626,Z2626⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,(R Z5373 u36 36),Z1035,Z1035⟩,⟨(R u37 Z1973 37),Z6861,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2923 57),(R Z7754 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4348,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5765 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z7165,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u6 Z691 6),Z4598,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1503,Z6358,Z1503,Z1503⟩,⟨(R u44 Z2446 44),(R Z7417 u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3384⟩,⟨⟨(R u72 Z817 72),Z5058,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1635,Z6676,Z1635,Z1635⟩,⟨Z2662,(R (R Z7578 u85 85) u98 98),Z2662,Z2662⟩,Z3697⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4154,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u6 Z1101 6),(R Z5433 u36 36),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R (R Z2058 u102 102) u120 120),Z7065,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R u121 Z2945 121),Z7783,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4414,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1378 91),Z5854,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2330,(R Z7310 u98 98),Z2330,Z2330⟩,(R u128 Z3198 128)⟩,⟨⟨Z745,Z4664,Z745,Z745⟩,⟨Z1519,(R Z6441 u85 85),Z1519,Z1519⟩,⟨(R u57 Z2499 57),(R Z7449 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3470⟩,⟨⟨Z901,Z5089,Z901,Z901⟩,⟨Z1765,Z6764,Z1765,Z1765⟩,⟨(R Z2699 u120 120),(R Z7602 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z4210,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z5491,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R Z7099 u85 85),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u121 Z2977 121),Z7834,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4476 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1398 27),(R Z6130 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),(R Z7357 u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3263⟩,⟨⟨Z771,Z4914,Z771,Z771⟩,⟨Z1544,(R Z6548 u98 98),Z1544,Z1544⟩,⟨Z2578,Z7476,Z2578,Z2578⟩,Z3572⟩,⟨⟨Z928,Z5136,Z928,Z928⟩,⟨Z1854,(R Z6796 u98 98),Z1854,Z1854⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7688 u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4072,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z995 24),Z5221,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1902 101),(R Z6840 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z7730,Z2858,Z2858⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z4304,(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5708 u36 36),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u44 Z2227 44),Z7142,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3105⟩,⟨⟨(R u6 Z679 6),(R Z4560 u36 36),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1470,(R Z6310 u98 98),Z1470,Z1470⟩,⟨Z2430,Z7395,Z2430,Z2430⟩,Z3351⟩,⟨⟨(R Z803 u8 8),(R Z5012 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),Z6606,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R Z7525 u98 98),Z2639,Z2639⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1040 u88 88),(R Z5377 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1987 101),Z6872,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2932 121),(R Z7759 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4368,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u10 Z1324 10),(R Z5774 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2291 37),Z7293,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3179 u64 64)⟩,⟨⟨Z713,Z4616,Z713,Z713⟩,⟨Z1507,Z6370,Z1507,Z1507⟩,⟨Z2463,(R Z7421 u85 85),Z2463,Z2463⟩,Z3413⟩,⟨⟨(R u72 Z823 72),Z5066,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u128 Z1651 128),Z6701,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2677,(R Z7583 u85 85),Z2677,Z2677⟩,Z3742⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4164,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u6 Z1105 6),Z5452,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u121 Z2096 121),Z7073,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),Z7788,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4428,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),(R Z5990 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2348,(R Z7321 u85 85),Z2348,Z2348⟩,Z3204⟩,⟨⟨Z752,Z4682,Z752,Z752⟩,⟨Z1530,Z6500,Z1530,Z1530⟩,⟨Z2537,Z7455,Z2537,Z2537⟩,Z3498⟩,⟨⟨Z910,Z5095,Z910,Z910⟩,⟨(R Z1789 u36 36),Z6771,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2716 37),(R Z7608 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4226,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1148,Z5552,Z1148,Z1148⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7118 u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2981 121),Z7843,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4496,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1404 27),Z6146,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2383,Z7362,Z2383,Z2383⟩,(R u128 Z3296 128)⟩,⟨⟨Z775,Z4937,Z775,Z775⟩,⟨Z1550,(R Z6556 u98 98),Z1550,Z1550⟩,⟨(R Z2588 u98 98),Z7481,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3591⟩,⟨⟨Z932,(R Z5148 u36 36),Z932,Z932⟩,⟨(R Z1867 u98 98),(R Z6807 u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7693 u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R Z5156 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),(R Z6813 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2824,Z7701,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z334 72),Z4264,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1164,(R Z5588 u36 36),Z1164,Z1164⟩,⟨(R u44 Z2175 44),(R Z7128 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z668,Z4524,Z668,Z668⟩,⟨(R u91 Z1425 91),Z6236,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z7372,Z2403,Z2403⟩,(R u128 Z3306 128)⟩,⟨⟨Z781,Z4949,Z781,Z781⟩,⟨(R u27 Z1558 27),(R Z6563 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2593 u98 98),(R (R Z7491 u85 85) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z5315,Z1013,Z1013⟩,⟨(R u37 Z1960 37),(R Z6846 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R Z7738 u98 98),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4324,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5753 u36 36),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2236 44),Z7149,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z684 10),(R Z4578 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1495 u85 85),Z6319,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,Z7406,Z2435,Z2435⟩,Z3372⟩,⟨⟨(R u72 Z808 72),Z5021,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1598 91),Z6622,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2647,Z7531,Z2647,Z2647⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1067 u5 5),Z5383,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u101 Z1998 101),Z6881,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),(R Z7766 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4390,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1354 u74 74),(R Z5787 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2313 101),Z7299,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3186 128)⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4632,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1512,Z6394,Z1512,Z1512⟩,⟨(R u128 Z2471 128),Z7440,(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3443⟩,⟨⟨(R u65 Z859 65),Z5077,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6738 u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2688,(R (R Z7591 u85 85) u98 98),Z2688,Z2688⟩,Z3750⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4180,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 Z1110 24),(R Z5468 u36 36),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2112,(R Z7085 u98 98),Z2112,Z2112⟩,⟨(R u57 Z2954 57),Z7808,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4448,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z6006,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),(R Z7330 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3234 u64 64)⟩,⟨⟨Z758,Z4700,Z758,Z758⟩,⟨Z1537,Z6525,Z1537,Z1537⟩,⟨Z2560,Z7462,Z2560,Z2560⟩,Z3524⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨Z1811,Z6782,Z1811,Z1811⟩,⟨(R u101 Z2740 101),(R Z7620 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z5177,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),(R Z6829 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,Z7719,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z388 72),(R Z4276 u36 36),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5610 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R Z7133 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u10 Z672 10),Z4532,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1429 91),Z6264,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z7383,Z2414,Z2414⟩,(R u128 Z3313 128)⟩,⟨⟨Z789,Z4963,Z789,Z789⟩,⟨(R u27 Z1566 27),Z6578,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,(R Z7498 u85 85),Z2616,Z2616⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,⟨Z1029,(R Z5353 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1970 37),Z6858,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R Z7744 u98 98),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u10 Z471 10),Z4340,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5761 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7160,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 (R u6 Z688 6) 10),(R Z4588 u36 36),(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1500,Z6332,Z1500,Z1500⟩,⟨(R u44 Z2440 44),(R (R Z7413 u85 85) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3378⟩,⟨⟨(R u72 Z812 72),Z5033,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u24 Z1620 24),Z6665,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u56 Z2654 56),Z7543,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u6 Z1098 6) 24),Z5409,(R u24 (R u6 Z1098 6) 24),(R u24 (R u6 Z1098 6) 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7060,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2942 121),Z7773,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4398,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1358 u74 74),Z5799,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2322 101),Z7304,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3195 128)⟩,⟨⟨Z729,Z4650,Z729,Z729⟩,⟨Z1516,(R Z6426 u85 85),Z1516,Z1516⟩,⟨(R u128 Z2481 128),(R Z7445 u98 98),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3460⟩,⟨⟨Z894,Z5083,Z894,Z894⟩,⟨(R (R Z1733 u36 36) u38 38),Z6743,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2695 u120 120),(R (R Z7595 u85 85) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4198,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u6 Z1115 6),Z5478,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u44 Z2129 44),Z7092,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2974 121),Z7813,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4468,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1392 91),Z6018,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,(R Z7353 u98 98),Z2374,Z2374⟩,(R u128 Z3246 128)⟩,⟨⟨Z764,Z4904,Z764,Z764⟩,⟨Z1541,(R Z6538 u98 98),Z1541,Z1541⟩,⟨Z2568,Z7466,Z2568,Z2568⟩,Z3566⟩,⟨⟨Z925,Z5127,Z925,Z925⟩,⟨Z1817,Z6790,Z1817,Z1817⟩,⟨(R u56 Z2768 56),(R Z7627 u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5197,Z985,Z985⟩,⟨(R u101 Z1898 101),Z6836,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2855 u120 120),Z7725,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4290,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u24 Z1202 24),(R Z5670 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2222,Z7139,Z2222,Z2222⟩,Z3093⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z4552,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1449,(R Z6298 u85 85),Z1449,Z1449⟩,⟨Z2420,Z7389,Z2420,Z2420⟩,Z3322⟩,⟨⟨(R Z799 u8 8),Z5005,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z6586,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,Z7517,Z2627,Z2627⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u88 88),(R Z5374 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1974 37),Z6869,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R Z7755 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4352,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5767 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),Z7167,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3155⟩,⟨⟨Z700,Z4600,Z700,Z700⟩,⟨Z1504,(R Z6362 u98 98),Z1504,Z1504⟩,⟨(R u44 Z2448 44),(R Z7418 u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3385⟩,⟨⟨(R u72 Z818 72),(R Z5063 u36 36),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u128 Z1642 128),Z6682,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u56 Z2665 56),(R Z7579 u85 85),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3726⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4156,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1102,Z5441,Z1102,Z1102⟩,⟨(R u57 Z2067 57),Z7066,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,Z7784,Z2946,Z2946⟩⟩,⟨⟨(R u10 Z576 10),Z4420,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1379 91),Z5957,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,Z7312,Z2341,Z2341⟩,(R u128 Z3199 128)⟩,⟨⟨Z749,Z4668,Z749,Z749⟩,⟨Z1520,(R Z6442 u85 85),Z1520,Z1520⟩,⟨(R u121 Z2516 121),(R Z7450 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3472⟩,⟨⟨(R Z904 u2 2),Z5090,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1786 u36 36),(R Z6766 u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R Z7603 u85 85),Z2700,Z2700⟩,Z3784⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4212,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5493,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u10 Z2135 10),(R Z7101 u85 85),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2978 121),Z7835,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4480,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1400 27),Z6137,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u102 102),(R Z7358 u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u128 Z3291 128)⟩,⟨⟨Z772,Z4923,Z772,Z772⟩,⟨Z1545,(R Z6550 u98 98),Z1545,Z1545⟩,⟨Z2580,Z7477,Z2580,Z2580⟩,Z3575⟩,⟨⟨Z929,(R Z5138 u36 36),Z929,Z929⟩,⟨Z1863,Z6798,Z1863,Z1863⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7689 u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4076,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1001 24),Z5224,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1903 101),(R Z6842 u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2860 56),(R Z7733 u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5716 u36 36),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2229 44),Z7143,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z680 6),(R Z4564 u36 36),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1476,(R Z6311 u98 98),Z1476,Z1476⟩,⟨Z2431,(R Z7398 u85 85),Z2431,Z2431⟩,Z3352⟩,⟨⟨Z804,(R Z5013 u36 36),Z804,Z804⟩,⟨(R u91 Z1591 91),Z6610,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,(R Z7526 u98 98),Z2641,Z2641⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),(R Z5379 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1988 101),Z6874,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2933 121),(R Z7760 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4370,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u10 Z1327 10),(R Z5776 u36 36),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u101 Z2304 101),(R Z7294 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4620,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1508,Z6378,Z1508,Z1508⟩,⟨(R u128 Z2464 128),(R Z7434 u98 98),(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3415⟩,⟨⟨Z826,Z5070,Z826,Z826⟩,⟨(R Z1653 u88 88),Z6702,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2681,(R Z7585 u85 85),Z2681,Z2681⟩,Z3743⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4166,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1106 24),(R Z5454 u36 36),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2100 121),Z7074,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),Z7789,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4432 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1383 91),(R Z5992 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),(R (R Z7322 u85 85) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3209⟩,⟨⟨Z753,Z4684,Z753,Z753⟩,⟨Z1531,Z6510,Z1531,Z1531⟩,⟨Z2541,Z7456,Z2541,Z2541⟩,Z3512⟩,⟨⟨Z913,Z5100,Z913,Z913⟩,⟨Z1791,Z6773,Z1791,Z1791⟩,⟨(R u101 Z2729 101),(R Z7609 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4228,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1151 24),Z5557,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7122,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7844,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,Z4506,Z647,Z647⟩,⟨(R u91 Z1421 91),Z6158,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z7364,Z2388,Z2388⟩,(R u128 Z3297 128)⟩,⟨⟨Z776,Z4943,Z776,Z776⟩,⟨Z1551,(R Z6558 u98 98),Z1551,Z1551⟩,⟨Z2589,Z7483,Z2589,Z2589⟩,Z3596⟩,⟨⟨Z933,(R Z5150 u36 36),Z933,Z933⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6808 u85 85) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2806,(R Z7694 u98 98),Z2806,Z2806⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z5158,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),(R Z6814 u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2832,Z7702,Z2832,Z2832⟩⟩,⟨⟨Z352,Z4268,Z352,Z352⟩,⟨Z1193,Z5596,Z1193,Z1193⟩,⟨Z2207,(R Z7129 u98 98),Z2207,Z2207⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z669,Z4526,Z669,Z669⟩,⟨(R u91 Z1426 91),(R Z6254 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z7373,Z2404,Z2404⟩,(R u128 Z3309 128)⟩,⟨⟨Z783,Z4952,Z783,Z783⟩,⟨(R u27 Z1559 27),(R Z6564 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R Z7493 u85 85),Z2594,Z2594⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z5316,Z1018,Z1018⟩,⟨(R u37 Z1961 37),Z6848,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u24 Z2869 24) 56),(R Z7739 u98 98),(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4328,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5754 u36 36),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2239 44),Z7150,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u6 Z685 6),(R Z4580 u36 36),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1496,Z6326,Z1496,Z1496⟩,⟨(R u44 Z2436 44),Z7407,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3373⟩,⟨⟨Z809,Z5022,Z809,Z809⟩,⟨Z1606,Z6654,Z1606,Z1606⟩,⟨(R u56 Z2648 56),Z7533,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4142,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5390,Z1095,Z1095⟩,⟨(R u101 Z1999 101),Z7053,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2939 121),Z7770,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4392,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1355,(R Z5788 u36 36),Z1355,Z1355⟩,⟨(R u101 Z2316 101),Z7301,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3187 128)⟩,⟨⟨Z724,Z4640,Z724,Z724⟩,⟨Z1513,(R Z6406 u85 85),Z1513,Z1513⟩,⟨(R u128 Z2475 128),Z7441,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3446⟩,⟨⟨(R u65 Z866 65),(R Z5078 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6739,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2689,(R (R Z7592 u85 85) u98 98),Z2689,Z2689⟩,Z3752⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4182,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 (R u6 Z1111 6) 24),(R Z5470 u36 36),(R u24 (R u6 Z1111 6) 24),(R u24 (R u6 Z1111 6) 24)⟩,⟨Z2117,Z7086,Z2117,Z2117⟩,⟨(R u57 Z2955 57),Z7809,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4452,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),Z6010,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z7343 u98 98),Z2367,Z2367⟩,(R u128 Z3239 128)⟩,⟨⟨Z759,Z4704,Z759,Z759⟩,⟨Z1538,Z6526,Z1538,Z1538⟩,⟨Z2562,Z7463,Z2562,Z2562⟩,Z3550⟩,⟨⟨Z921,(R Z5117 u36 36),Z921,Z921⟩,⟨Z1812,(R Z6783 u98 98),Z1812,Z1812⟩,⟨Z2753,(R Z7621 u85 85),Z2753,Z2753⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4052,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z5180,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),Z6833,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2852,Z7720,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z397 72),Z4280,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5615 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R Z7134 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u6 Z673 6),Z4536,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1430 91),Z6285,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z7384,Z2415,Z2415⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z793,Z4970,Z793,Z793⟩,⟨(R u27 Z1571 27),Z6580,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2621,(R Z7512 u98 98),Z2621,Z2621⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1030,(R Z5363 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1971 37),Z6859,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7745 u98 98),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u10 Z472 10),Z4344,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5762 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2246 44),Z7161,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z4592,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1501,Z6341,Z1501,Z1501⟩,⟨(R u44 Z2442 44),(R Z7414 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3380⟩,⟨⟨(R u72 Z814 72),Z5039,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u24 Z1623 24),Z6666,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u56 Z2658 56),Z7544,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4150 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1099 24),Z5431,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u72 Z2044 72),Z7062,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2943 121),Z7774,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z560,Z4404,Z560,Z560⟩,⟨(R u27 Z1368 27),Z5801,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2325,Z7305,Z2325,Z2325⟩,(R u128 Z3196 128)⟩,⟨⟨Z733,Z4652,Z733,Z733⟩,⟨Z1517,(R Z6434 u85 85),Z1517,Z1517⟩,⟨(R Z2483 u108 108),(R Z7447 u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3463⟩,⟨⟨Z896,Z5085,Z896,Z896⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6745,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R Z2696 u120 120),(R Z7597 u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4200,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1139,Z5481,Z1139,Z1139⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z7096 u85 85),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2975 121),Z7815,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨(R u91 Z1393 91),Z6022,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2376 u102 102),(R Z7354 u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u128 Z3247 128)⟩,⟨⟨Z765,Z4910,Z765,Z765⟩,⟨Z1542,(R Z6540 u98 98),Z1542,Z1542⟩,⟨Z2571,Z7474,Z2571,Z2571⟩,Z3568⟩,⟨⟨Z926,(R Z5128 u36 36),Z926,Z926⟩,⟨Z1850,Z6791,Z1850,Z1850⟩,⟨Z2784,(R Z7628 u85 85),Z2784,Z2784⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5214,Z989,Z989⟩,⟨(R u101 Z1899 101),Z6837,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2856 u120 120),Z7727,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),Z4292,(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5671 u36 36),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2224 44),Z7140,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u10 Z677 10),(R Z4554 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1455,Z6308,Z1455,Z1455⟩,⟨Z2427,Z7390,Z2427,Z2427⟩,Z3326⟩,⟨⟨(R Z801 u8 8),Z5006,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z6588,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,(R Z7522 u98 98),Z2630,Z2630⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),(R Z5375 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1985 101),Z6870,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2930 121),(R Z7756 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4360,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5771 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),Z7168,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158⟩,⟨⟨Z701,Z4604,Z701,Z701⟩,⟨Z1505,(R Z6364 u98 98),Z1505,Z1505⟩,⟨Z2450,(R Z7419 u85 85),Z2450,Z2450⟩,Z3386⟩,⟨⟨(R u72 Z820 72),Z5064,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u128 Z1645 128),Z6690,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2675,(R Z7580 u85 85),Z2675,Z2675⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4160,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u6 Z1103 6),Z5443,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z2086,Z7071,Z2086,Z2086⟩,⟨(R u57 Z2947 57),Z7785,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4422,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1380 91),Z5959,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,Z7315,Z2342,Z2342⟩,(R u128 Z3200 128)⟩,⟨⟨Z750,Z4672,Z750,Z750⟩,⟨Z1528,(R Z6494 u98 98),Z1528,Z1528⟩,⟨(R u121 Z2523 121),(R Z7451 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3491⟩,⟨⟨(R Z906 u2 2),Z5091,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R Z1787 u36 36),Z6768,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),(R Z7606 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3786⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R Z4216 u36 36),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5533,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7104 u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),Z7838,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4490,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1401 27),Z6138,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),(R Z7359 u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u128 Z3293 128)⟩,⟨⟨Z773,Z4926,Z773,Z773⟩,⟨Z1546,(R Z6552 u98 98),Z1546,Z1546⟩,⟨Z2582,Z7479,Z2582,Z2582⟩,Z3579⟩,⟨⟨Z930,Z5141,Z930,Z930⟩,⟨(R (R Z1865 u98 98) u108 108),Z6800,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7691 u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1002 24),Z5261,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z6843 u98 98),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u56 Z2862 56),(R Z7735 u98 98),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4312,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u24 Z1212 24),Z5720,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2230 44),Z7146,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z681,(R Z4566 u36 36),Z681,Z681⟩,⟨Z1483,(R Z6312 u98 98),Z1483,Z1483⟩,⟨Z2432,(R Z7401 u98 98),Z2432,Z2432⟩,Z3353⟩,⟨⟨(R u72 Z805 72),(R Z5014 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1592 91),Z6614,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,(R Z7527 u98 98),Z2642,Z2642⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1063 u5 5),(R Z5380 u36 36),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u101 Z1995 101),Z6875,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),(R Z7761 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1329,(R Z5778 u36 36),Z1329,Z1329⟩,⟨(R u101 Z2307 101),Z7296,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4624,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1509,Z6386,Z1509,Z1509⟩,⟨Z2465,Z7435,Z2465,Z2465⟩,Z3417⟩,⟨⟨Z830,Z5072,Z830,Z830⟩,⟨Z1659,Z6704,Z1659,Z1659⟩,⟨Z2682,(R Z7586 u85 85),Z2682,Z2682⟩,Z3745⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4168,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 (R u6 Z1107 6) 24),Z5462,(R u24 (R u6 Z1107 6) 24),(R u24 (R u6 Z1107 6) 24)⟩,⟨(R u121 Z2102 121),Z7076,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),Z7804,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z596,Z4436,Z596,Z596⟩,⟨(R u91 Z1384 91),Z5994,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),(R Z7324 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3211⟩,⟨⟨Z754,Z4686,Z754,Z754⟩,⟨Z1533,Z6512,Z1533,Z1533⟩,⟨Z2553,Z7457,Z2553,Z2553⟩,Z3517⟩,⟨⟨Z914,Z5101,Z914,Z914⟩,⟨Z1799,Z6774,Z1799,Z1799⟩,⟨(R u101 Z2732 101),(R Z7610 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4230,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1152 24),Z5559,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7123,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7846,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z660,Z4508,Z660,Z660⟩,⟨(R u91 Z1422 91),Z6160,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z7366,Z2389,Z2389⟩,(R u128 Z3300 128)⟩,⟨⟨Z777,Z4944,Z777,Z777⟩,⟨Z1552,(R Z6560 u98 98),Z1552,Z1552⟩,⟨(R Z2590 u98 98),Z7484,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3613⟩,⟨⟨Z934,(R Z5151 u36 36),Z934,Z934⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6809 u85 85),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u56 Z2811 56),(R Z7695 u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z959,Z5165,Z959,Z959⟩,⟨(R u37 Z1885 37),(R Z6815 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,Z7703,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z384 72),Z4270,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1194,Z5606,Z1194,Z1194⟩,⟨Z2211,(R Z7131 u98 98),Z2211,Z2211⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z670,Z4528,Z670,Z670⟩,⟨(R u91 Z1427 91),(R Z6256 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2405,Z7374,Z2405,Z2405⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨Z784,Z4957,Z784,Z784⟩,⟨(R u27 Z1560 27),Z6570,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,(R Z7495 u85 85),Z2600,Z2600⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,(R Z5317 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1962 37),Z6850,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u24 Z2872 24) 56),(R Z7742 u98 98),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4332 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5758 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),Z7158,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u6 Z686 6),(R Z4584 u36 36),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R Z1498 u85 85),Z6328,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2437,Z7408,Z2437,Z2437⟩,Z3375⟩,⟨⟨Z810,Z5026,Z810,Z810⟩,⟨(R u24 Z1608 24),Z6658,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2651,Z7540,Z2651,Z2651⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1096 24),Z5403,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u101 Z2000 101),(R Z7058 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2940 121),Z7771,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4394,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1356 u74 74),Z5789,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2317 101),Z7302,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z726,Z4644,Z726,Z726⟩,⟨Z1514,(R (R Z6410 u85 85) u98 98),Z1514,Z1514⟩,⟨Z2476,Z7442,Z2476,Z2476⟩,Z3447⟩,⟨⟨(R Z878 u85 85),Z5081,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6740,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2693,(R (R Z7593 u85 85) u98 98),Z2693,Z2693⟩,Z3753⟩⟩,⟨⟨⟨Z187,Z4184,Z187,Z187⟩,⟨(R u6 Z1112 6),(R Z5472 u36 36),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u44 Z2119 44),Z7087,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2956 57),Z7810,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4460,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),Z6014,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,Z7347,Z2368,Z2368⟩,(R u128 Z3240 128)⟩,⟨⟨Z760,Z4708,Z760,Z760⟩,⟨Z1539,(R Z6534 u98 98),Z1539,Z1539⟩,⟨Z2563,Z7464,Z2563,Z2563⟩,Z3563⟩,⟨⟨Z922,Z5120,Z922,Z922⟩,⟨Z1813,Z6785,Z1813,Z1813⟩,⟨(R u56 Z2764 56),(R Z7624 u85 85),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5184,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6834,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2853 u120 120),Z7723,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z4284,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5616 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),(R Z7135 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u128 Z3089 128)⟩,⟨⟨Z674,Z4544,Z674,Z674⟩,⟨Z1446,Z6286,Z1446,Z1446⟩,⟨Z2416,Z7385,Z2416,Z2416⟩,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨Z796,Z4980,Z796,Z796⟩,⟨(R u27 Z1572 27),Z6582,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2623,Z7513,Z2623,Z2623⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4104,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1031,Z5364,Z1031,Z1031⟩,⟨(R u37 Z1972 37),Z6860,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2915 57),(R Z7746 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4346,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5763 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z7164,Z2276,Z2276⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z690 10),Z4596,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1502,(R Z6350 u85 85),Z1502,Z1502⟩,⟨Z2444,(R Z7415 u85 85),Z2444,Z2444⟩,Z3382⟩,⟨⟨Z816,Z5048,Z816,Z816⟩,⟨(R Z1629 u64 64),Z6674,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u56 Z2660 56),Z7552,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3696⟩⟩,⟨⟨⟨Z141,(R Z4152 u36 36),Z141,Z141⟩,⟨Z1100,Z5432,Z1100,Z1100⟩,⟨(R u72 Z2055 72),Z7064,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2944 121),Z7782,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z565,Z4410,Z565,Z565⟩,⟨(R u27 Z1377 27),Z5820,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,(R Z7307 u85 85),Z2329,Z2329⟩,(R u128 Z3197 128)⟩,⟨⟨Z739,Z4656,Z739,Z739⟩,⟨Z1518,(R Z6438 u85 85),Z1518,Z1518⟩,⟨(R u57 Z2490 57),(R Z7448 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3469⟩,⟨⟨Z898,Z5088,Z898,Z898⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6746,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R Z2698 u120 120),(R Z7599 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z4204,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5487,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u44 Z2131 44),(R (R Z7097 u85 85) u98 98),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2976 121),Z7833,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,Z4472,Z621,Z621⟩,⟨(R u27 Z1395 27),Z6112,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),(R Z7356 u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3257⟩,⟨⟨Z770,Z4912,Z770,Z770⟩,⟨Z1543,(R Z6546 u98 98),Z1543,Z1543⟩,⟨Z2574,Z7475,Z2574,Z2574⟩,Z3570⟩,⟨⟨Z927,Z5131,Z927,Z927⟩,⟨Z1851,(R Z6793 u85 85),Z1851,Z1851⟩,⟨Z2797,(R Z7630 u85 85),Z2797,Z2797⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z990 24),Z5215,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1901 101),(R Z6839 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2857 u120 120),Z7728,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4296,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u24 Z1206 24),Z5673,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2226 44),Z7141,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u10 Z678 10),(R Z4556 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1469,(R Z6309 u98 98),Z1469,Z1469⟩,⟨Z2429,Z7393,Z2429,Z2429⟩,Z3339⟩,⟨⟨(R Z802 u8 8),Z5010,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z6590,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R Z7523 u98 98),Z2632,Z2632⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1038 u88 88),(R Z5376 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1986 101),Z6871,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2931 121),(R Z7757 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z4364,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1307,(R Z5773 u36 36),Z1307,Z1307⟩,⟨(R u37 Z2285 37),Z7170,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3178⟩,⟨⟨Z707,Z4612,Z707,Z707⟩,⟨Z1506,Z6366,Z1506,Z1506⟩,⟨(R u44 Z2453 44),(R Z7420 u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3390⟩,⟨⟨(R u72 Z821 72),Z5065,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u128 Z1648 128),Z6693,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2676,(R Z7582 u85 85),Z2676,Z2676⟩,Z3729⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4162,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1104,(R Z5444 u36 36),Z1104,Z1104⟩,⟨(R u121 Z2093 121),(R Z7072 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7787,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4424,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1381 91),(R Z5978 u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z7317,Z2345,Z2345⟩,Z3201⟩,⟨⟨Z751,Z4676,Z751,Z751⟩,⟨Z1529,(R Z6496 u98 98),Z1529,Z1529⟩,⟨(R u121 Z2529 121),Z7453,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3495⟩,⟨⟨(R Z908 u2 2),(R Z5092 u36 36),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R Z1788 u36 36),(R Z6769 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2710 37),(R Z7607 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3787⟩⟩,⟨⟨⟨Z300,Z4224,Z300,Z300⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5550 u36 36),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7105 u85 85),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2980 121),Z7840,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4492,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1403 27),Z6139,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,(R Z7360 u98 98),Z2382,Z2382⟩,(R u128 Z3294 128)⟩,⟨⟨Z774,Z4930,Z774,Z774⟩,⟨Z1549,(R Z6554 u98 98),Z1549,Z1549⟩,⟨Z2585,Z7480,Z2585,Z2585⟩,Z3589⟩,⟨⟨Z931,Z5146,Z931,Z931⟩,⟨(R (R Z1866 u98 98) u108 108),Z6804,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2804 u102 102),(R Z7692 u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),(R Z5276 u36 36),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1958,(R Z6844 u98 98),Z1958,Z1958⟩,⟨(R u56 (R u24 Z2863 24) 56),(R Z7736 u98 98),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4316,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5727,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 Z2233 44),Z7147,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 (R u6 Z682 6) 10),(R Z4568 u36 36),(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1489,Z6314,Z1489,Z1489⟩,⟨Z2433,Z7403,Z2433,Z2433⟩,Z3355⟩,⟨⟨Z806,(R Z5018 u36 36),Z806,Z806⟩,⟨(R u91 Z1596 91),Z6618,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,(R Z7528 u98 98),Z2644,Z2644⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1065 u5 5),(R Z5381 u36 36),(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u101 Z1996 101),Z6876,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2935 121),(R Z7763 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4380,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1348,(R Z5780 u36 36),Z1348,Z1348⟩,⟨(R u101 Z2310 101),(R Z7297 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z721 u70 70),Z4626,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1510,Z6390,Z1510,Z1510⟩,⟨(R u128 Z2469 128),Z7438,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3420⟩,⟨⟨(R u1 Z836 1),Z5073,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6732,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2683,(R (R Z7588 u85 85) u98 98),Z2683,Z2683⟩,Z3746⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4172,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 Z1108 24),(R Z5464 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2106 121),Z7079,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),Z7805,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,Z4440,Z608,Z608⟩,⟨(R u91 Z1385 91),Z5998,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),(R Z7326 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3232 u64 64)⟩,⟨⟨Z755,Z4688,Z755,Z755⟩,⟨Z1534,Z6514,Z1534,Z1534⟩,⟨Z2554,Z7458,Z2554,Z2554⟩,Z3519⟩,⟨⟨Z916,Z5104,Z916,Z916⟩,⟨Z1801,Z6775,Z1801,Z1801⟩,⟨(R u101 Z2734 101),(R Z7618 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4252,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u24 Z1158 24),Z5570,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7124,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7849,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z665,(R Z4516 u36 36),Z665,Z665⟩,⟨(R u91 Z1423 91),Z6161,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z7368,Z2392,Z2392⟩,(R u128 Z3302 128)⟩,⟨⟨Z778,Z4945,Z778,Z778⟩,⟨Z1553,(R Z6561 u98 98),Z1553,Z1553⟩,⟨(R Z2591 u98 98),Z7486,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3614⟩,⟨⟨Z935,(R Z5154 u36 36),Z935,Z935⟩,⟨(R u37 Z1879 37),(R Z6810 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2813 56),Z7699,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30358 ok30358)
