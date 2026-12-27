import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s20089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138547391594580) (lf 90117) (lf 90117)) (node (lf 33538930286613) (lf 117654187327572) (lf 33538930286613) (lf 33538930286613)) (node (lf 16644776136) (lf 990910678028714046) (lf 16644776136) (lf 16644776136)) (lf 3178773)) (node (node (lf 1155085) (lf 112156226453532) (lf 1155085) (lf 1155085)) (node (lf 12685107381) (lf 15234924564) (lf 12685107381) (lf 12685107381)) (lf 132506789404841) (lf 3342673)) (node (node (lf 33537050976269) (lf 1080959575597514798) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028805) (lf 14765096972) (lf 7047028805) (lf 7047028805)) (lf 909359) (lf 98959536390149)) (node (node (lf 1400995) (lf 1135024762163740726) (lf 1400995) (lf 1400995)) (node (lf 53331750412365) (lf 14765178902) (lf 53331750412365) (lf 53331750412365)) (lf 2023543) (lf 102263507337270))) (node (node (node (lf 1204363) (lf 125353251864672) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 1026938369496268886) (lf 134702322458773) (lf 134702322458773)) (lf 745551) (lf 3473693)) (node (node (lf 1204243) (lf 136347495645212) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 15235153968) (lf 1564847) (lf 1564847)) (lf 892971) (lf 3490145)) (node (node (lf 12013854883) (lf 837768492777685044) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 103363622961166) (lf 6107537483) (lf 6107537483)) (lf 8892402629997261095088) (lf 136348368306204)) (node (node (lf 846773498378748044) (lf 918836585008037946) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107619411) (lf 91270471270436) (lf 6107619411) (lf 6107619411)) (lf 66527500640313) (lf 138547391594550))) (node (node (node (lf 122887) (lf 1135033558256893957) (lf 122887) (lf 122887)) (node (lf 1515577) (lf 1117018059967332442) (lf 1515577) (lf 1515577)) (lf 107598678076771388835266596) (lf 3309873)) (node (node (lf 83418980732527781374738436) (lf 810743596881182766) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13624729795) (lf 16845946950) (lf 13624729795) (lf 13624729795)) (lf 1958059) (lf 3457393)) (node (node (lf 127005338443943) (lf 1035926877187555380) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 90169885884436) (lf 121510062301381) (lf 121510062301381)) (lf 2056437) (lf 95666572099630)) (node (node (lf 7010555477762724118670) (lf 1026922976333479994) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 104464745218086) (lf 48934106488855) (lf 48934106488855)) (lf 2056379) (lf 1116994971095728186))) (node (node (node (lf 1646727) (lf 1035926877187244060) (lf 1646727) (lf 1646727)) (node (lf 11584834534455804051482) (lf 1135039055815114848) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 131407143297191) (lf 3506491)) (node (node (lf 5972893719) (lf 9298086850338686091310) (lf 5972893719) (lf 5972893719)) (node (lf 118211393167559) (lf 6936714439023520940044) (lf 118211393167559) (lf 118211393167559)) (lf 16175177933) (lf 3416479)) (node (node (lf 7046832169) (lf 112156629106742) (lf 7046832169) (lf 7046832169)) (node (lf 5436465167) (lf 990906277163565076) (lf 5436465167) (lf 5436465167)) (lf 8389599349) (lf 98961684070407)) (node (node (lf 1974449) (lf 1117004865827766348) (lf 1974449) (lf 1974449)) (node (lf 53332287348821) (lf 107764488110136) (lf 53332287348821) (lf 53332287348821)) (lf 3260675) (lf 1035941170838618117)))) (node (node (node (node (lf 155659) (lf 117656804655190) (lf 155659) (lf 155659)) (node (lf 93091568025198314593337364) (lf 126450683035732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810636) (lf 14765555780) (lf 1810636) (lf 1810636)) (lf 3162391)) (node (node (lf 1171471) (lf 1080977167783411740) (lf 1171471) (lf 1171471)) (node (lf 139100906021045) (lf 15234940950) (lf 139100906021045) (lf 139100906021045)) (lf 136904835899561) (lf 3178841)) (node (node (lf 1269903) (lf 9298194936729743179822) (lf 1269903) (lf 1269903)) (node (lf 13490512069) (lf 82472901722126) (lf 13490512069) (lf 13490512069)) (lf 16040911055) (lf 102263507337244)) (node (node (lf 12550791339) (lf 131948912263222) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 7305658335394219212826) (lf 62128917192721) (lf 62128917192721)) (lf 8121147447) (lf 8926167094))) (node (node (node (lf 1597587) (lf 136348502524000) (lf 1597587) (lf 1597587)) (node (lf 9002839869819446395028) (lf 1080981565830070358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 827491) (lf 3309861)) (node (node (lf 10134659219) (lf 131948912312348) (lf 10134659219) (lf 10134659219)) (node (lf 1564857) (lf 15235219512) (lf 1564857) (lf 1564857)) (lf 811083) (lf 3424613)) (node (node (lf 10773348921001831055364) (lf 927840484922605620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980235) (lf 990900779202691086) (lf 13758980235) (lf 13758980235)) (lf 974965) (lf 810743599364210734)) (node (node (lf 1062952877562298508) (lf 927843784262795322) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 48933972369429) (lf 7674692301558441803812) (lf 48933972369429) (lf 48933972369429)) (lf 136905775456473) (lf 918836587491065914))) (node (node (node (lf 1171591) (lf 1135039056419192944) (lf 1171591) (lf 1171591)) (node (lf 11511308765289750265880) (lf 1135033558256894042) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 128108474179749) (lf 3522869)) (node (node (lf 98966046916740) (lf 1116988373153005614) (lf 98966046916740) (lf 98966046916740)) (node (lf 55531042086981) (lf 16846094424) (lf 55531042086981) (lf 55531042086981)) (lf 2056363) (lf 3424627)) (node (node (lf 1035920284480454790) (lf 1026919677798645812) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 7674674278363839266836) (lf 130306155323533) (lf 130306155323533)) (lf 2056439) (lf 1080959577006932014)) (node (node (lf 8781505959783715618958) (lf 1135009369000984634) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415303) (lf 103365904662576) (lf 135804250415303) (lf 135804250415303)) (lf 208915598835772) (lf 1135009369739460666))) (node (node (node (lf 109962438164612) (lf 6040240156) (lf 109962438164612) (lf 109962438164612)) (node (lf 105015911276699) (lf 9298276031209849946212) (lf 105015911276699) (lf 105015911276699)) (lf 9076843046387410583718) (lf 3195205)) (node (node (lf 1269787) (lf 1035923578652622894) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 96766418878476) (lf 127008023044291) (lf 127008023044291)) (lf 1941733) (lf 3539325)) (node (node (lf 12416524455) (lf 113256140750902) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 127553281785876) (lf 131405666967751) (lf 131405666967751)) (lf 8389566565) (lf 98962489376773)) (node (node (lf 3959857203) (lf 1135020364117213262) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 990896384243122236) (lf 66526963769429) (lf 66526963769429)) (lf 3178761) (lf 1135020364117164037)))) (node (node (node (node (lf 548899) (lf 8926265434) (lf 548899) (lf 548899)) (node (lf 101716973740181) (lf 125351037239380) (lf 101716973740181) (lf 101716973740181)) (node (lf 16913244364) (lf 118761215164496) (lf 16913244364) (lf 16913244364)) (lf 3293463)) (node (node (lf 13892968591) (lf 138546787287068) (lf 13892968591) (lf 13892968591)) (node (lf 2072765) (lf 1022418281489170468) (lf 2072765) (lf 2072765)) (lf 9150666052579048063144) (lf 3391835)) (node (node (lf 1564815) (lf 927840484519755828) (lf 1564815) (lf 1564815)) (node (lf 14027399365) (lf 90169483231246) (lf 14027399365) (lf 14027399365)) (lf 1974385) (lf 117656804573212)) (node (node (lf 11879669901) (lf 126450683084854) (lf 11879669901) (lf 11879669901)) (node (lf 132505178579145) (lf 990893083426488346) (lf 132505178579145) (lf 132505178579145)) (lf 7986798679) (lf 9060483126))) (node (node (node (lf 172037) (lf 1117018060839911524) (lf 172037) (lf 172037)) (node (lf 31339772796967) (lf 9298194958719975735382) (lf 31339772796967) (lf 31339772796967)) (lf 1892579) (lf 3309863)) (node (node (lf 10403111059) (lf 1080989262411497500) (lf 10403111059) (lf 10403111059)) (node (lf 1548465) (lf 882809987213590590) (lf 1548465) (lf 1548465)) (lf 1958125) (lf 3424615)) (node (node (lf 15369412773) (lf 98962489638964) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 14765113358) (lf 44535388872717) (lf 44535388872717)) (lf 974947) (lf 918829990421299246)) (node (node (lf 26941189316623) (lf 1026922976333430842) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544182333624451366932) (lf 114360215797796) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 136904835801273) (lf 102263641817146))) (node (node (node (lf 204807) (lf 95661135872028) (lf 204807) (lf 204807)) (node (lf 136901614280873) (lf 1035953265466703968) (lf 136901614280873) (lf 136901614280873)) (lf 8707908163813707907236) (lf 3178809)) (node (node (lf 10256777027746147745798) (lf 837765194645454894) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 918844288368394372) (lf 15571116136) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584194661) (lf 3375481)) (node (node (lf 2751782949) (lf 102260219002934) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 990895282047123476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056419) (lf 1135002772669693998)) (node (node (lf 11216124826914795094032) (lf 1116994970223116346) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 108863462883376) (lf 135804116066455) (lf 135804116066455)) (lf 1139548161054703804) (lf 1117004866700378188))) (node (node (node (lf 9597722763) (lf 136347495350300) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150619963546) (lf 138003474382860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66527500755045) (lf 3211591)) (node (node (lf 10404224881745549475850) (lf 8855401021365870575662) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8486466154191170060422) (lf 103363488743436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1957999) (lf 3441023)) (node (node (lf 15637749925) (lf 125351037141046) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 7010591492808599076886) (lf 131405532684431) (lf 131405532684431)) (lf 7852564533) (lf 1026919677798285319)) (node (node (lf 12148170899) (lf 113256140849230) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 114361826410556) (lf 66526963769369) (lf 66526963769369)) (lf 3326217) (lf 9060483156)))) (node (node (node (node (lf 1335429) (lf 131950321729626) (lf 1335429) (lf 1335429)) (node (lf 101716973625493) (lf 138546787385428) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272591) (lf 15571058792) (lf 6510272591) (lf 6510272591)) (lf 3244315)) (node (node (lf 5435957263) (lf 6443188252) (lf 5435957263) (lf 5435957263)) (node (lf 4228341807) (lf 16845684774) (lf 4228341807) (lf 4228341807)) (lf 9150666052578913616040) (lf 3539291)) (node (node (lf 11208532131) (lf 1080962874132054068) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 6936768483318561112078) (lf 15638077641) (lf 15638077641)) (lf 13577312605488510795824) (lf 125351036682245)) (node (node (lf 11879620749) (lf 1117018059967332406) (lf 11879620749) (lf 11879620749)) (node (lf 131955422757064) (lf 104463939911706) (lf 131955422757064) (lf 131955422757064)) (lf 16712130775) (lf 131950321729590))) (node (node (node (lf 1220741) (lf 1080990361923141637) (lf 1220741) (lf 1220741)) (node (lf 34638307680295) (lf 136347495694426) (lf 34638307680295) (lf 34638307680295)) (lf 57731139018789) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 1117024657037197340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 16845881406) (lf 4765294659) (lf 4765294659)) (lf 1941675) (lf 3285391)) (node (node (lf 56628540203047) (lf 963869282746941492) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 84672327663636) (lf 114912724082885) (lf 114912724082885)) (lf 811059) (lf 963865986829303854)) (node (node (lf 91277957943849737030778894) (lf 963872581281824826) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 96768163708966) (lf 1761367) (lf 1761367)) (lf 9187586568371679461560) (lf 1026922978548154426))) (node (node (node (lf 598057) (lf 98959670804508) (lf 598057) (lf 598057)) (node (lf 34638710399003) (lf 1080990361923141728) (lf 34638710399003) (lf 34638710399003)) (lf 108203214782563847118798918) (lf 3359035)) (node (node (lf 14429642899) (lf 927837186387722286) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 8559955859918876213260) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 3187075)) (node (node (lf 3288670245) (lf 1026922976333217846) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 990896381558767636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859763) (lf 837768495663366196)) (node (node (lf 11879702697) (lf 112156629172300) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 127555160834096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 974911) (lf 113258623877198))) (node (node (node (lf 10403045515) (lf 1080966172666970140) (lf 10403045515) (lf 10403045515)) (node (lf 33539064504349) (lf 1022407285298987028) (lf 33539064504349) (lf 33539064504349)) (lf 136904835916005) (lf 3457357)) (node (node (lf 102264984453258) (lf 1080959575597465646) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973286983) (lf 990899679556829196) (lf 5973286983) (lf 5973286983)) (lf 909415) (lf 8926167047)) (node (node (lf 8560118009301034123428) (lf 117653784674358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416656526) (lf 104463671476246) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16712114357) (lf 1116991671687872519)) (node (node (lf 1482805) (lf 1080977167783559246) (lf 1482805) (lf 1482805)) (node (lf 14564376776) (lf 990899682912272446) (lf 14564376776) (lf 14564376776)) (lf 3211535) (lf 126452763508820))))) (node (node (node (node (node (lf 155655) (lf 138547525812308) (lf 155655) (lf 155655)) (node (lf 31339638464533) (lf 1135024762163740756) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586587) (lf 118760007204926) (lf 6107586587) (lf 6107586587)) (lf 3195157)) (node (node (lf 81000833945388945089052676) (lf 112156629106716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548475) (lf 1022425977131155478) (lf 1548475) (lf 1548475)) (lf 136904835915977) (lf 3375445)) (node (node (lf 1279055281468424204) (lf 1116988373153349678) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 5973352521) (lf 990873291411587086) (lf 5973352521) (lf 5973352521)) (lf 16175194343) (lf 98965106622492)) (node (node (lf 1532075) (lf 6443188278) (lf 1532075) (lf 1532075)) (node (lf 62127843434573) (lf 127553416003606) (lf 62127843434573) (lf 62127843434573)) (lf 991351) (lf 102258474139655))) (node (node (node (lf 1335435) (lf 125353386082400) (lf 1335435) (lf 1335435)) (node (lf 6936804533563976614036) (lf 1080981565830021206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 712783) (lf 3522845)) (node (node (lf 1543675923) (lf 138546787336220) (lf 1543675923) (lf 1543675923)) (node (lf 12819325103) (lf 16845766704) (lf 12819325103) (lf 12819325103)) (lf 909411) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 837768493180338228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 990896381156114446) (lf 6107553867) (lf 6107553867)) (lf 1085498367919390896) (lf 138546786828293)) (node (node (lf 1062952877965000868) (lf 927843783457488954) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14430134467) (lf 96768029491236) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164312) (lf 138546787041287))) (node (node (node (lf 188423) (lf 1135033558861054054) (lf 188423) (lf 188423)) (node (lf 66524279136309) (lf 1135032458745249882) (lf 66524279136309) (lf 66524279136309)) (lf 130307766132933) (lf 3375413)) (node (node (lf 83418980840614172431630340) (lf 95663149203502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8338874188302428700867) (lf 15235416144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859787) (lf 3482023)) (node (node (lf 127005338427555) (lf 1080962874132348980) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 91269397528596) (lf 130306155323589) (lf 130306155323589)) (lf 2007267) (lf 1026916381478387758)) (node (node (lf 8781505959783715651750) (lf 1035930175722438714) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839052823) (lf 114360350015526) (lf 5839052823) (lf 5839052823)) (lf 2072701) (lf 1116994970222804999))) (node (node (node (lf 1384581) (lf 1116991671687872540) (lf 1384581) (lf 1384581)) (node (lf 11584834534455803985946) (lf 1135043453861691488) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 135805189808295) (lf 3522875)) (node (node (lf 3825410069) (lf 95663552102446) (lf 3825410069) (lf 3825410069)) (node (lf 127008023060679) (lf 990882087370522636) (lf 127008023060679) (lf 127008023060679)) (lf 1974509) (lf 3441021)) (node (node (lf 7046897705) (lf 113255335444534) (lf 7046897705) (lf 7046897705)) (node (lf 5302181903) (lf 114359142055956) (lf 5302181903) (lf 5302181903)) (lf 8121131109) (lf 98965106884660)) (node (node (lf 16174686377) (lf 1135019264605683788) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 114361557975096) (lf 66526426882133) (lf 66526426882133)) (lf 3416479) (lf 1080977169192976462)))) (node (node (node (node (lf 286731) (lf 1035945571099918422) (lf 286731) (lf 286731)) (node (lf 93091568007182266614972436) (lf 131948912263252) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2064605) (lf 114362497499206) (lf 2064605) (lf 2064605)) (lf 3211543)) (node (node (lf 9961448974183116652550) (lf 1135020364117164060) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16980091067) (lf 16845553686) (lf 16980091067) (lf 16980091067)) (lf 136905372803273) (lf 3277145)) (node (node (lf 1564827) (lf 9298239972726016966702) (lf 1564827) (lf 1564827)) (node (lf 14027399367) (lf 6125012664882062114830) (lf 14027399367) (lf 14027399367)) (lf 16040911023) (lf 112155286536197)) (node (node (lf 11745452171) (lf 136347495645238) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 91269800181786) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974951) (lf 9060384822))) (node (node (node (lf 1597603) (lf 138546787385349) (lf 1597603) (lf 1597603)) (node (lf 9002857884217955877012) (lf 1117010363385905238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 843875) (lf 3162407)) (node (node (lf 10403094675) (lf 136347495694364) (lf 10403094675) (lf 10403094675)) (node (lf 1564849) (lf 16845832248) (lf 1564849) (lf 1564849)) (lf 811051) (lf 3457381)) (node (node (lf 12148056227) (lf 927840485325258804) (lf 12148056227) (lf 12148056227)) (node (lf 13893198019) (lf 108861181181966) (lf 13893198019) (lf 13893198019)) (lf 958563) (lf 95666437537838)) (node (node (lf 1062952877964951692) (lf 9298086856935755857978) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 46734814781461) (lf 103365099356196) (lf 46734814781461) (lf 46734814781461)) (lf 136905775325369) (lf 927843786745823290))) (node (node (node (lf 1237127) (lf 1135043454465704056) (lf 1237127) (lf 1237127)) (node (lf 11511308765289616048152) (lf 1117024657037197402) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 134705543946405) (lf 3408183)) (node (node (lf 98966046916740) (lf 1135002771930923054) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926090784102505085681668) (lf 1802339) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1663147) (lf 3506547)) (node (node (lf 1035923583082487942) (lf 1080962874132398132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793800333) (lf 990893083023835156) (lf 121509793800333) (lf 121509793800333)) (lf 2023651) (lf 1116988374025961518)) (node (node (lf 8781505959233624260750) (lf 1026922976333529146) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 990896383437815856) (lf 119311441649815) (lf 119311441649815)) (lf 208915598770236) (lf 112159112200268))) (node (node (node (lf 1006739467) (lf 6442893340) (lf 1006739467) (lf 1006739467)) (node (lf 102816351084699) (lf 9298240003512342544486) (lf 102816351084699) (lf 102816351084699)) (lf 9076870067985174806694) (lf 3260741)) (node (node (lf 50031738724379) (lf 1135002771931168814) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023109831) (lf 7231952416195958210572) (lf 127008023109831) (lf 127008023109831)) (lf 16980484301) (lf 3359103)) (node (node (lf 15637749927) (lf 117653516222518) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 6125012669280108625942) (lf 114912858267791) (lf 114912858267791)) (lf 8389566549) (lf 98965106982964)) (node (node (lf 3959873587) (lf 963883575995449422) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 104466221613116) (lf 66526426865737) (lf 66526426865737)) (lf 3227913) (lf 117653516222471)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060483162) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517816152213) (lf 126450683084884) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510305367) (lf 14765654096) (lf 6510305367) (lf 6510305367)) (lf 3326231)) (node (node (lf 927837190347636870) (lf 117653784674332) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564735) (lf 1022420480512458788) (lf 1564735) (lf 1564735)) (lf 8855486620552901755048) (lf 3440987)) (node (node (lf 10403111055) (lf 98962086740020) (lf 10403111055) (lf 10403111055)) (node (lf 14564270277) (lf 6936723447322287325198) (lf 14564270277) (lf 14564270277)) (lf 62129454063665) (lf 9060433948)) (node (node (lf 11476967565) (lf 131948912312374) (lf 11476967565) (lf 11476967565)) (node (lf 114912791199944) (lf 101165404979226) (lf 114912791199944) (lf 114912791199944)) (lf 7986798647) (lf 125353251864630))) (node (node (node (lf 303109) (lf 1117018059967332359) (lf 303109) (lf 303109)) (node (lf 34638441930791) (lf 9298276023513268551766) (lf 34638441930791) (lf 34638441930791)) (lf 1859779) (lf 3326247)) (node (node (lf 12013723795) (lf 1117018059967332380) (lf 12013723795) (lf 12013723795)) (node (lf 1515697) (lf 972881979761164350) (lf 1515697) (lf 1515697)) (lf 1941731) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 1080962874132299828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12248998395249496195084) (lf 127552879132686) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 974931) (lf 927837189676056622)) (node (node (lf 34637904994319) (lf 1080966172667183162) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308436063486623764) (lf 14765293604) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1121531563521933528) (lf 102261024309253))) (node (node (node (lf 598023) (lf 963865983540641820) (lf 598023) (lf 598023)) (node (lf 16711622825) (lf 1080989262411497568) (lf 16711622825) (lf 16711622825)) (lf 9003056068993060733092) (lf 3227961)) (node (node (lf 84023517546404981246148614) (lf 9150422825756193669166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8412634141899923931268) (lf 990869992742436876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389533805) (lf 3408249)) (node (node (lf 3288670247) (lf 963872580610506806) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 8560136008302017871892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056403) (lf 98959670804485)) (node (node (lf 1369155862660448272) (lf 1135009369001033786) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1108004270019068102) (lf 114361021104176) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1139548161054572732) (lf 1135019264605519877))) (node (node (node (lf 10403029131) (lf 138546787041308) (lf 10403029131) (lf 10403029131)) (node (lf 9224218816401005428890) (lf 15234859020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 66528037642343) (lf 3260743)) (node (node (lf 10404368996933625331722) (lf 9150548926545760272430) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1646665) (lf 990896381021896716) (lf 1646665) (lf 1646665)) (lf 7584211047) (lf 3473791)) (node (node (lf 12416589993) (lf 126450682986550) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416656582) (lf 101165136543766) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7852433461) (lf 1035926877187244037)) (node (node (lf 12550824099) (lf 1026933971449757774) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 118759872987196) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195149) (lf 125353251864660)))) (node (node (node (node (lf 1138823) (lf 136348368306266) (lf 1138823) (lf 1138823)) (node (lf 134702591025317) (lf 1117018059967332436) (lf 134702591025317) (lf 134702591025317)) (lf 794711) (lf 3277083)) (node (node (lf 3288473613) (lf 125351037190172) (lf 3288473613) (lf 3288473613)) (node (lf 4228309039) (lf 1022418282294476848) (lf 4228309039) (lf 4228309039)) (lf 909421) (lf 3318163)) (node (node (lf 11476967587) (lf 1135006070465806388) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 990888684574605326) (lf 15638143177) (lf 15638143177)) (lf 132506789224625) (lf 125353251864604)) (node (node (lf 12684927117) (lf 1135032458745249846) (lf 12684927117) (lf 12684927117)) (node (lf 1728595) (lf 114359544709146) (lf 1728595) (lf 1728595)) (lf 16577781975) (lf 136348368306230))) (node (node (node (lf 1351813) (lf 1080990363332509798) (lf 1351813) (lf 1351813)) (node (lf 34638307581975) (lf 138546787385434) (lf 34638307581975) (lf 34638307581975)) (lf 107598678076773038304280644) (lf 3211569)) (node (node (lf 1220629) (lf 1135043453861691420) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 15235317828) (lf 13356277955) (lf 13356277955)) (lf 1958115) (lf 3375473)) (node (node (lf 88858040197222780681601030) (lf 8855401024664405458996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301387) (lf 7674584206371291693076) (lf 121510062301387) (lf 121510062301387)) (lf 679987) (lf 95666437832750)) (node (node (lf 97318524510375) (lf 8855401027962940342330) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106587159) (lf 101166210285606) (lf 48934106587159) (lf 48934106587159)) (lf 1121531562716496056) (lf 1035930177802911802))) (node (node (node (lf 79791760605869320014184452) (lf 837768490630152220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33539064487963) (lf 1117019159478976608) (lf 33539064487963) (lf 33539064487963)) (lf 108203214782563847118798886) (lf 3391803)) (node (node (lf 117657878806662) (lf 7896134300734210031662) (lf 117657878806662) (lf 117657878806662)) (node (lf 56630687948871) (lf 6493947545257412608012) (lf 56630687948871) (lf 56630687948871)) (lf 8389501005) (lf 3219847)) (node (node (lf 3825541157) (lf 1080966172666970166) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 104463537258516) (lf 1695823) (lf 1695823)) (lf 1728691) (lf 918833285130780677)) (node (node (lf 16174686383) (lf 963882476886474828) (lf 16174686383) (lf 16174686383)) (node (lf 1108004270018969750) (lf 7674692312553558081592) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 909375) (lf 113258758094926))) (node (node (node (lf 13624270987) (lf 1116994970222805020) (lf 13624270987) (lf 13624270987)) (node (lf 68723570860085) (lf 1022418280415428628) (lf 68723570860085) (lf 68723570860085)) (lf 128108608659657) (lf 3490125)) (node (node (lf 15944730714125) (lf 1116988373153300526) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047028807) (lf 8560172032700990390284) (lf 7047028807) (lf 7047028807)) (lf 7449927759) (lf 136348368306183)) (node (node (lf 1400875) (lf 117654187327542) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 108861718052886) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16980549861) (lf 1135006070465789957)) (node (node (lf 31339638579237) (lf 1117005965339394126) (lf 31339638579237) (lf 31339638579237)) (node (lf 16644776150) (lf 108864402407486) (lf 16644776150) (lf 16644776150)) (lf 3244303) (lf 131950321729620))))) (node (node (node (node (node (lf 286727) (lf 117656670388310) (lf 286727) (lf 286727)) (node (lf 33538661720085) (lf 6443188308) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558295504352788506) (lf 14765506622) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227925)) (node (node (lf 13758472331) (lf 113255738097692) (lf 13758472331) (lf 13758472331)) (node (lf 16980091067) (lf 1022435872735952918) (lf 16980091067) (lf 16980091067)) (lf 136904835915945) (lf 3424597)) (node (node (lf 10478020865789331144716) (lf 1135002771931267118) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047094345) (lf 81373390077966) (lf 7047094345) (lf 7047094345)) (lf 16175194319) (lf 8925921308)) (node (node (lf 1400971) (lf 125351037190198) (lf 1400971) (lf 1400971)) (node (lf 62128917192783) (lf 6494001596149522546714) (lf 62128917192783) (lf 62128917192783)) (lf 8121147495) (lf 112159112134710))) (node (node (node (lf 1597579) (lf 136348368306272) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424759972) (lf 1117010363385856086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510288977) (lf 3195173)) (node (node (lf 1812111379) (lf 125351037239324) (lf 1812111379) (lf 1812111379)) (node (lf 1564861) (lf 1022420481854636088) (lf 1564861) (lf 1564861)) (lf 909387) (lf 3375461)) (node (node (lf 1351717) (lf 8855274923874838855732) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 104463134605326) (lf 13893214411) (lf 13893214411)) (lf 1085498367650955440) (lf 138547391594524)) (node (node (lf 1062946280492531852) (lf 7896134307331279798330) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134419) (lf 7674674287159932289060) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466164280) (lf 138547525812278))) (node (node (node (lf 319495) (lf 1135033558995271782) (lf 319495) (lf 319495)) (node (lf 11511025036863824265240) (lf 1080990361923141722) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 134705812644037) (lf 3391797)) (node (node (lf 98966046916740) (lf 95663551856686) (lf 98966046916740) (lf 98966046916740)) (node (lf 1613893) (lf 14496325720) (lf 1613893) (lf 1613893)) (lf 1859755) (lf 3359091)) (node (node (lf 783718705347707014) (lf 1116991671688183860) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 990888684977258516) (lf 114912724033677) (lf 114912724033677)) (lf 2007251) (lf 1035923578652311557)) (node (node (lf 8781442908838841073806) (lf 1080966172667232314) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748167) (lf 14765309990) (lf 119311441748167) (lf 119311441748167)) (lf 208915598835820) (lf 1135009369000722437))) (node (node (node (lf 1646725) (lf 1135006070465789980) (lf 1646725) (lf 1646725)) (node (lf 11584825526706189451290) (lf 9298194966416557129828) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 9076870068535266394310) (lf 3350935)) (node (node (lf 5972893717) (lf 95663954755630) (lf 5972893717) (lf 5972893717)) (node (lf 118211393151171) (lf 990883186882166796) (lf 118211393151171) (lf 118211393151171)) (lf 16980484325) (lf 3473789)) (node (node (lf 11342766245) (lf 963883575726948406) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300615) (lf 118757188632596) (lf 114912858300615) (lf 114912858300615)) (lf 8121131093) (lf 98962086723589)) (node (node (lf 1466419) (lf 113255738146894) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 118759604551736) (lf 66526963769431) (lf 66526963769431)) (lf 3514795) (lf 1117005966212005966)))) (node (node (node (node (lf 548875) (lf 1080981567239487574) (lf 548875) (lf 548875)) (node (lf 93091568025196665124454420) (lf 136347495645268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16913244364) (lf 118760544075846) (lf 16913244364) (lf 16913244364)) (lf 3227927)) (node (node (lf 9961593089371192508422) (lf 6040485916) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1548469) (lf 15234973722) (lf 1548469) (lf 1548469)) (lf 136905372803241) (lf 3342681)) (node (node (lf 1237135) (lf 9298276001523035996206) (lf 1237135) (lf 1237135)) (node (lf 14564270279) (lf 990876589946519566) (lf 14564270279) (lf 14564270279)) (lf 16040714415) (lf 113258757996572)) (node (node (lf 12550758563) (lf 138546787336246) (lf 12550758563) (lf 12550758563)) (node (lf 114912858317001) (lf 990888685379911706) (lf 114912858317001) (lf 114912858317001)) (lf 974935) (lf 8926216246))) (node (node (node (lf 7158066364012550996100) (lf 1035953265466703877) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424645268) (lf 1135024762163822678) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 811075) (lf 3227943)) (node (node (lf 12013707411) (lf 138546787385372) (lf 12013707411) (lf 12013707411)) (node (lf 12685090993) (lf 15235252284) (lf 12685090993) (lf 12685090993)) (lf 614443) (lf 3506533)) (node (node (lf 12148088997) (lf 9298086853637220974644) (lf 12148088997) (lf 12148088997)) (node (lf 13893197963) (lf 114358739402766) (lf 13893197963) (lf 13893197963)) (lf 958547) (lf 95666571755566)) (node (node (lf 1433647) (lf 102260621869114) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 104464611000356) (lf 48933972254741) (lf 48933972254741)) (lf 136905641238745) (lf 102263507550266))) (node (node (node (lf 1368199) (lf 1135043454599921784) (lf 1368199) (lf 1368199)) (node (lf 12416622761) (lf 1135039055815114842) (lf 12416622761) (lf 12416622761)) (lf 9003074085041039229124) (lf 3424567)) (node (node (lf 12080816260) (lf 837765193840148526) (lf 12080816260) (lf 12080816260)) (node (lf 97926681115941660810297348) (lf 1859804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9224444023323630321834) (lf 3539315)) (node (node (lf 1035923583015338118) (lf 1116991671688233012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960629901) (lf 101165002326036) (lf 130306960629901) (lf 130306960629901)) (lf 2023635) (lf 1116988373152940039)) (node (node (lf 1450033) (lf 1035930175722487866) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 104465416306736) (lf 135804250415255) (lf 135804250415255)) (lf 1711436585663037500) (lf 112159246516300))) (node (node (node (lf 1812045835) (lf 125351036895260) (lf 1812045835) (lf 1812045835)) (node (lf 9224227824150620029098) (lf 9298276032309361573990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1908841) (lf 3342661)) (node (node (lf 50031738707987) (lf 963865983809404974) (lf 50031738707987) (lf 50031738707987)) (node (lf 7896134315035445444742) (lf 990893082486964236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2072813) (lf 3383707)) (node (node (lf 11879653541) (lf 6040485942) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 91269531746326) (lf 131405666967695) (lf 131405666967695)) (lf 8389566517) (lf 1026919677798285317)) (node (node (lf 12550840499) (lf 963883576398102606) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 107764756545596) (lf 66526426865689) (lf 66526426865689)) (lf 3260681) (lf 8926265428)))) (node (node (node (node (lf 1138821) (lf 126450683035653) (lf 1138821) (lf 1138821)) (node (lf 103916265447589) (lf 131948912312404) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510305359) (lf 14765719640) (lf 6510305359) (lf 6510305359)) (lf 3162395)) (node (node (lf 1140973581) (lf 117654187327516) (lf 1140973581) (lf 1140973581)) (node (lf 34638576148527) (lf 15235055652) (lf 34638576148527) (lf 34638576148527)) (lf 9150634525732254580904) (lf 3473755)) (node (node (lf 104463940632718) (lf 98962489393204) (lf 104463940632718) (lf 104463940632718)) (node (lf 15638012101) (lf 990883187016384526) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992464) (lf 6442680325)) (node (node (lf 12684976269) (lf 136347495694390) (lf 12684976269) (lf 12684976269)) (node (lf 131955422773452) (lf 103364428267546) (lf 131955422773452) (lf 131955422773452)) (lf 7986667575) (lf 126450682740741))) (node (node (node (lf 565253) (lf 1135032458745249797) (lf 565253) (lf 565253)) (node (lf 34638441930775) (lf 125351037239386) (lf 34638441930775) (lf 34638441930775)) (lf 1859747) (lf 3440943)) (node (node (lf 14161207443) (lf 1080990361923141660) (lf 14161207443) (lf 14161207443)) (node (lf 104466222612656) (lf 120959030550590) (lf 104466222612656) (lf 104466222612656)) (lf 2056429) (lf 3359083)) (node (node (lf 1368103) (lf 1135006070466052148) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 82473304375316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974899) (lf 95666437783598)) (node (node (lf 34637770711055) (lf 1135009369000935482) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308434414017740820) (lf 6936768496512700645414) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1121531563521933496) (lf 102263641866298))) (node (node (node (lf 204817) (lf 95663551791132) (lf 204817) (lf 204817)) (node (lf 136351858458792) (lf 1117018059967332448) (lf 136351858458792) (lf 136351858458792)) (lf 9003074083391570215076) (lf 3277113)) (node (node (lf 10256777044238889312262) (lf 9297996778346138517550) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1026930679425286276) (lf 78074720927756) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194637) (lf 3424633)) (node (node (lf 3825541159) (lf 102260621656118) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 103364025614356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056371) (lf 98964972421172)) (node (node (lf 1450159) (lf 9150611983537613340730) (lf 1450159) (lf 1450159)) (node (lf 972895731106496662) (lf 118759067680816) (lf 972895731106496662) (lf 972895731106496662)) (lf 1139548160517701820) (lf 1135019265209892940))) (node (node (node (lf 11476770955) (lf 102260621656092) (lf 11476770955) (lf 11476770955)) (node (lf 9224227823600260169882) (lf 15234875406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66528037642341) (lf 3342663)) (node (node (lf 12550627475) (lf 9298122879135705120814) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 104463000387596) (lf 4899528773) (lf 4899528773)) (lf 925807) (lf 3506559)) (node (node (lf 15637815465) (lf 131948912214070) (lf 15637815465) (lf 15637815465)) (node (lf 936862535504150670) (lf 103364159832086) (lf 936862535504150670) (lf 936862535504150670)) (lf 16980582645) (lf 1080962875541815348)) (node (node (lf 12550824083) (lf 1117005965339344974) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 14765490236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244301) (lf 125351037140999)))) (node (node (node (node (lf 1204359) (lf 138546787336197) (lf 1204359) (lf 1204359)) (node (lf 134702591025301) (lf 1135033558256894036) (lf 134702591025301) (lf 134702591025301)) (lf 794703) (lf 3375389)) (node (node (lf 5435957261) (lf 126450683035676) (lf 5435957261) (lf 5435957261)) (node (lf 12819325103) (lf 124809335144496) (lf 12819325103) (lf 12819325103)) (lf 893027) (lf 3375457)) (node (node (lf 12013838499) (lf 7600896326860307644468) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 96766553096206) (lf 1663051) (lf 1663051)) (lf 1085498367919587536) (lf 126450682527749)) (node (node (lf 15906152589) (lf 1135039055815114806) (lf 15906152589) (lf 15906152589)) (node (lf 5839167571) (lf 14765211674) (lf 5839167571) (lf 5839167571)) (lf 2039929) (lf 136347495350279))) (node (node (node (lf 1613957) (lf 1117019159478976517) (lf 1613957) (lf 1613957)) (node (lf 93696104730989123407855654) (lf 1035953265466703962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 107598678076773038304280612) (lf 3244337)) (node (node (lf 46732801187861) (lf 6862999539014284247086) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624713411) (lf 1022435875957178438) (lf 13624713411) (lf 13624713411)) (lf 2056431) (lf 3408241)) (node (node (lf 88859811084653856798556166) (lf 98962489688116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 990882087907393556) (lf 114912724082829) (lf 114912724082829)) (lf 13651122103079349665842) (lf 95666572050478)) (node (node (lf 97318524477583) (lf 9150548933142830039098) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973401671) (lf 103365233573926) (lf 5973401671) (lf 5973401671)) (lf 1121530463204868280) (lf 1080966172666970117))) (node (node (node (lf 1106053) (lf 98962086723612) (lf 1106053) (lf 1106053)) (node (lf 34638576115739) (lf 1135033558256894048) (lf 34638576115739) (lf 34638576115739)) (lf 131407277777095) (lf 3440955)) (node (node (lf 1677910037) (lf 927837186790375470) (lf 1677910037) (lf 1677910037)) (node (lf 98530627489893313900199942) (lf 990876589812301836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177957) (lf 3375485)) (node (node (lf 7046766629) (lf 1116994970222805046) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 990899680093700116) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 927840488210939956)) (node (node (lf 1450153) (lf 9150548943038434689100) (lf 1450153) (lf 1450153)) (node (lf 1108003719927611542) (lf 103366441533496) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 210014640652350) (lf 113258623926350))) (node (node (node (lf 11476885643) (lf 1135009369000722460) (lf 11476885643) (lf 11476885643)) (node (lf 68723570860061) (lf 1022420479438716948) (lf 68723570860061) (lf 68723570860061)) (lf 136905372803303) (lf 3178833)) (node (node (lf 33537051025429) (lf 1135002771931217966) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416069) (lf 990900779068473356) (lf 5436416069) (lf 5436416069)) (lf 7449927727) (lf 138547525812229)) (node (node (lf 3959808043) (lf 1035945568885194806) (lf 3959808043) (lf 3959808043)) (node (lf 1071970524325265550) (lf 114359276273686) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980549813) (lf 1135006071070359604)) (node (node (lf 31339638579221) (lf 1135020364117311566) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221000) (lf 990906279982137406) (lf 136354006221000) (lf 136354006221000)) (lf 3260687) (lf 136348368306260))))) (node (node (node (node (node (lf 548871) (lf 117656670437462) (lf 548871) (lf 548871)) (node (lf 93091568025198314593337380) (lf 125351037190228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16913244364) (lf 127556100358206) (lf 16913244364) (lf 16913244364)) (lf 3277077)) (node (node (lf 112159649513604) (lf 113256140750876) (lf 112159649513604) (lf 112159649513604)) (node (lf 12685107381) (lf 138003474464790) (lf 12685107381) (lf 12685107381)) (lf 136905372803301) (lf 3490133)) (node (node (lf 1269911) (lf 9150611976940543574062) (lf 1269911) (lf 1269911)) (node (lf 7047159881) (lf 6124994650483552600078) (lf 7047159881) (lf 7047159881)) (lf 16175194287) (lf 102258473926661)) (node (node (lf 11745452195) (lf 126450683035702) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 6789149501329412243482) (lf 62128917192781) (lf 62128917192781)) (lf 8121147479) (lf 113258623778870))) (node (node (node (lf 1335443) (lf 136347495694343) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759956) (lf 1135024762163773526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 193520556769360) (lf 3227941)) (node (node (lf 1812127763) (lf 126450683084828) (lf 1812127763) (lf 1812127763)) (node (lf 12819308721) (lf 138003474743352) (lf 12819308721) (lf 12819308721)) (lf 909355) (lf 3391845)) (node (node (lf 10773132748219717271556) (lf 918833285667848244) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758980291) (lf 107761669537806) (lf 13758980291) (lf 13758980291)) (lf 1085497268139327664) (lf 138546786828295)) (node (node (lf 1062952877965000844) (lf 927843783860142138) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 48933972369477) (lf 101166076067876) (lf 48933972369477) (lf 48933972369477)) (lf 13872496543863466033208) (lf 918836583665713157))) (node (node (node (lf 581639) (lf 1135039055815114757) (lf 581639) (lf 581639)) (node (lf 94300641405253634983526424) (lf 1117019159478976602) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 134705812644005) (lf 3424565)) (node (node (lf 10000416900) (lf 95663954509870) (lf 10000416900) (lf 10000416900)) (node (lf 55531042054213) (lf 15235481688) (lf 55531042054213) (lf 55531042054213)) (lf 2056395) (lf 3391859)) (node (node (lf 8486285992611741450374) (lf 1135006070466101300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 96766955749396) (lf 121510062301325) (lf 121510062301325)) (lf 2007219) (lf 1035923580733145134)) (node (node (lf 8781505959783715651726) (lf 1116994970223067194) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748119) (lf 101166881374256) (lf 119311441748119) (lf 119311441748119)) (lf 1711436585663037500) (lf 1135009369605242938))) (node (node (node (lf 1646761) (lf 102258474139676) (lf 1646761) (lf 1646761)) (node (lf 11584834533905444192282) (lf 9298240002412830916708) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 9076870068535266394278) (lf 3547567)) (node (node (lf 5973155865) (lf 1026916379263664174) (lf 5973155865) (lf 5973155865)) (node (lf 127007486173379) (lf 990888684440387596) (lf 127007486173379) (lf 127007486173379)) (lf 15906676941) (lf 3506557)) (node (node (lf 11879653543) (lf 113255738097718) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 14765162516) (lf 114912858300559) (lf 114912858300559)) (lf 8121131061) (lf 98964972716084)) (node (node (lf 3691421747) (lf 113256140800078) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 14765457464) (lf 53332287332425) (lf 53332287332425)) (lf 3383707) (lf 1117005965339246599)))) (node (node (node (node (lf 286739) (lf 1117010364258517078) (lf 286739) (lf 286739)) (node (lf 101716973740197) (lf 138546787336276) (lf 101716973740197) (lf 101716973740197)) (node (lf 16913244364) (lf 14765572166) (lf 16913244364) (lf 16913244364)) (lf 3277079)) (node (node (lf 13892706443) (lf 6443139100) (lf 13892706443) (lf 13892706443)) (node (lf 16980091061) (lf 1022413883442593828) (lf 16980091061) (lf 16980091061)) (lf 9150666052579048063176) (lf 3359067)) (node (node (lf 1564823) (lf 837768490630168628) (lf 1564823) (lf 1564823)) (node (lf 15638012103) (lf 84671925010446) (lf 15638012103) (lf 15638012103)) (lf 1080995317645164718) (lf 8926167068)) (node (node (lf 12550758539) (lf 125351037239350) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595533) (lf 96767358402586) (lf 132505178595533) (lf 132505178595533)) (lf 974903) (lf 8926265398))) (node (node (node (lf 106501) (lf 1035953267547095140) (lf 106501) (lf 106501)) (node (lf 34638441930803) (lf 9150611998930776129622) (lf 34638441930803) (lf 34638441930803)) (lf 1876195) (lf 3260711)) (node (node (lf 14161191059) (lf 1035953265466703900) (lf 14161191059) (lf 14161191059)) (node (lf 1548473) (lf 16845865020) (lf 1548473) (lf 1548473)) (lf 13355938164704931299370) (lf 3359079)) (node (node (lf 15369314469) (lf 98962086985780) (lf 15369314469) (lf 15369314469)) (node (lf 1679437) (lf 118756785979406) (lf 1679437) (lf 1679437)) (lf 958515) (lf 837765197128482862)) (node (node (lf 34637904994343) (lf 102261024522298) (lf 34637904994343) (lf 34637904994343)) (node (lf 12544308436063486623812) (lf 8560172045895129923620) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 136905641107641) (lf 102263507599418))) (node (node (node (lf 1630343) (lf 810743593928343580) (lf 1630343) (lf 1630343)) (node (lf 16711622837) (lf 1135043453861691482) (lf 16711622837) (lf 16711622837)) (lf 9003074085041039229092) (lf 3473719)) (node (node (lf 10256632912558071889926) (lf 837765194242801710) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125907840311491) (lf 2056412) (lf 125907840311491) (lf 125907840311491)) (lf 1941613) (lf 3252619)) (node (node (lf 1384489) (lf 1135006070466150452) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 7674692292762348781588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023603) (lf 1135002772535476270)) (node (node (lf 1369121227842846736) (lf 1080966172667281466) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 118211661586583) (lf 107763951239216) (lf 118211661586583) (lf 118211661586583)) (lf 139104664527069) (lf 1035940071326973957))) (node (node (node (lf 1812062219) (lf 131948911968284) (lf 1812062219) (lf 1812062219)) (node (lf 9224227824150620029082) (lf 9298276037806919712880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 62129454243941) (lf 3162439)) (node (node (lf 50031738707979) (lf 963865984212058158) (lf 50031738707979) (lf 50031738707979)) (node (lf 8486430125394151096454) (lf 101164465455116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941709) (lf 3408255)) (node (node (lf 12416524453) (lf 6443139126) (lf 12416524453) (lf 12416524453)) (node (lf 113813078204559) (lf 96767089967126) (lf 113813078204559) (lf 113813078204559)) (lf 7852564565) (lf 1026919680013271092)) (node (node (lf 12148170915) (lf 9298122896727891165262) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 108864268189756) (lf 66526963769417) (lf 66526963769417)) (lf 3293449) (lf 6443139079)))) (node (node (node (node (lf 1204357) (lf 126452763508826) (lf 1204357) (lf 1204357)) (node (lf 103916265447573) (lf 136347495694420) (lf 103916265447573) (lf 103916265447573)) (node (lf 794715) (lf 127557845188696) (lf 794715) (lf 794715)) (lf 3195163)) (node (node (lf 3288473615) (lf 1117010363385823260) (lf 3288473615) (lf 3288473615)) (node (lf 4228341815) (lf 15235072038) (lf 4228341815) (lf 4228341815)) (lf 9150666052579047833768) (lf 3490139)) (node (node (lf 2617548835) (lf 1035926877187260468) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 91268994875406) (lf 14564335817) (lf 14564335817)) (lf 13577312605488510992432) (lf 9060483100)) (node (node (lf 12685025445) (lf 138546787385398) (lf 12685025445) (lf 12685025445)) (node (lf 131955422773448) (lf 990896381961420826) (lf 131955422773448) (lf 131955422773448)) (lf 16712130791) (lf 126452763508790))) (node (node (node (lf 1155205) (lf 1135032459349426276) (lf 1155205) (lf 1155205)) (node (lf 31339772698647) (lf 131948912312410) (lf 31339772698647) (lf 31339772698647)) (lf 1876069) (lf 3457327)) (node (node (lf 12013756563) (lf 1117019159478976540) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 12751495230) (lf 1597507) (lf 1597507)) (lf 1941707) (lf 3457387)) (node (node (lf 30239724199971) (lf 963869282344288308) (lf 30239724199971) (lf 30239724199971)) (node (lf 12249124497688531337228) (lf 8559982885914686996500) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 811091) (lf 95666572001326)) (node (node (lf 91277957943850287122169894) (lf 963872580879171642) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486509076) (lf 990888686185218086) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1121531563521802424) (lf 1026922976333217797))) (node (node (node (lf 598033) (lf 95663954444316) (lf 598033) (lf 598033)) (node (lf 1531963) (lf 1135032458745249888) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 3309881)) (node (node (lf 10256777044238822162438) (lf 7896125293534955274286) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1026932878649892996) (lf 990873291277369356) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8389501029) (lf 3449251)) (node (node (lf 7046766631) (lf 102261024309302) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 7231979442191768993812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859795) (lf 837768490630152197)) (node (node (lf 16174686383) (lf 9298185936127558189114) (lf 16174686383) (lf 16174686383)) (node (lf 1108004270019068054) (lf 14765391920) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9335178535360133824700) (lf 113258758045774))) (node (node (node (lf 13624254603) (lf 102261024309276) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 16845488142) (lf 1548349) (lf 1548349)) (lf 132506789404901) (lf 3375437)) (node (node (lf 12550627467) (lf 95663954804782) (lf 12550627467) (lf 12550627467)) (node (lf 5436416071) (lf 7969876222341210996748) (lf 5436416071) (lf 5436416071)) (lf 7584210991) (lf 8925708295)) (node (node (lf 15637881001) (lf 138546787287094) (lf 15637881001) (lf 15637881001)) (node (lf 8781587041621250719886) (lf 990896381692985366) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16712114405) (lf 1116991672560844852)) (node (node (lf 837768498751226002) (lf 1135020364117262414) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043081) (lf 127555966140476) (lf 136903762043081) (lf 136903762043081)) (lf 3162383) (lf 126450682986501)))) (node (node (node (node (lf 1335431) (lf 138547525812314) (lf 1335431) (lf 1335431)) (node (lf 103915996881045) (lf 117654187360342) (lf 103915996881045) (lf 103915996881045)) (lf 745559) (lf 3440925)) (node (node (lf 5436219409) (lf 131948912263196) (lf 5436219409) (lf 5436219409)) (node (lf 1564859) (lf 138003474677808) (lf 1564859) (lf 1564859)) (lf 893003) (lf 3408225)) (node (node (lf 11476983971) (lf 837768492375031860) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 101164599672846) (lf 5302231115) (lf 5302231115)) (lf 1085498367919587504) (lf 131950321729564)) (node (node (lf 15906349197) (lf 1135043453861691446) (lf 15906349197) (lf 15906349197)) (node (lf 6107603027) (lf 127553684439066) (lf 6107603027) (lf 6107603027)) (lf 66528440164409) (lf 138546787041285))) (node (node (node (lf 1105927) (lf 1117019160351539302) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 1080989262411497562) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 107598382910851810972958756) (lf 3260721)) (node (node (lf 83417800140907063963435012) (lf 810743596075876398) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 14161584323) (lf 15235334214) (lf 14161584323) (lf 14161584323)) (lf 1958091) (lf 3441009)) (node (node (lf 96218610196643) (lf 1026919677798596660) (lf 96218610196643) (lf 96218610196643)) (node (lf 121509793849485) (lf 8560027921910960783380) (lf 121509793849485) (lf 121509793849485)) (lf 2023669) (lf 95666437881902)) (node (node (lf 131403384938639) (lf 102261024571450) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401623) (lf 990896382766727206) (lf 5973401623) (lf 5973401623)) (lf 2072827) (lf 1080966174076698682))) (node (node (node (lf 1384583) (lf 98962489376796) (lf 1384583) (lf 1384583)) (node (lf 11584834534455804051498) (lf 1117024657037197408) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 128108608413863) (lf 3473723)) (node (node (lf 3825410071) (lf 927837187193028654) (lf 3825410071) (lf 3825410071)) (node (lf 98531217821735768226848774) (lf 8559982881516640485388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16980517101) (lf 3391869)) (node (node (lf 3825606697) (lf 1135009369000722486) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 107762072190996) (lf 44535523106831) (lf 44535523106831)) (lf 2007157) (lf 98964972666932)) (node (node (lf 16174686377) (lf 112156629221452) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 104465953177656) (lf 1777753) (lf 1777753)) (lf 3195139) (lf 113258758144078))) (node (node (node (lf 13624369291) (lf 927853678659469340) (lf 13624369291) (lf 13624369291)) (node (lf 68723570810909) (lf 120956211978260) (lf 68723570810909) (lf 68723570810909)) (lf 132506789404873) (lf 3260753)) (node (node (lf 33537051025421) (lf 1026916379263762478) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973286981) (lf 1044956069225103372) (lf 5973286981) (lf 5973286981)) (lf 909391) (lf 95666437472284)) (node (node (lf 1433771) (lf 1117010363385823286) (lf 1433771) (lf 1433771)) (node (lf 1712209) (lf 118757322850326) (lf 1712209) (lf 1712209)) (lf 16443547829) (lf 102258474139653)) (node (node (lf 33538930286629) (lf 117653784674388) (lf 33538930286629) (lf 33538930286629)) (node (lf 136354006221000) (lf 114361960628286) (lf 136354006221000) (lf 136354006221000)) (lf 3326223) (lf 136347495596039))))))
set_option maxRecDepth 524288 in
private def p20089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x330260dc03d183533b626b8569192d01ee03d84cc99d72f645ea85a1178d33a6262818f031a1574673c3a3074a00b2672c4f908b50d961b28ce385820bba670c049009a071266fc577090e16ca66ec04f07a9336e59281b11781335e66b841d083627ba66bc9fd084628b22dec9f70b7933462cc83d70a8a16da484c50109f224224fbc41d082e27da2dec9fd084228ea2ddc5bb0a7e16f2667c30d06260b0a656c505064a0de2655c05f003e04ca3ddc505071e148a3a3c24f015d01766608039007632fc02e44fd885613f42c98cd680bb32ac667803d089a335402e87290ede1d6426b856902fa1aca02eccab19aa0172359c29919a10176667803d089a01743a187b903c232b414c8501198a11b4613882f0cbe10ac2c586c30d66116c09c879280bb15b4667803700ba006401d806309ae336c0a28cc70f761cbc3a381e1034a0a5c27c817b0dd51eee14d805d00c600640a28cc70f75336e3958ccf19b60a643c04cdb89ae15b401b803b0a0207840d2817b0dd6333c3c04cd982f617323ddcccf006e00ec0f081a502f6140426b856d0dd61eea66bc13908b51eee64b87ba99ab00dc01d827719a707840d54cd18a021baa1e3c545078e16da667c03b006e332a666c56909ae171a663c431198d332e0f08183034933265d58b5504062f72613c17d184d331e23e85971591331623e8c738a06147a375c5c70cb331cc37545cd84be173432c43c5878a15720fbc1f70ab9330e0be829504bd32ae6558cc1806e00ec0eb817f034932ae3a78039007632ac3be8cbf849e0a340574cab995611f442184fd08da00f42268837085200dc01d81e1034a06ac0bd818304ee1f1c0f487a10b2604e414a845b196e097a65ec4c10a453126624853c995f02f43924cad806e00ec28f84c1034932ae6568037007613040f081a49593140c2334aab8a0e076c28f444d885e15dc243844c95172a2c01b803b195e1324555851b03491aae36186aa955712f4555408d80820232560c4f908b117ae36785eb00b52a2e25e8a8b155707842914a998d521b5c37146898d12182636c86088d8f1b84363853c951732bc65585490a822aac2db851b189e2b2455185530a92132425e804b009201340278a8b14ee2a640e28ac107b206c41e087388c071b6c3014aab8b62146c2468069097a0124264804d038a012c5558aa3151629dc54c823703621cb265dc0a301a127ae4f58417083e10844f649eb93d627c42118a1e93d7106c20e89ea996332d451d495f9962257a48dc1e903d6246a326c6d70c9932e62b886c98dae1b2429e46458dc219122fbc6d90bed32de652865e8be71b6c2f94cb5883e28b2659c29719630a644654caf897a32b60f0851e9957152425e85410916147418b85b290471a0c1d948219042208c03446278d9e189a654c1e300d1329e0eb8507038d314e0758c528cc7199c331464f8c9e329636186b298f30a5c63c46eb8dd61964651c5dd0a6a097a650cc410db930ee2e08c3a85b70b6c22c4c3b987609b22e8c4df0ba10dde1c7837698670c5403445d38b82174c2ea85471865185636c86148bdb17b402d46538d9e194a32bc69b0cad1b7e22f84948d6f141c29144af8d6e12ba2f1c5e30dbd327e2e08189053a09c264ec1f303ea0ca426646a181220de2347c6ed0d1d17962f286a0990b17046424945882e25121edc29b192d0f561ed854d07a9326e280858f0536177264cc139177d0cb628284cc86570cb4195802c992f171463e8c958b1613e42ee4c93864a318a648c16b02ca113a35ac4af0dba1bb435a4c1d885e151c60e8c5502d6113a34bc5e50d2d1a46370869086530ca4193802c991f0a2c646c4ed0345322e237845a99131ac43784c87886610d40164c85853e09d2641c6e50cf31b0c33c46bd8a2e1b7c37086bc9903124435d4c6389de318a63fc4f50bb90a8e04881890546071a63ecc730dd518d631a86b18dae1ac263dc29118a131e60f5825e98ef05f40f5826698eb1a3c639c6ed0db918de361863698e30514285814898df01340a2850b18a917b635c85ec845b0aec17742238076059408c8132815f088c2a3822c815b02bc056855c98db07b41364c6b807215e40664c5b88be0c3c62d4c69886211842664c6782ce05940d14c6586120c2c1a74c638b82060c2664c618a12317e19284cc98b7013462d4c5d809a05a4034462582be0912062c0ab018900060ac800b0002049c31281ce98b7052401582f098b3013c187806898af021c27781a28c770aa41598bcc8c4b18ec36d86248cdf01343374c5582ca013408c81488cdf052400c80688bcf1b6433745cd8bce1b742e64c5384ca14ee29d840498a316fc272857b0ba1313e1298068989b0c640344c4b9896173436e85e70cb21b1412f84ab0a79312e24e84a10a7a097c624c6c90dae1972623c29f186d032e05480ca948b105c5224c458a1a0df2621c59907ee0f4a620c6ed0cb130fe0f5858f04ce30f661485dc9877151c2e84c3985ca00b261bc5c103060a0c1384c3589da0a440d34c33897209b2618c1ed045530be217844c985b183436785fa9857093c1134c2384c214bc6114c298dde196e370865a984f07a412f4c258b7e1742611c263184312842e3467d8bee1b6433e4c1f83d6099260ec1f30291306e15d83090aee0b52248c6ed0dd5123e24780670921) (ReplayFast.packedGroup 6 0x15ac4664dcb8a9e08926e4c4d30b9536f66de86f29b87134c6e182770b95370e26985c51a4215ac6e188be9b8f153c1394dc38306370a6e2c13109d2068a6e1c29f18d935e66bc86f08d4711d421e86a30b49370623a843a8d471a8c3694d4f8d56353a6dfc4910bb936f635485169b77105c42a4db989a617126dbc56d04f6171a6dac4d30ada1712467c417119d36ce20d8d769a5713a46954db1919a36be14b88c29903320428a4dad8ad61712522ca4514b136ae05680c69b53036c05ac0b5016615726cbc3250a1a365a6d3c2dd0bff19d42ff4da5875a368e05180c286b312c425f835286a30d6425b8350869b0d3419f84cc8c6705a412a42df88ae04f416f86750c65317e16a82d109ce317a221c609019d0d0e221834305a5368625c84cb06a9367e013802301f10dee2bf845486eb0dd41bd4d9d868e0e626cdc0cf001e04ea6ccc4b1097e0d526cbc4ef1a712dfe1e18b7e91b7236c209841911b9236e476841511b51af626986bc9b2b12dc26581a29b270dac0494d91814603026c7c11d026536360b281449b170f2c06d4d8987720fe26c3c0ab018d361603980869b0701ac04680830be617e26c0c0bf1aca0342651c4911882328a6bfc5310a7235f62ee8c299852097a6b7c075010d30e66738d6f07a6036461c4d7b82da04ca35ec6bd0b8930ce01e8c329af31a6c2d24d77882e23b26bac49b0bb935ce54c843a9ae301bc0464d6f99ce0f5a343c56d0d0d1b5e18486d69adb1a6c3784d6b830609c26b4cc7d0b95359e5f582a917b93596301860a9ac70b0c0164d6183ce02f41044d5f8ac2172269bc4d91a6d357619083349ab714044804d5989da0a2c6124d578afa35562768c249aa713b46a8c2911849353e092843c9a9b14242cd82eb08c9352e0f386c89a9309ec6134d11850634426a3c56b0b9135162be8c249a8716143644d418afa0a3c6124d3f8942172a69ec17f034d34ee0bf81c69a7305fc2664d378592110269ac131045534ce19584cc98af15fc62b4d3183520d2c22a4ce999d209ca682c5091a0933e62bb8cf89a470a746914d2f8b3234b2679c56d19e534b62bc824f0b6d34ae098844e9913322427e4d298b36119a327c64f0479164e21585930d91349e0c782709a4b11b42334d238312340a690c27f0ada172268fc5ef0db934760338400985715e46154d1b94c209f44e74d198262345e27484549a2b127c2e24d138a1a1332688c18304d9343e0f6855c9a1b1bbc2f185c49a17135c2b485c49a13060c6814d078256068a67cc59719f1341617583729a070a046364d01857e0b4263bc29d18ed33fe12785b499f311e423284690962142c6488cf9028933f663e85c699f7142c2324687817a09fc1da85c70d0e1b9a67cc119089d33de15d82ec99eb05ac0a24cf384fe171a678c56b18a51996165866500b5339613b85c699a7178c3694ccb8ac611c42d24cbb838e07240c3814898ef062413646d989b21b6262bc131044907660ec806898a7136c2e24c3f850a314260ec4eb18492b060ba84928ddb077403446e18aca0fa42d146418bd219040e946db89b6325a36cc2c908750dd625f83748daf0aec17846d587c6168a367c32118a5164601b8c5685b7164416d46cd852e30fa365c42b19c90f1e2a683c68d8b010c65d46c388562b02360c4e319a51ae62718cca8d5f05cc03446a7809a307214ac29518ed10ee214843a817f00c405f445988561162094c0330251049e0198126859700d416542cd806a0b32041c02f0105034e02180d281a3010c06840d78086035a06ac04301a9033e02180ce818700c4061408b8082022a09ec045027904ee022813a818300c406042dd808e0b7216fc04705bd116e215845a8d471b8435345ef8dda17ba33fc6ed0d5d004e35c80128cd71ae4335462f8d7218ba31fc6b90c7d17f635c85fc8ce71ae433f46678d7219ca316c6cf0c591836367860c8c0b1b3c30246498cce1922311c6670c451a1e35186868cf71a8c33d44af8d8612ba354c6c30d811a6e36b86d48c8f1b5c32346858dae1a12336c6d70d511996332866c8d1b199434646818cca1a0233ac6650ce9190634d86408c631a6c31846298d3618a22efc6db0bbd19a636d86688c2f1b6c30b462b8db218aa29ec6cd0a7917c6365853c8bdf1b1429e405b8be2016a2f4c5ef00b517862f4805a8027178400945df8bbe004a645c4f30856322a21ec429087910fe214843e888310a42204ce3809e338a1b2c04f06c9333e2198cce959310c45644cad871e32b23ddc4e10f7533be0bf8ca68ba316fc2e84c6f82ca31ba638c04d18e132462178c90845b013c1164c8f8306323a151c50d054531b62e08c6c98b705ac62d40c5807203120a2c04d0289051e0268146829301340a4414d809a0532178c04f05e10bbe02782ee85db013c176414b809a052a13ac5c104e9021e01b8086824710d409142c388660b0a063c039018d024e024809288d710c423540cb8072032a06dc04b01b5032601c80c8819b00e4066444f885e113a229c42f08a511a6218846888cf10c4233446588621192099c03b02650b4e01e82d285a300f416842d5807a0b5216bc03d05ad09b62e0826c84df170413742718b8209c2139c5c104e51146217845088ab10bc22a45d78b7e175a2eac5bf0ba932ae01d8caa889b13742264cc189c6)) (q (ReplayFast.packedGroup 6 0x24c40f382430479284e09a849b1c96286426984d7142a28441e7846d08ee116c5094e4b899e3502724c293052e34444d74e4786361002722c6c70c9608f270ec3151c39390e10e8daa9c83019c0a2802701b538fe2bb844e837f062c0df807a9c7b12dc1bc4e3b889204ca71cc4e30a4119f633e838a9c6f1304265837c989b12c426081a280ff05d4626407d80fe01f4266445d88ba0da41774e3583de00b26c6c1191b1938ce282832509c21332687c5c11a1d38c667981e71a3d38be2a2854d0b6d0f1e1ea8599078e0f4a716c16f055e0682616cd71014e30b20e4c5f70c12023400480ce8383072426081c0888b13942224e2b8a8e175a714c4ef069d389e0be86cc9c4b03cc30a86009aa30bf415c835d1aa1364606e8d909c47091c70380ce9c43064c2664e0f8572383a70fc11702752a4601a82fd0bd916be18680688b5701bc54841ab8b5616bc05641a1834212e40d54c2d985a033a70ec4490929386e22f81489c2303ec7084007800e04ca70cc34b010d385e15d830905a138561a283929c270c4c1fc4e1180da020a707c2f705b938360bb80689c17037c0b180cf1c130924703c6570c2138160358095011937fe24384dd0a3d37f603880869aa30f0c16e4d2b82e23162640c31707fd31ae0398590802f005c00e8068802b005400d806898b70c5c1c94b2f819231ac0564b0f8b32165c1784665808e0ae4332420f841e04ca552c07500ee1332169c44905a52a4e0da808a95230d7c04646078062181a53ec03700d10db61b3836d09990dbe1b7837109990f061e080d094f7029410180be915f05544574447888e088a2f4c5e90cae091253cc397072613841ab4a7780de022a10ec21d019929462be857b026522e627685431aa122de043882680f301e46434827898a209a3fac7f515222a941028a7a904f06a441381a6916b080407180be9167037405180ce915f08cc12246078bda181c0604833807600dc0d44827885e10d46bd47ff8152031a3fac7f514fa07fc53c47f58402080c54947ef80e21fae1a380868fcf150c612409380e2024a3e1c60f01a11e762318ad08ef313446404463885e10c423146f981a21a241f9446388c61be42398475115d1dc604a85ec8ec317dc045444b885e10d4225474d8e9a294423a8a588e9b11c42398a528df72b4456385a115511be62178431116a11c445846f784ca1b7e25684048d1710bc21982d48cd7077c0bb851e88c710bc21888b3117211bc45b446186220d141cc444b82de04ca222c57b0bad0ff627a85830bb90f3e2bf8d2a8547107c20b89b8844326dc20d89be84370c3c22540038086000c58440b5896212e40e34053840601460648b04800f13a46174003816a011c595821b07962cbc1518221160a000c5938c1b05760b342bf844507fa2cca001c221160a0a8c0238b2b04360f2c59780b5008a2c5c1d686f900061d84025806918ba059458f82031621000e1d680070006014402981f90afa030c303866b05960cbc2088b3084430a8c0238b2b04360f2c59780b5008a2c5c0658221043a15e42bf8b11163e0b3459383cf1666112e0b586de879f168421c8832859b0aec16a42a3808e2cac10d83cb165e0ee40228b1700ce0b8c187830b061231540a48b33165a2c9c5888027084a10e415183ad018e2c12151c00700a2014c1f982cd0cd61a2a10dc0b5008a2c5c0238b2b18b62ccc1518b2f0436019c18480db164e009c0548149160a0f3c1d687ff0fd60f943f7421b85462cbc0238b2b008a2c5c62d8b3301b602d40238b2b0052009c05482f1160a0f3c1fe857f05aa2c9c1d687ff0fea168421c8b1f04362c421fec0b5008a2c5c3198b1f0b421ffc3bc83ad04062c9c588844b05a90f3e0238b2b008a2c5c230853f0af2306c2bb8dfd164e2c441d684390fe90a8e0238b2b008a2c5c62d8b33016a0c3406d83fd015215e460d85af0aee2c145938b1f04462c4410184390ee102d60228b17008e2cac53b8a7505460f2c18680db005202d423182f08547011458b83cf02d205ac2dd8b1f165e2ccc2d08167021e2c943ce82970536209c3e1874d083a0a8c3f343cf94ea29dc0238b2b008a2c5c37d8b1f079e036c01380b508c605221e7c045162e011c5958a7714ea0f3c0908149020e37fc1718b0f0c660abc1088c5d16422c1407e86f68df7011458b8047165629dc53a86fb0292009c09083cf01b51bee5978045162e011c595804b14ee29d422f84631bfe2ccc05a85a101b61bec1718068879f0f3c1e8855c9c0705a40a44e018152036a6ffc45f08c616ca5dac1b5176911a60b3817508d137f6099822302e2119a6fdc1f3031a09b26fcc46b19ea11926fbc45502e230ba6fac4ef035137062b18dc09be7012c02481149b7736ec42b4df18b1e1772682c325071e34126f7c5751ab135162fe861a8a4f0a246a245258a4e12c429242db88560b6a6f6c5c519a6168a6f5c67f0db937a6175859b07a5379e23985149bcb13a40d34de388ea168a630c43118c1378614884ed0ba9377e2ee84a704bd0ea6323869b0d9208241d485a69bbb169434d86be9bb71aac34a4dd98cf61ab20fec1fd0bdd375e0f385ee9bab11e42dc4dd384820f7c2db4dd189d635026e7c46d039a145a6e6cc9102320512640c4f50b0611d464085dc9b87021c0d448cd89a6370c2e585c504fa) (q (ReplayFast.packedGroup 6 0x27c355869b03d21d8473185a305fe039c12284210caa19cc1c54eb988ea10a42c185650de61bc4355869b074e1b2275bc0910a1a1a8426581c69893137c2ea459f88ee147a256c39f017a15940f480eb04f2167c20284ad095231241324eb58982069a6bacd750b893ace23886ca9a2b138c0d348a7910e35344534b51818a2d422f8c6910bc634546fb459f83d2159434986990d2e1a14323866307660824132859f095617c2758c27d0b91174613d85d09cab05fc72a4eaf97e62fdc2d08bdc9d5b0bac2cd85091bf13aae1d486e29d5311b423b86d913953a9e04881c09d4b248c49e81eb1d470e7c29e4ea18a02177274fc6dd09220ff26dfcdbf0db93a764568e9b9a16229274cc65d1d3114f66bf853d0d92198c74cc6f11bbd393664a8e4d0ddd35fe2558d7e9d2f396c3774e9589ea33f2749c40b180917462e88c269d2326fc747c42113513a365f98bed075a2d526bdc5071af53a2e18984009d130c3c1ea43a387ae0f541d182ee8fbb10843ee4e87817a21da742c0bd019a2d9a741c94f14d6265a740c92314d6255a73fc38f064a0d4a73ec9d31a16272a73dc39f0d22178c6ed84051a2a278a174c2e91bf139762b289231396255c34a81e70852162472e4dd78b12375a69cc4ed117234e273cc31305ad004e00980d09cef00f401d84549cdf04640d24d43826a2b2236ac42b1a850ebe1f185871cde0eba1bdc13106f61b545374e758b92192632486e89ce711dc1e74d5d833202ba31bc6dd0d1e376c1cf86e30d0a1b9433c86371ab939ae0f5856b073a39aa738c3050bd539be23682c5185d39b62cb84649cd7165462543a78b460e9c3b0426398821a3c1cf80eb04c539a6026804f08d5161609d862f0c1d13ce30b80f0875316240f383a888b713cc239858508b5399e3558e62817f029405f43b5806200d41da4e6588e616142d241f7805200ac0fb40138026183a2c3c5650b0d098e20284ad04c52d2e2b28b4a9c9b15947264e6385921d8237bc68f18821bda5b0c33116c11b5616280bb0769161e2c386d49cc334d472fc65d080a349625486c8992305fc72f8c9118de068a31bc0fb076906de31b86a9036e145c09a8d249c9b10ac2c28e5a9a9711b41e74b8d83de2e3269ac6930d321b2433184ab04cd0ea62b283a885a30c4c1684b8d830239325a2c03b006e06821aac32506a929be2bf8d3494d716246a5431f863e0cd2139c18303da0a1c1394a6794de299c2388a6a94db11d45364ae7968a2e3407d8ae69bb70e7c6ed46a389a21a8a6edc3210809370e55280868353370c03981a8869f12c425f834e887715bc2688475073e0b24190843b1bb610125c8c59708cd0af615e82d08d03016c340838a861315dc23c8cf9089e114c18482bb09ce0b425a5c58707c6169a576cb4b172203ec57642e9809e0ba4016467f8cfe1aea72fc1a71bfa07026fbc39f080932460d38dfd1a75125e6fb8497185d051e64881469cbb1b4c72dc39f0d8d1a8628686a09cb315f46a94d4f88ea158c2688dbd07fa07343798d4f0345395e0f084e30a45372e29f8dca9a0f06046834e558a0e075c271851f034611b4729c1251c9d394625385dc9c9f135c2b4843c9c9b04ac0914e4b89c6060c0d14e4988ea35e66bc83fc9b7b13d426883fd08ea36f2327c1390c9e38ee23884fc9af705fc27184cc8d2b15c423a8e228a7713bc6fa8d7b034d12be280817d053212bc32f86950a76099a6eecddd0a2d30ee2768183187538d623a8d6d8536388c6b683fc99fb33f42ee4ca19b6e32846a44e2d88de13f2711c2430b121692674c5c119d131a62698c6893cf134c4f34d3189ce34c270ec5471a21199617a8664987b037c71142df85f60b7a4ecc58f18790a8e2bf89d884430a8c11048b7896622da6bfc4a31afd37c627a8df09c37012c0344dcd82e638b253dc0e314f516ae04c85aa878303841e0466b89c619aa6c1c0951b0536960708da4999716146654dc182e2387269ec1711c750d0e18c834288bb0c3c22e420f82de083a169c31505a5209e0b58e1a8ec313446e044fb8966209a16dc4fb05b51b2e2c586ca8d8b037436246c38b161b0a0e8c09703a218e63b086388007010400142cd86120b3268cc3130d1533de2bf8d18993b0c2467b436586160d92545c4b5151531be08c8c6e845b0c2411641cb8a1a02440e54c3d852e30f463c4c699a1a37c2509c1f11c69279e67e8df093b304c468c834b1be91a9e0eb8d3c8ba3198c37485c889431a9c50c84d3142a078425085d1135e1fb44ec89e70936163c4b749e785260a64472850702fe070a4ecc1eb12dd1fb613e888e8ba31a9c50c84d3142a136c4ec85d1142210bc2e081831c66279c2108a048d4f174463d8a108ba313644ec84d1142a28140f087bb0842279a250c4a11432174450884d11c9628522e8c4a118f62862250c5d112dd126e24d84a11af9174626b8a1109a6285426785d11426285c24385771c7e2aac6e645d1899e1fc43f6829b052e23944d78e490b8206242ac85d11432134c26d8a1513b2141c64e45d1824207d42ad85470312170426787f10fda0a142eb85d1193e285407b84d1005a102450882cf064e1a9c63482c2942725bc2c7849b14261772725c4cf1a82078414885d518a2284411184d90d8231344ec83470a45284e09a896f0de61bc4652864d1426) (ReplayFast.packedGroup 6 0x170c04282310aca160c4c1839f084225a420f897b1a122454435840b017a3484371868507660f7c0fd89910daa079468841fb8d3635342cd850905d6192c235846d07aa36342d287ff167a29fc0fd86c8825f090c6b0408588f608c413582851bf617042ce84f909da060c6888c371c3a07942ad81f50bae0b0c042840909da175c0748183106616246988125025e11143a088f70842107c19480f711be0b3c477412f8b12159437886ef0c8e12a449e8899048602f4105408589da175c41988b9054607546988c35025e02141a6834b067e001c285849700c20c3c6b142c389da08c4142859d09f238742eb8d110ab6079461b8dfb0c9e102427685d701d2060c41985890aca14ec042834b067e1a444b084450bb623dc210841f0586237c17288ee92c315943778eb9095228d2348c901146e111425486ee8c9f30dc0ea8c8f044604240e044a98d220e7c20284a91cb5176e2c484450e8203d4016447b84620a2413542cf859e00b218ec4291a3e342a135c961046227e418e826b08f603a461b447b8aca101c2c48e7b0dde11144608e851b7509ae18e89f912c20e7c2c4856504d611ec2058c0515960a6c4608dbb1202134c718447b8b12241414d8445156e3a0c378426b8b1225844fc831d08f6296421782310aca344461b85c101d209ac719898e88f7102c1cf85890aca193c23d829b088a2ad437886ef14d6178c2ed4a59863a27e44b0894f120a079c14d8e4d18da2972327c94f120a295c0f3844508523a5a18ec9610b1208c42b2840b0c9e2b2c52c842f09d20c7252cc28304610c760c4839f0b82327c63b80e903ca1b2434986e30842101424f831d0b8a133428689fc8c9f2584205823113f20e7c2c4856505062b2c64f8c77018a07945b386c90dc63a7432780bd129d27e66848230931f10842f8898f11bd0b3e16782e50585263e377844492c308c420588991a123a1449e4779929e3b2c4a546c3807a00dc1ab467f8b36350a327cd210bb7342c4a4447b9b76241447f88c108f610a4121827f1d5511ee4828d0b11fd111614d8ea088770784725437b83aa3b1a151c4ed156108c632782310bb6160c23d8983132621ac2568915051e10ec4c784e5088a10241bd8299118e05fc151437b8b0612b448a839f0aca0ff437886ef0d0a1a4432d86df03ca0dea21dc47b0462260c435864f132603ac27a84d10ef211d421d8299083e2584463842112f625a43258091064a26443508c4506fe0b6428a867f0d8511ee2c182310bb6159414b847b04ee0a3c1d48ea488f7176c628847a8d9b09e41d4447b846207ac23d829707fa3ae437784f50b06193c2b28a351cb612ac36680eb0d6911ee3278231146e0a5c0f585db0b7e2b24217857b09ca393452c8421083e27e451485090c96166c6a682eb08f637e4235802b1b1a047c62f84549593193c2b282310b0628dc529839f03d610a436486930cba0a5c36f88a895670dfc19b43a984860a5c0f585831d3235fc1d44ab183aa324235ac8a9114a19ae75c83fc8c9f16742ed84f989be350414881e1056a095422dc16f189a19aa1c7c39f073a287a16bc939083e24f2118c2d7139a13e44ab8231053623442ed8565137e0e3c4e7847308b61afc21089a90a1a02442c384cb064a071c4d081cd09aa145a2c3c50d085716fc69c438f89be076c283842b0a460e3c747445b88e61624358869b08b608cc2d2442b89be076c283851f0a463b3418c809107250b5e4ab82310536234416b89a90c96088216bc421137d08c64ab85890aca0b5c4e783fd0de61bc43778ca50d36161c4e6842b1cca116c1188e5b137d161e1fe86f10b0e255c2c485db0aca166c4df8421135214246a682eb0c9611b423588d11bf236346b68d790242248c120857d051e0892325c0911d9d161e34d85650b3a0fec4dc839d07c6161c559846d08ea3a041e789ca85af255c2c485db0aca137c6a089230486079c4df839f04420b5c4e6842b0c8a391421088d1026a26a40ed8ea685af176c26f8d41137e0e7c491859b084226a46a68d0508fe11dc4d082d713961ad41648ab08c8b255c26f8d411246079c12185890aca04e4327823d1396192c628864504ee3a1c10446b592ae079c12185890aca375c72286a5026a3aa456445db9d261ad42b28297132e260c1cf82990842231c20f85db12d23a444bd80910dca1b8c36e8ecf0d521a3c4c886d504ba37dc6ed849f063a2584350838f06fe379c4c94e919d6221aa35ac22112ae3a4c14d88d113a616242b289bf1d220e7c2ed80911d9e273421586b5139e134c23985c50dc61a6c2c9822f0b491ad628681db195a071c4d0817b0642136c35a8c529d9f14346a682eb188a38dc1ba8325038e0c640ed8398996f0a5465b84fc9ce7274c6908e7d1ce6248a766c1c102d632ea2cfc4dd0b3d3b2e27a8c689d9331540e14ec782fe3712762c5050a451b7e07586df04cd3b0e4df81eb130531b62de841f1a0a28b21d3c56508ea0e9a144c28918da12e42934ec188da388a31acd4b09f906e631a81b89d7f05ac0a546c78d8e1b2437786e31ae9229e23688a69d7b07843dd407d80fa03e275dc431091e2b421d7c39d075d39260f4820c8d6f076c35b4d7d853214040be8d7c8bdf15941ce83e30bde208a339c6730ca91de623a85830aca0ff47248dbd0ef21bcc3788eb902be)))) (q (q (ReplayFast.packedGroup 6 0x16241fe85dd088a242c1618909083611dc6a688f482530cfc11f820b02520dec1038417128d081e274812902fe07540d18125067e08fc10582970b1207ac121820708fe13e2103c5670c8e1a6c10385a704f20fa444844f98de23a642ee827909fe222a256cd4d144d128e23f89f6880711141d4c41711f90cfe1d4827d0ac208fc14b858903d6100c19f8c530db61b7420e841b0922111444e8885112610dc42a4403895a100c1d4827d0ac208fc14b858903d614ec13584a309f2227c44683e9073a168c449846d079e226c238889d083a3414442453b882e220227cc417047d12fe20b889e895b0ea413d827d097e08fa251c6d30da2178c2488d74885b141469944038ac20e9e14b8eca81df038437c40ed879e373c6e240138de21a6c32686ef052e16240f5825b01d60eec07780ed11221c9c39182431cb62d2c2168012867f314c13584030dba124462083a684cf09f4446423f810a082c50c888f04fa0ea209bc5671c45004e2c4823d047e169c09b80e10025082e105833f094613e414b83fd0dde196c09481eb01d6105c12d826104ce239413c817b03aa13b44988d4f1d8e2842251c297067e0ff4378869b041604a46288e5909590cfe1058129067e128c27cc417111d128e14b80eb04b6105c50a84df1a8224c4472827905422faa19fc20b02520a5c4468a0b09be3504497824304f2359a105c20b010a0fa42b28589052e0ff4378869b0b4e090c2d1847308da1a140f5866b082e107419f83cf010a28f44f98d4d0836288219fc941127e24ac276857b067e353449b420b810a105c094820b010a227c62481e108121eec20e88848417396404283e902520a5c2c481eb0946082c4a184f908123122105c0eb041513e60f087bb083a24aa25fc41710b912b65038695125d129e2b18de289470a5c2c481eb0486159c13c85a70d363a62105c565073e082a23dc223059e315209ec4e303c204f40d0420982fe068a09ecd6f034504a613b813d07520a44094841708f504a613b829703d6162409e8e990d3619343238d7d0486159c7118209040e08fc11e85a702ae0f9409486110d8911fe04882a103aa143469d4129822e04a223dc28d128d11960bf850703ae070a21dc2a103850eee4a380eb10c904f6146813c875316241dd413d85220ea413b8589027a24d41ddc56104bd04f62b383ba825318c4314813d199604a221bc2a10c950eee13b8589052e07ac29e8e990d36193432383a90486388c10485a7047e028c06e830707761be21d7c4e315550ea6146829104ee159414b858903d63a8c2b283af0752251a1d7c58904bd0b0e28083ae84bf07ac14b849b0b8e097c16143e3896e12fc28f43af89fe23821d3ce5104cd0e3e23f859b0a060b8c232425b8a02389a097c1831bc90216097898304b621ac72c8915025e02142c184ad053e255a19fc565075d096e0978997010a0a4c2b2858313060a8c14f82a112ae231c28085dd0dde178c2f8825b0b9104c634d8565085204c2161c49b19f90a8e1cf826a84bf1b742538c4118f108c60e68e530345082e69a8e5f0dbd079626b85cc82630e9c364412f825e0a7c042412f8262162404282930aca079409781eb09da3504150820b0d9a08c2105c0850526215c35a820b1af904be0f28131010a0a4c4e783fd0de61bc4355864704be04bc4df8d4118a23972097c8770aca09dc147812f1245097e2b284e509d6272c4d084750db108c60f5893d11820e7c0758e610529082e13b8c5083cb04c426f8d410b12021414985650b3a0a8415184450de21a6c10583fb071e08c40f283e3158a097c740420b8b1204c426f8d41010a0a8415184450dde196c378869b0c9a0b0c10581eb1afa0a5413c80eb1279082e26f8d410aca248c760820a85870214149856510ee226442f81eb1c9a10844538e228547234442b86cd118108c644a885f04862d2a105c4df1a821624042829311a2248c322824303ce273433f823c83cb24e436689b88263021414f81e50b12021414985650462274c19f8a6103d61de41fe8eb904161bc452b869b051a04c41e7846d1af2168c12083df18ae02bc6e5855b0ffe0f5a118c565010a0a4c2c481e5046207ac15141e5810a0a7c0f28589010a159421b89d3058632d221bc39f052609ac0f582a1086e128a0f2ca3b03ca021423d829d0b12159447b8899146a111437785e30b92348413b893d026210ea0f2c08508f60a7451d858903ca23da24ecc7d1a1511ee24e8589137e28ec761847a864f126c19344a390ee23444e584450de61bbc65285e31a4239cc4918635139912761508084892f02f413c820884bf05f40f585890aca0e74364865d052a097c07e85ee88f723dc44c827d1af910de21b844511a2241442b81eb04fa14f221bc43708521bc437786c90bc607ac73e433f93a61b34456432799fa129c2e641e583ca342a175c4e30a3d0b3e281859e858707ac2c480850526159451d839f1c9a29741508905088a1bc4364842914ae11dc6a685bc85473b2c135839f146d09ae363849d094636fc2e242319d96273a105c59d07f60214149856514c228b41fe839d07c61bc456286c883f713d44f341e598fa1112042c085046207944cb82851bf61e443c7859d1306107c4bd84ed1a2230dc70e854f0ab607d407b85d7005a1024210832712d230e4667840083cb) (ReplayFast.packedGroup 6 0x9cc0c185c1035204ac21089fb01ea03dc643842c8887127453188b9088512766848293088610c42178a5b19da2952221ca390306170471983fd884227ea1f6c58f13290ea608982251c8608aa131c27d04c5049e0098978800b05640e7863d0c4e17ac0028126858f09f42e3426b89c61a9a117c4d71ae6342a0dccbcf08722e8a0c9c9670026269a089c113032609ac0dc8013058e08bc1fe83ed118a160c042841d0752259c21b898687db0ff40c982c70372004c089856510d108be0c981b9002608bc1f6844308422592221c1930372004c117897907db064c0dc8013083e108c4b3422f88fe08bc0c981130836021218ec4430ca21892117c35b03260b1c0dc81130b0609ac0fc855f07da0a644768417073e342c18e86e50dc61b7412e86ab0d521a6c2488659045e235c75e88f087db0fb4476856511250fb624e8d0b094a140436e868f1bee03ac42942c78326044c1f681930afa1acc0dcc57d03720b1c1fe89c91a4623f21fec11307da064a163c11303260b1c1f6c41701090b1e3278113032615e42a282c70b9a02141108693071710744d342c784d618dc13581930372135c2af86b10d363acc66585410466325a117c4d70b0613d423a86d50ec2145c28a84a707fa393c2d282c702b2027c1f6822f071619cc12246d59cc62a64678449d8b0612742ee41b98c9e044c0c9826b0af215f42a280850442107420b89a713921a4c0dc46d38922326a1cdc29b19f90ba614d8c988373160c26b8dad0dba0ea42488c9b130d044e0c9826b0af215f42a28113083a105c20d8a0f13ca27fc3498a0912da004c4d68d230736238a089c1930daa151c0dc896d0f161e243698951083e0a7c140896b0cb6340c6fd80f501ee00b417286c9022638da0dcc2e9037209ac24e8c9a85d31bc447241b98de215f4507857d032625dc00989b5050223ac14d85011006200413585470a7e108420f89e914060a7c32d8d031bf603d407b817b09820ba40168a1d05ca06e40448e368de3064c378801308fe1b4a378cd23135a108423f89a28db726bc36ac01312dd1b4e4b6842112c51b1e4e486b380262632325c3e9010918de3718d0a8a83255469188c48a770b941b94239802621ca0c9c1930836105c20e864b04d6342c36e84910af215144fa8a250d26291c64a898b0d8e1b4a0c9c64b0af2064c455827d0c9e27420c9c5790472192c13584d70a760a340f084e10abe064c0d3817b030605fc4e886b31205064e2bc82390c9614ec50b828d0c6e150c2a081931c6627ec2108a388c6f078427081a31c9605fc4e888ab0aca240a29dc26b0c96135c11c85790abe285c4f082c90c6e078436a84ad0b8e11b437286ab0cf214ec09286c1189a02045598e388dab15e436a864b115609f44e88d231206326c4ca46378af2285c13589e10592192c26b855f19ca22ac31b8a388db3232414b88d28dab1bbc2f1826b1a16192a369cc9b11f51b362718c4d0a451b262a2853f07b9192e2bc857d14c6105c5274239847215e436488fb0c960a6c4c5464b847215e4325898b0af208e4525855f1d951b2611c85791496192c2af86c71d96262a363c6c71a46271a363c29713151ad614b89948cff326c4bf464b847215e42be8a4e847315e411c841714bd08e62bc864b04d6135c2af8545082e108420f89fb142e28ac1cf86931a16296c372858b192e329418e8c8b04722652325c5790afa105c53145f185363b2a16dc46f05b515fe14681a0895b12b454c85c687c30f845ea426b8af215fc33f89990af215fc33f8a1b0c96157c2f889d503d629041cf858f052e09aa2f8c57f0cfe15e4520867f0afe15e469189070502286c325855f0a8e0a7c13780e90be21bbc64d425f8b1e097a33fc67f0afe25c4009864f13611a6607486588d2b134c6d646939a9a391c6f446599bb631d467845658a0205f414c827d0cb21592348c0e904e519fe33f829f1a1219fe042857f0cfe105c009857f130919fe20b89c08cd71ffc057465b850209ba325c57f0af215f4534864b0c9f0a7c684464b9336004c4eb464590ea004c434447388e611bc534463583c2121c292462d86e618a618682f08c1b078468a45ef863238322e6c5cd1385176e03485d7861a0c5c1ba45cd882e27320ddc167023e06ec0a245a78c1a18b46cd45a397aa2d1c1d68bce8b3f0624689445b9c9e2a6468541df83be116a2c4c42f1d7515962b58eb086f70a341bd453b8ade34da27cc4e11cfd12b62b786d889570a2c61d420f89be350208ec11d041d128e62c806900920dd2222c24d088908260ea820888ef1a4c34c86c90cc612ac132444582e202ba1d4c3a91a15100e2728e76877711dc22843a988e20ea20dcc139037238ea1d4ccd30dc10e6e6858deb1c750cfe0f58cc28587028c6c0423f9416105c50a412982522982105c1810289081e27a851480270cfc11f820b0b1207ac00982c308060ea410386f30de210a42b18ca50d361b2471d839b0776168c1ef83e5082e29245138de913ed0eee2c4820b047e0cfc16183a90026081c20186f3194a38ec20b8a4908da27dc20d84ac85870cfc11f820b0945081e20b8a428253105c5264013867e08fc10585890252081c378869b0752096c00983bb079e11b43708417141d004e19f820b0b1207ac6be81f90ace09e400988a2840f0cfc11f820b052e)) (q (ReplayFast.packedGroup 6 0xdc01d81cb00260a3461886c10f7d072e01b803b092a0a343604131826200dc01d85408263072c28881310b86018c03284070f0e1d9a0e5c06300ca04c42e18cc11032108420f87e3101a103c0e5478783961e1a2bdc78f070e1e12098c8e102621f743e3413182621f743d04131852e04c221bc11319fd04c621b8131007200dc01d803d02fe1f742bd81d50f7220dc1468725034a1df405e84ef0faa0b241508b56900b00ec01e84e708a91f6627a85168f7300ec01e87d8886f10dc098803b007a1f643f94437886e342c3ee88008f5315a462947878f0e201440347878836107c40844378dba12443c48cc10ff60b1c481429589f21e3421087868263241c09888e10f5a004c3c4413191c204c413b857a826310dc4838561006e00ec098817f198207543df81a5052a13bc27486e50f52399c3dc4131886e241c2b08583006e00ec009817f198215ec0ea8799051a069414a875509d21b9437181e90f261aac0984907886e1ff42b58cc10af6238424a82770f820a5436e8491058e1e6a2a0c17f09de150221bc7dd086d240e47087ac899700e401b803d15ae2d845ae44379002212c2658d23086e018c12a877d007232bc5a64805882e201247dc7e50842206a475c4dd08a919be337835691c710a465c48e1850615ea3eec29111c11f662bb8d168d4300e401d8cbe8cdf0c941cb44cb8f42004c3e344a78f72100c3e3445388da114c3f944378f421df4121884a83970a8421b866f0396132c25383990d411d9e3ee8811083a1f623aec75d08421d9a3eec4170fb915ee0ea8b44880715ec20148e182fe13b4419405b8572016c33a8d8905b91dc601780410ee1235e6388d3b0289234e06681131b55232632e888e847308e445d48ab84062d4a453c87710eb105c43a48a3803a032244fc3c301a1220601b8880913b12cc2a182b118491ad612c886680ab015402b86b48a370c6428d46b58d6a034244dc2b905b916162c280ce8d6b183c33382dc82bb05840b1815d0d6a2a6a448c2fb0bd91ad626284b3151e1ad4225488b810a24c242ac0a701dd202e55d880b1a32152c25d84c30aae10bc16683d306e62afc5618ac706ba2152440c43508660124038802d0aae15640868109017121966e081a490af1d34076480b90ae2aea161c0dd05851d0625d84b30e820acc28f47038fea1c0a378c6f11015215e188868a8a3710bc218851b158102c656880b1158521561de842513d9214e04c8d7090531b1403580950c1e17f4046422f8ad208ba412c825077a0efc5414825957a0f0c54247e79a8a03ca3d8c54b0aae012c02783d88e5b08ec39646b3855e1aca0e8c1b303a11e2e1a384108e9b10bc218874c8c5f037c11b813b049218bc32a4779868e10221f9c3f30c960fd23b0c4bb098a10c421a810b0212071c0a6474182ee16c4349413b82aa08dc09d472782e2068a21dc4bb098a10ea37cc4b30fcd1bd6127844b03451bc65688a9708ae2afa375c017018d1b7e5688abb08722a5236ac0f501ee321a256c56f09591b0e0ba8366895b135c25646b5842a069a359c54b0a8616da058c513154101e605880788d63152c21784310a86123c0b585b70d4f0c6c2494697862e0e5a349c31906cd19ce25c84c10a3d198e5ad8b4703662c12330c31700d1197604280ec8cb712c471e448b8916123403446598c6e1ed231ecb2d06c6302a31bc4170f610dde282804f00920c941bb447d88fa39b2313c27f1a42192410645c7807634aa2d7c30d1b160f2c01482ec8afb15f420d841f146d15f65148417144515e6025804f07b915060ea81a486470b24191453d810e138c55244ab86c2360a254c04f0b5d129e26584b90d85127e0f6865a892b292c20b80ec8677140419d442b853e12aa1cec2971cd50c8e05e8b5c81db03b451c41db873a163429e40ed932a163c07689d1052e07ac50b839f0646298c0ed86971156396407586df129a101432e85731a490fb636e85ca866f198c37485ca86670cdc24f833286cf10c42178494864722ac1b3832312050d9e07689d10aca285a19dc6eb067614bc614433b8bba14a437542c7852e37c20edc0ed13a21ad40ed8a5f0dea0fb463f429589a6171a132c58f1bbd076e37380ed13a20a5451c81db14aa31ec531837b129a07a413d856d1842198407689d1094e09920edc29503b6141c16384b709961adc55583190856298c1078de10522354c19d81a3088e0e4c1b381c488570a5437386ad09ae39542b48ce4858f0a5428386e701da27442158a631156135c2b482c6852b240c51c80ed13a226543308295094f03ac45544a5822636340a2816904490ff60f9818d04e903b61fe8a5501da30fc531449d8ae602f4106444389b633ca076c8ab132a28e4076894d04fe15b42e486dd0922108464d89fb08fe240a1fec28301da25342b88183132a079c2c7829f147209c407483231206326c37784a9142d0c8e51c847f07f908c614f826c81db06a452a8e5901d906a6143827303da361c53740ed947206a453180ed13c213bc52f827301d20a1c0c185c10ad2342c37286dd08861aac3478405094a0c8c4fd8c6114b611bc11886bc81db39640d48a5f09aa342414982870306298c6918903132a14047658c9b0ad21bcc52a86a901d9110e36e84910352297c68482930a6631fa0d4c82909c60a1c41284431472) (q (ReplayFast.packedGroup 6 0xee2c1805d03fa1efc3ba83db04f21c7a01cc0190806160c01b81fd03960a4401c84a70ede0f6c13c871a8073018c02e80650032100c2ce84990b0607f428080390ac6134423a8dbd0a2e377414c86bf0eb219b41d5843c806f396400cc1fd039600e401d8019099e1e843e3817d00260c242a0884a8033072c3be81cb0032212c2b3805d109207f401d803d09fa20dc27484ff08a1006600c8039007600dc1538b40806f072c02e87b9106e15c442484d1037200640fe8501006e00ec3d0858f19360f6c37987c70d561aa414182c90882146457083310fa90a9e156801903fa072c01d820108a60a9c3d0829b17590ab60dc801900762e8a0dcc019039607f428081cd168a09dc14187250f8e0a640be81e907b6328c294864309f2083200cc1cb03fa00e400c81cd168a0a0c14687250f8e1df414c8801017a0a945ad413181f62e3a00cc45503fa14040e58039007600643be84cf049e1e843e380af02fa09dc4ec401988aa072c02e884903fa04c400c80630f7220dc26881b902f605f43e38283106605143d084b119361bcc65286a91c5a1f64421846d172106e60e5805d109211543dc883709a200e401e81b909be1aec3ec843916be08141018bed055a2f820dcc1cb00ba212422a87b9106e13440fe8501007200ec01e8b47168a06e410282830a2e1f1c35d8299194511560e5845510950c2618481fc88ab072c02e884903fa115441b84cb1b79115602e81cb109207f401d803d09d233dc22a84510efa157c27fc46d1ada1e8227ec567039638d43d044df8396137c0fe44f9817a200226fc6d30f41132e14d87a088a700e401d8ba7040a2d321edc1e91af90c2628081cb099e1e844ec87c680bb00dc01d86c103960a44271830900ba212a184c1cb006e00ec18486b90f8d0c262c1827703fa072c6be81e9051a1df20fec1fd0262072c72c874e83fb072c098874f0e5207f43a484df06120f6c37f430982621ca401c84530e6a0c245aa44538262072c148874e83fb04c40fe873487b704c413b82791066060c39743bb85222d120fec1310e5204c40e5874f08061d0c26884f50a2215c401c80370076018c0328291034207341d3874b093207f42c184751bba0eae0ff88aa874f15d46a941fd8262072c3a784030e8613442888571085200e401d803d00c601943a584990b0611d4351843d167e2ebc35283ab03f90c2605e86fe852b09ec19d41cb86120a541dd81cb02620f6c39783a70e550f6e18484528777157c2b58569100a1fca184c295059300dc01d8183050637d214ac4cb052a0b24149829b0f121e1461b86990f190b2616481cb07760c243c2879b1d3e33c2184c2c906123b2c0e543bb85920c240e584f518d21e22184c5610ad61ff2164c4cb099e0eec1ed856d0396134c01d8db9192e3b2c36e87970f1212441848c7f0f2614cc16486870e090eee0e587cb07761e1214ac131052a1cfa265c1cb0262114c39887350e5e33c436e84910995114e0e584530f5a1e042b585f088a7072c2698299067609f438781cb09ea15ac634870487b7072c3aa875f077715ac765433b85320cea14ac1cb09ea04c41ed83bb039613d41ed829508a604c40e5872f09970b1c39544538396134c27a838707b6114c67886e50d5214640e68037007615fc0e584d309ea0e1c1ed829508a633c437286a90a32073403285110732170c27c875908221c2405e84ca89f3072c269803700760a6419d82770341114e098873519361e221edc4d3007600f437986ef0d52178c34a87cb070e314c3d485150abe114a14ac131052a072c27a8c9b09a600dc01d87850f1215ec67886e50d5214640e6828303410eee3988c9b0f090a5620b873a83971d9c39980370076072c13b86c083970a5427c83db0a020eec0e584db19fa163c3c444f98ada1d7a1edc3bb039604c4394856d09c6136c01b803b0d72078466a872f034a07a466c43bb89c6072c26d8131006e00ec1dd82990e5209ec6db81e10dba06943478c4102f61bfc367873a877704c401b803b07761ae439743bb85360f6c3c041cb852a072c3b387cb006e00f427c83bb09fa0a641ed85c489fb04c435043db806e00ec35c43bb89c604c401d803d07b6135c39a87f308a20eec23687f9192a1bcc65284fd0f110f6e01b803d09f21d742b683db1a1a13fa1edc5c30b060f6a23ec50308f91d9e14a87fa8e8f060c41943db89c601741ed41cb83961cce1468732867705f419d4733806e00ec36041cb807200ec1468799015e093c0e546a18e66108439d45c58f5610843d743db806e00f43e884f911f50a561ed85c5052a170c271805c89ff04c401b803d1d42177439884ff09f21cca14ac131006e00ec395879b0a02160c14a85dd05321ae43c04295806e00f437785e319e20a543c245c587b61e622c9c2991a91150613b8746899f00e401d8113050230c21ddc03b007a0eea1edc0370076133c1ed85411036004c35c87ae8a83105c32e44cf8a82163c2b581310e922064350877487b716742a08063026200640a2856b0b86331c02e84cf07b60e7c2e286dd0922326c39481e70b250f6e2b581310e760f6c40b459380c604c400c81450b1e1b8c2c988e30842107c3c387670fca203c756883e8f0f04c400c87e3101a3ab441d4767807a1134663882e8d430a6c0f382a28a831a840e5c1130072) (ReplayFast.packedGroup 6 0x119a090c1210291139e44a841f113113961ba89ea89b3163c2c5858d12f9079e0f481e689a30a646d744cb9be601a224cc17d13b1079e0f3895688d701340b5806888cf024465d42ef83d20e7c07586f705dd113e60e840885af0b5c1c3c417083624da1c0c387070222221c1c8a911060e0c4434449853636ea223c54f04d9110e5c78b9b0a262e7a21fc0f91be5100e1b989ea87eb0a5c4b443b58b323a242d94017802e234414d8956802f0a6414b88c6802b005400b80f88767019c1fc433782c6037c04b82fb0c810cd6435841710d10cce08b84ca863f16644a9431584f20f6a16ac1f501ea09ba144c29f05110afe18a82bf05a903c603680ff01e108f614b829b1179073e04b8159036600060e780010c71082e0bf820a83df08940f7814482a700bc04d85ec801703841fa8689037100260a985a70bf6022c004800b0b0904d62cb824104a608f409a846b09fa119a18ec30b06d60e4a177c6830c8615cc05e84471ba60eca106c0e70bd107ee27985f8820b00bc01a8afb15d6168457b406385060e9c13b80330062018c146831d020a1c1c3ab856d03f633cc3718647080608320fdc1fb005e135c26987b705de1ef2082c3a7051a0c7413b81050e0215b473a8332820b0e9c146831d04ee00cc018810501d60c7c3b2856d0c4d0bbe75e8635089a121c1a082ee863f07a40f58752820b00bc01881050c3e1874311864718821ba41998d3f183e1d4a18ec277005e00cc01887230f8a1dec0f4831d020a187c323820d076a207218ec0eb1039018e14683a7063a0c7c2068062866715b421f431f90561da43d984430e29018e0fd83a7063a018c13b8333066a0cdc18f8499108d0cce0fd8035101600bc018857709d211241998c2f089e31540cd8ae514e22b5c57f845715fa2cbc36b82e105ca2c3a199c033066511260fd802f00660bbc199c33303362eca199c02f006600d4571844915f10bbe2748577185e113c1168c5503362bf4572845715fd018e13b81fb005e078427182ef066a113403184871bfe31540cd850515ca2bfc116845715f90bbe017803509b20c7c356866d0cf61b8c19982ef199a0dfc76287e8866b1c6426887b6863f0cd426c831f0ef5134641a876d088715b42218649087d0c7601980310fa61c2c3ad831d0f4d100e0f3877e866f100c6ec802f006a0cda19ac033006a135c19a449995323332220c487079d100e2688402887f00cc018827b1c91100e019803508de10fa0fdc1fb10290cde1c3833283f707ec38e431f806600d42b8844083f707ec420831f04ee314441684290932173472c8def1ab21dcc41e855f0fee0e7c19b868308061e5224cc1fb108209e472c8772863f07ec420831f0fee15bc41684e5076a17342b985270ee50ed6297852d005e00c407581050dee187218fc02f00620c7c082861f0d0a1fdc19bc39f07690c7e07480eb188e173218ec56d03d2189a0fdc81503f610843f042ef805e00d418f41fb805e00d417781fb0f9e136c18e881483f707ec75e883885df0bbc38e43358ad21102177c27f04fa1dcc32785cc83f707ec3e78335102907ee28881fb05de17320fdc035101617040fd8d970e8907ee0fd86f319361e520fdc1fb0ad20cdc41641fb8d560c942698035101600cc220882d09ce12643a281a90ee61c7413f8795053607ea19bc56d03521dca19ac51105de1734269802f006a0c8419a86770cf21a3c3728c530a5a15b420286910ee50bbe41c84d30b8a0cdc17745c584fa1c72177c2ef08fe1d1218ec3210b96320c19a42ef867e1e520a5c0df046a0c7203cc14b029a019c01582ee8033006403c45c380321b52245c019091512a600c84a88b3f00642ed44a38032128a216c019085915fe00c8e1a8af70064509407f803201fa2a0c019187114ce00c8ce88a53006467341d98032076228cc0190dd9145e00c86ae8a2b0064654432b80320caa194c019065113fe00c8c5c89fb006462c402d803200b2034c01900d113e617a805a89bf1b6414d829912b904de09b84030da1137600c8660899f037c067405d86060172265c1550c5d129e04286da893317042cf44478ae6111a1d8c0a50761125e17a889a807b0c3401e415182a2387a22ac1131a1d08960898224844f044c113445383c20a0c72542a38ad60a8a228c68b18bd111e0f48496887b15b42e844038ace375a1ddc5671c690b7e01a866482af055c16f417580320c6c0ba8068876f044c223400d81ba028c1e1800d0f850176212805c876303f445a4229822608a21d5c48118e50cc600c8c4e861300642f7400d8bfa199c046800d05b90bc6071820304890b2601780950bc10ab60aa8237054f092406ace0701a90a160d981b1177d08ae58d8b15035e2c8a0fec1d51a7607046378c4c8053009401480f88397044c0f8822a8373038406841b7876e14b41d8417b89da06840d3811b0265019600c807f0d5e16d2031c4dd090e38fa02ec0e5077e0fcc34486c4807b0f2c6c5802905e100ee11a88b280732ff4579833117f100de2b086bc803300641d38039006e1ddc14884ed1066060c3e0803b04f21c8201dc1fd00320e9c01c829109da20cc0c187c10532100c418805d092a1344260817b168a073401b87770a020f6c61385810b16197c0db883e8073006401c828509da1d1a01cc019006e00ec01c81cd0775))))) (q (q (q (ReplayFast.packedGroup 6 0x102c5b346438ada097c4ba462d84be2462131c56b04c60e7c4114575874e018c0944553882e271227cc9c5052e2622263c4d3067512ae11a8b4c80c70ac403144898aea10021a8c66306aa2f1c1a8840784062e8a1c0c8df06db108447b435791ba105c46f435599b606bc0d98b1686a32f1c3918349978e2dbc5a3803b17990cce5ad8af501f62e62098c131168d018e031829108150bc61d3840a8593105c46240f581ea1c6a020c0410591056e0ad82f0859b03746d142bf81ba190a032c28d0d050066024801880670c5c032400580660012147c70517fd018e157806282470d6c3a2406380c6391c20083170d9d018e1aa8063052218b418b840080c70a44091851107ee16641528063021a22043368dfd057e067c0ca828f0e2a1cec1a7846b0386024a147c69706d60db42a983dc80c70a94148833307ee1674031871508d608ac6098b6717ce2f5c5ce8b31180a2f1438e80e302be29dc11985fb0ca60922031c123054a0ccc1fb851108c20e6434b834906b637cc08a8a7d0796053c71b835718c2018c1668b6717ce2f5c5988c0f051e3022166c04700822ca2147c0e3012e13e2091c351059a048c14784071c8e0d562cc8acf0d7d0a3e091828f01990d46166812307720d44189868b080216641aa42cd8a220c5c166839886af12f4263837c859b048c18b83b90802166416683558b3a1ffc06680c703f2028439888d3150e2a9c06f80d102be381c12542cd9a320d5a091c123059a0e04244804902460d5419983f700d2044408683a70cc2101a244c12307020d6c1dc837507961d121c0c12309120e042558e470e4112ae74583508703048c19984ab070119860b8814a89570fdc255812306660d44088810d057e132a255c12306660e040918333065e304c5988b010e3e12aa244c123074e0b321c0cc130e3e0e02166ce470d9d048e1998511062e1c641528df3080201a435c8599059a0434047836b057e0f7433085450ab614a425c85b508d605c409142cd86661c6428886b9065e0d6c38f86da857f16643a185b509120afc166433382120cca2ebc46b03850cce19987470bae1002166c2cd07b91d1e28883331c8e1a5c36744a7894e03b2316ce470e290cce2ce862d020e042c3a380730506066c23f80f9004e3ab40a683328e8f18b4083835b1b0e0ee43a2cb0116ce2cc44148b808e8716642a28c1b07b918b608383a70e320fdc2ce8d8702161c5423583330b8e18b239fcbcd16de08d45e347198a221a5a25ac41d082e2372228c451083a105c4424451910e108444c435586aa366425a845086e70c941a7837286bb0d745e8414b96ce2f9c5eb8b81180a2e745d980a50406052a2a4c54b0a921c6239dc3251c511b6e36d8b308c5b304c5b38b31181e2f5c5c08097001910ce2198431098612ec316473593be107c4ed44e789ce162e20d858a8e6716341ed4731953e2a74469472f85aa127c064472b96062b4c07d8b0c8e53008c08f85908c7b274c13c894e8b4f169c31e471d8132027c58e47018e3a1c02392c09b013a2f4a391c15b02aa2e82390c511072a101a38fcb9d16ce03ec580471d96fa2f0c11b8be28e3703dc0f9802c8e3313bc0ca84cc8e2b102c367470f81f603f4578470b966e040456f470989de069a383cb8316de144c5be47058a26301a105c20b1b1a0692380cbd317862f8c5be800916591bfe5d08b4317822eec5b682030075002604b80df00111bde11d823717bd1bb65bc8b6d04662dca199c22b17662f9c5e283331701101e20386ce8db7360c58046d997ea2e7407f8b008daf355420646d580c20ffa369c54f01711b465a38b690a262d8a367cc1317ae144c60c46bf959a234a35cc31707310a16242806884570a1411586bf179511461a88da1064a0c4c22882bb06e508a606f86b882433154090822886af12cc26183568b8b37ec16a85c4831f063c01646bf836a2eda35ecd9506f11aee03083f88d7308dc00446618cc20d42357c06707fd1ab642f88ad04f621da355c8bb10f609ec4314285850a08aa352c4b3098a069a351ce29010d0e0e2588eb4870314441c18381070a21fa0cec19d1c4110d63518435169e080c5d446a3886a08040ff8b3a88e711cc5368a64886b2e945a4820517b5001e0038d8f0869198618b86608d4305bc12a41f7886607da34cc3c3014e015234ac0430d2910d621a855c88af115c48b4695808a01045834691809a059c034468f9c0a35c456d468995462a842ae4687809a01a22f8c0a70be11a0e096824d015d19ee11b82468cf305b40b980ae8cef044c12885b88cdf0cac622466d809201a2332c31b07fd198633783988cbf142c734407b831601ec0e24649868a0b4a321c0a301a518e602388908277029c0a5400f801e04ea274c4e90aee30ba31ac32f1c2118be3628d651b21189e0c989f48bff0acc0cc82248be308d461e435f86be16ac2ff8496847308e443e45ef82c639c22edc4a9063633ea2e8c167028900ee06e82350076381c12245c59a4e00b22d9c29f1bf500260d88008855b037c156400d85ee0d7400645a786c20d74595413182622ba22c5c417112515ce0f68573114d161618883988ae70a5c19a43298652318a132cc41092207ac14b82648ae3322464d452d80921372293c0a706062154005c64b001513ce241806888cf0c4470a41498a1a) (ReplayFast.packedGroup 6 0x63a0cfc27d1372067c23f856e833f09f42e68957002e23442b88d4b06dd05060a08a2d13a6265c2ca81eb1afa241423f8cd6828306540a089cf1326097c2b6856912960dec52941418442065423f8141033e25ea0e1c25f04b9067e2118968832b11340ca89cf03ce24020cac1e5089a005c1db85dc826b124c27e831906e900e60ca8039049e136c09a8a61139e264c4a5856d04bd04d612784db0a16067c4e98997089a246c14b8e990c9a04d20cfc19f08f233e423f8c9d09d1067e27a844d09a6093c26d819f19fa11fc1fa414184ca1b746e44039832a142c2cb865f0072074c26d81d502fe044c0e185b9028213ca0e9c03904c2074c51689d3132e286452b829703b5074e01c8261055a074c4dc825f12f50ab62b585691421074e20f822104be260a0cfc56d0ad225220cac2d5002e0bac12784db055a067c0e989d3032a2412175c017007209841758cb106df09f44e78957139615a476542eb873a074c4e98905132e079424c41d3802e074a16aca29145a26e426388ee832b13dc2c68d7d07b614bc4a784d303290ab64e789010e66252a130c5970aee375212ec983083e25ea0f3c1e71af908a62a78da883cb13d46ad41d39b921b742488c7f1be216344bd419f83a6067c269852f0a6a3a520cfc1d3073a134c2e586dd0922310413089cf1be2255a0cac53504ba33f2047c49f04a900e61fd80390b620acc0478251151614941f186730e820cc419682ea811f00e415983a70b620fe418b840b0d9e15f201cc039053e00e41558111011e1abc36a859f13d5023e047825107f1023e04783a707f20c6c38a88a91a360e7205ccaf5179a026c2b140398072023e18b83f8807b025c1144039807200f44f581e502ea0a0c15a403d80720c6c33289eb0946121401e810906ea00a4314403d80720c6c4f581e502ea3adc33284a3090a05c40a7843308d616a4273808f022a00f41ba408f856a167408680171572234c199808f032a067c1b7408f97f61bfc5bc8bdf07860ab201cc9eb03ca00e404786af0b3e0424623408f80720a0c01c89eb03ca0b546fd832b011e153416a826f0e5e036c2a780b8807300e41fd408f82120ecc2cf403993d60e9c0f283f90766384c205830d0b3e0dcc048808f010e1cd400b80388ae7044c113854f0b6913ee27d8a0087eb0fd44dc856f884626a21fac3f504be108c4bd454d8a8a15342da4563979a2de45928bdf04522f020b1cbeb17ee2d545ee8b751992058c01d439d9452298450a8993073a273a1dbc4d31ad10a3e1478bcc817316d41fc86bb0a8e333c05c413b980a2e045f38bd702762e72175c80908461f7a167c1e105d50af6187846a84d70c4415e422380de07420a3c383034209ac27182eb076e088c08c82cf028d02fe0528e25017d157e11a84ce89f702f449c44db8d5a18f4356827d04fe248a263c27d098d11be5308a5d031e11bc52b44d18ae6089a256cc2b088a153c33b41c584f226aa0c4c189053a329a0a1c143038912762b185a4890f22dc03984fa889b16342c7897a887b0e44034416182c217b21d4c12b0751076e2b781eb03b50bbe0768085094226bc1778a1883ef07dc4e9432d89c60cb221cc4c50ab2170c64243af892a21e4009886e87031914450435996b22e5c07d8af2852b078415082948647273c009899284eb21ac0098876831f265c52e8571120902e605c83fd031e09d2177c33b11c90a560bf83af0a0e175a131c50506f9096e3638a4e84a30c6c18b852483ef004c4cb41b789c206da031c3a700c6102c56641e783d6264a0f2c049009e0dd2031c2b100c5074e4e9890504b6265a0dbc3590a4505f6128806880c70a0c146817d0b3215d454588d304ee018c0e983f70b3206dc33083a7082211b42d881e716ce2f9c0fb8263117e0794473426385320cec21e84db124d07de48f89b103cb080c22d41d3874e200c245866080c705f42ba84e300c6190a0dbca8b0aee113468081f705a1018e2ba83a702fa10442cc8a8b11a60fdc0318277036e074c243848d08da122c41084ad0f99074e2b585b10b3a09dc1ef8d4717ae2d9c5f386e701c6057c2f281e504be092432a863f03a6027c21341e58cb2122a0dbc4871cf20e9c20885991516234c0db81e483cf141c0bf8ce10915079645689e3129e0c8c52b41b7874e122c20b881e82fb15d40be828d0f7616641fb8277036e07941d78263052a079c2da833109a21d8c21e873683cf157c0f34295923e15b40f34263926226bc47284a10529079e2e486dd188210744d189290b2623620f2c7bb09161fc420e87d6836f1eec1d38a19083a27a20bec28d0b7a15d42708cc50f7609dc1778525075e0abc2d6859907be16d42bb837f0cc6005c0db83810ad605f40f38915129207ac0f241e7817a328413184d7146906de2e6892312ae272c46880bd03ce04e466686e50dc6329434286470d9606dc21c849c8cc7351c37385e5084d16b6453856b1a8e097c36e885910a231042c942ef8b7a15d43dd827707be16b424586590cc61664336876b05de204a336c4e11a8e159437385e5082e109c1bf86b70e79198e386841d0e2d16f62ba83a70f7616f2330c4e30c87149428f850518b518b612f89928aeb0a0c146806304ee03342ba862d1266190c4d9462d874e15ac331862d0ad6097c330886e8cc7249443c8661817a)) (q (ReplayFast.packedGroup 6 0x31043748ce3074615242c084f108b2173412e835105d2308c370890c86b3042c035435789c6367c196434980c633420dbc3a5036d01ae0f0806a84172fac75784de80d703d403b806a8327107420b8192827b2f4458e8bcf06be2e3a03bcd5305220ad4087837904a21222035c06b00ee04f46fe84e306b20a54196413d89c21eec14a8093041501de07a813d00d601241c8810d0816311c2328c0502762f145f38bd7002e137c12183ba80d704f4205807700d633bc271832d0046021c3dd8c0517ae2cc40d9835680d704f403b834908161444035434989c60d2414acaab0d6e0c6414a406b80d62bb21a4c0c9004e0cb61c7814480ef04f42058349195a0454065871f010e35bc03b8acf159a0cb21d2c4b919790d2609e840b069105e60bc852487230ad4031848b0b750d260e082eb84560d5a130c50305d634a20bcc1790879051e2cc80631c5e0f642dd804f091504f6152813d028e102c1d2413d85420a942058261027a36341d2426186920a84152840b09c20e441d2804d1b1a0984394814c874b043c088803c86930a84152810f0222102c29283a500790b9e1a482e7168d0f6e1ed85228417138c10543db8a4a140c75f41b78a4a138c43281b684170d64105838f8756053201ecb81178a2f9c5eb803d166104160828ceb07de19020e8cdc703a10db638580fd01fe2b620c8c1911b850d6608f8e6e86af0d5c25a836c83a7136c20b81d2854f1684153422382d2235a0e8c3d706f2156c299406b86b22b9c395815f044607440358adc84b708d42d08e0a83a7074c12d42eb8b360e3c734848100d106be0d782ea85d30ba46af84de878b136c0e2c41d03890eee0d782c883ef074c0fb43b781ce03841f884df16e10e9667a8d8d0e510e86119815a873b1a7c34e85e309221724174c95f1966326c46a41db847a107448841c583b60714174439b85c20b8c28742e59be6171413882e51c6d0e1e085810700e60f5a1bcc53f0a8a0f5a153c235054d01ce2ad83a500e50dde1e483c486e7105c313436f986e060c635434d9a7631bc0e0433f989a1af2136c5290a821b4c0164137894e09b44a28415026d0c86190849485af0dac16b433b89520f72191c41712250c86191841709f10c561fb8068850b120c142426d84da105c49542eb83662c4a08cc1190e5109b644580ec80e701cc13680f885d3076c49642d786160e5a156cd1d09510a2e5da8b18832306441a64279969a2e4c07d8aee84cb2e543878b54830f0c2c1cc41379242004c48940f581ea27aa099c29f03060a0c0f081370c1a0ad4128825314f903d6099850501ea00e423f818706ee099421c8c92830f11fc01c818704cb106c1454187988e0a0c2438186831f099446a41878a0a324c0c74133830e0c9407a80390266161c20d827905170e1c20b89b711da0ab45124279864a161c61f857d082e0baa099c039083604cc2be418781ea00e4145847f0836061c24a893b0b060ba20c3c22105ae09e40c38583062a35da0c3ca2513ba23cc26a818685170c84276828b053e10247158d10864310341418c471b0a031416d42e993760c5447840f581ea3af419d857d074e04ce01c847f082e24dc5138db506421b7207ac03901ea0cec271850508fe07841678dff198a123409984d9082e24dc4768315136d04ce14184530b6604ca07ac3a7007203d419d857d08fe0ba420b893685d30ba46da86dd1882105c4768593136d07de0fb89c885d3105c51340f58072103419d847f053e311c68881f301ea0534174833f05ad0ba64c08a3105d223d219fcd210dba105c190c49106410cee20d803885cf101c5e340f58a9e14247348df905ce03d2193c10d06f10c864768c9b12f10bbe28581c685d725e451288ed126e0eec510427f941a004c4b6418781d60c84257852b04fd050e0c3814285b72c045fa810116cd0b562398a66855b160c18a42898a0e138c0bf84651a7637f423d81a484ff14dc298853908ee1012132c8cb00262432130c0690a2a0eaa12ec8e9067e25ca0f3c58f03cd07de4a3831511f907a613e84d318fe0cec37785e31199079e0f5827d052e0796132849b07d9076e13f827d1239074e13f827d1241067e15081fc832b153c2db40398072139a0c7c4e30306311c0f082831b0a069a09bc29f1a12114c0f082831a220ad42a781df023a337c12a4039807204dc14f85c10306138c6888c4703c20a0c2ac81a71b0a38cc4f54141813219f46b841378072050414481370282063c50041378afa050401c83a7187e03b432e8a11126228144b7842908ea0e8409b41418072193c0a08a2d127209fc27d80390816311c1418b508283050420f819e828305042c6819483872fcc1df8b74833f28ec13f893c832b079420f8a3b146e24f44c188f709a615b41cd418f874e197201cc039074e129a01cc221196200e40c7847f13da108450f418f883e11fc21189f0807309f401c844d002e063c177827d032a231c12f8569088223fa0cac27d06761594250418f831e07a40f58914831f35f4193856d118100e601c8293031e273c4dc89d309ea16342ee86ef0bc636e42b589ae831f32c413e8039054206520a0c47f13d500e6110803901da07dc01c80ed0ac209f40e140398072050426d819f145a29844e9899714ba0b1c3798ca5031e11fc1bd89fd05b6295a0c7c46f1a96) (q (ReplayFast.packedGroup 6 0x1e56680330a96155c0038061003215e41ff4019800e1ec401981c5009e01340258431104a1bc2003c019006610bc25984310a86001c02280b1056610e461286fb155a103407680bd035e162423182d5082e09f44e340bd896600cc40582c50976130c2ac851d06a616242ff80bd08c502c61588018808b001c00c80330a9612ec26185570a361b0c18783d30805006645c8018800f001c019854b0aae0fec200830d0ffe0f7200cc007016206943528033042a082c0814007881612cc2a18c250562001c37c8007098a12cc05881a6800f22e405881a50066202c01a854b0976155c2ac84b30a86085428f80070d122a045688a7315520c040ae8857013603ec071841d08362a343b08a97008a17ac2f685fb0c1e38143628a7500322a220d2c0b10066078c3498171034902c601984bb085e12cc218878b03c614840588495148a2b443a6841708e228fa10ac033097612cc28f879c8417087c0d241e3806612ec21784b30862148c2474033842a00cc00e80c703c61564217821b185632ac3814033841608f410d831700d20854259854b098a150c01987270b69082e11e854b0a8608fc10581750b69082e10a823d047e078c2a584bb0ab212cc21885430b6a082c291846d044a1ac4066843b0fea21644308571109d08fe15985b1097612cc28e81e310160b1421780b11162093c22586de847b150c2a585b704370acc10a84c509661bd210ac54b0a86085415785b4842b1acc18d806307f1082e2a584bb085e12cc21885430a46082c2da4007800e069626284b30349001e40582c50a96155c2a8842f0a8605bc10a800683c700042ac8229049e30ac2a5854303c616d40ed848a83c708a40f1854b0ab210bc2188543043616d2114c28d0001086e112820b82e21a9a101c171044907de10b800083c7152c696800081870eb406141db803a031a0e8c24d0dd50716030805f06cd06de0fc813a8363359416641af83c610f2035c6ed046a01aa0c8c1130451062606a8624816f155405b807c830b06c45dd41638046006c0108185085903d65e086f716f101ce1a38392807710242ea40018206033400082af074e102c16d80f50206000412982a9055e16640b18183186e00ec08380730675058e08183a70002102c15482af031230145fa810909b607f42ec841703ed04de0d7828a8207000412a8dcd017b02f46f0800105660aa4157825502de0dbc00080bd055e040a05ec40b00020acc157825500ce05bc09b8401017904de0438075191902f607a8001055e0aa401d840b04aa019c2758347026e041c000825502ee0acc29284a7019a0abc05e86d1088603f40b140bd80020aa405e403b807605ee0838c3682c72fcc2128bf0828f051c608414b98a205ea09bcc2508020de2082c42517c501ae11d8bba8077060c01d810b088e0e1a01dc3d5009e074200ac3c709fa16ea000c00101ea0aac158801500760e9c2e98409183a151c0e9810704dd00ee066800105620aac0a5840b020e2e045b38bf517ce301411a82010646245200ac0f50076041c00a83a703a6354a00ac0cd00020ac400a840b05b50056000803b03ba03d4035810507ee0052082c001007601ac0cc81dd0212041c06682b10556100472380610b3e0f140b1406b800207540ee803b020e0ac415580f519a20f540db84a709fa0714105403b81ea000415880cd02960e9c6aa81d3021a03642a2853f055637cc253803b04ca0ccc13c806b1a3a362c20083170b3e169c1b9406b81ea0f4c07a81dd03aa146427e84df05c20db40ed85a104022d9201dc0f500020ac4066814b074e129c6aa81d3021a0aac6f9806b033237840c88d1d14fa0c5c2cf81370076041421a419181ea000415880cd029635542a2853f07a622742df82ab1be601ac2e7819103aa0e6c28c41d386f20ab436441b787aa013c17085188327300c2128bfe831303340a5c40b00f104161c28372817b1254253823f06420fa4601403b892a064c2534001800200ec14882b48077000407a810f054a35541bc86c9061a1222000c105019a00040838109081630145b38bd717ce2e04598815f046a00ec10181b3017a2ecc1a688c28003311c08282b5019a102c0c4871f16ce2f5c5f381ad0336057c5d9814b04060434598809700010626602871f16ce2f9c00b819b1766080c11e890f05320b220bcc425028f144c60b4105819a042c152810502470bc403c4105854a0a7c205810383a62fd203ccb67173a03f45fa4077827a2f4a035c06b020e078403c807701e901e60f0835901ea0ad40a3807904a2100205cc355179a2ee40da8b1c80f301ac06280791b0a104405c82b105b502e607a8cd100d603141ea810900f2385c2088d8506f20ee405c818902063634475821b0a4a0f8c185812314f1040e035810900f2104401e40b986b201ac084807908220a241ab803c80f3078403580f506b20f540848cad09c2013c05c818908160bac1ed8079075610f205cc359056a09dc03580f507aa03140848cad09c233440278511052a0d5c130822d020606dc1bf843d029e1a5425380b909be076c2b3839d084e0edc32581050b8e0d446d84105820a33ac04d809715a9040e07a835907aa01ac06284e1052a0ad41ab826119a204242538277195a013c16c80e90102066c08181790c42187c30e862308da0c3c652869b0922) (ReplayFast.packedGroup 6 0xa9402e8bcd0996109412d8bd306322f6201acd87006901761ef803907e609e41798068806b042c5e68109163a04c45b783bf07be003c5a380a300ba2f4c06180690d0e09e45dc81c1036a1ce2007c14f017a090401a8bd501ce01d40078bcd02622dbc1df82e7054e05aa007c00f02162e3a03ac00f1b0e2e3a02ac0d5048900d60078b8f00b6003c5c7810b02622dbc05e814f00ce028c03a859d0801009600081f90361003e01280bd001e04c45b780df014e020401c83b901a2184c346803517aa149c1f98bd305fe015201ac13116de029c05e80df010200e41dc80d10c16180c0078035154603a2040c13116de029c05e80df001e009401a8aa301060ee4068860b0c0602045ea80e9879203a41528bc90762086c5a340e9817a09040a78aa3056a066c10d82e68107003c01283b317aa02062128bd7068e2f4a03acb6f01be09045e6873f1c12157a020c071067a0b5c1058d92801f003c574806d004a0cbc01a80bd0482053c098811116de2f3439f80df014e157c308860b0cae17cc12281f90002020c392836b08a1003e574806d005e009419780bd029e000c58e809502622dbc06f80a7001e1dc42f5860f0bea157c0418bcd01fe0102007c13116de037c04a8067001e2f4c1828bd908d62ee411b83611859003e0078bcf06822f5a007c00f0529009608b8b1d000603a401a80bd029e019c551813116de037c053808115d2021c012807502a22f4c38e815b05da0ee4068860f152204f20adcbd30e3a02f40988b6f01be2c74120835b185a08dc39f8bb9054a196c633415187320e4c1b48214810302f40988b6f01be00d40a78067005e02540408bd307260d6c70b8e05179e17ec00782950bd5020604a8081005e02f40988b6f01be00d40a781510bc217dc1b0868e82a30bf409ece17179d045e01a80bd0482053c6fe831d15d22f4c0178725026204445b78bcd0e7e010c06f80a70abe18443078657152217b41248bcf060616747458bd4818b04c45b780df113d00d65eb80350811016e6c38b4680ab0d145e74035806a2f5a020c2a5179100d65e88047017a053c01a8ae9005e04c45b780df00aa2f4c39282f70bda1784020860f0bee2e3c2d580a7163a157c0888bcc80ab02f40988b6f01be00d4574802f065e2f44120814f00ce0d045e782f5057201045c780a700b6025458e8111179a0f0c2af80550c160d6c3348397059603145ea85a30c9603340fc85f0818b019c1d984010d9212342cc85b480b70bd4023814f0bda183c1e080d117aa0ee41d94041817a04c45b780df0482053c084810b163a1cfc04a804106c6072201ac32f068e0d2c5e98bcf17a20ae405e813116de037c1ae80350e3a042434c8b8e806b011c17e8035029e17842f382df00ce383c340805b07c102f605e8bc680e7119c230850500e502f60988b6f02de2e8c03384ff17720abc31d824d179208ec0008859040a2d1c0628b8f017a1ad2067c0950bd1003e033846b177204c45b780cf014e028c5c78b470212042c0628b1d179a07e400740cf82622dbc033846b177208dc0b88ba3022e00bc06f814f0086033c308860b0c62195c0a8815b048a06b45a381f903fe03140648bc9171e0084152806d179a177c0da82b9163a364c5e8413180961ffc5a3813d17a6041c5c7810d021e02940018b1d018601a40a7813117ae07ee178840082632d1c5c780a501862f345eb8bd502622e3c0378b47014a2a8c0038ae9012a07ec2d182c5868210220fdc0e50182181c30083070bee2f64549846b177104c65518131000e2f5a061cb4705e60c5c188830b17aa2f3c2d18bd101ca0ae41b183bd05ba19c430180c104ea030a0b5c17117b104f63ff8b4703f60abc5e380e3054a2f340838b8f0062012c0868003163a1c741b08d710bf6194c2f78bd9027a05ac0b88bb907422e8a09ec069186613f418d813d17a20ef45ea41fb821e1ffc5a38107171e2f2407e80a5179a09640868b1d0e3a01bc1b081fb1ae10b063f3808c855b009416086a2852b0c045ec407395460d1410a40078fd6367403984e3000d0a2e72c840a85130c6c222806884ff2c5c11b8b0884df059c137408581da02140f441b183621b1213cc04b19b907a60f489af034a223a12bc273000107a612b8279126209fc50a896f094e0e9c50c82c70dde178c0f4837b14221fb466641e984fe28544b78257094e0e9c50c82970b1e07a4447427f84ae129c01c827f04f224c408987f10b3216d42db848d062909fe13c824f126109e60fc8001111d09d60fc8000801f08d406f88af036a1944304862b001e133a137cd8d03dd09ae1aa8bcc84cb044c2cc824f091616d2130c5611bd90976224886705322142016c32b0a7600b20f1c5990a52078a129c27f1359058e72c8000800f001c0b140b7800e02da0c8c007032109460038376847f001c597423d800e0ea20cec0070339087e003832880f7001c03d407d800e01f210dc00711a50856003853c8417001c6bd41bf800e06fa103c0071c65078e00384548357001c0d541d1800e36aa056c0070159071600384cc835f001c2ae41a789a6081a0d2c29f1a1200020cac547032905760e880cc82871744196404581be0112019c3f70065040e285814281f70ce4135405b806a016a05ec29f0e5d02c603385da808b055433d403386f20ed200cc27501d9)))) (q (q (ReplayFast.packedGroup 6 0x3640638b55008e039405281e900d2030430280210ef22bc2034c0011aae102a010c10d00422c82008c107172a003c5f9810d164238045aa8bf500222fc402380690e1e00041a381130dad01a65aa80a517e6039403780c10c02185408b40479d1a03ec18883410b0a0e4c70b8262804301bc2fd86191c0a10540794011884a00e2007c02101b201a418b857f020e2e5401083cd07960ee4086810f16422fac059800f018e2d52007cb2100de0c5c5f780bb0022001c0d980970116003c2fd82fb0c0a2fdc04180a702e22f740008a7b175500465f7817300b619e434880e908d22f745fb8bbd199208cc22b400f80622c84037814f008e023400785fb002217ac0718bdd02ee05cc0b48bf7026e055c5de4069820e2e5401083cb17de0ee45f882f7021a036459080990b560d7c00785f917da0adc2f98bf5018e03845aa8af10c6a0b42010c0db020e2e540108af100da02a45aa870f01420434590809500d102ce1ad83630b5e2fba034c01901aa106420982c0804302840108107172a0434590806f00d2045c30d85fd17ea1fac00c80d517e210644294069821e2fac0868b21015202cc00080390396089c034816f01f207f402788da822f03cc00c841301a903e60d681b51c822ef2078c1f1044903ae17c82ff17de0aec5f6406980d20ffa074c16d003503861a5840881af0fe42cc840081370aec22e8343104e117c08f836503890176189805b1a7a05c4015811b00ba1c24169400f86c6003a01ac99704fa255a00cc86b01c236ec01a801906f6229200cc0191152026c43b82c70dde178c68580d681c3026c43b80d7053221ac0f5858f11320a8c0f4403581ae217c2b6809b006a136c43b825f10d5026e06b80191152026c684885f0ada21ac765844908fe114204dc86b0b1e006445484f501ae0a4c2ee86ef0bc6026c6da885e8137006445484f510d6163c14985dd0dde178c06b81a91d3501ce141829d193e04240fe4019803201cc042401990ee21ac00c829710ee07ac2c78899007200d406b81e90ad60e7c625809b09b500be017817f09de068c096801a81af00d445640d58b162252062c001097d030e46788d0817b0b3c18c8e56815b00042734053815a0a3402940ad815a02f450789ad04ce2fd4056840b074e094a05ec163111902b6327805380022232004c00900a5029e004828881370024132402d801200b2044c00903c5020e004830881030024142407f801209b203bc009062901ce004813280d300240be4063801219ba030c009043d017e00484dc80bb002453e405b801205d2027c0090b3d0136004857a8097002403f40498012150201fc0090a5100be00481d8803f002428c401d8012145a00dc00900d1004e19880098012012402783750b4e1f7c20b87da8013002400e801b01f2004c6f94009801201841cb801300b6013c02480011c6e340a009c009009e006c0248061072e0e64154832505560a941be80130fd60e0a009c04d0092012c01e400980b600040048791003e03b4009864f0f69007e02d8009007200041278d2f00c600fa004c05b0002007400d8009054a0a0421f4009809a012400482b3055207040038355082e1cf2004c01f00b60134024804b00ba0a4c155829f005e001c31b827d00e6359c5ba8009177901760f082b4807f16642bc81db0ab6089a00fc01f034a016a00fc01f074e1f2402d803f01d6207a01fc1e100ee007c1d38751009e11f442287c90dfa144402d804d007e01240258001051a093c15a810b0f4a017465b8b8916d62c2c5c28337170d007e040820f0036007c02f8d531bc20a440f08a510d9a1fac0a540818f4a1f24009884c80ef05fc0eb850719c101ce026804b16ea2ef411b8bdc80bb1d4442281390f49016e38b84170e2501561e7895880a7044c2bd81ae80a313bc0c081c4806b0e9c464402f805e2c7c0268b1700962c2415982a9000e2c940e083550e5900be0178053009a012c13f8b1702aa2c2406f8054805f00740fc8035162200bc0cd8b2104020142017c1f9003e00d45888053009a012c13f8b1702aa2c2406f804f1656000c56a802f00b62c1415f82010c1e2c840cb80070136054c31c82f5166634f4593403583f200d202dc1f91145014e0278b2b00960f0c5844035803a014a007cda71ae100360008dba800f04c45b7800f1546001c5ea800d171e029c01a8b1d009214b408884a900d22f4c5e68bd106260f0c5e78d510cea184c2af86c501ae2f1c5a3823b018e08745dc8027035602b4701859b07f500d60038bd502622dbc01a83b907862f4418683f8806b0224006800717aa00d418b8313061a01da01ac00f00d200340988089022a2dbc5c780a7009e2f441b180350c1e03141548bc6806b17f43338e050b56125c5748bd300e62f3a006c05b02122c7401a8bd30e3a001c5ea813116de003c00684a917a100d60858bcd02122c740038bd502622dbc00783170d0e01a45dc81c1036a1cb2003c13116de0efc01a8b8f014e06e4305861700ea2f4c00382a9179a04541578bc917ae096407887ef15d1001e5e3813116de00d45c7807517a60efc05381b90c1e199c1ef800f00ba2f2415a8bd702222c74003831106162f3c5e88363092d001e5518069000e09e438880ff15d101d61df84250a4d01760988b6f077e00d45c780a70372184c34680e1001e) (ReplayFast.packedGroup 6 0x4641118020809305342288ead0159010e06c850d00c6071c1e583d10316012201fc067007e0524228403f85de132405a850b0206166c171804d016200fc1e9400f821e01a402e81070ffe010c007406b882e0e02034c003021a043c02e805f1b7609ac01081691b1a0514030c1190341017e087810d03f90176148810f1d25016e126801a80af05dc101402f805e167411c827b10e901560e080b91b750146000802e809b062c03d81bf038d01160828be4808301040c1804d008a0aa46b58d090d4231aa026c18304620bc40208c4703da07cc0fa818304d236140848c6b00c207f46378001045636ea025c18706fa0e52020c041008b0a7c0104041830604bc0d0811d046100de148800a806b0a5c0f5858f03c900be42e8027882e0062010c0030569007e14f808e802b01dc00a400584fe2c7a001c0210002014472c8021000207e400182b10016009c15982ab006a07540ee81e1003e09bc17980050f461e7c4ce895f17be2de45e080df02aa17a41c48bff0096017c02b8045005d00160058113039a09f4061895b0a020014017804d044a315c092895908b611b420d831f0b6900163c1877f006e001423680548043009c19a400383aa0084158800b0082016c01382b3000619ac01840038ffe05b400d82f300420434158800b0082016c01380030063219c42c827b10e5000e0cc802705620acc15581f9025613442e8800316b62f7c5e08af5164a00c40718155019d016e155817a808310ac0ea802103c20ac41d38c51004e0734436887110de09746de40218002044c08382b10ffe008403c402785620acc1558041004e00040ea826f0ffe011a02cc0c304fa063a028c2ab1a11009e02082b1004e016415982ab03aa007c224826f008e0434700845105c20dd4602838d0819009e02082b30556032c0648047004e014202cc0411cb2033202bc04b00be16ea023c06b01e9010602382b105660aac005804100ae01ac083805901fa2e2c1198b9280b3016402040578082015c02cc1d50891015e15882b30002075413740418562002c02382b305562f7c100805902ce015c0838b7900b60b0c0008d5d0081016e1df83c3180612a45fd4057808e0ac400582b305562f7c10080431732006402b8b7908360b0a02bc2b305562f7c158800b00320804071810d00ae2c9202cc0470562002c15982ab17be080407180f5020e04340218b99164a006402bc06f082e02fa028c1d50ba101360ca85470a9e016c2da4047808e014415982331699011e5a1804705620acc1558057009a2d6a02bc69102ce00041378227024215542a7855b03220b8c05883d2809b0134158800b008e041c59c825905662d3415581bb04e202bc5a081ff10b501461558b5a809b07546c6404785562d6c59a82b3095501165ef8c030b42301a021cb9901fa2d6a020caf502022d6a017c99f04fa2572002c47509ea135c2c18d0b045e116c01b82610dca1b8c36e82ff02b21aa434d8491034e12742ee809f01ce07fc002829b041900b6114801d822200746fe800102262b3c086802d172e2fa45bb80fd16b200bc0498041003609340968dcb03a101061c6873b17fa0c4c03a8c00805f37f427781d50412086415a402d973a2fd412c801d02220004567810d1ad637f427780410122010c0178d6b00e227ac016803f008a310c2534045882e0e2a020c0c3002e0a6c20b8954805b37f4277807100820114004859b005a024c11681d502fe08241a78ec8805b044c0388045009a09446fe832506e20144016807e80130134004823d007d011615d82ac8087341c0de8b8c805b37f4192828d09de01c41b88c65033a00b40ae80f0803b2e74088871f160203fc034800103f2085c08682b10275002e00580431642025c5e4809515e202645f8801d001e2dd40348b5503862fd40cc82b3008e33240d840438016015c00e8bf3001e2dd40348043021201c46fe8b9503862fd41a38e1917e23a3421288548087002c00e800f16ea01a45aa8af1013a2fc40e18109172a1c3c5fa862f058a3a32012c0250c5d002e00e8bf3001610945f8800f03862dd40348b550146037401880430372182c3078603008a17b402c8bed1d1a369413a80c080b30c4402c4045803a2fcc0078b7500d22d5405180dd07ce01140604059829e006a005c01d001e070c00c801d17e6003c5ba806916aa028c02280ef0032011400e8bf3001e2dd40348b550146002a022c01d17e6003c5ba806916aa028c06e805906060bfc18382f901d62fc45f68bf717de020c5ee804501a6184430586570c06017466482cd07d6091a02ec2d30c920d0416d4045801e2dd4557823701362ef200ec06d001e2dd40348b55003a0c4c1868bef008a0f0c362404597da2fc40078b750c1e199c6a8401d80da2fc40078b7500d22d5405180dd07f210041dc859d01a218443078657003a2f7402e8045177a1a44003815f049500760078b7500d22d5406e8031008600742d8800717ee027c182816080bb07e40078b7500d22d5406e803100862f7466480e9000e027c0af85ed15220c145f6805d17ed01b65fa831703f501a65fa828b01990086227840a8023035c10d400f801e2fcc0088bf106061094010810d16420d840838001172a2fd40a0832f1cb2103a010c00f17e600445f8842500310046008800f17e6041c5ca8bf5021a)) (q (ReplayFast.packedGroup 5 0x3629280088017193c00640098016002420b81e88017014c004c0190016011c327800904fa00d2004c5530011011e06280088033006401ac4bf0011006600580091a8e1b742488001006a006464d841711f100d66918035003300644c440358012002c01a85528033105c004c00b0ad6021400c8039000200244e7827d0c5900de0898036808700142734041800a00ee27383fb13d600c4000803b02120194027403b806200bc000803b001e045201dc03b054a029c2b9403b800a0fec2738015849e0002004c0150b32002201bc597010216d2013c897004e00dc4de827d006a25fa01bc001004e00dc37785e31a1606a451740378cfe348c4794033821202e2004c5c1050e0022018c4e700060004007801f00660aa41508111007a363401880f1018d00ce018800107f6093c0104031803e361c0fb800f054a000400181b6805f007c016400b801604a2015c00b13dd009e0058a32803f002c205401d8016103200ac27301ee0222004c02b00460022009c05b0041004618c801a80173964000842b0016009c322400b8016374400083a701da105c450400b806e09dc276803a800b010c00a80210542003c002800b1b1a07bc1128dcb015e019c2aa855b00220f5a005c00f008600540108111000600f400780430026007c2054005801e010c00980150042007c150829f0222002c0018007000201446dd801d0d5600c412181850009007e0e98d54803b010c00a80210542000c6c681a1023205347568450802b004c02180030552005400e80010c66015200ec00b1a1239640fe801d0172016402a401d844636340304015803a010c009801500ce0a2c12a401d8086004c00a80670212007c00e806b0031005600580030036016c0b78001003201040d08dfd00e216440bf84ef002a175401786aa802b05dc0b782a9000601040d081df04ba0ebc3f5828e8027010c00780150222004a00ac599074e010c005800f000601241548033002a102c01e846b02ca10dc02380508093010c0078013804200cc0094047959e2ecc11f820516cd010e157800f069208a400c828300d500fe11a80df0311005e02380b90591003e001810d021e00fc007822900a9003e021810d021e000c01f81c1001e041c00b825d05ca114200bc10f0042041c0008273021a043c001803f0382093c00b80b90091005e0838273021a043c001803f0382003c00b8113183a083c6a084b1096e012c19380b90969012602c800a808704340878003007e00e40e080b91b6500fe026828d021e003c08681070006000402480ad007e006c09f804308a10126000825d07fa0122026c05f1b1a043c08680030342) (q (ReplayFast.packedGroup 4 0x7c60a40138022001c006c41b004d001e20b81268003003c0038001055200bc08a4001801a017400880050076003c001800704ae02140008021044a0444150812d1b1a006c0098700801b01740028003000e0004006821304220084088833f13d5003600f8078800f010400380050071001e003810b0016064a003c1090216041c00081f900220214020800d00060014003819300262df45968c11004a0efc5b18015007e07dc022401583f200840e782191761004e0038385002a0c3c0bc400d8212041c009800d0b4e0f5400ac0590029004e0858013000100360068029000a0bb2006c2af00220214084810b020e00040fc8003008a3adc00682bd002d00961df80270c96009200ac3750055004602e8015002200cc0008005022200c401b81950b76315c02b804f13d500ce00a8020802300040898123021230ac12780050076153c2dc84ad002213f4272400d801a001c383828f028e0efc01f402b934a00ac0f389648017000c039829300b607b424f8d030502063425280330015017e02d80b700fa02ac113405980b22dec1df8c0c80bb0a3402dc001008501661de8b7e801302f4004405583c20022029c1430011014668a8008809f144409a404d8c1a0022025c207001101263608008808f32b400440358f76002200cc4e30011) (ReplayFast.packedGroup 3 0x2181a5000600040028109000e011c4f540078002016c02a80031b0a006402e804900a20e0c26480090432017a001c001001a015402e804d000600740054003800200140068003009627aa001c05b097a000c0008065000d0036001800980b6019400084c1000f002400d4003803e001c00280030002002c01a89ea8017003c0008dfd010e045400c805d033e008c15480530079001e002802d1c02045415286d88003001400f8013021600040058c04800300440008013007232040838b81182a088400683bf000d004e00280110002095c042822100223204006801307ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20089 : (runProg 6 (evenMask 217) (s20089,get4 s20089 0) p20089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h79 h80 h86 h91 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u16 := (R u80 Z758 80)
  have u76 := (R u96 (R u80 (R u79 Z790 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s20089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4582 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1300,(R (R Z5754 u106 106) u112 112),Z1300,Z1300⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7787 u46 46),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3412⟩,⟨⟨Z228,(R (R Z4841 u78 78) u109 109),Z228,Z228⟩,⟨(R u96 Z1527 96),(R (R Z6166 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2699,Z3696⟩,⟨⟨Z669,(R Z5294 u112 112),Z669,Z669⟩,⟨(R u4 Z1834 4),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u63 (R u53 Z2821 53) 63),(R Z3985 u78 78)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5479 u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2032,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2032,Z2032⟩,Z2999,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4650 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1334,(R Z5790 u109 109),Z1334,Z1334⟩,(R u63 (R u47 Z2415 47) 63),Z3455⟩,⟨⟨Z387,(R (R Z4880 u78 78) u109 109),Z387,Z387⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z6490 u64 64) u128 128),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,(R u53 Z2725 53),Z3762⟩,⟨⟨(R u65 Z851 65),(R Z5332 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),(R (R Z7000 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2908,(R Z4038 u78 78)⟩,⟨⟨(R u86 Z1123 86),(R Z5525 u112 112),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2095 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3072,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4701,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1394,(R Z5825 u109 109),Z1394,Z1394⟩,Z2585,Z3550⟩,⟨⟨Z462,(R Z5201 u112 112),Z462,Z462⟩,⟨(R u65 Z1698 65),(R (R Z6652 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2745 117),Z3829⟩,⟨⟨Z950,(R Z5392 u109 109),Z950,Z950⟩,⟨Z1961,(R (R Z7094 u64 64) u128 128),Z1961,Z1961⟩,(R u121 Z2931 121),(R Z4228 u112 112)⟩,⟨⟨Z1176,(R Z5560 u109 109),Z1176,Z1176⟩,⟨Z2198,(R (R Z7604 u64 64) u128 128),Z2198,Z2198⟩,(R u121 (R u117 Z3149 117) 121),Z4410⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4794 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1470 u61 61),(R Z5848 u112 112),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2658,Z3595⟩,⟨⟨(R u4 Z555 4),Z5266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1796,Z6796,Z1796,Z1796⟩,(R u117 Z2782 117),Z3875⟩,⟨⟨(R u4 Z989 4),(R (R Z5447 u91 91) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1986 47),(R Z7159 u46 46),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z2947 57),(R Z4275 u106 106)⟩,⟨⟨(R u96 (R u86 Z1223 86) 96),(R Z5690 u112 112),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2243,(R (R Z7711 u64 64) u128 128),Z2243,Z2243⟩,Z3323,Z4533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4596 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1311,(R (R Z5763 u106 106) u109 109),Z1311,Z1311⟩,⟨(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112)⟩,Z3422⟩,⟨⟨Z281,(R Z4855 u78 78),Z281,Z281⟩,⟨Z1533,(R (R Z6230 u64 64) u128 128),Z1533,Z1533⟩,Z2707,Z3725⟩,⟨⟨(R u80 (R u79 Z733 79) 80),Z5305,(R u80 (R u79 Z733 79) 80),(R u80 (R u79 Z733 79) 80)⟩,⟨(R u68 Z1848 68),(R (R Z6916 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2844 117),(R Z3994 u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5484 u91 91) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2050,Z7325,Z2050,Z2050⟩,(R u57 Z3003 57),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4664 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1338,(R Z5798 u112 112),Z1338,Z1338⟩,(R u57 (R u53 Z2512 53) 57),Z3495⟩,⟨⟨(R u65 Z415 65),(R (R Z4885 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z6530 u64 64) u128 128),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u53 Z2731 53),Z3778⟩,⟨⟨(R Z887 u22 22),(R Z5363 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1907 117),(R Z7018 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2914 57),Z4190⟩,⟨⟨(R u86 Z1127 86),(R Z5535 u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2140,Z7525,Z2140,Z2140⟩,Z3086,Z4374⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4714,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1419 u32 32),(R Z5830 u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2602,Z3570⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5219 u91 91),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1729,(R (R Z6688 u64 64) u128 128),Z1729,Z1729⟩,(R u117 Z2750 117),Z3837⟩,⟨⟨(R Z967 u91 91),(R Z5397 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,Z7122,Z1966,Z1966⟩,(R u121 Z2935 121),Z4238⟩,⟨⟨Z1180,(R Z5564 u109 109),Z1180,Z1180⟩,⟨Z2223,(R (R Z7651 u64 64) u128 128),Z2223,Z2223⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),Z4416⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1485,Z5860,Z1485,Z1485⟩,Z2663,Z3633⟩,⟨⟨Z599,(R Z5272 u106 106),Z599,Z599⟩,⟨Z1805,(R (R Z6828 u64 64) u128 128),Z1805,Z1805⟩,(R u117 (R u86 Z2786 86) 117),Z3879⟩,⟨⟨(R u68 Z1004 68),(R (R Z5457 u91 91) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2009,(R (R Z7172 u64 64) u128 128),Z2009,Z2009⟩,(R u57 Z2951 57),(R Z4285 u112 112)⟩,⟨⟨(R u57 Z1242 57),(R Z5715 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R Z7737 u46 46),Z2254,Z2254⟩,Z3351,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4622 u109 109) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1317,(R (R Z5768 u106 106) u112 112),Z1317,Z1317⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R Z7836 u64 64) u128 128),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3428⟩,⟨⟨(R u79 Z327 79),(R (R Z4866 u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z6358,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,Z2714,Z3735⟩,⟨⟨(R u80 (R u79 Z739 79) 80),(R Z5316 u91 91),(R u80 (R u79 Z739 79) 80),(R u80 (R u79 Z739 79) 80)⟩,⟨(R u68 Z1857 68),(R (R Z6958 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2859,(R Z4016 u78 78)⟩,⟨⟨(R u86 Z1105 86),(R (R Z5489 u91 91) u112 112),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2068,(R Z7349 u46 46),Z2068,Z2068⟩,(R u57 Z3013 57),(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4682,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1343,Z5809,Z1343,Z1343⟩,(R u121 (R u117 Z2544 117) 121),Z3505⟩,⟨⟨(R u65 Z424 65),(R Z4890 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6569,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R u117 Z2737 117),Z3787⟩,⟨⟨(R u86 Z908 86),(R (R Z5375 u106 106) u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1937,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1937,Z1937⟩,(R u57 Z2920 57),Z4206⟩,⟨⟨Z1135,(R Z5545 u106 106),Z1135,Z1135⟩,⟨(R Z2158 u46 46),(R (R Z7556 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3098,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4769 u78 78) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1435,(R Z5838 u112 112),Z1435,Z1435⟩,Z2609,Z3581⟩,⟨⟨(R Z515 u15 15),(R Z5228 u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1760 u106 106),(R (R Z6710 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2754 53),Z3858⟩,⟨⟨(R u4 Z973 4),(R (R Z5421 u91 91) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,(R Z7133 u46 46),Z1972,Z1972⟩,(R u121 Z2939 121),Z4248⟩,⟨⟨(R Z1207 u32 32),(R Z5569 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,(R (R Z7672 u64 64) u128 128),Z2235,Z2235⟩,(R Z3206 u128 128),Z4502⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4810 u78 78) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1497,(R Z6016 u46 46),Z1497,Z1497⟩,Z2668,Z3644⟩,⟨⟨(R Z620 u15 15),Z5281,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1815,(R (R Z6847 u64 64) u128 128),Z1815,Z1815⟩,Z2806,Z3883⟩,⟨⟨(R u68 Z1012 68),(R (R Z5467 u91 91) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2022,Z7239,Z2022,Z2022⟩,(R u57 Z2955 57),Z4291⟩,⟨⟨(R u121 Z1271 121),(R (R Z5725 u109 109) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,(R (R Z7758 u64 64) u128 128),Z2261,Z2261⟩,Z3359,(R (R Z4564 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4634 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1328,(R (R Z5772 u106 106) u112 112),Z1328,Z1328⟩,⟨(R u47 Z2406 47),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3445⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u63 Z1568 63),(R (R Z6448 u64 64) u128 128),(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2718,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5323 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),Z6972,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2883 u64 64),(R Z4025 u78 78)⟩,⟨⟨(R u86 Z1114 86),(R Z5496 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z7369 u64 64) u128 128),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R u121 Z3028 121),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4693,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1352,(R (R Z5820 u109 109) u112 112),Z1352,Z1352⟩,Z2576,Z3545⟩,⟨⟨Z436,(R Z4898 u78 78),Z436,Z436⟩,⟨(R u1 Z1663 1),(R (R Z6600 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2741 117),Z3823⟩,⟨⟨Z935,(R Z5383 u112 112),Z935,Z935⟩,⟨Z1951,(R (R Z7067 u64 64) u128 128),Z1951,Z1951⟩,(R u57 Z2927 57),Z4220⟩,⟨⟨Z1155,(R Z5552 u112 112),Z1155,Z1155⟩,⟨Z2189,(R (R Z7577 u64 64) u128 128),Z2189,Z2189⟩,Z3102,Z4398⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4784 u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1450,(R Z5843 u112 112),Z1450,Z1450⟩,Z2634,Z3589⟩,⟨⟨(R u79 Z532 79),(R Z5258 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,(R u53 Z2759 53),Z3866⟩,⟨⟨(R u4 Z982 4),(R Z5425 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R Z7141 u46 46),Z1976,Z1976⟩,(R u121 Z2943 121),Z4258⟩,⟨⟨(R u96 Z1213 96),(R (R Z5665 u106 106) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,(R (R Z7687 u64 64) u128 128),Z2239,Z2239⟩,(R u63 (R u47 Z3230 47) 63),(R Z4522 u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4822 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1506,Z6114,Z1506,Z1506⟩,Z2694,Z3675⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5288 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1827 4),(R Z6859 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u63 (R u53 Z2817 53) 63),(R Z3935 u106 106)⟩,⟨⟨Z1018,(R (R Z5473 u91 91) u109 109),Z1018,Z1018⟩,⟨(R Z2027 u111 111),(R (R Z7264 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2976 121),Z4303⟩,⟨⟨Z1288,(R Z5734 u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7772 u46 46),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3384,(R Z4570 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4584 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1302,(R Z5759 u106 106),Z1302,Z1302⟩,⟨(R u47 Z2308 47),(R (R Z7790 u64 64) u128 128),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3413⟩,⟨⟨Z250,(R (R Z4842 u78 78) u112 112),Z250,Z250⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6206,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,Z2700,Z3707⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z5295 u112 112),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u4 Z1836 4),(R Z6897 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2833 117),(R Z3988 u78 78)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2033,(R (R Z7292 u64 64) u128 128),Z2033,Z2033⟩,(R u63 (R u57 Z3000 57) 63),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4652 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1335,(R Z5792 u109 109),Z1335,Z1335⟩,(R u63 (R u47 Z2418 47) 63),Z3458⟩,⟨⟨(R u1 Z389 1),(R (R Z4881 u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u79 Z1593 79),(R (R Z6492 u64 64) u128 128),(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u53 Z2726 53),Z3763⟩,⟨⟨Z859,(R Z5333 u112 112),Z859,Z859⟩,⟨(R u53 Z1885 53),(R Z7005 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2909 u128 128),(R Z4041 u78 78)⟩,⟨⟨(R u86 Z1124 86),(R Z5532 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2123 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3073 u64 64),(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4702,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1398,(R Z5826 u109 109),Z1398,Z1398⟩,Z2598,Z3563⟩,⟨⟨Z464,(R (R Z5212 u91 91) u106 106),Z464,Z464⟩,⟨Z1706,(R (R Z6670 u64 64) u128 128),Z1706,Z1706⟩,(R u117 Z2747 117),Z3830⟩,⟨⟨Z956,(R Z5393 u109 109),Z956,Z956⟩,⟨Z1962,(R (R Z7106 u64 64) u128 128),Z1962,Z1962⟩,(R u121 Z2932 121),Z4230⟩,⟨⟨Z1177,(R Z5561 u109 109),Z1177,Z1177⟩,⟨(R u47 Z2207 47),(R (R Z7622 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3158,Z4411⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4796 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1471 u61 61),(R Z5850 u112 112),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2659,Z3596⟩,⟨⟨(R u4 Z560 4),(R (R Z5269 u106 106) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1799,(R Z6802 u46 46),Z1799,Z1799⟩,(R u117 (R u86 Z2783 86) 117),Z3876⟩,⟨⟨(R u4 Z990 4),(R (R Z5454 u91 91) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z1995 47),(R (R Z7162 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2948 57),(R Z4276 u106 106)⟩,⟨⟨(R u96 Z1226 96),(R Z5691 u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,(R (R Z7722 u64 64) u128 128),Z2245,Z2245⟩,Z3331,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4604,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1312,(R (R Z5764 u106 106) u109 109),Z1312,Z1312⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R Z7822 u64 64) u128 128),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112)⟩,Z3424⟩,⟨⟨(R Z302 u15 15),(R Z4857 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1535 86),(R (R Z6232 u64 64) u128 128),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2709,Z3729⟩,⟨⟨(R u80 (R u79 Z734 79) 80),Z5308,(R u80 (R u79 Z734 79) 80),(R u80 (R u79 Z734 79) 80)⟩,⟨(R u68 Z1851 68),Z6919,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2845 117),(R Z4001 u78 78)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5485 u91 91) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,(R (R Z7331 u64 64) u128 128),Z2052,Z2052⟩,(R u63 (R u57 Z3010 57) 63),(R (R Z4332 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4665 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1339,(R Z5799 u112 112),Z1339,Z1339⟩,(R u57 (R u53 Z2518 53) 57),Z3498⟩,⟨⟨(R u65 Z418 65),(R (R Z4886 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z6532 u64 64) u128 128),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R u53 Z2732 53),Z3780⟩,⟨⟨(R u86 Z895 86),(R Z5365 u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1909 117),(R (R Z7021 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2916 57),(R Z4194 u91 91)⟩,⟨⟨(R u86 Z1128 86),Z5540,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2145,(R (R Z7530 u64 64) u128 128),Z2145,Z2145⟩,Z3088,Z4378⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4722,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1420 u32 32),(R Z5832 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2606,Z3574⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5220 u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1734,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1734,Z1734⟩,(R u117 Z2751 117),Z3840⟩,⟨⟨(R Z968 u91 91),(R Z5399 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1968,(R Z7124 u46 46),Z1968,Z1968⟩,(R u121 Z2936 121),Z4242⟩,⟨⟨Z1181,(R Z5566 u112 112),Z1181,Z1181⟩,⟨Z2224,(R Z7656 u46 46),Z2224,Z2224⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1490,Z5864,Z1490,Z1490⟩,Z2665,Z3637⟩,⟨⟨Z609,(R Z5275 u106 106),Z609,Z609⟩,⟨Z1808,Z6831,Z1808,Z1808⟩,(R u117 Z2787 117),Z3880⟩,⟨⟨(R u68 Z1006 68),(R (R Z5464 u91 91) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,Z7175,Z2010,Z2010⟩,(R u57 Z2952 57),(R Z4288 u112 112)⟩,⟨⟨(R u57 Z1248 57),(R Z5717 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R (R Z7740 u64 64) u128 128),Z2256,Z2256⟩,Z3353,(R Z4555 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4624 u109 109) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1322,(R (R Z5769 u106 106) u112 112),Z1322,Z1322⟩,⟨(R u47 Z2402 47),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3430⟩,⟨⟨(R Z330 u72 72),(R (R Z4868 u78 78) u109 109),(R Z330 u72 72),(R Z330 u72 72)⟩,⟨Z1553,Z6362,Z1553,Z1553⟩,Z2715,Z3737⟩,⟨⟨(R u79 Z742 79),(R (R Z5319 u91 91) u109 109),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1859 68),Z6961,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2878,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u86 Z1108 86),(R (R Z5490 u91 91) u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2078 u72 72) u112 112),(R (R Z7352 u64 64) u128 128),(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,(R u57 Z3014 57),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4683,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1346,Z5814,Z1346,Z1346⟩,(R u121 (R u117 Z2550 117) 121),Z3506⟩,⟨⟨(R u65 Z427 65),(R Z4891 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6581,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u117 Z2738 117),Z3789⟩,⟨⟨Z914,(R Z5378 u106 106),Z914,Z914⟩,⟨(R Z1946 u46 46),(R (R Z7036 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2921 57),Z4210⟩,⟨⟨Z1137,(R Z5547 u106 106),Z1137,Z1137⟩,⟨(R Z2159 u46 46),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3099 u128 128),(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4775 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1438 96),(R Z5839 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2610,Z3583⟩,⟨⟨Z517,Z5232,Z517,Z517⟩,⟨Z1761,(R Z6727 u46 46),Z1761,Z1761⟩,(R u53 Z2755 53),Z3859⟩,⟨⟨(R u4 Z976 4),(R Z5422 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z7135,Z1973,Z1973⟩,(R u121 Z2940 121),(R Z4253 u91 91)⟩,⟨⟨(R (R Z1208 u22 22) u32 32),(R Z5570 u112 112),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2236 u111 111),(R (R Z7677 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3207 u128 128),Z4505⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4811 u78 78) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1498,(R (R Z6026 u64 64) u128 128),Z1498,Z1498⟩,Z2671,Z3647⟩,⟨⟨(R Z621 u15 15),Z5282,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1818,(R Z6852 u46 46),Z1818,Z1818⟩,(R u53 Z2807 53),Z3884⟩,⟨⟨(R u68 Z1013 68),(R (R Z5468 u91 91) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2024 u111 111),(R (R Z7247 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2956 57),Z4293⟩,⟨⟨(R u121 Z1279 121),(R Z5726 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,(R (R Z7762 u64 64) u128 128),Z2264,Z2264⟩,Z3373,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4638 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1329,(R Z5776 u106 106),Z1329,Z1329⟩,(R u63 (R u47 Z2407 47) 63),Z3446⟩,⟨⟨(R u4 Z346 4),(R (R Z4877 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u63 Z1571 63),Z6450,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u53 Z2721 53),Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5325 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R Z6978 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2904,(R Z4026 u78 78)⟩,⟨⟨(R u86 Z1119 86),(R Z5497 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2083,(R (R Z7387 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z3039 121),(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4694,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1358,(R (R Z5821 u109 109) u112 112),Z1358,Z1358⟩,Z2581,Z3546⟩,⟨⟨Z440,(R Z4901 u78 78),Z440,Z440⟩,⟨(R u65 Z1689 65),(R (R Z6626 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2742 117),Z3826⟩,⟨⟨Z938,Z5386,Z938,Z938⟩,⟨Z1952,Z7089,Z1952,Z1952⟩,(R u57 Z2928 57),(R Z4222 u109 109)⟩,⟨⟨Z1156,Z5555,Z1156,Z1156⟩,⟨Z2193,(R (R Z7587 u64 64) u128 128),Z2193,Z2193⟩,(R Z3103 u128 128),Z4402⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4785 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1453,(R Z5844 u112 112),Z1453,Z1453⟩,Z2635,Z3591⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5259,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1782,Z6767,Z1782,Z1782⟩,(R u53 Z2761 53),Z3868⟩,⟨⟨(R u4 Z984 4),(R Z5427 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R (R Z7144 u64 64) u128 128),Z1977,Z1977⟩,(R u121 Z2944 121),Z4265⟩,⟨⟨(R u96 Z1217 96),(R Z5673 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2240 u111 111),Z7691,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 (R u47 Z3231 47) 63),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4823 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1507,Z6126,Z1507,Z1507⟩,Z2695,Z3677⟩,⟨⟨Z657,(R Z5289 u109 109),Z657,Z657⟩,⟨(R u4 Z1828 4),Z6861,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2818 53),Z3963⟩,⟨⟨Z1023,(R (R Z5474 u91 91) u112 112),Z1023,Z1023⟩,⟨(R Z2028 u111 111),(R (R Z7277 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2977 121),Z4305⟩,⟨⟨Z1290,(R Z5735 u112 112),Z1290,Z1290⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7781 u64 64) u128 128),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3385,(R Z4574 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4590 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1305,(R (R (R Z5761 u106 106) u109 109) u112 112),Z1305,Z1305⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3415⟩,⟨⟨(R u86 Z264 86),(R (R Z4851 u78 78) u109 109),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 Z1530 96),Z6214,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2701,Z3710⟩,⟨⟨(R Z677 u46 46),(R Z5296 u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1837 4),(R (R Z6900 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2835 117),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5482 u91 91) u109 109),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2038,Z7320,Z2038,Z2038⟩,(R u57 Z3001 57),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4662 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1336,(R Z5793 u109 109),Z1336,Z1336⟩,(R u47 Z2459 47),Z3489⟩,⟨⟨(R u1 Z392 1),(R (R Z4883 u78 78) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z6494,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,(R u53 Z2728 53),Z3775⟩,⟨⟨Z864,Z5336,Z864,Z864⟩,⟨(R u117 Z1900 117),(R (R Z7008 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2910 u128 128),(R Z4042 u78 78)⟩,⟨⟨(R u86 Z1125 86),Z5533,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2125 121),Z7516,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3074 u64 64),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4704,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1415 u32 32),(R Z5828 u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2600,Z3564⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5214 u91 91) u109 109),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1712,(R (R Z6685 u64 64) u128 128),Z1712,Z1712⟩,(R u117 Z2748 117),Z3833⟩,⟨⟨(R Z964 u91 91),(R Z5394 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1963,(R Z7114 u46 46),Z1963,Z1963⟩,(R u121 Z2933 121),Z4233⟩,⟨⟨Z1178,(R Z5562 u109 109),Z1178,Z1178⟩,⟨Z2217,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2217,Z2217⟩,(R (R (R Z3179 u46 46) u61 61) u64 64),Z4413⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4797 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1472 u61 61),Z5855,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2660,Z3613⟩,⟨⟨(R u4 Z561 4),(R (R Z5270 u106 106) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1802,(R Z6814 u46 46),Z1802,Z1802⟩,(R u117 Z2784 117),Z3877⟩,⟨⟨(R u68 Z999 68),(R Z5455 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2004,(R (R Z7166 u64 64) u128 128),Z2004,Z2004⟩,(R u57 Z2949 57),(R Z4281 u109 109)⟩,⟨⟨Z1235,(R (R Z5709 u106 106) u109 109),Z1235,Z1235⟩,⟨Z2248,(R (R Z7726 u64 64) u128 128),Z2248,Z2248⟩,Z3337,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4606,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1313,(R (R Z5765 u106 106) u109 109),Z1313,Z1313⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z7826 u64 64) u128 128),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3425⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4860 u78 78) u106 106) u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z6290 u64 64) u128 128),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,Z2710,Z3732⟩,⟨⟨(R u80 (R u79 Z736 79) 80),Z5310,(R u80 (R u79 Z736 79) 80),(R u80 (R u79 Z736 79) 80)⟩,⟨(R u68 Z1853 68),(R Z6928 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2848 117),(R Z4008 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5486 u91 91) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2057,(R Z7339 u46 46),Z2057,Z2057⟩,(R u63 (R u57 Z3011 57) 63),(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4673,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1340,(R Z5800 u112 112),Z1340,Z1340⟩,(R u57 (R u53 Z2524 53) 57),Z3501⟩,⟨⟨(R u65 Z421 65),(R (R Z4887 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1643 96),(R (R Z6566 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2735 53),Z3782⟩,⟨⟨(R u86 Z901 86),Z5371,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1913 117),(R (R Z7026 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2917 57),(R Z4196 u91 91)⟩,⟨⟨Z1129,(R (R Z5543 u106 106) u109 109),Z1129,Z1129⟩,⟨Z2151,(R (R Z7538 u64 64) u128 128),Z2151,Z2151⟩,Z3092,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4724,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1431 96),(R Z5833 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2607,Z3575⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5225 u106 106),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1736,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1736,Z1736⟩,(R u117 Z2752 117),Z3841⟩,⟨⟨(R Z969 u91 91),(R Z5400 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1970,(R (R Z7127 u64 64) u128 128),Z1970,Z1970⟩,(R u121 Z2937 121),Z4243⟩,⟨⟨Z1182,(R Z5567 u112 112),Z1182,Z1182⟩,⟨Z2225,(R (R Z7659 u64 64) u128 128),Z2225,Z2225⟩,(R (R Z3183 u46 46) u61 61),(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4807 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1495,Z5866,Z1495,Z1495⟩,Z2666,Z3641⟩,⟨⟨Z618,(R Z5277 u109 109),Z618,Z618⟩,⟨Z1813,(R Z6835 u46 46),Z1813,Z1813⟩,(R u117 (R u86 Z2788 86) 117),Z3881⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2013,(R (R Z7226 u64 64) u128 128),Z2013,Z2013⟩,(R u57 Z2953 57),Z4289⟩,⟨⟨(R u121 Z1268 121),(R Z5718 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,(R (R Z7747 u64 64) u128 128),Z2258,Z2258⟩,Z3355,(R (R Z4562 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4629 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1325,(R (R Z5770 u106 106) u112 112),Z1325,Z1325⟩,⟨(R u47 Z2403 47),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3441⟩,⟨⟨(R u4 Z335 4),(R (R Z4869 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1564,(R (R Z6398 u64 64) u128 128),Z1564,Z1564⟩,Z2716,Z3738⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5320 u91 91) u112 112),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u68 Z1860 68),(R Z6967 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2880 u64 64),(R (R Z4021 u78 78) u112 112)⟩,⟨⟨(R u86 Z1110 86),(R (R Z5491 u91 91) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2080 u72 72) u112 112),(R (R Z7361 u64 64) u128 128),(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u57 Z3015 57),(R Z4349 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4685,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1347,(R (R Z5817 u109 109) u112 112),Z1347,Z1347⟩,(R u121 (R u117 Z2551 117) 121),Z3539⟩,⟨⟨(R u65 Z428 65),(R Z4894 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6585 u46 46),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u117 Z2739 117),Z3801⟩,⟨⟨Z917,(R Z5380 u106 106),Z917,Z917⟩,⟨(R Z1949 u46 46),(R (R Z7052 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2922 57),(R Z4214 u106 106)⟩,⟨⟨Z1146,(R Z5549 u106 106),Z1146,Z1146⟩,⟨(R Z2161 u46 46),Z7568,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3100 u128 128),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4776 u78 78) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1444 u76 76) u91 91),(R Z5840 u112 112),(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,Z2611,Z3585⟩,⟨⟨(R Z518 u15 15),Z5233,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1762 u106 106),(R (R Z6730 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2756 53),Z3860⟩,⟨⟨(R u4 Z978 4),(R (R Z5423 u91 91) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,(R (R Z7136 u64 64) u128 128),Z1974,Z1974⟩,(R u121 Z2941 121),(R Z4254 u91 91)⟩,⟨⟨(R u96 (R u86 Z1210 86) 96),Z5574,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2237 u111 111),(R (R Z7681 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3208 u128 128),Z4506⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4818 u78 78) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1499,(R (R Z6098 u64 64) u128 128),Z1499,Z1499⟩,Z2677,Z3651⟩,⟨⟨(R u79 Z637 79),Z5283,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u4 Z1822 4),(R (R Z6855 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u63 (R u53 Z2808 53) 63),Z3885⟩,⟨⟨(R u68 Z1015 68),(R (R Z5469 u91 91) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2025 u111 111),(R (R Z7256 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2973 121),Z4298⟩,⟨⟨(R u121 Z1280 121),(R Z5729 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2267,Z2267⟩,Z3375,(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4641 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,(R Z5781 u106 106),Z1330,Z1330⟩,(R u63 (R u47 Z2409 47) 63),Z3451⟩,⟨⟨(R u4 Z347 4),(R (R Z4878 u78 78) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1581 96),(R Z6478 u46 46),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2722 53),Z3758⟩,⟨⟨(R u65 Z845 65),Z5329,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z6981 u64 64) u128 128),Z1871,Z1871⟩,(R Z2906 u128 128),(R Z4029 u78 78)⟩,⟨⟨(R u86 Z1121 86),(R Z5504 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2086 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3052,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4697,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1363,(R Z5823 u109 109),Z1363,Z1363⟩,Z2582,Z3547⟩,⟨⟨Z459,Z5194,Z459,Z459⟩,⟨(R u65 Z1692 65),Z6634,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2743 117),Z3827⟩,⟨⟨Z940,(R (R Z5390 u109 109) u112 112),Z940,Z940⟩,⟨Z1954,(R Z7091 u46 46),Z1954,Z1954⟩,(R (R u57 Z2929 57) u61 61),(R Z4224 u109 109)⟩,⟨⟨Z1161,Z5556,Z1161,Z1161⟩,⟨(R u47 Z2194 47),(R (R Z7596 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3104 u128 128),Z4405⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4791 u78 78) u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1459,(R Z5845 u112 112),Z1459,Z1459⟩,Z2645,Z3593⟩,⟨⟨(R u4 Z548 4),(R Z5260 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1787,(R Z6775 u46 46),Z1787,Z1787⟩,(R u117 Z2780 117),Z3873⟩,⟨⟨(R u4 Z986 4),(R Z5428 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u47 Z1982 47),(R Z7148 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2945 121),Z4270⟩,⟨⟨(R u96 (R u86 Z1219 86) 96),Z5677,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2241 u111 111),(R (R Z7696 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4824 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1510,Z6130,Z1510,Z1510⟩,Z2697,Z3689⟩,⟨⟨Z658,(R Z5290 u109 109),Z658,Z658⟩,⟨(R u4 Z1831 4),(R Z6865 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2819 53),Z3966⟩,⟨⟨(R u53 Z1038 53),(R Z5476 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2029 u111 111),(R (R Z7282 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2979 121),Z4306⟩,⟨⟨Z1291,(R Z5736 u112 112),Z1291,Z1291⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7783 u46 46),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3386,(R Z4578 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4594 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1310,(R (R Z5762 u106 106) u109 109),Z1310,Z1310⟩,⟨(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R Z7796 u64 64) u128 128),(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R (R Z2395 u106 106) u109 109) u112 112)⟩,Z3417⟩,⟨⟨(R (R Z276 u72 72) u78 78),(R (R Z4852 u78 78) u112 112),(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,⟨(R u86 Z1531 86),(R Z6220 u46 46),(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2703,Z3713⟩,⟨⟨(R u80 (R u79 Z732 79) 80),Z5300,(R u80 (R u79 Z732 79) 80),(R u80 (R u79 Z732 79) 80)⟩,⟨(R u4 Z1838 4),Z6904,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2836 117),(R Z3993 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5483 u91 91) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2044,Z7321,Z2044,Z2044⟩,(R u57 Z3002 57),(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4663 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1337,(R Z5794 u109 109),Z1337,Z1337⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3491⟩,⟨⟨(R u1 Z398 1),(R (R Z4884 u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1637 96),(R Z6520 u46 46),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u53 Z2729 53),Z3776⟩,⟨⟨(R Z885 u22 22),(R Z5353 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1903 117),(R (R Z7015 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2911 u128 128),(R Z4043 u78 78)⟩,⟨⟨(R u86 Z1126 86),(R Z5534 u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2138,(R (R Z7521 u64 64) u128 128),Z2138,Z2138⟩,(R Z3075 u64 64),Z4373⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4713,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1418,(R Z5829 u109 109),Z1418,Z1418⟩,Z2601,Z3566⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R Z5215 u91 91) u112 112),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1726,(R (R Z6686 u64 64) u128 128),Z1726,Z1726⟩,(R u117 Z2749 117),Z3835⟩,⟨⟨Z966,(R Z5395 u109 109),Z966,Z966⟩,⟨Z1965,(R (R Z7117 u64 64) u128 128),Z1965,Z1965⟩,(R u121 Z2934 121),Z4234⟩,⟨⟨Z1179,(R Z5563 u109 109),Z1179,Z1179⟩,⟨Z2219,(R (R Z7642 u64 64) u128 128),Z2219,Z2219⟩,(R (R Z3180 u61 61) u64 64),Z4414⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4799 u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1473 u61 61),Z5858,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2661,Z3620⟩,⟨⟨(R u4 Z566 4),(R Z5271 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1803,(R Z6825 u46 46),Z1803,Z1803⟩,(R u117 Z2785 117),Z3878⟩,⟨⟨(R u68 Z1002 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2007,Z2007⟩,(R u57 Z2950 57),(R Z4282 u109 109)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5710 u106 106) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2253,Z2253⟩,Z3341,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1316,(R (R Z5766 u106 106) u109 109),Z1316,Z1316⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3427⟩,⟨⟨(R u79 Z322 79),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1539 96),Z6354,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2713,Z3733⟩,⟨⟨(R u80 (R u79 Z737 79) 80),(R Z5313 u91 91),(R u80 (R u79 Z737 79) 80),(R u80 (R u79 Z737 79) 80)⟩,⟨(R u68 Z1854 68),(R (R Z6931 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2857 u127 127),(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5488 u91 91) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2059,(R (R Z7342 u64 64) u128 128),Z2059,Z2059⟩,(R u63 (R u57 Z3012 57) 63),(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4674,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1342,Z5804,Z1342,Z1342⟩,(R u121 (R u117 Z2538 117) 121),Z3503⟩,⟨⟨(R u65 Z422 65),(R Z4889 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z6568 u64 64) u128 128),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R (R u53 Z2736 53) u61 61),Z3784⟩,⟨⟨(R u86 Z903 86),(R (R Z5374 u106 106) u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1924,(R (R Z7030 u64 64) u128 128),Z1924,Z1924⟩,(R u57 Z2918 57),Z4198⟩,⟨⟨Z1134,(R (R Z5544 u106 106) u112 112),Z1134,Z1134⟩,⟨(R Z2157 u46 46),Z7544,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3094,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4768 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1433 96),(R Z5835 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2608,Z3577⟩,⟨⟨(R Z514 u15 15),(R Z5227 u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1744,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1744,Z1744⟩,Z2753,Z3854⟩,⟨⟨Z970,(R Z5401 u112 112),Z970,Z970⟩,⟨Z1971,Z7131,Z1971,Z1971⟩,(R u121 Z2938 121),Z4246⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R Z5568 u112 112),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2230,(R (R Z7666 u64 64) u128 128),Z2230,Z2230⟩,Z3201,Z4493⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4809 u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1496,Z5869,Z1496,Z1496⟩,Z2667,Z3642⟩,⟨⟨Z619,(R Z5278 u112 112),Z619,Z619⟩,⟨Z1814,(R (R Z6838 u64 64) u128 128),Z1814,Z1814⟩,(R u117 (R u86 Z2789 86) 117),Z3882⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2016,(R (R Z7237 u64 64) u128 128),Z2016,Z2016⟩,(R u57 Z2954 57),Z4290⟩,⟨⟨(R u121 Z1270 121),Z5723,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,(R (R Z7753 u64 64) u128 128),Z2259,Z2259⟩,Z3357,(R (R Z4563 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4630 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1326,(R (R Z5771 u106 106) u112 112),Z1326,Z1326⟩,⟨(R u63 (R u47 Z2404 47) 63),(R (R Z7848 u64 64) u128 128),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3443⟩,⟨⟨(R u4 Z340 4),(R Z4873 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u63 Z1566 63),(R (R Z6446 u64 64) u128 128),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2717,Z3739⟩,⟨⟨(R u1 Z814 1),(R Z5322 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R (R Z6970 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2881 u64 64),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u86 Z1113 86),(R (R Z5492 u91 91) u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z7366 u46 46),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,(R u121 Z3027 121),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4686,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1349,(R (R Z5819 u109 109) u112 112),Z1349,Z1349⟩,Z2560,Z3540⟩,⟨⟨(R u65 Z430 65),(R Z4895 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R (R Z6597 u64 64) u128 128),Z1659,Z1659⟩,(R u117 Z2740 117),Z3806⟩,⟨⟨Z928,(R Z5382 u109 109),Z928,Z928⟩,⟨(R Z1950 u46 46),Z7066,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2926 57),(R Z4216 u106 106)⟩,⟨⟨Z1151,(R Z5551 u109 109),Z1151,Z1151⟩,⟨(R Z2162 u46 46),(R Z7574 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3101 u128 128),Z4397⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4777 u78 78) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1447,(R Z5841 u112 112),Z1447,Z1447⟩,Z2623,Z3586⟩,⟨⟨(R Z519 u15 15),Z5249,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1764 u106 106),(R Z6744 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2758 53),Z3861⟩,⟨⟨(R u4 Z980 4),(R (R Z5424 u91 91) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,Z7137,Z1975,Z1975⟩,(R u121 Z2942 121),Z4257⟩,⟨⟨(R u86 Z1212 86),Z5575,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2238 u111 111),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3209,(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4819 u78 78) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1500,(R (R Z6100 u64 64) u128 128),Z1500,Z1500⟩,Z2693,Z3671⟩,⟨⟨(R u79 Z639 79),(R (R Z5285 u109 109) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1825 4),Z6858,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2810 53),(R Z3895 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5471 u91 91) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2026,(R Z7261 u46 46),Z2026,Z2026⟩,(R u121 Z2974 121),Z4302⟩,⟨⟨(R Z1282 u91 91),(R Z5730 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2276,(R (R Z7768 u64 64) u128 128),Z2276,Z2276⟩,Z3382,(R Z4569 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4644 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1331,(R (R Z5789 u109 109) u112 112),Z1331,Z1331⟩,(R u63 (R u47 Z2413 47) 63),Z3454⟩,⟨⟨(R u4 Z353 4),(R (R Z4879 u78 78) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6480 u46 46),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,(R u53 Z2724 53),Z3759⟩,⟨⟨(R u65 Z849 65),(R Z5330 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),(R (R Z6991 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2907 u128 128),(R Z4034 u78 78)⟩,⟨⟨(R u86 Z1122 86),(R Z5506 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 Z2089 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3062,(R Z4361 u91 91)⟩⟩,⟨⟨⟨Z88,Z4698,Z88,Z88⟩,⟨Z1364,(R Z5824 u109 109),Z1364,Z1364⟩,Z2583,Z3548⟩,⟨⟨Z461,(R Z5198 u106 106),Z461,Z461⟩,⟨(R u65 Z1694 65),(R (R Z6650 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2744 117),Z3828⟩,⟨⟨Z944,(R Z5391 u109 109),Z944,Z944⟩,⟨Z1959,Z7093,Z1959,Z1959⟩,(R u121 Z2930 121),(R Z4226 u112 112)⟩,⟨⟨Z1174,(R (R Z5559 u109 109) u112 112),Z1174,Z1174⟩,⟨(R u47 Z2196 47),(R Z7601 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 (R u117 Z3136 117) 121),Z4406⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4792 u78 78) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1469 u61 61),(R Z5847 u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2649,Z3594⟩,⟨⟨(R u4 Z554 4),(R Z5261 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1790,Z6777,Z1790,Z1790⟩,(R u117 Z2781 117),Z3874⟩,⟨⟨(R u4 Z987 4),(R Z5429 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R (R Z7151 u64 64) u128 128),Z1984,Z1984⟩,Z2946,(R Z4274 u106 106)⟩,⟨⟨(R u86 Z1221 86),(R (R Z5680 u109 109) u112 112),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2242,(R (R Z7704 u64 64) u128 128),Z2242,Z2242⟩,Z3319,(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4838 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1519,(R Z6153 u46 46),Z1519,Z1519⟩,Z2698,Z3692⟩,⟨⟨Z660,(R Z5292 u112 112),Z660,Z660⟩,⟨(R u4 Z1833 4),(R Z6879 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u63 (R u53 Z2820 53) 63),(R Z3982 u78 78)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5478 u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2030,(R (R Z7286 u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2981 121),(R Z4313 u91 91)⟩,⟨⟨Z1299,(R (R Z5753 u106 106) u109 109),Z1299,Z1299⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7786 u64 64) u128 128),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3390,(R Z4579 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20089 ok20089)
