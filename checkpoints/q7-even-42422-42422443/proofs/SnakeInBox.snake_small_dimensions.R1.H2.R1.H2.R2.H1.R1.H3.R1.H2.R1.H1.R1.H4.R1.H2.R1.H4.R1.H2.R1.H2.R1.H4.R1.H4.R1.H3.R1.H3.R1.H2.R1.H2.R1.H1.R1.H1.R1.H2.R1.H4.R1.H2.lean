import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36260 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1153040262600785952) (lf 155653)) (node (lf 12013854883) (lf 112159246712908) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 9298194941127789690934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 729169) (lf 1022431476971077688) (lf 729169) (lf 729169))) (node (node (lf 1384593) (lf 3473723) (lf 8560262124484747264048) (lf 1384593)) (node (lf 837764100167843978) (lf 1080990361923141637) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980291) (lf 8412679180088710447180) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 1153009474932572172) (lf 893027) (lf 893027))) (node (node (lf 1543675923) (lf 3457393) (lf 1153043564356943952) (lf 1543675923)) (node (lf 1532083) (lf 981879282807242796) (lf 1532083) (lf 1532083)) (node (lf 7583965257) (lf 126451891093588) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992432) (lf 8191048004439824875540) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1532059) (lf 5637521415) (lf 1532059) (lf 1532059)) (node (lf 94905178124558541550600218) (lf 117653516222510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401685) (lf 1022431474152505358) (lf 5973401685) (lf 5973401685)) (node (lf 7986798679) (lf 1153043560464629782) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597573) (lf 3326223) (lf 1153035864822644772) (lf 1597573)) (node (lf 56628003282983) (lf 1144027564110495822) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151028807) (lf 9371864826031473524794) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 1044959920871243838) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3211591) (lf 1153035866164822072) (lf 11476787339)) (node (lf 130304007577765) (lf 1144046255673950320) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1035940072535146572) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 1153024868095590412) (lf 1958059) (lf 1958059))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 981879284820557868) (lf 16443187349) (lf 16443187349)) (node (lf 6107603027) (lf 9298194958719975735382) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014928) (lf 7969849205141493235732) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684845197) (lf 138547525812270) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 1144034160575987758) (lf 12685107373) (lf 12685107373)) (node (lf 14564262040) (lf 1022431474689376278) (lf 14564262040) (lf 14564262040)) (node (lf 1040507) (lf 1153029267081691162) (lf 1040507) (lf 1040507)))) (node (node (node (lf 565253) (lf 3277083) (lf 1153035864956862502) (lf 565253)) (node (lf 2751782949) (lf 138547525812308) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 8043744288718243676218) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 972891875365814352) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3490135) (lf 1153035866433257532) (lf 1171471)) (node (lf 34637770743823) (lf 1080958476085477420) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523106831) (lf 8855401038958056620110) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 7969714093854136991758) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026202252887867526) (lf 100064618266629) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 963870381587218478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 1144034160576233562) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007267) (lf 6936696430122569564182) (lf 2007267) (lf 2007267))) (node (node (lf 12819112087) (lf 1135007169977434117) (lf 12819112087) (lf 12819112087)) (node (lf 8523341871) (lf 7600977392753112088630) (lf 8523341871) (lf 8523341871)) (node (lf 696397) (lf 1022424878290599968) (lf 696397) (lf 696397)) (node (lf 14093884496544902529118) (lf 6936768493214165762080) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204817) (lf 3522861) (lf 8191201142220318539824) (lf 204817)) (node (lf 15637749925) (lf 1135026961187028997) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 1135009369001230394) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 6493893502061884063756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957261) (lf 3408231) (lf 1153040265016705092) (lf 5435957261)) (node (lf 7583703081) (lf 9371783753541599313964) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 1080981565829988436) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 1153024868229808142) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 1080958477629521964) (lf 10805780629) (lf 10805780629)) (node (lf 9076626847213796245654) (lf 112155823800366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1135039055815180400) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 7969840199041750106134) (lf 8121131109) (lf 8121131109))) (node (node (lf 999887088542466190) (lf 1026922978682372154) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4094107697) (lf 1080963973643927606) (lf 4094107697) (lf 4094107697)) (node (lf 140202699612375) (lf 1022420480646676518) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002353) (lf 1153024869437767712) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 286727) (lf 3293449) (lf 1153012775078117412) (lf 286727)) (node (lf 55528357404707) (lf 1144026464464650316) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926090784102505085681668) (lf 9372026953419035902006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585318751787155488) (lf 1130507972691607612) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 1646761) (lf 3375425) (lf 7010609525898806263864) (lf 1646761)) (node (lf 26941055082509) (lf 1135033558256893957) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 9298122895628379537484) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1153011673955860492) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3391859) (lf 1153049062452035672) (lf 10134659219)) (node (lf 12282388627) (lf 94566053740588) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 1135039055815114836) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 6936696429023057936404) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111115) (lf 119855693643822) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276715) (lf 131948912214062) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401625) (lf 1022401787740766228) (lf 5973401625) (lf 5973401625)) (node (lf 17114783959) (lf 7231844337501482516506) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3277077) (lf 1153049058962374692) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 125351037140999) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 8855364999165921312826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 1022431477776384068) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3440975) (lf 1153049060304551992) (lf 1155085)) (node (lf 130303739076749) (lf 139646433427461) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9298239989218691383372) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 1153035863212032012) (lf 1663147) (lf 1663147))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1098981675520901284) (lf 9371972904725949218860) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14430134467) (lf 1144031961552978006) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464106941382832) (lf 7969930269934786052116) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684796045) (lf 837769595309211702) (lf 12684796045) (lf 12684796045)) (node (lf 139100906021037) (lf 1144040757645852718) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245066955) (lf 1022405086678351898) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089211) (lf 8191327230915257237530) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1613957) (lf 3260709) (lf 1153049059096592422) (lf 1613957)) (node (lf 3288670245) (lf 1035945571099918422) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 9371909862027747311674) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 1044959922079203408) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 1153049060572987452) (lf 9961593089371192508422)) (node (lf 91277957943850287122169870) (lf 7527091331768779194412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 981897976518230094) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 6936723447322287325198) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410071) (lf 94566925844524) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091751) (lf 100063611633710) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 7674584207470803320854) (lf 2023651) (lf 2023651))) (node (node (lf 14966841505) (lf 1144014369836744758) (lf 14966841505) (lf 14966841505)) (node (lf 69823216672815) (lf 8486421108292781178934) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 1022439171941974048) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 8191147090228696973344) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598057) (lf 3457327) (lf 7969849220534656024624) (lf 598057)) (node (lf 1400875) (lf 1144034161180262490) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 7896134317226884448332) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 1153002877862707212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731956877) (lf 3211625) (lf 8560226107782356140102) (lf 9731956877)) (node (lf 132503030833297) (lf 8412634126500250615852) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781587041621250719886) (lf 1026940568519524436) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735087) (lf 8191291195521168441358) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 1135001673158066220) (lf 14563942553) (lf 14563942553)) (node (lf 3825655849) (lf 112158239719470) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 1022405085738827788) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 1153025968278323222) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581216882830) (lf 102263642062906) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1441185969646010416) (lf 8043744286519220420662) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17114587355) (lf 1022435873809694758) (lf 17114587355) (lf 17114587355)) (node (lf 17249059056) (lf 1153025968949411872) (lf 17249059056) (lf 17249059056))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 8191147092427720228900) (lf 548875)) (node (lf 11342749859) (lf 981897977524863054) (lf 11342749859) (lf 11342749859)) (node (lf 125907840311491) (lf 918836584202731578) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1022435875286089788) (lf 1876195) (lf 1876195))) (node (node (lf 1812045835) (lf 3522881) (lf 7305766438277950718008) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1144040757645852677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8855419052257054507084) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 7969786150348663422988) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 12416606373) (lf 8412679162496524402732) (lf 12416606373) (lf 12416606373)) (node (lf 132505178579089) (lf 1144052852273938516) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347177) (lf 1153009475469443092) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627467) (lf 126452897726510) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 981902372551442478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901705) (lf 1022435872601735188) (lf 8120901705) (lf 8120901705)) (node (lf 16577650871) (lf 6936768489915630878746) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3211543) (lf 8191183122324250886182) (lf 1335443)) (node (lf 127005875314855) (lf 131950321729620) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 963872580610719802) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 140752723673156) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3211601) (lf 7969849227131725791292) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 1144052852743716988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936861435992506508) (lf 981897974504915022) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389533805) (lf 1153002877996924942) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 3359103) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098981675520786580) (lf 9298239971626505338924) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 981902380672499858) (lf 8855473103149164445786) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958515) (lf 1153040261795479572) (lf 958515) (lf 958515))) (node (node (lf 103364831690892) (lf 963870384875814966) (lf 103364831690892) (lf 103364831690892)) (node (lf 2072765) (lf 138546787581998) (lf 2072765) (lf 2072765)) (node (lf 1126020317460381850) (lf 1022435873004388378) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675347516) (lf 1153049058291286042) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 319495) (lf 3227943) (lf 7969822198936891752496) (lf 319495)) (node (lf 7046832169) (lf 117656804851798) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 9371927876426256826426) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 1044959922616074328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 927820697673220230) (lf 3490145) (lf 8191291221909447508030) (lf 927820697673220230)) (node (lf 3288719405) (lf 9371765739143089799212) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 8855473096552094679118) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 7305703364793423233038) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893717) (lf 837764097751072812) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669479) (lf 102260219002926) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1144039658134372452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 8191102048734865047574) (lf 2056403) (lf 2056403))) (node (node (lf 12819062927) (lf 927843786745823290) (lf 12819062927) (lf 12819062927)) (node (lf 17114325175) (lf 8043708257722201391158) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 1022413883442593828) (lf 6376054863) (lf 6376054863)) (node (lf 141304358887615) (lf 7674674284960909033504) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1253511) (lf 3408183) (lf 1153029268558086192) (lf 1253511)) (node (lf 3959775267) (lf 125352379449351) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 981896874993287244) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 6493947545257412608012) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805715085) (lf 3391851) (lf 1153040265150922822) (lf 10805715085)) (node (lf 131953275011216) (lf 9371864818334892130348) (lf 131953275011216) (lf 131953275011216)) (node (lf 1712209) (lf 1135026961187029076) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1153040261392826382) (lf 16175194319) (lf 16175194319))) (node (node (lf 50031738707987) (lf 100064484048942) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511308765289750265880) (lf 963883575726948398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 1022424876948422668) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7969885235038023893014) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 927853682484691020) (lf 1319065) (lf 1319065)) (node (lf 1597507) (lf 9298122883533751631926) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 1022420481317765168) (lf 17114587343) (lf 17114587343)) (node (lf 3195139) (lf 7674737335355692335136) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 7969840206738331500580) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 113258758340686) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 8486421110491804434490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 1022424880303865918) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3227973) (lf 1153025970560024632) (lf 10403029131)) (node (lf 95119232770189) (lf 131950321795184) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 1153022669072302092) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 12685090965) (lf 9298122878036193493036) (lf 12685090965) (lf 12685090965)) (node (lf 1080978823360086160) (lf 1026938370838528086) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314385) (lf 1153022669609173012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805797005) (lf 8053440519) (lf 10805797005) (lf 10805797005)) (node (lf 4094124077) (lf 1035947767908483118) (lf 4094124077) (lf 4094124077)) (node (lf 119311374549144) (lf 1022405086409916438) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466033208) (lf 7010609509406131847194) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1089541) (lf 3326231) (lf 7674701309857208188966) (lf 1089541)) (node (lf 8486322021408760414342) (lf 9060679764) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023109831) (lf 1080966172667183162) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 1022439174492110918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112711552835723) (lf 3359063) (lf 1153029269363392572) (lf 112711552835723)) (node (lf 34637904994343) (lf 927836086473179180) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027648652) (lf 1135020364117213262) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693645) (lf 6493974567954688507918) (lf 7315693645) (lf 7315693645))) (node (node (lf 14429659287) (lf 3473791) (lf 14429659287) (lf 14429659287)) (node (lf 34638441930775) (lf 9372080991117006307372) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 1080983765390327898) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 8191048005539336503318) (lf 679987) (lf 679987))) (node (node (lf 10805797007) (lf 1035927978913873974) (lf 10805797007) (lf 10805797007)) (node (lf 4228341807) (lf 837769591886659638) (lf 4228341807) (lf 4228341807)) (node (lf 1024091) (lf 1022413883174158368) (lf 1024091) (lf 1024091)) (node (lf 1153060609606975676) (lf 6494001599448057430048) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1368199) (lf 3244331) (lf 7231970450385677025328) (lf 1368199)) (node (lf 12416524455) (lf 1035947767908483077) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 9298194943326812946490) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755017) (lf 140752723886174) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473615) (lf 3424613) (lf 1153043563148984382) (lf 3288473615)) (node (lf 7583703087) (lf 8043618180232095678508) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 1135020364117508174) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 7010591488410552565774) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268893333) (lf 1026915281966759980) (lf 10268893333) (lf 10268893333)) (node (lf 135801968320663) (lf 102262634922030) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 9372026979807314968678) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 7674674279463350894614) (lf 1728691) (lf 1728691))) (node (node (lf 14966513807) (lf 963872583899070522) (lf 14966513807) (lf 14966513807)) (node (lf 4228358177) (lf 963870381587464246) (lf 4228358177) (lf 4228358177)) (node (lf 69825364451415) (lf 1022435873675477028) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106302) (lf 7010609512704666730528) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1253509) (lf 3178809) (lf 7969930285327948841008) (lf 1253509)) (node (lf 12550774955) (lf 1144039658134208517) (lf 12550774955) (lf 12550774955)) (node (lf 5302214723) (lf 112158239785036) (lf 5302214723) (lf 5302214723)) (node (lf 1049465172316979368) (lf 6493974566855176880140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14027071633) (lf 3285391) (lf 8191327260602071187536) (lf 14027071633)) (node (lf 3959873587) (lf 8486430109994477797420) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 125352379449428) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788341966) (lf 5903633724897170210836) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1270064576834265106) (lf 112159246352430) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1531963) (lf 1080977167783411758) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 1022420479036063758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 1153035863883120662) (lf 8121147447) (lf 8121147447))) (node (node (lf 2886000675) (lf 981896878013235276) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 9298140897932261146678) (lf 14161584323) (lf 14161584323)) (node (lf 778273) (lf 140752723509296) (lf 778273) (lf 778273)) (node (lf 3482023) (lf 7969930276531855818784) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 1153043561135718432) (lf 548869)) (node (lf 12013887651) (lf 1135019265209892940) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 9371981917422762115126) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1044959920468590648) (lf 729121) (lf 729121))) (node (node (lf 1646737) (lf 3506491) (lf 1153040263674527792) (lf 1646737)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 8486466156383682871372) (lf 14698520779) (lf 14698520779)) (node (lf 1007725) (lf 7010501415318493364236) (lf 1007725) (lf 1007725))) (node (node (lf 1812111379) (lf 3482023) (lf 1153049061915164752) (lf 1812111379)) (node (lf 1466531) (lf 1026915279752036396) (lf 1466531) (lf 1466531)) (node (lf 7583965201) (lf 1135033558256894036) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510795824) (lf 1153006176934510612) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1794203) (lf 9060384814) (lf 1794203) (lf 1794203)) (node (lf 94905178124557991190806554) (lf 119852807913518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882133) (lf 1022439170734014478) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 1153049058022850582) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1138823) (lf 3178773) (lf 8191327236412815376420) (lf 1138823)) (node (lf 30239724199971) (lf 117656804573268) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630151012419) (lf 927843783457488954) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108474179749) (lf 140752723623998) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3227975) (lf 8191327247407931654200) (lf 13624270987)) (node (lf 103915728511117) (lf 1144046255808168048) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9298194953222417596492) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1153025967607234572) (lf 1859787) (lf 1859787))) (node (node (lf 1243039678253408260) (lf 3219847) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12684927125) (lf 9298140892434703007788) (lf 12684927125) (lf 12684927125)) (node (lf 6107619411) (lf 1080981566367072342) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 1153025968144105492) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805747853) (lf 139646903238702) (lf 10805747853) (lf 10805747853)) (node (lf 1548475) (lf 1144039658134208558) (lf 1548475) (lf 1548475)) (node (lf 1794139) (lf 1044959918186889238) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 7969930273233320935450) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1155205) (lf 3178789) (lf 8191327237512327004198) (lf 1155205)) (node (lf 3288670247) (lf 139647037456468) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 8855401027962940342330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1022435876628267088) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 43433863553039) (lf 3342681) (lf 8191327249606954909756) (lf 43433863553039)) (node (lf 34637770711055) (lf 94566053429292) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 963883578008715342) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177957) (lf 8191075022739054264334) (lf 16175177957) (lf 16175177957))) (node (node (lf 1253401) (lf 125353386082309) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 981884780365135918) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775721031) (lf 9372081016405773746266) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 7305631311597431685142) (lf 2007251) (lf 2007251))) (node (node (lf 14966595735) (lf 1135007170581987382) (lf 14966595735) (lf 14966595735)) (node (lf 34638576148527) (lf 918834385179476022) (lf 34638576148527) (lf 34638576148527)) (node (lf 1024085) (lf 1022425977802244128) (lf 1024085) (lf 1024085)) (node (lf 14093884496544902529086) (lf 7010555469509138186272) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335889) (lf 3359023) (lf 8560136023695180660784) (lf 335889)) (node (lf 12416589993) (lf 1135026961791287386) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 1144016568390189114) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 7969633027961332547596) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3424615) (lf 1153043563551637572) (lf 3288604689)) (node (lf 7583703057) (lf 918828887621337132) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 117655797940308) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 1153025967741452302) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 94566926450732) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651826838) (lf 963882476215304238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1144046255204139120) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 1153024868766679062) (lf 8121131093) (lf 8121131093))) (node (node (lf 999903581619568790) (lf 1080966174076698682) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4094107681) (lf 100063611879478) (lf 4094107681) (lf 4094107681)) (node (lf 14967070935) (lf 1022421580158320678) (lf 14967070935) (lf 14967070935)) (node (lf 141304291885296) (lf 7674701306558673305632) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 6936768495413189017636) (lf 548871)) (node (lf 10773096719422698307588) (lf 1144026464598868044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681079912863791333380) (lf 1135007169977974838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1022424880169648188) (lf 1859683) (lf 1859683))) (node (node (lf 7379454317793767374980) (lf 3408193) (lf 7969840217733447778360) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 1135033558861054054) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 9371909871923351961676) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 6936768482219049484300) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 3424627) (lf 1153049062854688862) (lf 10403094675)) (node (lf 12550824099) (lf 1135001672419541036) (lf 12550824099) (lf 12550824099)) (node (lf 114912858316945) (lf 1144046255204073556) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363537) (lf 7674566191972782178324) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14698373275) (lf 119855827861550) (lf 14698373275) (lf 14698373275)) (node (lf 105015911211163) (lf 8053751854) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 1022405086275698708) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783927) (lf 7969714100451206758426) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 3293461) (lf 6936768496512700645414) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 125353386082388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 927843785873408058) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 1022435875822960708) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 7231979464182001549372) (lf 9887652990688889487364)) (node (lf 130304812884109) (lf 139646903238776) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 1135019264605880396) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 1153040261258608652) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098981675520901268) (lf 8855473077860397006892) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14430134419) (lf 9372081014206750490710) (lf 14430134419) (lf 14430134419)) (node (lf 9445818463007429755056) (lf 8191291198819703324692) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 846764701211852940) (lf 918834388602028086) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091067) (lf 131949449314350) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868874) (lf 1022407285701640218) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056411) (lf 1153040262198132762) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1105927) (lf 3309861) (lf 6936804530807277813808) (lf 1105927)) (node (lf 3825541157) (lf 1080981567239487574) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 8855419042361449857082) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 140751447810128) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961593105863866925062) (lf 3490139) (lf 1153029269497610302) (lf 9961593105863866925062)) (node (lf 91277957943850287122137102) (lf 819749695819005996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100948774286038799349235726) (lf 9298140911126400680014) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 8191102044336818536462) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 94567060062252) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091735) (lf 1135007169977434158) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 9298240002412830916708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 7969732112650693017622) (lf 2023635) (lf 2023635))) (node (node (lf 10403111055) (lf 1144014369970962486) (lf 10403111055) (lf 10403111055)) (node (lf 12819325111) (lf 918834387595395126) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 1044959918857977888) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953183) (lf 1153018272367902752) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 79791760605869320014184452) (lf 3522863) (lf 8191210149419573297200) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 1035953265466703877) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 8486430127586663841868) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 7674521151578461880332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715087) (lf 3260777) (lf 1153035867104346182) (lf 10805715087)) (node (lf 97318323159184) (lf 8855355984270085161004) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125297806) (lf 1035947767908483156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 8560226076996030562318) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 1144008871808172037) (lf 14564139161) (lf 14564139161)) (node (lf 8120639543) (lf 1135019264605519918) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 1022413881831981068) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 7969876227838769135638) (lf 16980549861) (lf 16980549861))) (node (node (lf 1318945) (lf 1135009369605242938) (lf 1318945) (lf 1318945)) (node (lf 1441185969646010400) (lf 8486466144289054965814) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 140202699579599) (lf 1044959919260631078) (lf 140202699579599) (lf 140202699579599)) (node (lf 17249042672) (lf 7674728328156437577760) (lf 17249042672) (lf 17249042672))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 1153018272636338212) (lf 286739)) (node (lf 11611185315) (lf 1035941173053407310) (lf 11611185315) (lf 11611185315)) (node (lf 918844288368394372) (lf 7896125300132025040954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1044959920737026108) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3547567) (lf 7674701319752812838968) (lf 1812062219)) (node (lf 97318390292645) (lf 1144040758115811430) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 981896877006602316) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 8191147079233580695564) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 12416606357) (lf 8486466138791496826924) (lf 12416606357) (lf 12416606357)) (node (lf 1080978823360118984) (lf 981902374564741206) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856721) (lf 7969786154746709934100) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111115) (lf 131950321729582) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 1035945568885194798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901657) (lf 1044959918052671508) (lf 8120901657) (lf 8120901657)) (node (lf 66527500640313) (lf 1153018271965249562) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 3227927) (lf 7010609516003201613862) (lf 1597587)) (node (lf 127005875298467) (lf 131950455947348) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 981886979388637242) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 1022431477910601798) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270329483268) (lf 3244369) (lf 8191210156016643063868) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 1144052852877934716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1035941170838667342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 8191029986742780477454) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777044238889312262) (lf 3383707) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1499191) (lf 9372026947921477763116) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 1035947769116541018) (lf 5704933445) (lf 5704933445)) (node (lf 974947) (lf 1153043560330412052) (lf 974947) (lf 974947))) (node (node (lf 103364428988556) (lf 981884783385329718) (lf 103364428988556) (lf 103364428988556)) (node (lf 16980091053) (lf 139646433427502) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 1044959918455324698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 6493992592248802672672) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 581639) (lf 3260711) (lf 8191183127821809025072) (lf 581639)) (node (lf 7046897705) (lf 1135024762768031830) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 9298185936127558189114) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 140751984681048) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 3514795) (lf 1153035866567475262) (lf 1187857)) (node (lf 62125695688749) (lf 7527109346167288709164) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945547) (lf 9298194954321929224270) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484269) (lf 7674638246268285353998) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 94566926155820) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 963872580610506798) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 9372081021903331885156) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 1153012774138593302) (lf 2056371) (lf 2056371))) (node (node (lf 14966546575) (lf 927843786880041018) (lf 14966546575) (lf 14966546575)) (node (lf 139650796044470) (lf 927841586850152502) (lf 139650796044470) (lf 139650796044470)) (node (lf 8523604055) (lf 1022418281489170468) (lf 8523604055) (lf 8523604055)) (node (lf 141304358756543) (lf 7969822190140798730272) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1384583) (lf 3424567) (lf 7674737344151785357360) (lf 1384583)) (node (lf 3959775243) (lf 125353386246244) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 1026932871938080844) (lf 5167996995) (lf 5167996995)) (node (lf 1080992019110461640) (lf 8191048000041778364428) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11879456909) (lf 3441003) (lf 8560289158177139441734) (lf 11879456909)) (node (lf 131953274978448) (lf 927836086876094508) (lf 131953274978448) (lf 131953274978448)) (node (lf 44535523156041) (lf 1144034160575987796) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 8560289127390813863950) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738707979) (lf 100064618266670) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416639145) (lf 981897974504865838) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1044959917515800588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 8191246163922941165590) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319057) (lf 112159112200268) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 8486484158687564480566) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088654) (lf 1022424879364341808) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227907) (lf 7969885240535582031904) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 8191201135623248773156) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1135020364721520718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 8855355991966666555450) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 936853182742134846) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476770955) (lf 3260741) (lf 1153030368606601272) (lf 11476770955)) (node (lf 103915460059277) (lf 131950456012912) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448781) (lf 1026932873280389196) (lf 5436448781) (lf 5436448781)) (node (lf 1958115) (lf 7010609501709550452748) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220153) (lf 9371909854331165917228) (lf 16443220153) (lf 16443220153)) (node (lf 1080978823225868432) (lf 9298185951520720978006) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419314353) (lf 7010609506107596963860) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12684894363) (lf 9060679726) (lf 12684894363) (lf 12684894363)) (node (lf 8389107771) (lf 1080983764853276718) (lf 8389107771) (lf 8389107771)) (node (lf 14564376728) (lf 1022420479572934678) (lf 14564376728) (lf 14564376728)) (node (lf 13872496543862660726840) (lf 1153024869035114522) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 106501) (lf 3162395) (lf 1153025969352065062) (lf 106501)) (node (lf 1035927981128999046) (lf 138546787287045) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7896134315035445444742) (lf 102262635135034) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11611021453) (lf 3408215) (lf 1153030368875036732) (lf 11611021453)) (node (lf 26941189316623) (lf 94563637510188) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1144027563506171982) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 6936696425724523053070) (lf 7315693613) (lf 7315693613))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 837769590141796398) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704818709) (lf 9298239996915272777818) (lf 5704818709) (lf 5704818709)) (node (lf 111830139851395718072385586) (lf 1153006177068728342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819112091) (lf 1080963975053443126) (lf 12819112091) (lf 12819112091)) (node (lf 8523341883) (lf 8043618185729653817398) (lf 8523341883) (lf 8523341883)) (node (lf 6107603021) (lf 1022418281220735008) (lf 6107603021) (lf 6107603021)) (node (lf 1153060609606910140) (lf 6936723457217891975200) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1630343) (lf 3375405) (lf 7305757426680649449520) (lf 1630343)) (node (lf 15637749927) (lf 1035947770123173978) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1080966173204283450) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 140754334498910) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957263) (lf 3457381) (lf 1153049060707205182) (lf 5435957263)) (node (lf 3288703017) (lf 8855274919476792344620) (lf 3288703017) (lf 3288703017)) (node (lf 122609573945487) (lf 1144027563506466894) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523751535) (lf 1153022669206519822) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780631) (lf 1035922479140667397) (lf 10805780631) (lf 10805780631)) (node (lf 7010591510958326464662) (lf 1135009369000722478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653084887) (lf 1135033558257041510) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 7969822184643240591382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966841495) (lf 981886982274367546) (lf 14966841495) (lf 14966841495)) (node (lf 4228325425) (lf 981884780365381686) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 1044959919126413348) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099733975230) (lf 7674692299359418548256) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1384581) (lf 3359035) (lf 8191291214212866113584) (lf 1384581)) (node (lf 11611234443) (lf 1144039658604183652) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 1135019264605585484) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110232232) (lf 6936696424625011425292) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14027202705) (lf 3375473) (lf 8560262142076933308496) (lf 14027202705)) (node (lf 3959840803) (lf 8855364991469339918380) (lf 3959840803) (lf 3959840803)) (node (lf 7583965263) (lf 1135032458745249876) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834265098) (lf 113258757996590) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638710399003) (lf 113257751363630) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 1022421578547707918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 8191327228716233981974) (lf 8523800679) (lf 8523800679))) (node (node (lf 11208532131) (lf 1026932874287022156) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 9371927874227233570870) (lf 13624729795) (lf 13624729795)) (node (lf 6376071249) (lf 140754334122032) (lf 6376071249) (lf 6376071249)) (node (lf 3514795) (lf 8191291205416773091360) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 1153049058693939232) (lf 90119)) (node (lf 8338730055520019054755) (lf 1135019264605519879) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 1080963974181027894) (lf 55531042021443) (lf 55531042021443)) (node (lf 663585) (lf 140752723574840) (lf 663585) (lf 663585))) (node (node (lf 1384601) (lf 3522875) (lf 1153043562209460272) (lf 1384601)) (node (lf 33538124898341) (lf 126451891093509) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 8855401037858544992332) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 7969732107153134878732) (lf 892971) (lf 892971))) (node (node (lf 1812127763) (lf 3539313) (lf 8560289168072744091736) (lf 1812127763)) (node (lf 1466515) (lf 1035922479140995116) (lf 1466515) (lf 1466515)) (node (lf 101553901283135817486237712) (lf 1144040757645852756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312604388730732592) (lf 6493974571253223391252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 117653515911175) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 125351037141038) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973401673) (lf 140752723230734) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 6493974574551758274586) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204359) (lf 3195157) (lf 1153040262869221412) (lf 1204359)) (node (lf 56628540203047) (lf 119855827861588) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 8043708259921224646714) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497435301) (lf 140754334236734) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476885643) (lf 3260743) (lf 1153040264211398712) (lf 11476885643)) (node (lf 130304812916909) (lf 138547391594616) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 9371981929517390020684) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 1153029266142167052) (lf 1859755) (lf 1859755))) (node (node (lf 1220755) (lf 3375485) (lf 1220755) (lf 1220755)) (node (lf 16443023509) (lf 9371927868729675431980) (lf 16443023509) (lf 16443023509)) (node (lf 6107586627) (lf 9298239994716249522262) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 1153029266679037972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684894357) (lf 139647037456430) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 1080990361923141678) (lf 16980091067) (lf 16980091067)) (node (lf 6376087579) (lf 140752723296278) (lf 6376087579) (lf 6376087579)) (node (lf 1007675) (lf 8191291202118238208026) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1220741) (lf 3195173) (lf 1153040263003439142) (lf 1220741)) (node (lf 3825541159) (lf 981902375571374166) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 963872582892437562) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 999913473130086480) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 43433863536651) (lf 3359067) (lf 1153040264479834172) (lf 43433863536651)) (node (lf 91276186993368266130636814) (lf 1135001672419229740) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 43435743043599) (lf 9298122896727891165262) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517101) (lf 1153009475066789902) (lf 16980517101) (lf 16980517101))) (node (node (lf 1677910037) (lf 126452897726469) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091763) (lf 1035927976698888238) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 8855473108646722584676) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 7969714098252183502870) (lf 2007219) (lf 2007219))) (node (node (lf 12819112079) (lf 1135007169977434119) (lf 12819112079) (lf 12819112079)) (node (lf 69823216705591) (lf 7896125297933001785398) (lf 69823216705591) (lf 69823216705591)) (node (lf 1024077) (lf 1022431475360464928) (lf 1024077) (lf 1024077)) (node (lf 14093884496544902398014) (lf 7674638256163890004000) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598033) (lf 3408175) (lf 1153024870511509552) (lf 598033)) (node (lf 15637815465) (lf 1135026961187028999) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 9372080998813587701818) (lf 14564270277) (lf 14564270277)) (node (lf 108807456308923179341512744) (lf 1152999579327774732) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436088337) (lf 3457383) (lf 7969930297422576746566) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 7896125292435443646508) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125297862) (lf 1135024762163740756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 1153029266276384782) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 94567060668460) (lf 14563877013) (lf 14563877013)) (node (lf 9076653868811560468630) (lf 981896874993221678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 7674701301061115166742) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581619568782) (lf 1080966174210916410) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4094042145) (lf 1135007169977679926) (lf 4094042145) (lf 4094042145)) (node (lf 140202699612367) (lf 1022424878693253158) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249059068) (lf 7969849211738563002400) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 7010555471708161441828) (lf 155659)) (node (lf 88255274378863047984037892) (lf 113258758045774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1144014369366933558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 1022425979681292348) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3440961) (lf 8191201146618365050936) (lf 1138699)) (node (lf 33538124849165) (lf 1135033558256893959) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 8412697194487219961932) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 7010555458514021908492) (lf 811051) (lf 811051))) (node (node (lf 12013707411) (lf 3473779) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 1144008871808499756) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 138546787582036) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363505) (lf 7969714097152671875092) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550627475) (lf 125353251864622) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 138546787287086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385289) (lf 1022424877485293588) (lf 5973385289) (lf 5973385289)) (node (lf 16577781975) (lf 8191075029336124031002) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3326229) (lf 1153018272770555942) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 126450682986501) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 9298086856935755857978) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 1022439174357893188) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797105876965343236) (lf 3490127) (lf 7305766440476973973564) (lf 9887797105876965343236)) (node (lf 6936768500368374268044) (lf 139646433427463) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 9372081008709192351820) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1153043559793541132) (lf 1941613) (lf 1941613))) (node (node (lf 10256632912558071889926) (lf 3473789) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1098979476094877844) (lf 9298194935630231552044) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 1153035863748902932) (lf 974965) (lf 974965))) (node (node (lf 87971266199692) (lf 927841587856785462) (lf 87971266199692) (lf 87971266199692)) (node (lf 1548461) (lf 1135039055815114798) (lf 1548461) (lf 1548461)) (node (lf 1126021967331868826) (lf 1022424877887946778) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056379) (lf 8560289133987883630618) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3162407) (lf 7010591507102250238000) (lf 122887)) (node (lf 7046766629) (lf 1080981567373705302) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 981886981401952314) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 140752723771472) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13892722831) (lf 3539291) (lf 1153030369009254462) (lf 13892722831)) (node (lf 91277957943849737030778894) (lf 8855256905078282829868) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 9371927887421373104206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 1153012773601722382) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 819749699107340332) (lf 2214797333) (lf 2214797333)) (node (lf 135802505339063) (lf 1144014369366392878) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 9372026978707803340900) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 1153011674626949142) (lf 2023603) (lf 2023603))) (node (node (lf 12819062935) (lf 918836587491065914) (lf 12819062935) (lf 12819062935)) (node (lf 140200551866551) (lf 9298077847537477845046) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376087631) (lf 140752723378208) (lf 6376087631) (lf 6376087631)) (node (lf 141304358953151) (lf 6936804522011184791584) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1106053) (lf 3309873) (lf 1153025970023153712) (lf 1106053)) (node (lf 3959791659) (lf 1035953267681312868) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 9298086866831360507980) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 7969669056758351577100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879456911) (lf 3309929) (lf 8191327255104513048646) (lf 11879456911)) (node (lf 131953275011240) (lf 918828890037256236) (lf 131953275011240) (lf 131953275011240)) (node (lf 8781650092566125265038) (lf 1080983764853276756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1153035863346249742) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161576596) (lf 1144008872278605868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639529) (lf 1144026463994478638) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1022418279878557708) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072821) (lf 1153029266813255702) (lf 2072821) (lf 2072821))) (node (node (lf 270361) (lf 1135009369739460666) (lf 270361) (lf 270361)) (node (lf 1441185969645944864) (lf 8855401025763917086774) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 14967038159) (lf 140752723427366) (lf 14967038159) (lf 14967038159)) (node (lf 3162371) (lf 7969876233336327274528) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3293453) (lf 8191183121224739258404) (lf 548883)) (node (lf 15369281699) (lf 1080977169192976462) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 8043699252721969889338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 140752723607612) (lf 1859779) (lf 1859779))) (node (node (lf 2885804043) (lf 3178821) (lf 7969849224932702535736) (lf 2885804043)) (node (lf 103915728511147) (lf 1144040757645852679) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996941) (lf 9298140910026889052236) (lf 5167996941) (lf 5167996941)) (node (lf 2056429) (lf 1153018271025725452) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 12685041813) (lf 8855401020266358947884) (lf 12685041813) (lf 12685041813)) (node (lf 941365585509941392) (lf 9298140915524447191126) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419347153) (lf 1153018271562596372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698373275) (lf 131950455947310) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 117655797940270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048106303450790821912) (lf 140752723279892) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164312) (lf 8191183115727181119514) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597603) (lf 3277079) (lf 7969840207837843128358) (lf 1597603)) (node (lf 819747502366670982) (lf 8926462036) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 127007486173379) (lf 1026922976333430842) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 972886377807675462) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11610988683) (lf 3260753) (lf 8560145037491505184828) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 819749693805674540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 1080977167783460942) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194605) (lf 1153003977508569102) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256777044238822162438) (lf 3408255) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772796951) (lf 1135001672419835948) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385285) (lf 9298194960918998990938) (lf 5973385285) (lf 5973385285)) (node (lf 974899) (lf 7010456384819777716246) (lf 974899) (lf 974899))) (node (node (lf 103364831641740) (lf 1026920779659116598) (lf 103364831641740) (lf 103364831641740)) (node (lf 1564735) (lf 1144052852273938478) (lf 1564735) (lf 1564735)) (node (lf 745557) (lf 1022407286104293408) (lf 745557) (lf 745557)) (node (lf 1153060609606975724) (lf 6936714450018637217824) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1171591) (lf 3309863) (lf 1153022671488221232) (lf 1171591)) (node (lf 11342766245) (lf 1135024762902249558) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 140752723837016) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3375461) (lf 8191327250706466537534) (lf 1140973581)) (node (lf 3288719401) (lf 837764094328520748) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 1080977168320561230) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 8191147080333092323342) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959257) (lf 94567060373548) (lf 5972959257) (lf 5972959257)) (node (lf 100617327796375) (lf 981886979388424238) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 1080990362460094566) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 6936768487716607623190) (lf 1859795) (lf 1859795))) (node (node (lf 14966841499) (lf 102263507550266) (lf 14966841499) (lf 14966841499)) (node (lf 4228358201) (lf 9298086854736732602422) (lf 4228358201) (lf 4228358201)) (node (lf 8523604047) (lf 1022420480512458788) (lf 8523604047) (lf 8523604047)) (node (lf 140204310257855) (lf 8191183119025716002848) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646727) (lf 3473719) (lf 8191246178216592326704) (lf 1646727)) (node (lf 90067113590792198824411146) (lf 1135032459349426276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107537483) (lf 1035940071327039564) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110461608) (lf 1153006176397639692) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14026940557) (lf 3457387) (lf 1153043563685855302) (lf 14026940557)) (node (lf 1080961228892078224) (lf 7896134299634698403884) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5436465229) (lf 1035953265466703956) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 1153043559927758862) (lf 16040911055) (lf 16040911055))) (node (node (lf 1270046982567772170) (lf 102263507337262) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416639129) (lf 1026933971449659438) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 140752723214348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1153030366324899862) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 112159246417996) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8855419040162426601526) (lf 13356277955) (lf 13356277955)) (node (lf 778329) (lf 1022431476434206768) (lf 778329) (lf 778329)) (node (lf 3260675) (lf 8191246169420499304480) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1153024869706203172) (lf 1204357)) (node (lf 1368103) (lf 1135020364117164039) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 918836586618650682) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 1022431477373730878) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624254603) (lf 3342661) (lf 7969930289725995352120) (lf 13624254603)) (node (lf 103915728511141) (lf 1135039056419192944) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 9298185946023162839116) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056431) (lf 7969840193544191967244) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 12416491669) (lf 8486484153190006341676) (lf 12416491669) (lf 12416491669)) (node (lf 1728595) (lf 8855473100950141190230) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 7969840197942238478356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094669) (lf 138547391594542) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860077) (lf 119854821228590) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311374549144) (lf 1022424877619511318) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496542763149099064) (lf 7305766421785276301338) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 172037) (lf 3195163) (lf 1153030367398641702) (lf 172037)) (node (lf 1035927981061849222) (lf 138547391594580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1135009369000935482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 140750776721478) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13758734477) (lf 3424599) (lf 7969930291925018607676) (lf 13758734477)) (node (lf 34637904994319) (lf 963864884029014060) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523139599) (lf 8043744299713359953998) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 7305631307199385174030) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429642899) (lf 3539327) (lf 14429642899) (lf 14429642899)) (node (lf 34638307581975) (lf 927841584031383598) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 9372026973210245202010) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023669) (lf 6493974572352735019030) (lf 2023669) (lf 2023669))) (node (node (lf 14966595739) (lf 1080963975187660854) (lf 14966595739) (lf 14966595739)) (node (lf 4228309039) (lf 9297996782744185028662) (lf 4228309039) (lf 4228309039)) (node (lf 8389353557) (lf 1022420480244023328) (lf 8389353557) (lf 8389353557)) (node (lf 1139548161054703804) (lf 1153012774809681952) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 204807) (lf 3391789) (lf 7674692308155511570480) (lf 204807)) (node (lf 11879653541) (lf 1080983766396960858) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 9298239979323086733370) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 140753059471464) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 3539301) (lf 1153035866970128452) (lf 2214731789)) (node (lf 3288702993) (lf 837764096744439852) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 9372081009808703979598) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211023) (lf 7010609502809062080526) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393367) (lf 1035922481355735084) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 1144016568389681198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 1144040757646000230) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 1153022669743390742) (lf 2007157) (lf 2007157))) (node (node (lf 14966841487) (lf 981886982408585274) (lf 14966841487) (lf 14966841487)) (node (lf 4228325409) (lf 1026920777310175286) (lf 4228325409) (lf 4228325409)) (node (lf 69825364418639) (lf 140752723410980) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099197104318) (lf 7969840204539308245024) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1646725) (lf 3391803) (lf 1153035865627951152) (lf 1646725)) (node (lf 12550758563) (lf 1144039658134208519) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 1144026463994544204) (lf 5302214667) (lf 5302214667)) (node (lf 1080992018976014504) (lf 7010483400919983849484) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7674638256168252850316) (lf 3408241) (lf 1153040265822011472) (lf 7674638256168252850316)) (node (lf 3959840787) (lf 9298086849239174463532) (lf 3959840787) (lf 3959840787)) (node (lf 7583965261) (lf 1144039658134208596) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 1153003977911222292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269907) (lf 5637521413) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665770) (lf 1135020364117164078) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 1022424877082640398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 8560262110191096102934) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476967587) (lf 1035940073541779532) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 9298185933928534933558) (lf 14161600707) (lf 14161600707)) (node (lf 6376071201) (lf 1022420481854636088) (lf 6376071201) (lf 6376071201)) (node (lf 3547567) (lf 1153035864554209312) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 8560036937906308562980) (lf 155655)) (node (lf 1351717) (lf 1135019265344110668) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 9298239977124063477814) (lf 55531042086981) (lf 55531042086981)) (node (lf 5973352481) (lf 1022421581634715708) (lf 5973352481) (lf 5973352481))) (node (node (lf 1646745) (lf 3350935) (lf 1153049059767681072) (lf 1646745)) (node (lf 33538393350181) (lf 126452897874022) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 963882478497087564) (lf 13893198019) (lf 13893198019)) (node (lf 909411) (lf 8191093036038052151308) (lf 909411) (lf 909411))) (node (node (lf 3422773267) (lf 3359091) (lf 1153043564893814872) (lf 3422773267)) (node (lf 12550856883) (lf 1080958476085788716) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 131949449314388) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363561) (lf 6789122476433113088020) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627467) (lf 117656804573230) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 126450682986542) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901719) (lf 140754333843470) (lf 8120901719) (lf 8120901719)) (node (lf 17114783975) (lf 6936696432321592819738) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335431) (lf 3227925) (lf 1153043561404153892) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 125353251864660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 8412643141396086767674) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 1022425980218163268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 1153043562746331192) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 138547525812344) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 1080976068808933452) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 1153030365653811212) (lf 2056395) (lf 2056395))) (node (node (lf 1253525) (lf 3391869) (lf 1253525) (lf 1253525)) (node (lf 846777896962130068) (lf 9298185928430976794668) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14698602707) (lf 1135024762164019286) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 1153030366190682132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684894349) (lf 837769595174993974) (lf 12684894349) (lf 12684894349)) (node (lf 12685107373) (lf 1135033558256893998) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 140754333909014) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 1153035864151556122) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1351813) (lf 3227941) (lf 1153043561538371622) (lf 1351813)) (node (lf 7046766631) (lf 1026938371845161046) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 9298122885732774887482) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1022439175163199568) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 1153043563014766652) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 1144008871808188460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 9371909873022863589454) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 1153011674090078222) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797335) (lf 8926461959) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957911) (lf 1080963973643681838) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 9298194966416557129828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 1153009475603660822) (lf 2056439) (lf 2056439))) (node (node (lf 14966595727) (lf 1135007170716205110) (lf 14966595727) (lf 14966595727)) (node (lf 69823216705583) (lf 8043699250522946633782) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389304397) (lf 1022435873407041568) (lf 8389304397) (lf 8389304397)) (node (lf 14093884496544365527102) (lf 7969786161343779700768) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598041) (lf 3440943) (lf 7674701315354766327856) (lf 598041)) (node (lf 15637881001) (lf 1135026961925505114) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 927853679062138956) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487591464) (lf 6051198665889813790732) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5436219409) (lf 3539303) (lf 8191291226307494019142) (lf 5436219409)) (node (lf 132503030833321) (lf 8043699245025388494892) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191291231262545068174) (lf 1144031961552699476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 1153030365788028942) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1080976068271767598) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 1144052852273938552) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 7969849206241004863510) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581619536014) (lf 102263507845178) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 3825606689) (lf 1144014369366638646) (lf 3825606689) (lf 3825606689)) (node (lf 14967070927) (lf 1022431475763118118) (lf 14967070927) (lf 14967070927)) (node (lf 141304291885296) (lf 8191210140623480274976) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 7969786163542802956324) (lf 286731)) (node (lf 10773348921001831055364) (lf 963883579015348302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907571876035) (lf 9372080996614564446262) (lf 125907571876035) (lf 125907571876035)) (node (lf 843875) (lf 1022431477239513148) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3473729) (lf 1153024871048380472) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 8486484170782192386124) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 7674638245168773726220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 3506547) (lf 14161191059) (lf 14161191059)) (node (lf 12685090995) (lf 8043744281021662281772) (lf 12685090995) (lf 12685090995)) (node (lf 132505178579145) (lf 139646433427540) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 8191075026037589147668) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111123) (lf 126452763508782) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 139646433132590) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901717) (lf 1022431474555158548) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 1153009475872096282) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 3162391) (lf 7674674288259443916838) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 126452897726548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 9371873833230728282170) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 1044959921273897028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 7674701321951836094524) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 139647037456504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 963883575726997582) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194661) (lf 1153049057351761932) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777027746147745798) (lf 3539325) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098981675118133396) (lf 9371981911925203976236) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14698569875) (lf 9298185953719744233562) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 8191327227616722354196) (lf 958563) (lf 958563))) (node (node (lf 103364831690900) (lf 100064618512438) (lf 103364831690900) (lf 103364831690900)) (node (lf 16980091053) (lf 1144046255204073518) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331803290) (lf 1022425977399590938) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 1153043560733065242) (lf 2072701) (lf 2072701)))) (node (node (node (lf 188423) (lf 3211559) (lf 7674674293757002055728) (lf 188423)) (node (lf 3825606697) (lf 117655797940231) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 9298140900131284402234) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 999917871176597592) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3318163) (lf 7969930293024530235454) (lf 13892706443)) (node (lf 1450033) (lf 9297978762848117375020) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 9298185947122674466894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 6936768483318561112078) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410069) (lf 837764097616855084) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 918836583665713198) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1135032458745413732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056419) (lf 7674593214670058078230) (lf 2056419) (lf 2056419))) (node (node (lf 14966546583) (lf 918836587625283642) (lf 14966546583) (lf 14966546583)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 140754333990944) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887647) (lf 7010591498306157215776) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1187975) (lf 3359031) (lf 8191237171017337569328) (lf 1187975)) (node (lf 3959808043) (lf 125353252028516) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 963882476215369804) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1153003977374351372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940559) (lf 3359083) (lf 8560262136579375169606) (lf 14026940559)) (node (lf 1080961228892078224) (lf 9298077842039919706156) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781650092016033906830) (lf 119854821228628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 8191327224318187470862) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269787) (lf 1144008872412823596) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 113255335444526) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 1022420478901846028) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 7674737329858134196246) (lf 2007269) (lf 2007269))) (node (node (lf 270353) (lf 1144016568860000314) (lf 270353) (lf 270353)) (node (lf 1441185969377509408) (lf 963870383869182006) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 17114587351) (lf 1022418282294476848) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 1153029267484344352) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 3326221) (lf 7010609514903689986084) (lf 548899)) (node (lf 11611218085) (lf 1080977169327194190) (lf 11611218085) (lf 11611218085)) (node (lf 1026930679425286276) (lf 8412634134196832010298) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 140754334220348) (lf 1859747) (lf 1859747))) (node (node (lf 9597722763) (lf 3195205) (lf 8191210153817619808312) (lf 9597722763)) (node (lf 97318390292621) (lf 1144040758250029158) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 9371927886321861476428) (lf 5436448837) (lf 5436448837)) (node (lf 1941707) (lf 8191183108030599725068) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 12685090981) (lf 963864886311043116) (lf 12685090981) (lf 12685090981)) (node (lf 1080978823360118928) (lf 9371927891819419615318) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057660081) (lf 7969822183543728963604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805797013) (lf 8926461998) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 1135024762163740718) (lf 1548349) (lf 1548349)) (node (lf 14564376776) (lf 140754333892628) (lf 14564376776) (lf 14564376776)) (node (lf 13872496543863466164280) (lf 1153022670011826202) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 1153024869840420902) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 8053751815) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 1035930175722389562) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472331) (lf 3424597) (lf 1153025970828460092) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 918828887084220460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 113257751412814) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501029) (lf 1153006176531857422) (lf 8389501029) (lf 8389501029))) (node (node (lf 12282175639) (lf 3441023) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930791) (lf 1144008871808794668) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385237) (lf 9371981937213971415130) (lf 5973385237) (lf 5973385237)) (node (lf 811059) (lf 7674539171474529533974) (lf 811059) (lf 811059))) (node (node (lf 10805797015) (lf 1035927978779656246) (lf 10805797015) (lf 10805797015)) (node (lf 4228341815) (lf 7600896327959819272246) (lf 4228341815) (lf 4228341815)) (node (lf 745549) (lf 1022408385615937568) (lf 745549) (lf 745549)) (node (lf 9445872513900345131196) (lf 1153011675298037792) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1237127) (lf 3326247) (lf 7010609521500759752752) (lf 1237127)) (node (lf 11879653543) (lf 1144031962157006934) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 8855473085556978401338) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 140754334449752) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731791) (lf 3391845) (lf 1153040264614051902) (lf 2214731791)) (node (lf 3288719377) (lf 7896044227642150830124) (lf 3288719377) (lf 3288719377)) (node (lf 122609573945543) (lf 9298239990318203011150) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 1153018271159943182) (lf 1957999) (lf 1957999))) (node (node (lf 5973155865) (lf 981879285827190828) (lf 5973155865) (lf 5973155865)) (node (lf 105015642742935) (lf 1080966172666970158) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 9298240003512342544486) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 1153018271696814102) (lf 1859763) (lf 1859763))) (node (node (lf 12819030159) (lf 102263641767994) (lf 12819030159) (lf 12819030159)) (node (lf 4228358193) (lf 9371873831031705026614) (lf 4228358193) (lf 4228358193)) (node (lf 52232909938767) (lf 1022424878559035428) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099734106334) (lf 1153022670414479392) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1187973) (lf 3522871) (lf 1153030368069730352) (lf 1187973)) (node (lf 11611234467) (lf 1135032459483644004) (lf 11611234467) (lf 11611234467)) (node (lf 5167996939) (lf 1080976068271833164) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 6051252709085342334988) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879587985) (lf 3506539) (lf 1153049061244076102) (lf 11879587985)) (node (lf 1466419) (lf 8412643133699505373228) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1080989262411497556) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 1153049057485979662) (lf 17114718415) (lf 17114718415))) (node (node (lf 1270064574753816586) (lf 102263641554990) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717040758936) (lf 1035941170838618158) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798002144061571222) (lf 1022401787338113038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 8191291199919214952470) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 963882479503720524) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 981884782378696758) (lf 13624713411) (lf 13624713411)) (node (lf 778321) (lf 1044959919931719728) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 1153030366995988512) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1153030367264423972) (lf 1335429)) (node (lf 30239724216359) (lf 1135020364855738446) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9298077849736501100602) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 972881979761164350) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403045515) (lf 3162439) (lf 8191291218610912624696) (lf 10403045515)) (node (lf 97318390243469) (lf 1135039056553410672) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 8855473095452583051340) (lf 5167947789) (lf 5167947789)) (node (lf 1958091) (lf 8191201122429109239820) (lf 1958091) (lf 1958091))) (node (node (lf 1243006692703223812) (lf 3539321) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443187365) (lf 8855419034664868462636) (lf 16443187365) (lf 16443187365)) (node (lf 5839167571) (lf 1035945570093285462) (lf 5839167571) (lf 5839167571)) (node (lf 141303419117745) (lf 1153024868632461332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12684845205) (lf 138546786975751) (lf 12684845205) (lf 12684845205)) (node (lf 8389107757) (lf 1135026961187029038) (lf 8389107757) (lf 8389107757)) (node (lf 119311374549144) (lf 1022425977131155478) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 1153025968546758682) (lf 1024123) (lf 1024123)))) (node (node (node (lf 303109) (lf 3244315) (lf 8191291208715307974694) (lf 303109)) (node (lf 1384489) (lf 138546787287047) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1144016568389894202) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 140752723689542) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 8191291220809935880252) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 981879282806931500) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784583) (lf 8486466157483194499150) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 7674566188674247294990) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429905047) (lf 94566925828103) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 100061195714606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1135026961187274842) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 6789122477532624715798) (lf 2056437) (lf 2056437))) (node (node (lf 10805764239) (lf 100064618807350) (lf 10805764239) (lf 10805764239)) (node (lf 8523341879) (lf 9371783759039157452854) (lf 8523341879) (lf 8523341879)) (node (lf 8389353549) (lf 1130507970812559392) (lf 8389353549) (lf 8389353549)) (node (lf 2089087) (lf 6789194540624220913696) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598023) (lf 3457325) (lf 7969840213335401267248) (lf 598023)) (node (lf 12416524453) (lf 119855828107354) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 9372026955618059157562) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 5903597691702104670220) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 3359079) (lf 8191327254005001420868) (lf 3288473613)) (node (lf 7583703085) (lf 9297996777246626889772) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 981902372551442516) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 7969840194643703595022) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 1080958477495304236) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 927853678659469358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 9372081023002843512934) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 7010609507207108591638) (lf 8389599349) (lf 8389599349))) (node (node (lf 855771900466610318) (lf 1026922978548154426) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228259873) (lf 1035927976699134006) (lf 4228259873) (lf 4228259873)) (node (lf 122610245099727) (lf 1022418281623388198) (lf 122610245099727) (lf 122610245099727)) (node (lf 9408965512754617893054) (lf 8191201133424225517600) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1253521) (lf 3440955) (lf 8191327243009885143088) (lf 1253521)) (node (lf 12550758539) (lf 1144039658738401380) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 8043744298613848326220) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 7674566187574735667212) (lf 909421) (lf 909421))) (node (node (lf 1204243) (lf 3441009) (lf 8560289163674697580624) (lf 1204243)) (node (lf 1499315) (lf 963864884029325356) (lf 1499315) (lf 1499315)) (node (lf 5436448785) (lf 1080990361923141716) (lf 5436448785) (lf 5436448785)) (node (lf 13577312605488510992464) (lf 5903651739295679725588) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269899) (lf 8926167086) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 1144027563506122798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 1153040261929697302) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476983971) (lf 1080976069815566412) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 6376005665) (lf 1022424879901212728) (lf 6376005665) (lf 6376005665)) (node (lf 3383707) (lf 8191327234213792120864) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p36260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e4674523780d6083491ac8451005201e403812111f220a2919c511011522ce4028911116548c6174808aa45f098c17548479222211a916ca7b14fe022a915c0ef011548a688e83e8a44f05ac04552258bb63312911c14902ae1532442c381110a169a910c52707fa10ea90fc249041548763d586f709121f7c3a585aaa4171eac2d785ad0d3e482a90dd2010b621aac297852d04f609dc01b512d830223361d3912c910b221444988cca4331ea43c386f30fb1485e3d283c511a109c61368271041522f648c88bca42b234c456521391262212908c4690ae9483e43a88e5920623928c8c7a5078a4642498c2d1059121ee498887b0f871e843e1873506f948368958924a4171d2c3ef52098d2e1a540c185aea40f1e941db9190a40b0eac3d687baa32f183c8cb52038ef61b843e052018d461d542d851ff884a18d28fec933111147ee28484e8a3f30e7c16883eca3ef119c04551f58f5a44541c9911706160c348e051f38d8a1fa241dc921107545ee8bd806aa22b1eb4354827d04fe44528f8c46d011547be291854ca3db18fc33c51eb8d8e1c828f4c6db0f8123d647a868ea3cf1bbc3eb51e58f121f5a8f1c79f0efa1f128dfc7ad0eb20c2c18691bf0b65249e3d685ad0eb20e523fbc7f7124d478627b8702a3bf06042cd51dd8daa02f415948c5926623123e3c7a10f8d476e37387c6a3b31bbc3ee51d7924e24a444548d18efe1f123fdc7fb11a1166e3d6830707960e3a2cbc597010e166a8eac7ad079e1f7a178c26505d50bb6178808105d9474e3d68195236915ee3c8813f06c915d62bd874b0ae9474637487a10efe0f243e151cf8de21aaa8e6c48b090e00da8e5d19f23931e843bd86e10f8518e63078638a38f184c37a84390f1a19328e2c47f235523be12d82550c511ffe3ff88ef0d1d470e3098617046d232e3fd88ca918f24a446351c1891e46fe2468036a37b12142408036a3770b7c38051b991c624da8dbc6150c2e00da8dac5270bc616ca8d9c77d0bba1f028d8c18d032200da8d7c927125223f23f7c7ef103203228d6d11b11f546ae36a9160a3531e843e151a785be1c0a8d2c6110ed61b2c31451a38f2204fc1af51a1817a0ac28cfd183126121ae3ac857c8ffb1ff443547f98f421fe28cec3e1067d238e48c88e2a33709bc163519984d60b4c16348f191e21a3a8cbc4250c7146564728903117d21a615782b501e60bca3fcc26b07821f2449c87f910d20b441635193817a0ad28c8c2f906f9463e13782f90705463628f854aa31711942d051898a4e1e442f1813f0af91f063d087c0a30f13ec381518584de0b641635183926624928c0c90310d145fe3d0826f078e0b343e4917d90d2240c49c423580b208d28bdc8f9100d0c26184875b022a0d7a31dc3f508790cc602c863b046d0c9e1938745066145e602c8257046905ee1a6837682f3149c2d6410f82f600340bc410d821e04343ad517786020e328bac2ff06bd45ce2a9855b0eb545c602281630115456e31f846122b5190630986410d5545be0fd821aa2db016c1fd847f087545ae02c8277046d45a612b8255055d137626e83fb0875459e1c5916583fe0a028b1c45b08ba12ba8b0c7ad04f21aaa8adc05922b5457e02c82590115457624186aaa2b708e401a843e8acb15ac2b2875aa2b3117426b8518a2af016c230808aa2ab40148a9c6fd1ff9454630987a90f0e1d6a8a7c19703360cba8a6c1a3034e0cba8a5c71b06ee021c33d514988d61c6433d4845924621128a3c25500b207ec11c514580b2095c11d489f9242227a8a1c7a70d961dac3db514188d6022a89fc9250ffe21ec483837d0d1a1cea340c6810d0a1cec1be890b123221fa89ec07f0b3144ee0c78193006d44ae499887a8a2f1e8417c877f070644d43e145138a26020c28b5113a22616ca894c433006d44968558e9b093242ba6a2c7a1078e1ba413787c7226a0e025d2cba51aae170c67f4d3186020cba5d2cba50f4e1b4c1d987e90f7534763d383b30f792e965d28b2a8c4f18443134cd19066244440e4ba5974a327e6ab8c9f225234c264fc18319fe170464f83b122792e9635f8d59174a1ffc49287a1073e44ec3d84c578f56120c2d84ba59ab224c462b8d571a8a2e942e785d50ba634c46688d1d1aab1eac0c19124974b35643d0912b0f8e0f045d24d459a8a16e46984d458b921e842f185e71a3a33443be913e98af0ec46ac87a7126223bc8948d310306315c3de87431aaa17242d64c57a27a327c36087a70f421a5c34c86cb0b5e445c6a285e718ae1834668826d0dce11c43474d558f4e1e843a185b11aaa12243b98cd1227f1b9c3e0513d8f4e1b4424187bd0e8616c2448c7fd112144ee3b38cfea273104401b51378f56149c2ef84890b5544c63d585270bbe12242d9487d8f4244c43ff8925225e21f43fb89350f8a1f1c396867f0f6144be1bf8731225d44d649a9133925221f2898c7a110f624c41bf87350f8944be1c086850f6144b613c8390a2571ba45d251298b6a33fa893c58f0f31449624485270b65448e3d086e904d61f0c347893511e324a447851218ebe1af43d8511f85a21ba41e083e90f864476444911b926624c288cc7fb1275445e2d88759072544562d891138a5a14bc01b511187f6110a887c78b0fbd443603f808505e919d6137826d158519ce33980890ce9) (ReplayFast.packedGroup 6 0x1e4c883511987ea10fa88bc5830f29444e01d92689a2f1e7c92b49338f56486a442c7a5110924a630791948d071eac88946818d061a02491c79f225d24863d0911e92331e048ff47f98dd21fe248bc6e922fd2446131914a921f1eb488b4517878a145a486c60f2231241e0278d169207183c92c49018f52498247cc26324a109c601f827091ef00fc90f48f58dbe4662475c6d52325237e1e1918e91a31e8446843818f4a0e0230ec60d0c39047e01e811e8c6b183c31a420d807e0832107c03f041d082e01f820a88170104205440980821022206c041081902be01d80ae816300ec05840ab807602aa056c03b015902ce01d80b28263013c098412f809e04ba09ac04f026904ce0278132825b013c09640c7809a031a064c04d0191032e02680ca84530144114422b80a208aa113c051044d08be028822e824700f4091422d80a208b2090c03d024110a602984288857014c215442780a6109a216c05308591f163d087c48c6f183c31b485d9252217246bc92911ad202e499880a91a724cc46f48b9926622e2437c93310dd006647c8018913723e444d485391f2214a424c8f91091204e47c8812916b23e4475481f91f2207a452c8f91169228e47c88a48fe724443f9489992222262428c91110a120ce4888832904f244441348939222228a43bc89310ed218644988609183234c46048f3920623d2476c9031201236648c8916916f246445b489d92322362443c8871139230e44388c2914f221c45348cf919e23b2436c8cf10d9215646788549097233c42547f192461fc244bc923112d20f6491883c8fdb24843f6484d9242213239dc90f0e752166486873a9017241c39d468f91ee1a3a404c8f30d1d09d642c827480d7202c0354803901201aa400c80300d51fd6400806a80331fd400c47f38fe600623f8c7f10031476e3d091da86fb1e941be43838f4a0e0a1bfc7a506fd44863cf91208f931e843e445a78f46169a30fc60d0c3d1886306862087f7016c1fd52658f524992931c61324c54a5e2849296a5271b1c949522180b64882466c7ad119944b63d6912ca3b31ea48ec51e78f52479a90ec5e5243947963d491e48663095c19852c184aa08d2477c61111dd18ee02d863aa3671b9c8d951b58f5646d20bcc7ab02f145de3d6917689bb016c26e516f84aa45ba8b3c0a522cd456e12d915aa293099c8a4423780b208da11cc059047108f602c823c887f016c21f444380b6110a21ec05b087910ee02d843a8883016c220511180b644423edc7a90fb51f663d487d88fbb1ea43ee47d78f521f5a3efc7a90fbd443e3d4910e8477016411d421b808e086a2d7c7ab0b5d16b63d585ac872b1eb41ca45b38f5616ca2d5c7ab0b5516c63d585b08f731e9c3dc42058c2e0812200c6150801034602a80d08c9b184c326414180ae050205fc043017d18a630886288c5b1844316464b8c26192a324c6130c91191e30986468c8b184c322441580921052209c049082510660248418882f012420b441b8092106a1c6c7ad07190e3e3d6838e87231eb41c843938f5a0e4a315c6110c5518be308862e8f7b1e9c3de47bb8f4e1eea3dbc7a70f6d1ed63d387b4a4031eac90051c380b2470a744c28b050e3a223f6c7ed00314afe035811f104a200a854c65506d642a295ed08721061e4c82a52bba5760b6416f8ac4a5772eb41688b30a57310fc30a83fd0eb54ade3ad811b255d4ad6352827f04fa1d6c959c5290a5600da958cfe12182181c86252af8d4a1a8c05391b6a55b0d740ed8360a5573f8484783e720c94aa60158530a54f06d40d78099017d44663708636915b1e8437384cd0f92446445643fb87f610f2952c05b0ae94a8e85383e720054a8677182bb20754a7e2ea85d319894a7637486e1174d4a6e2ea85cf19954a6624580cf014d4a5e378847f09d54a5602b805906c94a4e37885090e4d4a4688d88d4a517183c372878325154a3e3b2928d84de4a261e39288a517089431b52898dd221ee3cf887aa3fb1d9435b87b18f3e1ec242fc90310bd218e8fe8862a23b44741f55287907605d2942c26f240d4a0e14a86aaa503087416782c6a3071bb4391487b8f62460c43d48ab920622aa93fc3c1077625d293ec5d90f8149ee497889107d149e637582c6a3971e7c8e587b0a4ef15543ad5275808a011c939c30107460cba938c26d0732481a92ec2d124b949be3508726a4db4604440490b92321474485526b9266218a924d24900d549a603592490165499e03b807b05d5499637787d8a4c71bb432352618bde479a92fd12b1111497613582c6a4b70e9c15a48db9206236a3f7c04d0fdd49663708634900b2444402806a916722cc035523580d648d410552578eca1adc306832d0656081c1cb861f0f62495646c89191255494e0ae808a905f2484417525182ce48fa484c92912121cea927c547141d201e403806aa49b0aec2a38986904b248c412524b80d602ac924c80f1005345e080812e998f172c2e685cf198d33369248d170ba23332924c5d30baa32f2923d2470b6a16dc63d5247992a170467852438776490a439c91910e5491648c890b92161cea40cc9211031489692292251a2949162ec85dd19952ef61dd83bf177946563c0854b232a18d2921c3b91769203e491880ea48305a491fc0f7011548f607c808aa477203c4918830a473)) (q (ReplayFast.packedGroup 6 0x41fa92ac7790eee2fc2405c80b122545e692a861c90c71cd41be45658de2142423f91ab09d613949c886c70e36098c07693950f4e1aac4318277096615949d491790f9a191c9d545658de2142423f84eb01da1394363834d2782159488c47a78f4e1ea43f251ab83ba1424378847f09d2142437886c727361c9413187d3272211fc8d593c1277e0dda9e0c34d0692498a8d5c2630fa611fc3f287a70d5646ac041845b05d60a5c25953bf80fe4ea29cdc47f0d8e142437881dd09d211848d5850908fe1bc40ee84e908c21b1c21ac4350cd24e6a9dbc10502594e5e04980c8a72311fc36385090c2618449db87490c26185c28486c708fe4e3c378872504c64e4402a939503ba033c0eb84e5273a44649cb53bd8dd209bc43d53918de2142436386130e9211fc274916327214eee0b1832ea7730ccc1bb417b8a1211fc378817b09d207742724e379c6e37a43198e50a76f099c33c8467095d4ec629b8120a74302f4175539f9096200a431c263274105ee02d863108fe1b1c28486f102f61c94327826708c219e430891ab09d64e7c3d487e10f9a1aac3b7886322324ae4188862e90c74ed4050876f04d2030402d841d08fe4e3c1da8577273a1d649d8827d03fa09dc1e8877506ce0ddc0b1832f072e4edc9dc87970ec62c2c4318b8ca773246c48a88e5226618d43728b4b240e2d6a9dbc7750ebe1e5c48d891511ca1fdc31a867f0f614ed61a5815d06ed4ec60508269018211fc9c783b506ce1d0c3ac92b303fa09dc0669171065e0e5c9d88b352767170c58453b1a762170c4318bb0a763218c5c553afa75e2cd41cd8adca75f0e7c1cc8c6090c71b9416882c910c60fa29cfc5090de21b1c0bd872508fe18c423082670cf246ac275938f0e8e03341ba9156a73b4acc2bb53998ef647248dc89028e8f11fc8d584eb0c22016c9c783770ede05740b1939908661d1c3a687590aed1d1e9ce87470e961aac05083d303a209f408d8036a73b15dc3a886ab256a0f4a8d5c47f0bda4e620bdc6310a121b1c23f938f0de21c6c13191ab010601fc07680f306ee05ec27584b3068a1f4c88c83f50fca4e743d3939f082d46ae38d86310d8e142437893ab23554eb613782c8a757098c23f87a90fa61f3427593950aca446425982970d564e441e8921f810e0dda88cc45b22311596131805b08fe4e3c219842f011605742bb87430eb21d549cf8565243d4e9e46c8936a357098c318847f0d8e142437887e5274e1db49d4874923554ea61e9916105d54e9e131805b0a121b1c23f938f06ea458c04553a583ee082a9d1c29f043515962b286ab09d64e8614b9394a73f016c30886290aca1aac3ad81fd09d60284959539d8ed64e6e20b84aea73344642575397817a12ca9cac0ed05d54e4e1cc8b18a71f012402184b2a357098c02d847f07a61eb49c793910d5646ac1c4838507160bac95c807726ad4e4630a8755087e17b427581d70aed4e3e131805b00fa020c22d82eb0966458413c83a1060202e414f91b7065e042c1c9538da1ae42941ed9082a717147c405538988e244ba9c3c11f270b209441853838dea1aaa9c0c6e90f914dfe3b683a506021edc34c8392a6fb13d4642537b849a45ea9b5c307079a4dac9b646218d7218829bcc07f05e54dde1fe8530a6eb1dcc3e25373a6e233842c78d22a6e3161c2c08d06a6df09e41d3838ca6db1e2c1e687d8a6d71a841ca49238736248a9b4c6d30f6d4d9e37a878d087219129b2c76f0eb54d8e06e80b28c43101c310536184320cba8bbc3a322ed4d7e1d19342a6bb0c0495a9176a6b70dac3cc5359a39a1aaa969c76f25a54d5e95a8392a6ab11fc98ac6f526294d4e36693518ede189a9a7c78d0c994d362c1854ca69708643145349844a0b1a9a3c783268b0894945920fa41e0cfa9a1c301071d44be375912ea68309fc1c8533f8c9e191a99ec8d90f314cee3af87671a0d4ce6402881ca66f022404285a08a9f10742a7437f85f20dfa99ac25904754cce39e87450fb21a841c6533185a20fa2997c16706ed4cb61d082b2a65701fc28d532986020caa96fc3a725bd4bde28f92f6a64f0864992c6cf0c5d4c8e0c591f4a643120c987531f8316315a98ec39904da0e0298dc8d910fd4c6613c838c916722cc282531784260aba98ac43909c94c4e1fc8412a6231e1c37987d6a61f1b5405e84b4a61b1afc1cf87b0a617193c20e8644a6071914325869111de4c0c11a53098c9e4c1e2bf8794a60b233c332519fa33e1ec2981c1fb0c514c061fa843aa5ff3ff47fb84c11d894bf6450889708154bee12d8234a5f31024443806aa5ef160c2a552f58d961dac3da52f392324bc63ca92ef91a6244a976d0011fee151c7a352eb86ce0ca2961c6cb25854ba63fb8914a5cf05ac2cf52e582d61682971c2670ced4b863b086530f2d4b7e13c8392a5bb099c33d52db87460e4a96cd00520021e4c7eb52d7a546421296ac653232b1ae48ca52d384320ca2968d11f22154b3e7b4854721ad4b362cb9106a597094c122890ca5931fc440d52c782624b1641787f4a5871dac31352698dee4792930c587220d496636887baa4af15642cf52518da21ed290fc4170965486e3b191ff8b1e1e528ccc5270b554656203861ca327161c3ca518f84ca19ea8bfc6f70fad452e45488bd0a9544be13588f289cf1a7c273511fa14e) (q (ReplayFast.packedGroup 6 0x71469b8fab1de246840499397017a206c755880f01611626043808908ba11a41bb90f1220e07045a085491efd141e07c86fb0a0e146c043808908d60ddc85445078df6141c23f85890cf619cc13086cd0c5e071488c84ee8b1312440dd8d370b122e4c5ca8985157a16442c98655017a444c75745898922161c2c4858513322b0c5ce9113017a172c75650a99682161c2c08b8a96832d045c990a91729430e07c911f2186146a88fc087011211ac22e846906ee08ec179908720ee420c95e902d210a18cc2a18d1ea187141c23f90c305da1b5405e81c509de446425b50c3997e48448424f2d910e20b265fc1690b3d2ae607c85010df6144ca028519010e11a42318cbf0fb61f743c58f2d06ee4ffc55c90c320da41941ea9054a1870b6416f8ac3157a161c9c64cbf81f21bec28c808708d2117423594050a26140498883cf037607140e083d127fe08ec65f82d921861f5c3a58c5706ee4e7488591071f0243d488f854717294e769ce85cb0ba22dca9cecb910b9a2dc265fd08720ee420c76b9085205a18cc2a184c7197d430e37d851301f214642318f2d27fe2ae434f869108d211743dd85af2186468416f92118bea420a861d0c7220e3e0487a85472185468655e85cb157d3cb634f8691034e12da55cc69f0d2202f425b45018df649a43c487db2342140407c81c10a3211749084501a342140416f82e305b20b3c8f2869f0d421a443c487db24d24ed48808f2d1572173455f81bb23693cb688094010b9a50241598ea9033606947d38f2d02064e72a04c1a7017a06643dd85af173e17145b25401a8020acc05e8b5f0f7617145be540187662df498785c516bd4ed628082df05b2479434f926909f613f455c930f16bd468628091e50d421a4493493b528124684a0082670bf2502e88092378dfa442a32bc03f0cae194491b51a185be0b641678ffd22aa13ec27e8261157246845af5409a76a140498886fb28123ff480191550bf64004236867aa8134ed42fc8605220150061f390a10bfe4a8a9dac50105be0b8c16c87890fb649a437d851309225014a0093b50a3203bc07a8ec51d02023c057880d1032031a9dad00308d6117423490050ae640042ba8527276a3f5c3c98b9d0b9a2deaa02c08901021462a00c50107ce49a437d851305be0b8c16c87890fb64f5c28c845d08d215d49da92a327f717f485253d781ea4fec9eb808f18d54fee07785f91de94f5e07a8491018e206c40780b318d717e475645018f121f6c93486fb0a02144c9ff8491210a500484184690a32034c07780f51dae3a5404780ad101a2064a0280c68a031e243ed853f0a0231ac030850322023ff40dd81c503823e9c7768f7901264f5a635c53f0f121f6c280940927f61bec176828318d613f47fe80f705e608fc12e8257204241040dd81c503ee082c7d38eed10861fbe04987eea7f71bec27d91011ffa173407b82f304c642840dd81c503823e9c7768f79012605249e24c6b8df65024176850123ca1a7c9fd930f18d54fee80185f71ff931ae934931118d62d7c3c487db01ee0bcc12b83d1178208949fd85f72081502684293df8bee41f2280c501210a17fc83e450183de1bec176828327be0bcc11f826304ae17e42805407889a2012280c28303de07b488090a7208e13f428083e300a2444c86382a31d594f7e07980ed0bf244047568ef509f613f404793df0191501616c86fb27fe500484184690a3203e4a01c5f91f9550062bf85fd1f9603e40e0851908ba15d29ffc0fb0a324ff604482f2a7f742148a2904690d71e4409f886b0af54fe6476888ea7ef1b4c9fac76d0f794fce25184ab0d550d8e125803f009e05248bd435b86c61d341ad53f1909a08a221ac0e908694fbe413881c822f045c3ad53ed82020482034c06700ca01a4105884b105620549f5c11f001a02aa9f4c53f0b310d4e1a983470eb54f9e4258814a7cb204405553e38c46105a9f0c10302414f7e9e680aea7bb135c2b6843aa7b720c49ecc82502414f5e2d293c4a7ab04049e9c121104620bc48353d1909a210a9e7c84b10554efe04793bea79b203c40d53cb80fe14529c2c11f270a04ba9dfc0c9277e206a9e2c10502ee04bc419883ea77f203c056539d812202ac9c8c177271f20ec40647c3a23644ac3e151f791162224899911b0f8546ae3ab874906c11cce3d2873311e6220449c87c28e671ccc39b9129a352355689a837c9a6f12242f385b2970f4acc9ce8573027a44a23d3c25f04351d1e0a39397020a2074419812e8acb01248fb4015a2f601ac41a88a7026200542134435812e02fa0bdc7a70a121bc436385650e4a099c9da847f23561394230864f00b613ac9c8817b271e0d9c3558269014210d433c8747278e12d425780e92232455c8b8939d1aaa059c0e88277035e0e5c9df87e1170e34cc2da8d00970f34dc2da8d05170e4f145824d3797322c749e28d36a77f0e5c1b387e507a24f249df8d5aa793170c2dc8ceaa78f0d343e683d2a78b1dcc49053bf98b2300468192070ef21d8c9df53c391b21e5a3a3c05b08fe4e3c1e583890e8e1dbc3e692b5257110d6378850908fe46ac36384e50aca1c942308434a783230448e53bfa6361e5a9d5c5230a3e33c29c9c7770b0e172c2a550c3a1860e6c9c950c3988e0e7c56b50bda18642f42ff8fdca75319fc8d4539b8b96) (ReplayFast.packedGroup 6 0x51c477845698ad215c43ad54759dae0f9c76d547384b208e2a38c0511d9a014c7738d871b0a181c2fe8eed1dea117426b93dd0ada1104019803507fa190c3ad83550282021411a546f858640aaa36c25704ca192a9c9c523272551ae185827d07194bee32692fb0c8951a631782610c4d503e27e84fb16bd104636684110c5d406e3b0940e9d3f3a7c80d828920c1519e38b870f0d55233e0ca91bf28cd20aea3283928ccf199c467882aa8cf0654a328394a37f1d648df54658d5209f413f8682a8c7148c2d3533d877e23441b5933d126d51863bf91a8a62b11fc2849314a8035004489545f890616aaa09c6b70ca6504aa2ec81f1081516e3629204a8b3169c465893b23651cae8cf87c08e531cac34887289233183c48c454f8252153aa2bc6f70be24752a2ad30d235e46eaa29d2e90f29514683583d920c1513e2f087de9fc73f147f183db1fa14bce36e860f0caa4bcaa26d2e90f31512e2bf8576a37f16cc24791bea89310e43c68572a4fb1df493e5447a3a606543548394a88b19743ca5443926e23643ca5441890646d2a1fc7e10f6d50f612e82eaa8771e549778634a87346a4345837ca86f1e5ca1ac8d911fd50ce16f828ea8630c1c1c651bb8d6a46eaa17c6690dda1c82a16c6ef23c9125624a829090b323cc42c542ba74e46a2a14c41b20e1509e233841aa84b1b6c1dd8732a8470eec1369128a8431094494541f86d60edc938941da4be0fa2a0dc7a90f16506617f875aa82f1b6c35984fd0dfd50561338376a7e31b6c3b9865d27e246a2a09c939126e236c46c861f0f2e4bae10392eaa813502449c48d791ae23f29e1d3c3126d504632e861f281a1e5aa07c65d0c39503646b8914a817446c8d4540991da1c02a00d11b0f814fee8d687c0a6971b3c9a5535d8f5a4d729f8d1ad0dfd4f5e9eb8b010b722c2a9ebc5b50b862c8a9dac2c3044d4e0e21f843b22da4e0a9cec141271b0454089875aa5bb109c410c8a710414a8e29c93eca3e31a4434f84b2897312e434b84b0a28b0c2c13e8392a217111c1f990a982423cb42044e5984ce3962813c6330451215e3198229085a229c42b4ff7905e04b27dec6990d5212d272cc027003e05ac8f84d1f8e261c243554b4588da19e4317867b15ff1b0c33c48398ede18ba281c8a7107113b629c83f30811139e27384ec8a031bcc3ef42e3900621b4172429587820ee41de8bbe815f0b8c0579003052a021c0448501210a4a8c1ef850321b1195e30391068a070f441bb4501852a0b8604480830df60bca14ac2e3015e400c28093110df60a548808607220e140c2cf940b010a01fc854429585c602bc80181ef03da140498886fb05c2421489e80fb231e124428c910b22fe1e2c8a2904705e602142cf910708b2347c12380511cb21bec88982951d590b8617180af200607bc0f682d905c20b7c95183e50df64c4496e910b218e2bfc3c59335208e0c5c028902703ee082c32b93f110852ae62048887102d140e55c867a815f140405782d9168217e428182e326221bec7fb859f010a05ac0af823b0cf63f5c7a38fbd200a0cec5a4865516893fde2fa900096831e2c1e887da95ff1bec8bf851927ae144a281c0af05c614042818aff0bfe17f42cb90fc95ff3ff48aa85fb08da4002281c50308ba11ac2348089010e02bc16c82e30a022d0457f878b06ee3fdc1f393fa9fef40042a18ff695ff11ac234931122fe2ddc57f8b7aa6f3022490f4b41a6222dc45a0917e8a0711ac0448087015e0b6428093110ba22d043ed83d10a052d0604480870f16140e1bb8b40815f0b8c37d80af09f64de405784bb0a024c4437d84410a06146407d80ef20ee131c76b4503815e13ec17185f91ff902be17185010df602bc24884fd26f2140c7fe907d0bfa43f490885988a0744f42815379810602241798fcb20fa17f42349082a27b03ec28d45039f9641f42fe851b227a420a057c2e30a021bec05785f90a054af607a85188a073f2c07985031ffa17ec80082f31727022455cc0850b31140e6e6829581e61ea417682f327fe0a5c04486f727e6146a057c2e30a024c4437d80af01a607bc2818fcb1d023ff406a8ec505e64ffc044808504ca095c13184d90b3e40147de8fd71fee2ae480040af85c61bec5c982950bf23a040578ec4a42302149bc51a1825a447e0098226815f023c064881b101e02bc68fc28305d90a5617187a90df603b417682f304c6347c74c8e811aea0f8c2ff8ea11d520a9414a93ff09aa1bdc3554d1f81da1bec179825704ba08fc176828305c602cc4088d1f1f6e3ef442393a49a3f03b437d82f3010a022428081ed0bfe17f468f93ff0b3243f268fc03b01da4c4437d917f0f16451417682f305060224042823f04ca0974059859f204a2044822910903ee211c028820d0cbe20125c9c2e30a023f2c2fe859721052ae62a187930c66347a171c2e3223e2ae45c9511f8a02165a861c1830b592e4e17185010df62e4c65f8083011211b4a0590a985e642125c9c2e317252ae62fb8ab897274404300910695ff161c32a9108957317d487e49858d221a7c25a45898ba2441a171c50126222ae437b917f0fba1cf43a5878b05c5141e283858f0b0e2bfa283cb090b022c5a171c0f90df6430c16c82e105c60b7c283858908d626122c4c0f90df616244c2c51b197e441c24884bb0376)))) (q (q (ReplayFast.packedGroup 6 0xf2c9af55818d96361a258c4b1096a1b344cc557f8a4e17842d5557d8f02160c979557b8ebe1caa05cc0b9014f09ec05355799dde43e426090ecaaef1bb432255758b6206f42d54929884a194c49451998bc64662ab9c5e90fb555c60bb883b10454f6e08093daaadf06ec0e485aea7db05149f6556d882654fc1fb84e4aa17203ca9a4ff78d8618a243cc4a9017d0dc61b88ff710f1046621d950b087d045e08c8116aad7023c06a80acaad302242d055678d9a18a2ab2c2990d55558e0fb8226a9c714fca71556188d2022aaafc45f011555760499502aab7024401d80e5028e013c3fa88011076203c0bb85b70159556624d93beaaaf0d3c1bb53d38a6e4f4aaaac4630952104aaa9c6fb0a2555462ae8596aa9f124420942b782d21682156c2ad0d320adaaa6c46d0b41552e29f8596aa93334409654fd82d253f2aa3c6230cf155162338416aa8705acaa0c46d0b394d9617f9364aa7f0fd422d8412aa7b12a428a553b88ca1662a9cc83b02ed54de0708499015954d604880acaa671e242f594f4aa63112421354c784ce022a9edc14527b6531aa97c69709dd54b606a849909864efaa95c08f01aa0322a94c6c30e45549e0b58376aa4b117c21d5523869a0d143ad55218dee1f72a8fc4690b3d501e0299406aa3b006c011808aa7d7203c9f5551b893e02b2a8cc07f01061682a8bc46901f21452a8ac3f70829544e48488e10c71544602983f325f1543e1338678aa1b0c4c190875aaa171bd432353e1829a4f8204ec09b013a1aaaa84c55d0b31541e3118414a7c7119c9f155058586031aa81c4c10191540601e8806a9ff0fcc3198428a9fb010c078808aa9f711a428d54f99082204c05654f7888e0fcc2138409112e2282a7ac6f70fbd53ce1e88234a9e31d7c3d847c3877609b43e152698bd649a29fbc3af27ed491ea7892470b86171463854f18b72491a271c5e70b55137e26f84e30d5553be08194ed8a76442a9f3c547025d128e07a84a3013a02fa058c0b127ce4e92a75c103023d0fee230863f07f54dee01f814b009e11649bd54e98882110c041802f01a1539e12081f7041d5396133825f0c514f560a293d4a9c701fc041859c8007228c8bd8003084d538628c851529bf1b1c25b514181f64502a6ec093018d536e2a38da2a9b345a411b54d7a9ae37c41f38dfca9af0f8c1f28deea9ab027c8db474781ae1d1aa69c05700b246aa68ec6d30e823472a68c65519e9533e24c80e10165533603a80710b41532e3088613147228ac3298a2ea9930514a63c101025953160b594c388d21682650c651194152d6a5a8e2f089e3922a60c71b0ce552fe0238043056952f606e94bb812202aaa5cc1650b4152de07380d91b014eee9dd8376a96b115c2298e28a46b07dc91a412382462002a59c805100220449f5c82527d5048e4128122a963025c06854afa86a1c02a44c45f291152b60b5845f0b4152ae41a812ea7e31abc9f854a999f2194468054a798f231d43298c72a94b03548bd54a38c363702a50c147025d367e029804f1b3d527e0ae949d8e921d5430986150af215dc26b843ca9373974a4cce550f263812a4bc46d0cf1525606684eaa9271f4c3f45491a91e51f6a3e8dc6a91f18143018e42a91b38c429c8e54a917184430a8416a913184c30a8559087d521e899837ca90b0d9c1f454839caa39343038dcca903118c20a547f85ce099c391547d8c0237128f6c04523d951ee30d8cf8a8f3118c20b547788c603d4254851aa8e3380c1f38df6a71b03d428a534b909a1fd292fcdcd1c0a0f9c6fc523f84ae08da8f6c10b013246da8f3c7e123cd456e235871d01f614626c3c76b0f79361637b85f1221d29c692f83ec949f1b6c3b991a8946f1dbc9a54a298ba631024a3c461149d017e027805f1d690d5636786268227057c2b0814080bf014476680531dce044c02f834f1db61dbc2b88ef1128e118422d8ef706aa3b924a3c76f00a23b340298ee713323b945278ef706ab1e4c5148a371d8e14e41928eb080bf044c0298ee7128e017c772876f1331017e5388eb100a63b9c1aa85611de2044c29c800b000e017402f876d024228fc414889b0b8a1022538c94700a63b9c1aa85611de2044c0288ecd064a0c843b78ec71db626647728a291dee293e12d91ec94531e4c30d8a7093330fd420b494780a63b9c1aa85611de215b477a845d0bf63bb21aac0511d9a014c773915b1dee0d547788947010e022422d81411dca04247588539146e1e4c1bb8eda928f0d5477880531dce0144766915b1dee251c0a0815d1db61e4c51b8581149d251e089803302123ac43b784171dca14e451b8a290f26186c76d831f1d8d0d560298ee702be0d52089c0531dce044c2b8c15f0ac20d5622f859c822715c4762815b1de2014476680531dce015c6c38d8506aa044c31f86431dee4e340a0843103823b8c4cc932f1db60f6c3c98ed7128e48fa089c0511d9a014c7738d871b0a51c40198031022608e42b48089087d51c60ad80511d9a014c7738d871b0a05042b481c104023b8c11c899984ae096476b83db1db50d562b88ec51de2014476680531dce015c6c38d8506ae0d641aa834f1dc60c243ad85691db60ff429883db03863b5c3ed825701ee266495c844308ba122427586f105e526660288ecd00a63b9c31f8ef70f262ab41e089988ae3) (ReplayFast.packedGroup 6 0x187231ac7750c695a1e1d680bd1f7a47721bfc3b706fd5a1600c8834ad07183c37188f2ad03149c3ad567f875a1dbc9938a3704324d8496994e508ce0ab405d9170a22f1d8c88b567d8f1e192ab0bc7632c2d59ee36e966eacf3101c80d567782de16ba430c65d10c159d636895c6a22f1ddc88b5673810e2376042867c90c31ad430f88dd113a218447f828f0d161c02b38c85f052159be27b86feacdb1b7432e86af080e13dc46bd01b11ae1bfa886d10d2c6159ae32795beac0f191cb03864ca67f460447682c70e02087499f541d84de0b64a0e837cacd3193c51b55e78606579ab33c6f30f0e191ab32c68d0705598e2328412abcf09dcaf356618d2e1aa415a565f87f25942b2ec2df283d596e16f83ecacb3011c02182acacaf1bcc3235655843a191ab29c4930e05593e41c964f0c514d969938a3726ca0fe4b27534d8eee4d32b28d327146e593e2338412ac9b11fc25a564b87322c8a9b0c76f26c159262039632a2bb1b1c8ae5647aa7e18aab22c78d24c5590e07980beac83067415a46c18d8223cab1fc8e52ba941be83f853520dd478636e91e0ac230dac1129610ac7b020403f8376a37f51948df8392ac7716b42d787592c731aa41c951398ede44e2b1bcd611a96194c6ab54118cba356a844c3950d421aa43ef874b0b6512b625284ad0d55413635794109f9f422482683e51f9d58d64378912ac671abc32e901b11ae1c02b18c26306ed58be36f8700a2731b3431391390c5158b610a803687ef0fdc209562b8c5218b422d83f50d9a104ab0bc7770b061e625d7cbaf2c2e2ccab14c05b086e00dab13c0890b39589634f85b2ac47109487656218ca2357ab0fc4f10971234e46988faac3b099417a4baf85be0b445d7561b8caa3522a34c46128d158661ff8530924f249c35485aeac2f0b645635469a8d219ec313561583020e3ab09d05f07b23f1ab08c7750db2195431b92ef0f2d55f635a8290aa271e8c290890891831d8cabe473b8f0a183c21295130e760cf44608550a273085489c463991ca18e2b07c30707960e52b06c7730efa338aa30c3bf28c1582e3ff88faac13197435788db10be23b480d829109321c12b03c4610cf9581613782f9044a580e19f82c7230221d2940c6ed0e4a4a04931531784ee4c5ab00c64f06ce1e5aaffd5ff07760edc5f355ff987e0efc5dc55fd8c9e1c02a04c2d9281157ee06684e69057065441555f98cba561a26ed22109ba16c2afbc6b70eca187aafac65d2b7d47063ac8305238216ca9d4c7730ebe222c44487f722364ea43d855878dbe561aaf9d5f1227616b42d7852f091e00daaf8c52d091a16aaaf7c483017a57b636a84b6ab7f1de4adf55eb808e01ec022807906ee0c9aaf4d3bb06510ff601a83fd2b81579e1098204abcb0604af1c30125bd5786246848f227600dc09281aeabbf50243b983e12bbb1974aedd3c3149d57663b087651a19502636d86af149e1974a045431a6da1a84a1855d7873609bc8fe920d240d483e112920f2bab194c94555d387361ec4492912b07761dfc903868b233d574635c86bb15c550dea1b8700ab9f4e9c52755cd90c224ba8cfd19f2351534632e94d0aa27183ca894b878bda2e1a9abc7ad26ad00062258000aa23111ca88437182920dc2058c24101614cf63b9933c90af113442b52f38f024bca95ac7ad25694ae602d92b888230eb4208559f81aa567aac5c6b12b15561e35895868f870e643e1557b8ee655eaaadc1052ab5556606d95589453173c5144b4584ce2d12ae0c6f32b81518636d94608007052c001559b88c6566a91ec0572479572e0a794eaaabb036caae550381b6540aa7fc45329fd4d963089364a7cf052c9f3547f8d9251faae4c14d02414efe06a93be89db112c27652a382964a8a813c247204d4b863ba92e0ab671e1cad955ad82be56b200ac2610029463e235918eab8f0ec49fa55c582d2547a05cc4850171541e233950689c7122427153a584824e9280dc6af203524663718918a85f1b0ca1753dd88ba4f729d1c25d27454b2e3bd92ca921b1dec4864907828a241a481c77b120524063c4890091bf1e9446f405f809a017a4ccc45b133152c607494b09b0b0f446c255c388ca522a280c7870a014c9e3b79326a603116c98052c183f64b0231dc45b0c7545be023916eab831e1c97d5431879a50c2acac3052b2956fe1b58796ab7b07cc0f8808a88231dbc10c88eb082209ec13b8037060a049419755bb890616baadcc3af0f7556dea9f86448cff19fc3429128ab6b1e3c32655b38bde1402913c263244d56c620a802f017d56be132867cab5b158c0a055aba28a08d2ad4c90910e20cfaab3c4132ace105a474c89711d1551e22e84d70881005623395468007151c08281308003014c2a380150006000441a8130a6a34d4410d420d83ee0832ad3c5ed0ae9569634b84eaa763040c0a893b0ab471b2439255a18d421aa4277559f893e4efaacec2bb29b9566e02480f50952022c01484148aab15542cb559981de034243cc0f510f145061329140ab2f03e428d518f8e3a463aacac303006d564e07d82eeab2300d410d558f81de1452ac6c6f108fe1b1c355523d82b648f2a0fc399283d458696f9161030f061c0c2c185236d562e16f930d2b1346bc381558785b21c02ac2c45d087955269cb81052a910b2636f82c8ab07)) (q (ReplayFast.packedGroup 6 0x1a2634485a6a8730ec4a1c83970ef20be48948b8d0cff1de43af867eacd7174c2e78cdf19d632c4b359366a8731d8c1cb83c50ef20be42c796d728715eee21c857ca69f10e49a757b98dce17743e457b78dd25eda33fc2f9078a19fa68dc6970d3e1c8a150ca371a350a4e14982a10d555ede3738b7c8c931bb432444318cd61e3437684310c895ed605b817f03615ece05b848509695d6e0ac8140ae035d6cb8057b184f20baab16c6c30ede58b2313c78d0c4d5ebe35c846f10115eb63648722aef71bb4bbd57ab82de237ab2bc64f043a595ab2ac6f30f0e5952bd4c6ed2edd5e9e09c85a0930b1a444c284b708c61462bd2c26322e1591e3c69646af4710cc20056478cd21bb436192fb2c8e498a89fc6c30cd244fab23d2c12c8d5e86327878d2d895e7e1e497288c4f189ca9f9302af3b120cbc087430b555e261e282f90b5616c42e4816f2f121f12bcdc22510fe21cc19f513fa27e1922985c6ff2616132239dc6e30e7518e631c88beaf3304e4aa6579783065d52bcac15d02815dee361977aaf2711ac28a579182de315abc7c26f2ef15e3624191988d8311c4360578bacd24a2a96ac76325a95e2689a8382af0f096c11d5691844a5a42bc2c5e9119d5df609f87910e861d14bbe51e98ee647a2977d2ef25c15e0e30986731cb95ade3c796b6af031b443de577f8dda1e3cbb75129878e1ba41379128aefb5dc48d157638eda1ed2a27d763289d5dee3348722aef31bac23887fead3711ecb4d57778d86189abbac6c9056106260c4848f0b655dce329890ca6134d9c9849448a5130e7413686bf25115dc62bb94ad0af95dbe3bb85830a3e22f446c854b2616445abb6c78b0fb55dae0c592deaed31e44293813f0bc615daacec0d92b39512e0e6944aaecf060cba95765ae025d8e0c1975aaec30eec43e575fa18a43243c9908eaebb1aa4246848f297e00dabadc69f2e9d5d660ca975290b71f0c42d575589125d52babc6c50fc21ed2baac5e70b5d5d4e2f18178ac5b593cb164737a2661cdc47857518fd61f5a3edc7db2e7a1f7a9a4c26b05a24d22b1cc1952c72474aba7c5270bc216caba6c6a90b615d2e3b9973aae930f043749720ae8f011c022832eaba71afcae957458eda47ca998d1d726615d0e168941eae831794a7a573f90e623641a0935b0252512aa27c789289d5cf637787eaae770f04b945739872a1d343ef55b78dda56da9abc78d26ad47ce3dc91f30f795cde3349366ae6b09ec35555b78cd256dc313573385fa0bec3f6884304155cc6131932eae5f060496f572d8de2142439257058a420dac3b987a10ec6544cad48915043a5c14adf467f8cfe574ab88c51f2e215cae1d591dea34f1ad48d35711ae225bee3d291332df55ca637491a8ae4f1e3c931543990fe24dca1c57258ca64b84977890c83cf079c0f1809f01a15c8e86290b90a723c7ab90c6bf073e467aac1c1812b055c7e233948aae3b1d0c2be571b856a07eca6c5719835a5c5ea5881e0ae2b02f40d8571384ae0baab88c9152c2d5c3e0c5935eae1b120cabf570b8bd25bba9fec08327f95c262f2917eaae71e2c1e89572ae0f17bc3ed57058c9e498ab81d1d707d544560c59114ae0317848f256ff87a21f663c587d8adfb1e2c1e89264a11317a41e7819521115bee39b8908adf31e242f791d4adef17a4b7ac1832b75593636385092c994cc61cf9330ade7142423f84b2add704a4b7556f18a1211fc98756ef87a2443ab76c3d10bde443ab75c36722e95a361b583b72d1a4d6ab74c1df0fa60782b46c91f11220faa98dc101028a5a3298cd2c5025d0dfe98d837e87530ea498c531ba6364d6a5b2c7eb2cea2d92b73d54d26cd5986b3084b6adcb50d4b174c91aa9a11b446e4b658b822d942da8c9090171e9417c877910164d6a5b2c7eb16ca4bae1d8958096cb1fac2da8c8d2dca2f1c64686af0cba163c3b1876d07620bfc97588ff16c94bae44e88d90c3e4bac3ce56e58d5e19742c7876326b6246c4768b65ac5e2d92b71c2ff024e0dd419556e18de61912b6fc7a5076e0be43bc935b1c3e202ab17c2d92c5d5b76232841aad0b5a1409756db8bde1f7ab6cc5f10a015b4e16c96d2adaf23649ad54afa95e56fab6ac1692a995b4e36f8702ac9f0124023862eac5b58b4b2756d1879e5af2b67c15f0af95b363c48572ad970f3c896535b8ef24d6ab64c3d1027e17bc0f3534d8a3e4d32b63c2ff2d6959c635f930d05a209acb38892cad8b08749315331877a4cc2b61c669146d06163a483070796583c0c8929503095b063c892b4ad7f28dc38d967ead7b06049af513faa7e189a64bc5c70b7a325a340c39b0f3e0edc17c87850d0244fc3d856bba2561cdab5cd1c10d461d6a8e0c30323815ade37a8644ad6b0eb496956b3ab2a1d6a39bc68d0e6e0df2b58c4890b5d5abe3f6880cad5b04a410e8364ad57186c20556a997f60ef45d056a786024b6ab52c45710095a8e3a185b0ad430654b0747ef8fde22bab4fd20d26195a7623888f2ad371bac479569980b2016c3264853844e214c41a5697907a05d25cdcb1f05a22e6ab4ac0e305c523d65908d33044a23d2b49c1fb046d5a4636c86550eea18da1e6c3cd22595a3e367862aad1b4e1c096568b8caa1dd43cb5689877209bc1c042918d76236c42f96890522100c05484b8a5031e3c94056898d76) (q (ReplayFast.packedGroup 6 0xe6c1cc891d0ff65bdcbe943838d9244cc3d295e71ca6147c484860d0d1a182c72783830ba215240b78e352b76016ca9f9327199e29d424497350d05394e52a8a532be52c460a28608923b345459193ab123a242257ac36b076e0be43bc97d7122621bc1a081290ff62bd43c485e10a4e15f42bb845f0b4201fc0b485e10a4e062489b80d10306078257ac7fb0f120dac1db82f90ef25f5c489886f068204a448a91331236236c139839907360e5c2da858f0a660dfc3b18b23123a202c28e85ef2ee215f42bb845f0b4205a40938327040e08646978621192a02f45cf97ab03552476306860f1a5e5b0c69a47fb86fe0edc1b5876305421de417c87a50b1e5f5c2da827312260e5c1cd839910de0d0419f8129043a14cc3f28ab11566350c59c95e70d921fec29385e3030646d48e0975d024a046a3fdc5971a56394c9c5460982024e12299c37f0a2f1b14ae3437f8ec61de417c837f0a2e14cc3f5858f2fae16d4139891b122624741cd88ed0ff618242f487a5015e4c446ab97650c1e4e2c692460987320e6c3f58ccb1a76299c5318b230dba13ec05785c90c120f94923870308221abc69747d1a26619fe137837c8a67145c1bf82a10a66163cbeb8273123a0e5c1cd83990ff6359466e8b3909f61f442e4867e91bb1acc8f047d18c1207ac2e08cad0d0f060cb8a467f872e2acc55895f12be609dc10988eb195a5944b368d528a67145c15085b504e60e6c6a1451784e60e5cb428273072e5604beb8b6507325d1448a858f0ec61de417c87a50a2e14fc28f859712125b7c30687d30b825e749fb8ae88a2f09cc1cb958106d60edc1bf97d712362d941cc974505f21de4489886f067e08741a0812911b6163c3b1867f0fa617842cb96df0b8214cc28b901b2cea320233fd5812f3a19fc9fb8af5162a2c44b368ae48cff57c42938789289e15dc2be87d108be10f42d088dd0c8d0dfe3b1877905f21e941bf87eb0b1e5f5c2da8273122a0e6c33f92690b2e394c484851f1a2a34942f280ae8cff0dac1db82f90ef25f5c489886f067e08741398399073616d41bf82a11a862ce4af38ab31562179caf9437f876e1de417c97d7122a09cc1cb868684e716d417c8779076e0dacbeb891310de0d0448a91330b1e1d8c33f968d06fe0df40a3827327891a1eb4291330ec61e943f48b65091217942d585af0a3a05bcb3289088cff1d8cb884517acea3212150c67f0ec6145c15092170b920f143bc91a90d0e5e7c8e482f90b6a163c2e9922506d65f5c40589130a3a21bc1a0812917322e449a7c78d2f754896150867f0b6a145c1e287792f9919fe33f8517078a1de415091a90dce1b5c8e49217149e0be41b592250ef2173c2e98ceb19be5cdc3c6843919d219343b0821d2cd658d419f52258b9e33b233fc5170542485c1e2877923521b9c2e78cb08a2f145c3b182a1242e17241e2877923521a1c34582f92fae163c48a880b226614741c1816f0b59145e91284890cfe0a8490b85c9078a1de48d4868b28721efc8f9875d0a2d48961509217078a1de48d486e70ba65d9c657467f8cfe591cafa8763078a1de415091a90dce1b5c34391c9242e293c17c836b244a59dc1e282f90f4a34ec6ab85210bb256a49a78d24acef0be41e282a1242e47243bc91a90d0e57d4b23979f174e2e7c2ec97050f1a2e5a912cccb244a334c66b878d2e09591e33f95f50ec60a8490b85c9078a1de48d486870d160be4beb858f122a202c899851d070605bc2d984892f6d145eb3b85168c3f503430f55f58cfe1de4150979f1719505e2e78cf085430a84a1c94170f7e47caa0bc76d05414fc667495f519d9242e2c38cde85430a8433fc39b0cfd0a8649a9133126e236417c93f1282e0dac93882a12c2e2c2c49b88d906d6585c2c3890b26b50a8649b88d9126a1de458c8ce50ec6544cadf860d0c9e0a82a0bd3f1126a44cc49b88d910e624e447283c50ef20be42da836b24e20cfc585821d121656fc3278a372fb257d4be396451a11242e5208a3d126e23643b085b72f9e5f62292c52512154fc649b88d90f7e0de419983d327e21efc3f283c50b2e435cbeb97dca7e324dc46c93f12fae33c29f8c3c50f7e1f94199837907a638947118935226650e43bc82f90a4e505cb23848318ae5e240b793f104d209bcbe08bad23ba519c99056478ec224dc46c8873127223943bc97d106d65f5ca0495bf067e5f1cbd08d08a82f0be41e28937126a44cc46c97d924e224dc46c8873127223b43bc83332fae2e345858a3d14820dac2088a37067e59443278225006a505cb238d02afbb161c67257dba14218147eb57d98ef233ec1b591278ec6449abebc58f0ec64d6abeac6f109d1505e63d94171a115f4e57785c116151b0637386c0afa32e342e08b6a95cf16e42e28ae6a6b31bc49ac53f1949e24dc46c93f10c025112be7c41118f50d0e028804f06855f368d4979f2f971b9c5b9569d8d7a5a72be4c60d0d725f12be3cd032baa2e32be2c7a50dd209bc47956858eda1ee2a24c5ed2891242e3bc833f06821e64111814b2d09145e1e282f90f4a0e0c28b978910fe1a1c48554458ec25112be1c5d523b54d3e10e934eaf830be41c188df04da2b1289fc6ed227d187e3b086b90c3d56e636995b8af7f0eb456257bd88b22012b6bc36b0681220e909893d1106232c29185d90f92) (ReplayFast.packedGroup 6 0xeec4314b7b98562d645bd818123b60ed49af4c2b8dd20f043e34bd397560f3432f93b323fa249488d86b70eba1d0c2ea85cf2c6a4744946917f17a630aa8bfc4e322fe3132b1acb9d09c62dea9d9cbab0eda0e7cb1a93b32bca4f5a9d9cbab0e8a5dac9d95635975658be1cd85c31875197e32f8bab0b86343a9dec26b11e12f4eac18bd2a2ff560c5fb91d11739218e3e387c50d16218a602c5391e351546b5685508cbf4ef4602865f0dde2eac1e6917f19de5c2c5f195d717154ef68bf8c050cbe1bbc39e8cef2f1230ea9d6c26f2d354e1e20195d897571db45d58d0ca67304040a29386946b176c8ed472b9956170468646398c72154232fcc050cbe45fc6838cef0db61cac99c8c3b146a5d64b064a3598760f343b68d0d0d6e28d451c875d233e0e5c99153398e56197c8bf83cd0eda343435b875d07364ef45c5472b8cbe45fc68386db180a33bc51a8a390eda34341da83bf17c61cac1dd8c3a8e570f3435b875d0e8a511c46781952c1a17242cd83970e5545fe3b685c317572eac2e08caa97572eac6b1c74318ad35862c08d26975730143b685c31a7d2ab62e18d6095531b6c3e3465f97562ecc5d58d630eda359c1e68aad1552197c8bf8c628cbf0b6436f879f0d5e18341cd83b904de47f44968925125e460447688f3225622448cd93ad2da658bcb4483e907da091c06d84bd0cbe4e5c0a99338a2ff2eac3b68d670fc61d146b182d92e5e2cdc176839f074641925d5c3cd0eda30145d54cf58b6a341a62dc5f122fd30163b685b90b6a34325d5c7eb2cae2eac2e18cf519dd2eae54c8a9b1a722eacb1a957318b6575c60256578fd6358469f8cf58bd202ba5c2d7b90fbd28ae2f297a0879b1dbc1e6978319f10f36bb6876f0eba1cf4bc18b85079a2f743bc836b077a28ac67e979f186a0be4342839b287221c448a8cf5067e595cadf579f8ede5e0c3ae976d170a0f345ee836b26625e7c5815331a6624c32bcfc76f2f0628acb658cfc94575e0c3b78b85079a2f741de976d0ef21d743a282a10dd230d4b90972f16050f36bc1876f079a5e7c67443cdaf061dbc1e68c35170a28ac513963519fa0f04bc1876f170a5db43ae87450ee61ba4b90976b16050f361e697830ede2e14bb6875d2f5633f41e397bb87364ef2bd5d7830ede5db491c97ab02de1d0cb8585e92c495ee60c19624af575e0c3b7976d170a0f34bc8c39b2d124834a7843cd8ede5e0cbb686b119ee2e143a183cd124a5eac61a979119fa1bbcb859238af230ee435e8c730ee65cec49a91332f22248abd5c76f2f065db435f8b032e970f2c89643cd8d7e2c0c88d97ab186a0f34ba58cfcaf5744ac35e8c7307365a24bc8d79124714c263ae874326115e8624485b2af33120c2d957118e865c42a24d36728925e649a7579f8b725db2b03d2c1042e581abcec3e10e015e6e167919aaf1317a48ea5287a50e208abc2d0a7266a411a999d33306364262bc1c5c32ed929c698e839905a229c2bb6c76f0eda33ec3a185b50b8234bc62b8c9cadd71d7439e88bd11b21534b758798ac671abc32e9632a7871dcc9e191e8ac671c04b1988ff0a6a2364a2254d199ee341c3298cfea9535344a544d4f8caa19446a757658dee1392baec45f087d5cd616c88dcae2312242f285aaae0f03dc17a54c789823de262cc46b298d30de39e9756983330642e08c3698333064b3a8c5898af060c62b570587a25db2b79c7730f815b860b4808b08be5b7e23484e698b331642e18c36ad87095cb55c1ff046948d61209234a34320cc42891a0ad3f023c063544fa1063c5429c9070a68b0f7c84c480782a2040c40353058d8e49263f28722a22b11fc28484ae921f44544874baf8a121bc48f5496ba49252f21a1d3450ebe1ebc199837907a60a8417c82730ef20edc1b5839b2cee1a14b328871111624541a18341067e0fac1f495bf028e038c121864f08b22ebc37d944f12d62b1c40195d728724c12a27ca37289d5a360809500a89f2e3caeb8cfc975f2ebc3f183ad216d4d16b46876106d60edc15082f904e61de45c78cfd289e4d14ba18b0cad1b0dac1db82a105f209cc3bc8b8f2d1a507494294391a1621fc682887311b20cfc9ad95bf043a193cb22858719cd5a3615082731a220e649fb8b0ca68b28dc3278669268a3412342c39b0d0959deb4f9270acdb11d4479566b8a461a02a27c2a104e634443f4944eaccb1d7c9ad89150d0b44cc3fb92070d0a1ec2a27d5b9289d591e3089782ac6b0f3cbc2562b88a65aaa8aec7ab22b950261e094088ed31df4bdc46218ed21882afac7892e0d576636396f2830b1a940c251958ed2465248ec7692bb1243e1d5818b07261d1448e890ea2af455c045805509cd504e3b29412abe3020433e461f8ca6187c97055a98d8e1c8aa06d40d25c1513e13982a11a165974586543985f25e6c942538b8e7a479a9c2c4690a2948963c396e0a42f142427251e189e212d2792d2c12c55394e96086469c6b19a43154af58a6a3c9248ec6970f7921be2e08cac8ff723b4299468d8d5e182e32e9445286a14ce36e84fb0dfd0e0e04993c486ff02f4156427395ea1e9417c87790ec60dfc29985b52fae2454139839b073224742cb836b076e244c437833f043a0d042c787fb0dde1ea430585e90705182e57a87a505f21de43b1837f0a6616d4beb891504e6))))) (q (q (q (ReplayFast.packedGroup 6 0xe6cb1c8c228d83041c2ea85210eda1d0c2718cb88a43041c3b694170d820f3429091fc8d83197c0838773124a446cb9d85cf170514861cf839b020e1cfc2e79656859b4e648e4841d126e15cc46c9306820f197c08383cd0a421b9c35b957b059a1b043a187c10736315c39f47c18cbe041c1e685210dce1adcabd86c10eda1d143a1931f073e5cbc9eb4521820e16e429082cd0cbe1b043df876f0eda1d743a183bf267a1f949ba8587126e23643e0848309c6466465747c1ab7e193c6588baf27e1148632f8107079a1adc3ae852123d21b6c32e89392af64f0c39cc8ed2f39148616681070d820f343a1852123fa1ce42dc8c5719611ce608382cd0d821db43a184e30e721cfc2dc97a08e7f16e46194739873a4f5cb78853d8b7233b2290c65f0ee6041c492911b0f821ba416683cd16f62d44ac18b3e880b092cafb435787363092166c5c3020f197c3ae83572f121db40838b4b020e0d5c32f8773079a1db43ae973b126e2364166894718010b3632f87732e7624dc46c876d020e0f34a048c0706ae1b043df875d0e821cf4376858f0f2a193c93193052d8645742da8bf8820f0d5c32f82cd0b1e1cf43b683cd0cbe0d5c39f83bb26ea24dc3b988d9080a148437488b7127246043df875d0e8a1e543cc864f0cc2198c1b3836f020e0874931864b255a0d843f1857125a114865cb85832ede4d2c5e944058cbe1dcc39f83bb26ea24dc46c8935118e22dc49c88ab23020d5c36083cd0c1a1db43ae87450e7a04fc2c7934b0f2a1e6432786610cc60d9c1b7936706c25edc10e80590466041c4cf899d17a62df4322841d086e14f45cf85212a2611ec17d82fd0992169c26780db02e6101229ec483227646d2083c3bb122e466c02682d707c23514894810701261ce417d8405880a00f4020853c880b45ec4008829080a1fc2166d1a30cbe1cfc1dd9375126e236445b893923020d5c3b983cd0eda1d743a2873d151a2a2490d8d21027e163c3ca87990cc2198c1b3836f174e4a741b0826f043a0b1c16682d707c245ec3fa8d45225220a408380930e720bec3f68405880a047c29e521b8eda468c5448a8d0cbe1cfc1dd9375126e236445e893923020d5c3b987a1079a18343ae87450e7a147c88b9617269a491491186610cc60d9c09482fd174e4a741b0812d04de087441a82c705ae45ea8d1c65f0e7e0eec9ba893711b20d5c3b983cd0eba251e32991fe8e7f0d5c32f8773079a1d7439f95831832194c901893711b247fa39fd5830cbe1dcc39f9375126e236449c918106ae1b043df83cd0eda1d743a0873d16b61ba4a048c5d0dda163c3ca864f0c8e4c1410e82cf058e09a48ae85b5189d1cfe3b683c12b062d6a1abc65f0ee61db41ab973b17190d5e360921b0d8e197c3b987bf079a1db43a0873f0e7a24e449b8935127a460443988c711220d5c32786531a061bb49319305043a0b3c12b894717ca5b0c15083bf06d645743558c3d067e0fa4678846f0e720e5c2d3816f2b55251e5c686e907821fe48cd8b0b2e9630f21abc93711b224e432f87730eda1d743a2873d2b7e1e543cb8be506ce0d5c1b0813f2fb90d5e3b688e506ce2e348d183cb187a0f04374857f2302486c32f86c10f7e0f343b787430e7a08741ab97732336340c16786ed260a251c2bc97dca3471db432f874523465f7290dc65f079a1db4684940917192f1e60382a118b9255694892d48d832f1c4aa865f0ee61e841e6876d0e861cf490d976d032a578c69b97b70f8224e49c4979f0d82560c5e646c18ee65edc3e0893911b61e8430691952cf24b5432795d116962df4b5082690d815e7e0ca95e32b062b3aae8c7a10ff209ac10e86c119a6498c66b53898c1a31ec5c695d116164e2465c576da4362f1c4aa876d2eda560c5f2576d978e25543b6976d179a16ec5fc576dab06486e3b692472f3e197c3b983bb0f8a24e45e383cd0c1a1db43a184e3243631ec65c86b908e25f145c6521b8cbe163c1e6865f0ee60eec3e2893711b2486c329934b178e1db439e85c12ece32a4bb68ca2af3f2f1c3b69447983e170461e4bc792aa197c1e68bc716f6511c2e197aaa88f197c3b987450e861cf40ca8d372f3e24ac492911b24061f043e2973b0dae1b9c1da8b7716de511cbb78b70af3f0654af183cd0eba47f498683970b86166c5654bc792aa2f1cbdc979f0b7e2f0abcfd5832f3d5ee65e3979f12aa5e86ac18bda978f5e7c4aa85bd0b8e560c5e3579f879a197c5bd979f0b7a171c60a579f986616fc6084b7b8ee62dea4aac95523eb1db492349558cbe5e841e6979f05421d74bd5819523ea578c4aa898306d64cc2bd5c5c5182147d6199819523ea249488d8862a3eb47f41cb95eb23e95e86bcf865f05421dcc1e6876d0eba1cf461e83bf06d64dd4aee89371a122364adf92e10c9e340c931821d2f4206545c695e30ff22c2abd0cc7b0b6e33c2bcfc65f0eba5e262c7933caf071714633576daf523222ba6c18b2e9a5a9ab56c4712f912dee1cd91fd124a446c5bd56578e8a5cbc58053b3975e593494996f101e60bc29a5c77323d24e9ca22517fa69608b25e9c6ed17592e965d286ed0dea335a5d2cba50de2334a5d5c39b23f92dee1dd87c491a30f2cbbe4863877e234232fcbab079a197c9d991fd124a44ac88d874317a6218c5bd85b922fd58d62f6944890c7) (ReplayFast.packedGroup 6 0x21cc46c924527561492192cb990eda20ac61e81070b4e1cf43ed83d117ca0be432f836b0ef22e343d283cd0c1a1d743a188df1f1a3e5443f81c106492e663b6882b187a041c2d3873d0fb60f445f282f90cbe0dac3bc8b8d0f4a0f34306875d0e8605bc0dd81cd11be3f5443f8325aee249149d58ce486431db43a1865f105630f42d3873d020e2e343ed83d117ca430c6788b0b06d61de4375875d064205bc46f887f11b2180c3cc4321875a07ac17c865f06d61de41dc826f23ea124405e81ab06420c948468f951d2e40541f281730162580a2d3c1070bde041c2f8876d0cbe0f343068ce50b0e20ac61e875d17324eac4058be50eee33c42e487a5020e32e41e8847b2dd623242d3924702de32949eb86bb04da20243758b8c994b041c1e8873d075a02f40d881b303860c848ba4b998bd2041a475c777084a1b8c23b482bada2041a382d30d23ae47e2166cd0325de5f1a148cb810bd62dba083c10710562e6463e83cd0eda344435b879f059a18343ae8743052202f41d68ca5125a236c38295f70c3a342c103840311d657bcaec8b8f04d233ccb4d8cba994b47f41cd8c3f2e9a16e4679470591da561c5c74291820e20ac586810710562e3c1e681070eda20ac68886b7059a1d746528c3f073a47f449688db0c3a100c38282911a162e6463e879f0c1a1d0c6a28cbb2d36315c6794d45abb202a4b384ca58eba041c166882b0eda344438282911a162e6463e83cd0e864c7c6798b8f0d6e1e7c306930d073e59c449680a911b65a6c30e938719750a46083882b05221c161358b8e85231d743b683cd020e0b3441582df05222e6463e8d11073e1adc8fe892d11b6217c476861d2afa1c04382840301521b7427884b308fe32ea148c10710562e6463e86c71a160b7c083876d105634445cc8c7d0d8e342c1e68ca5187e0e748fe892d11da09b435b82cd0eba1c142788290994b1a64611c1812d4d2e963bb91929733041c3b6882b0b8a3442360c6dd0d812dee37692fa95fb1e94bc7499f876a0d720fec1fd050120ae2e1882a91ab1b1c88a482b820e1db441585b51a8520ae083876d0e86315c43745c78fca1c9a166c8d5079a20ac32f8653020e0b3465285c71a090b3641588d50b8a0b324aac7210e4603ec28a48d5820e20ac6b185b90b8633ca467d0710c36404a45bc77725ed20ae1e6865f0ca6041c3b687431a22357c2e085b5059a315c6a1452198ca09cc607447381da5c4a166c107032631f43b685c31959064e0c983cd0eda0b342398c110a422f0caeb8b608a431bccb85924688e7170c166c1930cbe1db463d8c1f04e62f341e8876d18f60b342da8c94859b17a42804193820e1db40c996d11959064e08387432da231f4ba68c96831f193c20e9224820f041c2ea8473020e17243b68743173220ac45b88cf032a063c6448c6d183e51241dd82cd1945063e4cf865f0a42041c2e484730e86163c0c9818f032a2e643df83cd0eda1d143a0873d143630b466282a107760b345ea8b7b18462e946699769231204fcbbe915d295a58a41b0827722cd233e69b85b3090631b2415c65f0a420f343ae88cf0b8e20aa467c4070ee61b6c32e901b2c92235446d911b123646a41ed879690572e6423981070b921db43a1895510560ed41e088cf1a6e06545ad48cf9436287c4678c2c90570f3435c8473020e172432f87730c1a1db43a2899f1436287c6168cc51056474c1d08b7d08de448c57e49558a420f345cc865f08e6041c2e4876d0e860eec4aa8c2309c60f3432f85210776255415086b9173211cc08385c90ee61e84306876d0e86286c50f8cd317aa33148c4843716fa5edcb9d826f127223cc46d846f232a16cc327913b04665912611cd2519ae51246ab4b7b8ee62dea5ccc5d3020d25564aa91c89207194c481499f8e86138c23942cd820e172432f83cd0ca61dcc3ae87430e7a0b323f6cbd1054230923e0cc4f0c430a845fc4473820e17243f68473079a1adc32f87c1133e308c3ae87430a42163c39e813f0afa10743108b990ee60e6c1dd928d2f96467a5ccc743027e1d749a7839b251a2e62611c99f0f82197c23983cd0d6e1fb415081070b921dcc3ae839b0776472c8fe919f17e624ac37388d926122f425e9c39b0776467a5bdd5cf28891f0608385d308e61fb408383cd0eba0eec35b85cf2f762e42239c1070b9e11ca310c7730f8111de329943a88e71db45cf876d08e632543f683bb0cbe1dcc3df83cd0e7a1ba4a04973b1a7624e449b918111b21884327865308ee34d2310c65f0a421dcc3ae91fe88ef1bb49319305043a5e6a239c7ed0776197c3b68a6114ca148408385c90ee60f34306875d0e7a1ae45cf86e928125cec69d8939126e24d446d91812f8a23648ca862125aa11c423984770c9e198c69a8ccb24c64c2410e8d152336147cb0b82d107c25cccb7d47ed8eda1fb445b899f173d2a362ea8c24933f173c08349478d6e1dcc36d865d11a247f4b1983d72bbd234636d8773125a24ac49288ed11b2446c380879707b6293a45bc5c30a411fb63f68521020e172432f8773079a1db43a185cf0ba6170c94d8d152e7658d446889391a6a58fc5fc47ed8a42041c3b685cf0b86313a3e0c65325e2240a360c65d2cdd1486290865f020e1dcc1e6875d0e8a1d0c2ea85d30d821adc2718b6f195e1ba41e0919f072e)) (q (ReplayFast.packedGroup 6 0xeec43dc87b11fe1cc46aa48ffa3521cb443d48dfa43208da46bc2cf11b9231635887b091531b14bb1489d87864a14112926d058d21ce08392c1046a0964194482b84c2086a185c30b04fa0e52404c6e923f21c14444872d28151fce083832f0656097c9974689a236231429185d90d1249f23b7c2891ad11db637191968e8b026401b465f8f565a022c4c6fb0fd1147e2c785811a51142e0838047008a0cb21f7c50b29290f36a3296a6871b4fe41f6431b8cd24c0c7928646859b483433f42918d9e59fa0c9d21924ca355a0b8c6e31251017641387f300ba047a09bc5cb0ba22f42083c3ef071a197c0b881070eda1cf409b94571b0a16d4627827317f104de1c6865f02e20b342c183cd0eda1d7409b82911a6a23ac665413782e216d432f82cd02e216243b6838d0ff6147c3bb8583020e17040c98137122622e497b854d083a04a40839225071a1db4166853f0b2e197c0b885830e8a1cf4b688c4f04e62fe41e896fd06be1c6438d8b9f06365a1c1dc964b216104de2c4810702e21cf432f82cd0b82064c363876d071a298c37796990b061dbc3ae8745222e585c9ad864f06ce2fe4912864707a20d7c1188233133204ec09b91bd095e458c91947fb8b9617446654589871a197c166877702e2160c08383cd0eda1cf43f58c5b0a4a1abc32e860b288a5b945be45258b6a34ea1c6c1070e8a422408385e90a4a1bdc1c6876d0b121facab945898cbe0b340b883cd0eda1d0c2c1853f0b2e1fac2c487fa8a4b0e3408385e90eda1cf4ba8438d820e17a439e865f02e20b342c1853f079a1dbc3b6875d0e861bbcb77859709c61fec2e888eb0a4a17040b8865f0e860e3460c827328be2f221c6c1070dde1d0439e8b7b0c9a0e340c94525883a266429247fb8ff609cc2e18c2c8ff72cf45db8bd50d6e1714bc88bc102de5e62292c7770b06437c8c688b91226170c88b864f0c365f5c8118e5318010e360ff915c859b05c42e1876d0cbe05c4166852504e617041c68bcc8e7f1fac988438d871a041c2f78525059a1db40b8865f04e61d0c2da945f17f11b0623f92168a4b0e34083876d0e7a17bc29283cf0fb514961c681070bde05c43b687430d810e360b885c30eda1cfc3f5876d0cbe05c4166854f17e21494083858f0b2e0ef41c683cf225a41a41688b18871b1db41668bf10a4a197c1e6873f020e05c4beb891b11ca5754690891f11220ef41b5854f0e8a1cf4167871b07d2498c1cb96c3079e0e3239fc76d0cbe05c4166854f17e21494083836b077a0f3c999452587de14941668171020e197c3b68b4b172e2eb413986ef2df22d6a360c5c10b6a307ca2f8c4e8a9f153c5f845a7980e09cc62e452587de197c1e686fb059a05c4083876d0fd61494057454f84e6311a292c58f16962e5c3bc85eb0d1a2df2267c05124690b360b885c3099e0b3414881070eda1cf468a85e90fb50b361668106899f0f4408343ef8b8605c218fc6ef23d50b362f7977c852316d40b8c2910b7205c2148c31f0522041c3b683ef059a1bbc26743ef87de0c7c0b88107059a5c2c2e28bc2899f1facab98be087df358c166c3ef063e197c0b882cd0522041c1e6875d0e8a1cf46768cb117b61bbc1cd96ed07a25bbc8fe8cdf12161724495877711d622f446c87990f2a33ac1b3864f06be153c912437f875a0dfa1f7c31f052220ac0838c3918662ee4377970a863f05c44158107063e30ccb7b97aa863f05c41e695d7063d0c96b1287de863f197c0b882910eba0c7a190c39b2cc90c7e17c877912fa26041cd83b72cee1a141b5966510e2222c19f85910b260fac1f482432d290b360b882cd079a041c1908b832bae36145ed42cd90561d0c2718c32852320ac0b882cd0e7e1db4166924705221db41e6865f105605c4166831f06490a461668171079a1db414891fd073a4f5a148c75d0eda0f3432f882b02e20b3418f865d0df6041c39e892d125623645d283ef16de0a4437b975087df23b4afc43258daa02f432e86b70b7232c45c1847f0dbe12d425b84f10806235a18fc65d0d6e14cc47f88fd113a1fdc80d95f723fa100c10392470b721cfc1cb839d160202f436a9660859b05c432f83cd0cba1adc166831f064a1fec496432582e22eac1e6431f82e20c7c24897830df6041c3b6873d06490c7e37d81070eda1cf418f8c67064b1facb84431f8cbe0f3432e81070eba120c190831f11fe23645d2957f195d0c86b888106863f197c1e6865d02e21adc083831f0bca2dbc36f87010dfe0b4c278932115e50c7e3a1945e859b05c432f83cd1056041c3ae8b512bf2197447f88d9174a1714618970d182105ce3068afd11f61b020b8c1070eda05c465c882b187a197c1e6860d0eba1d0c6c28be506d6138c166963519ca161c9d5880a82e31db439e85a7020e2e344158c3d0cbe1f6c1e88be502e65d0c0b841738eda20ac61e81070b4e1cf43ed83d117ca0be432f836b0ef22e341dc86eb079a1d743a185cd0ba233c4672973f04de1e94306887f11be05bca2085b32f5e31ea0b8c76d0b4e041c1e6865f0e7a1f6c1e88be506d60b3498887eb16161b244158c3d05f22e341dc86eb04de1e9451d8a3f0c1a1d743a190c319e211ec190832502e205cc292888d115220241f786b918f60b3c3758107075a4c5c05e95c1055a107418f92c1099e0aec81845258ef2) (q (ReplayFast.packedGroup 6 0x34c90d892d06de217c8c08803051e497442594e684130b3c30986111a921dd43af8a7d14f22ccc3a4875705ce095c5948ba306ba1afc1cf930d2ce209ac37283b5125a24ac382885f2302236406e828f24ba1e64a73836f273d056653f94d3240a2ccc19987490eae184c35b876522ee0b3c71f8a91152a3574330866322c248ac1cb94f1125a24bc42f889102b20b9c12b8b3717520d74b38826b076a0a3c90e83ed0c3608243c9836f01ba200c42a822b1bca570c6f441598c2638fc6ae8b330c9e29fc5559177240a534c8d591610d361a4c3f28721236a526407d81592ac148ae3ab8741065145863098aab0d361a8c3ab86110d26185c14e825d043648ac1cd9161183148ae3f28e14a333534c3a4875705ce0a8c8e1919906b938fe53f9177235648143f28b330c9e1a4c34d87210ca6184c55586110c2a061409f8c631a520e6c70a829d1bba186c7188463082a44642848e3f084a336a8bbd17716652aae5498653155545de3278da58d261a6c9244b37966e194c5974a7f8c9e1a4c599869b249248143f28a7f0c2648ac599864f0d261a6c39080fb04c61a9491a8e15073636941a591771832194c6315235853a377430d8e312467118ca454da59b4a2ccc32786930d361c843a487550eae1d041cb83752e8e022c234845d1caa15e471f85470a3e339a53fcb330c9e1a4c34d87e50e42098c30886130c2e352453f8e3f0c6608dc6f64a7f8c2229fc53d80fb04c61d243ab874f0c261d0422e922d244e527c95c4c558c2229fc53d869b0d461d5c349839b22c2315290dc61114f60b3c59982e917462ca4986839f125e22441f483b9243548ae54b8653155d488e68286531a1d487693d91fca437061462a5217830e0e4a902c6110c26354c6af86531acd46ae3098617247e46aa8ffd4a31b6946663a486a50eae1a4c15891ff05ce0d848cc813b03ae4aba8ffc6a50d260ac417391c2a3f758846a94af38d461a4c57951eb8c2e18548f54b338fd22cca8f4c6930e82069c3de4b338c22184c3398b3323d239728fcc7490eaa1d5c3a78741038206ec95b51f58c22184c04180810ced47ce36c9454a3d3184c8f451eba27648028f4d1e90cba19446ae51e98c22184cb0d8d50a37f1bf46fc51b58eae1d0419651998e921d5c3098617046e32926ddc2b3034636e6a6b8dbd1b760f846dc429d8c22185c14e919584ba086a599cb3318be18446a686131ab21a4c345865323321fa49024b33966646d48ca83b10fcd46563088d4d0c2646546ac51b58c22184c33951a38d461844349861508c6467625a841892d737046b88dad01ba05344b551998fc6591a599cb330c2235343098d590d16194c3398e1296670e641cd8b331a3a35928cbc11129a9465634586531cb918de3ba87610ca64bc431b519388da19da8c4c6f5087256d289ad51908d21462891c46b12f9445634c86a10e454226083974726b940c607b922ea03711a491550158d7e53c27d1c6912b493e56302860321f9264e16882df13253e36233956c9e4b1a44a974e979dda131c8754e53a20243d42608ef49ad3439c81f86330cf643fa67ac7890a4e33d262dc48918b534e637b847f09dd34de378805b00aa11fc8fd49d78b86275a691c6e72de5341e37987872d31167603880750b3930a6378869709a61c82468c45f08d2139239cc75f0d621b6c3b988d10e720f541eb94368e7323443af86b10db61dcc52795db0e7224e2468c6b10ebe2344a78438d85b20e34b694b858d7e4ef2525c45f02261584019843a926309ac49843cd970a30a41e697591a0e292c2e98d2494970eac0c585c90ba6292c52691be9a0f35945518aa1121d33d602b805b0af9285650b8a15006d0f366148b8519ea1724551819515420f3267acc29032a174c2ea85c319c244c465a4b85970a0f3c614d79718521744bb38c42970b172467a8b850b920c943c48c430ba248746144cf58b920c943a5852729ea310c2e88c28864b0654844874d0eb20c92653c5430a8e3e025d5c49b09864efa556c14b27892a6e1f283df216d238602d955e90ef1bac17c83b70f0a08943b688e111ce44cc3fe8877250a46748cd468b9a0e2ab44948a9b0d1605bc67a8d39090617a42d74a9b99ea34e42f48ca71756348c345816f19ea34e42cb93711536335625d85d109ea144c87c4bab8d1605bc67a8d39153317840bc468b8d1633d469c8e5315322a6eb588cd495332a6467a8d3909763a5c2894a9999ea34e454d8a991a6e3e946b48cd50ba22eac6914d6999ea34e48988d230b2e4dc47d14d3799ea34e47928cd509121bdc89884eb1a6e35a43a585fb0bfe5d042cb81c51f153c9667a8d3909ea329c74bc483288235a42e88d229ca733d42f48d389ad333d469c974f1a46165c9b88fa89ac70edc86a468b99ea060c69c42cb8dee1fac3ee42c585961a2c162489d8dca22726abc39d04da0f1c6aac6e910f5220e3be88829a8b0b448364ca586ba07341b0473b8a461cea62dc6f709dd24368e491b912192f4622e843e9793193c48c4bc18e621ec23b6c7810ed92ede08387ab0d46123cb594bab820e1eac29385e10f125ae4ba74b9987625a125b7c78328712cf689a87688917122c06784ee96330ee48364af3816e12da4c0c7a50f6224b449296bb275925f630986110cf124a6083891f876247ca47fc26d073a) (ReplayFast.packedGroup 6 0x2a4e5498e07165e05641e94b2f95260b743ab86a5072637f4597850b030d2cbe02b80591aa11b6636c870095270e1c4d28757070e1a945498393165e0e6c5ae4b2f8e821a4c3de838717692a4e3a0869315261ef45da4a9385ba1d5c285839b030e2d721c3c1590c26185c11e838707a6378c1128d051526381c1cd83991abe34745974a938c26185c0ac823d070e0f4c6f1822515260ec46af4a938c26056430b823d070e0f4c6f18611044a3524aeb8d04870f1d5c35292db0c26185c0ac823d05ba2a4c6ef8de3070e06ec6f083e31b6d2a4e0ac86131672089454981869aa3366c19d8de09a9b0ad46fb4d05983208945ae45218a423442631c7830dca0f0cb024c558c221854b3a841897672ecc7194b339666370a16ec2dd02b24de4a454bb39c9218cc6f34b339b6e18cc6e54b0d80ea522a54ac5350a763642403c45308b238aa16ec80706320b74159c2b30fc929fe309861728e50b7616e8b0d14fd0b765d982dc900f0b745998a9502b21a6c349880718c6315267ed201248d318e3f286930e821ef262ac7232c62058c53f8bb38c22184c9118cfc900f05ac0ac8806961b05ac5998a9502b21a6c34996310e450b760ac82dd15c305ac403d56906ed0b765d98a9502b21a94349861304be098c12c8ddb1bee37ac16e8e13055e0a1c5688b2f044a2b1a16eca9504b237ac02882631bee097c6ed823f1c5e3944228804115c20c646c98539161a0b7414488071ae606846d94ae1952a394471786a50d26098c12f82b1152a2b840d48d9295c32a5412c8deb02b2184c29c8ae1171d2ece54a8e5102b24cbc3018dca968b2f9c1a18d0e9673272c54b822513492cce30b86111666097c10d8d1d152a2ce43f18e5c9673185c3088b3304be086c68e8317008e184c59c87e7168a38541cd8c550ca22a5c5788c18968b184430991fa967318443098d591a9a194c3454b338fd22ccc30981590c2e098c11c8a950c2239747188ddd1bda186c6a48bff044a2e8a599ca950c2239747188ddd1bf2186c6a682d917452bc63528757242d2b86682822517cd2aae0ac86a50eae185c30a89a3169a26941db8b5d23620e5254ac61302b2099c308921f0cf1171e133912288e71a4c3a087b4856b184430b919482b30564159c6930e820ec43de41859ae2126c71441598fca06140ac8e5c830b06142398b330c22184c30b82670cf2448c23682b3274653043ab8741229a520a159c26722461a6c34985c6830b11cc35286110d26184c30b8373056a0c7410d83170566061400a8a94830b2aac30b861108e606141b982b504360c5c103836702b2184c709839b18aa30646a88c62952b18443098a950cf12aae2398185056a0c740ac861318ca2ed41dc8ae1002a2aaa570c3331b2638841a5931b1b452aae30b861108e60dcc15a821b16660c5c34986a505660dd45598663063a184c54ad123298211b454a42b588e606141b981590d4618443498613056a2aac18c8b450cf2448c23384b315c22ce46328cad073235bc70584991c1d2b863518693096618443098ae11baa35bc7058e0f09322bc41448df129823852570c39b073e2b825a2cd731bb6384c1468b3907362b82555c47302b22aac3f286130e822ecc5a28e5c9767184430984652a1e3972555c47306e60564308861315561f9472e84670cf12aae3f2847306e6056454a91231cb92a563518693096639346ba8e3114fe2a5215ac6a50d260eb415a4a7fa91a36520c2c47302b22ccc0c280830d4a184434986132a1e35cc5558a7f05d24cb253fc6a514fe5a9a555c0810c22185c141821b1bb60a341d18e12830b11cc1b38159166618443098185050648bc5d982d115562e8a5d9c69b0c221a4c3098df704ce19e423585c695571aec5da8ba917660e7c55541858d4a1a4c0c2804724b625b26aec31d03693546a0695f6955753c497492e0952b126463e4a7f92de25b40c34473955611cc3f2925e8edf36e43528693008a06a48f582b10ede29fc59c476fa4be1a8c3498a950ede37dc6b58719096a37d424d8cad192e31f23b7c3e70ede36d2239caab02b22ccc2398d511b961c6c6e64d519aba0f8c701871b1c09196e236897c88e71d5c59984730cb6142c8cc4473a356196ca6987490eae1d04285832d033e04940d492af08e6075c1ae4aab8c26185c555923f1aa13576709871b1c29354655591ab0e921d5c0e0835c966f2ce41cc8c649653096c11b4aab8fca2ccc3a4875716522aac0e0836096531d243ab835d15571a6c30886930c261c9c391846b04b619e254acdef1ba60a246b6465b808e1d243ab8a9504ba470c32d835c952b1d5c3a08a950656056435286110d26185c5558dbb10552aae7018df707c2384a54acb330d3618443498617053a0eb4415924894ff16e45924a7d9ba2186c6f94a79895210524cfc39f2ce1198e3088617008e0974918821a8cc3184c30a8561087d196e3098617247e46aca6987490eae18443a0829d27460cac08481d7194a4aba1b7c5c30b8a31f2104c6130c2e48fa0acc64f1666369453f81590c22354432782090fca526a104c61102b235443098b330c9e29fc8d58d490cb6196490287490eae15fc0af82090cc248b41748b29073e470c4cf836e8cc31a6c34984690fca1c821b7c6130c2235245d186e5059e1d7c53e8a7916520bac35f930d04d6)))) (q (q (ReplayFast.packedGroup 6 0x48f46f2825f1bae069c705828727490b8e076804302060acc4128263023e05440a28e2b1b3a11a491e40ed8566211408e803d0eaa1d5c30b86150ae63794028867701da37cc12187a71b8205341ef8e1905c60aec6be80550c3a15b402180971a0a00da2b6c61d0f4e15cc6f280ed1be6090c028856d007a35c415a896a8c3b03b46f985731bca00f402882b3108a19dc12187a71b8205341ef8e1905c60aec0e88d7c85c738a430e856d100a207417183e505060ad47058d710d461a4c25781a1086a36b4a6e8d7c8f4f03b46f982b3108a15cc6f28677101e1a8c34987a71ae206648f484af19f91e9e05482b5030a02ca15ac6110c2e0a0c14487a71bad03b615988450ae6379433b880f01da35f44888d71011e272c6e080ab05060ad44038dd6939703b46be89111ae2023c15988450ae6379433b80510ada38a4407803d029a272c6eb956b0482201440e84f50191244630b86112746375c2b98de50566211441293a50506244404c8dad0206047c0a690311b8124463518693095e590a2e3c103155503b615988450ae6379433b882500aa213c2e38dc1029a03b40218097236e03fc08f40ed8ae6379415988450cee213c2e38dc1101e35c40768283030a4d8a076c0ed245d213e02a82630566203c3088617008e086c9d182831ae24faca5d81451b5a465c6ce45c7856621142b98de51bae171c6b88807900e1dbc70548079ae20acc42285731bca19dc407819b1b5a0614a9a45c78b8e2b1a33bce290c22185c07380db01c237cc6be8d7127462b1c6eb85c785064e922b9c259238515b62228572856720c41598be714fd0ace418803d1bca01442b682b31b3a051456885c7100219dc4278e288cef0acc6ce81010cee20c4234845d100e38aa427c0e701ca37ccb988dc08cef0acc6ce883102021d243ab874f0c261d0433b8e2b293a4ae4403d3e71c4d19de1598d9d106205ac9f489068b8f36743098615088a15cc2e38e2f089a389c21f853f120d15ce30886130ae50ace15986771be5198e06a969e85670acc70c880701c6198a403cde504860acc70c8de500a200f43088613100e20042228c02900f0534331c1c11b8115cea8794b4856705742b68de505660ae4b188df285670ed42b687490d361a4c33b8df3056638a430e86630fbe15cc0ac8725077e2d1a331c3df0cc5187630886130df61bf43398e2e856738c46f286771be61a6c1da856d0e92184c8a48e2f0c3a1f7c159461d909e206c30a93dd03b2389c6be902701b2003c30e46779c62098c2b68de500a200f430989110cee38bca9382471c56054440080d3100e38a438f82f2900f1d5c30886170e8203940708dc11ae24e8c8a6456d9bca213c3a4869b0c22185c1998bcf069615b43ef8e310ae638bc1238807044e07dc6eb825f043634743f248079c321d2434d87df078205622b9ce2d1c321d2434d8e311bca1a8c3aa86110c264524a8794c11c5211842368df31c4e13942b98e2b0572150c25f8b708adb15b40a68663838637022b6c34b1c320ccc427803d0c22185c56886631c5e201c5df8c9703ee375c023825f04360c5c8968e0b0ada35f406c80d5181915b602b86130c2a465c6d6837b183218cc71384e10ada110a331c663069638640ae8057066601444278c0f1bae07dc64bd3b503b235f2607c2670c22185c023808b22461114714880101c2039c606cd71274637ca568c243048e37cc5688e2e8cc7057402b86110c26020c60682410486091c6eb8df31c5e198c9714c0d81a6020c02886110c262004601c8072a1e38ba5e7c33310622f3a5ffc53f0c2618542a285491c565d747134be7869e0ccc5e7d4c91b392efe0288247100119de3088613088a201c33b8e2e900f1114403844d174719847134b3b8eae1d0414e832a9673040495f4ad18c22184ca608e30958f1a8c34984af086919de132871b0ced2aae0a6811e93970ad414180aa8edf0a349d2470182fe46da36cc3bf16750b76309861705860b7230ec6130c2e541416ec23d1bc905660ac82dd077a0b741da8aaa870f1c048d788c482b305645a681591392272c16e83b50d4a1d5c14a818707290b7630e82dd02b20e1c4e489cb0d261d041cb87b7158e303a30ec2dd1c2a0b740ac8e2307460f4a16ec1590c260e1c601861117fe18743278ba3072e2efc60786b723fa24b447682dd059e1c6c36c8c0885bb1a9434981590c220e1c5ff8bbf181e18743278ba3072e47f449688db2bee081c16e82b10d461d5405e81a10b62325c5f342dd82b218441c38bff177e303c30e864f17460e5c8fe892d11b657dc10387650c26300c4e582dd0eae1d045688b3923e6302419681a50edd2efe1d88ba296731c6c59c4ba382b20e1c4e489cb0d261d043de8c0f15e22e8a30ec1590c260e1c601861117fe18743298c0c97472efc1cd83d31c0d18760ac83870c3a303c68e83b105ba380c3ab87411c260f846a683288c3b05641c3861117fe1adc3b28ba3072e47f449688db0c3a2f3c0ac861117fe0b743ab87411a2d2f3e20181590d461a4c0d48d73096e127c5e74ba382b20e1c4e489cb1c262b1e1cd8af1177d08e6309861704ae08e2549c0450c2e185404f810b006d0e1e54983a3070e35245da861117461d945498b5d2cee0eb45634d4987622a4a682c1d702352ce68fa961c965f184c30b825b0471) (ReplayFast.packedGroup 6 0xb7613391708567185c30a8055012e00dc0c3c7550eae06fc0dc811a828701a40a1818700d2522c2318613097618ec15982dd0c2a184403a8419018201a448880490e921d543ab874f0e820d5c0e192b7023602dc8db42398d760e7494741878c2612ec31d8dc30982061a0a1c0690c22050c11c89991b8508e6034923304710d5e0be8700847301a430886152a8a08e4060869b0d461a943ab86110c26201c2748e3b06ae213c2488199017a069c8f48daf1c1a0e4c3f7865119a630641ce8af88fdf333c57b839d184d194622b80db0ca21fbc282496b902602aa11cc611133238ca0a1c0690286061c91982391223068c1ab4239ae3e48cc724844d0d46107434d80c109d2184c6c789111c3a25ac0b3897d01ee08e45d98de705862dda11cc04922be08e42328333069e390c6d0853727b525f670e8e490d36184434986130e4a37d415e8b7516ee19445bc496b9c3a38044b583db1be925ae3ab874112f924466c786a30d36030427487570c26185c3a08911247e2ecc4b5897d96760cb24b5c6131426363c02488f908ca390c29b8cb29223392402680c11bea52dc12895c31c8614dc48881c11b4124460a2968c8b5716942a493c4830f48cc6e241438d461074278844901b6013403486930286061c1ab81990346362442797b3261e522c02486110c2e185403a808908ce119401b821b1b6636c407f8dab02a214dc126950086af1a8c30886930c2a46720c3cda9030e13c435186110d26185425a841508ca18046e341878d461a6c06084f109d20124349874103421ef40c38a1f02fa16aa0c3c6a30d36030427884e90c2e18541ab913b0b72061a1abc6a30d36030427486110c2601d40398059142619e45994187834236f4508818706ad050e351841d0d36030427884e90eaa05bc2d881430b72170c65841438eaa1a8c0b785b1083a1a6c06084f109d2050c62a8cca828718042fb86a3083a1a6c06084f109d21a4c2da884f096a32e404986930e821ef48f481a91b8e37246c584652a06040c40e882727da04846cc81432a11213e30886150831211672e91bf1c99201e30889988e8b0cec4d844e18c2218542318a7885bb391c2608e388567130c2638e3284134f34055406980d20aca085c7490eaa015c02d857880d30b7429f84e10c2652242ae8e271b3e3674104805500b235f46f280691b82051c06b87451c5e11343198247128a1fd4085882f1b5a1e9e082812e8e8b082433bc07300ea25f2034c0691b1a1a8c3aa81970b620ad2330cae715dd08260348d8d0412049433042b58d461a4c3a082b48cc3011434991b715e6571c923461da792340c2da8d3485bb165c159c0691b1a38ac1599201032e180c6e042b380d2363435186930e820acc15a8dc0841301a46c6804523d5042e27080691b1a01143a48757021608240bf81d5236e35f470c8059252a379416e833d12e50ad60d181a5096e0ad2304c71f227915ce0b2951e8adb1c6433944e19c5a01a46c686930e8215b43de81a509c115b635186930ada12dc3aa85728adb38b40348d8d034613862fc8dc0856b1ef4923420980aa2a4a0c2c6130c2a2f42076c165298501a603480ed1bfe0474127824b1be62cec6eb406980d238a40768dff029e06146ce8101023e20a4104884901ce19dc6f98de5235608e2104c101009e38a40768dff029e00f43098615104620a4417917b088a52d42248e27087e14fc098833306762cbc6f2418580d238a40768dff029e00f402b82b5041220a4270856d1afa0134400880f2b96047c6d680ff030a16ae30b861500861d120c2cd71030a55aa2b6c209105203b46ff95cb039636b2270c0db01ca35f40df8dc0841301a4714884909c2039c33b8df304123792270c0691c520ad40768dff029e00f48bd80511bca138404491c289c300f40348e29056a03b46ff814f22f601346be80531c4e184c30a843d0cc2138471585fb1c590ad6222845508922e8c715406981da37fc0a7811d0eae1d040348dad02060cb4195811f1676208c6f98819056a35f430883ad2b3a45bc6f242b581da04743ab8741065a2cec6f98dff07ce0f6c6e081c51c310a7604880df015501a60768757023a1d04195856d01da37fc0a7806901ba035c6b88d7d008601540e991971c5a36745ff860880d303b46ff814f007a184c30b83e307ce38c47058df30e3e0a740d0923f1bae35c46f281f705da0a0c03484ce81db0ad46e080ed0567180c71540ed81da0acc6ce815d29850ace07682b3104a4fb429b94c51c550b8e04780aa856b0b8c6f982b50566203c35187550d261d040cd81991c1635c425b87bd0516037c055808f1afa074c2b9c5ab248d0b8e15a82b3104a0b8c6b88043013206646e0814d023e03fc08091b700ae3672171c0ed0566203c2b9861d1afa023c17180aa8c3b15cc15a82b3104a0154427809f0c3a37040a693eb023e0a0c07f9267236d18763ab8741229d15ce15a80dd01aa37040dc8d7c8adb066c6e042e3850615b215ac5731b820acc4078dad05c635c415a8df30206209408f806129760a0c81842b581be0ad4a5d45739b5a0b8c6b880ed0566203ca5e8283056a37cc2b6c26301f60bd438f8e3085c736b408182b3104a0b8c5558dc085c70b8c6f9856d02060acc412811e8adb059c07680f500860acc4228151028a38ac6ce846922be)) (q (ReplayFast.packedGroup 6 0xdac4f3407980da09ac168801b073e1afc03b94f123fa29ba03bc925125e44ac448837d07d20bdc1b3850a80db01dc1dc806c80ef011c02481070c5a193c41c86c315a209ac168801b073e1afc57c879f13c6273436f82b128aa23f4397885d092a2e12036c047009220e436182d100360e7c35f806d00ee59dc3d889bb125e0bfc44894850a1501de023804910721b0c99d801a80db011c02481070c5a193c168801b073e01e200ecaf90036041c03680470092268c4f7839b07720dfc248807712da0b440628a7b003a18b4550864f00f31b7c158945511fa1cc43e8407780da01e403b804900f601f4993922d018a0b3c43d437f80da268c083807900ee011c03d807d14122b4491680c5059e0b441bf896c818b01b44d18af913de0ee400d839b018a2b9c38040c580362be403689ef1346575c4e44021932625244af401b820e01140239273128e27ac00d8aa50e9e28f200dc947133a0bfc2b6850b072e0ee41b3801b07d20b443b8401b928e2a9400d899d0772008400e8a750ec2280c35c892105fe142c1b3856d072e09bc446888b111223648998afd25c20df450d8a8b0e6a1e5c3cc864f0b0e4d9c5294021928e008400d8a03133a01dc03e8a9d0a361fac27e82d920f900865ba9266803725f44b3804706fe251c0838ad114ea01b4558867d153a1b1c4a6802109661bbc4be87a90036007c06286ab07460a02259c047009229f46fb40c5928e0312010c947020e2b4433e8a9d00421b1c02180490e3212cc062c48314c616d451e4021928e01b4558810715a219f454e80430092576400f802100f601f406286790f0e5bf4480843b16f5259e1d69266818b251c0838ad114ea01b4558867d153a1b1c55289c31516194c02180492bb2007c03d82370dde1c8c50d801b00ee0344248899d008e499c8148ef71d5e412414180c5016125364a38047059e2674168837f12cd19f64a3899d05b2251c53a86fb00ee01ec03e8aa50cfa0bcc3f5894c95e7130487b4aab9dee436c161904891bb131c83942c18d660af416088dd2ef223ea53fc7870dde007c010807b00fa498c32282352dda361421d4a2780da268c32786532cce263a4ead0651d2a0a3480947bb8d8a1eea4a4c99305b225224e1c01f00f64864b33823506921c020b9c6af02e52276137889c936f0c1c1b2497f84de09b44a44953844a1db24a6c65d210d2486306860f14ea2c34545487b875a5962158c0470092593c31686ad2bf901b643d82b100da0b444a687732e7624f4448894712fa0e5c53f89211556270a4a6c06d154a251e1d8897c90f725f403683b10ee30eb44b342b192fa01b41d8899c80db0ac403683a30ad901b615889d50ee201244a4806d264e2632036c97f12a626dc0368947132d1dc603686b10db61dc44ba839d04da49fc43d477193aa0ac64a989b700da0ac43b8894d25120b4c59d89a6929b1dc41588953136e25d4ae989708ee3254c024877112fe25242de95ef13111dc6158806d0d621dc451889a68ee3289c03642b192a626dc03686fb05622bcc3b8894d144f0b6459d49b78eba1d9c3b28ad1144d1dc60368af305a609ac4a986b10db6010c0248b3b07824c341cf958b2e42472c49684f10ee226dc8f8933e9677254c03686b10db6010c02491d1127223b4b0f870295e701b437d895305621b6c4bf897112921d9c3bf83bf2e410ac603b8043008e01ec36a827905e60ac2518c39b13e5275603686b10db615b41cb89f313aa279c3b3927f0ee6467a4f9c3c716e1254e2e185c513e508e613c960e80db28c45798b3b0922170c00e8af912fe254c513823913a90076036801d00360084b164af3808a011c0838af3074234c2579c049264e1b2459d86bd0b862ddc579897513be1ba41e08765233e1dcc4f34af396761af493f83ad00924c9ca5f8af304d235544c64b778736275259dcb3b0b86254c5bac3ad12f92dc61378d549677170c08389f315a2289c3b2897f073e0b441e09289243a27541b383010a1528c62e18a30961b1b0c5864b2f875a15b2586c047009238d257cc10724e92bde7878f2b0c0e3cba579c045008e596419382cf15cf0d9c90e4ad1808e0124366862e8f8f48a43e34ac78086012424194de95570d9c3804a93809e4b1a53fc3bf06d60fa24acc959096d29e614590109397161c3bb879892fb15b4af5495988fe1462488c1531e2d214e20c8834909f1744b1148079f1614e477f47ef89f643f23efc42523191d3e4e1827313d51c0617f850a8d771adc35f89588cbf023c06a82092d3d11de3b084768ca31e4408382ff0cbd15b608382ff2e8d138602c80570eb21d2c1b2441980760134a52439587e6109a1c9c85302590d5e30886130ad90ace224917a826f11348bd406980d2570c09b415999a253220a1d50b100104de0349233291e04da09dce5129b638ea09bc069083204dca45813b0346468a09ec71f0fd504ee024948b0566468a09bc419028601a432886bb0c22266458680490e921a6c35187550d4a1d5c3a7874106ae35dc1c981a723f24adc9578d7b072a04f40e1813b1b061f7c27785a502b228a42ea83c5026e32f21c9cd771afe213c024869b0d461d5435287571af20e4c0d984e1016e360427491b7023607040e18d7b1b060dec2d284bf18491aee35187552ae919469198910883301a491995c328f9) (q (ReplayFast.packedGroup 6 0x16c2774a799d3e29e4143828d1d2529e653c8e868caf195c8804ca5851a186c5744c9785123a7262dcfef1d0254b47624b278bfe17f487e4b03998e3332574cb2715d22c0a62cc30304352ba62e08ae8964f31645934b0d891a2c32574d67515d131662e18b02861b08748e3418d861a06341c747338db609b416f83bb07321f0c42d873311f6594a62ac0872655309e1308267065930963a78726981f174c2e78d14981b19a4bbb4c03851252f202ec3f9082d002e04881748013098c12f82ac800f1b1437787e10e4100160058009000e001402e93e497ff00ec06f917a8007013c001844b25892f9e1df911d10c52ae6a9b849915712f46082817696cf0b7c1688b66979f01640fd8a9c977f0d9c10e8ca4880b094c2024bb785fe0ca25d9c03d029a038c3fa43938486468440e80c7001a003c1c94ba3878e4e025c3c25d06512e1622e84d92b1d2dfe2ac85f290b709b436d82df10b655f24c0c3b913012ddeb4b881a96eb1cc44624981873626025b8c5cd0b6a32ea104d52b011e0822548c13319a254aa544c09d017d08c6118866d2e4d2a16235851a95031e3c37a9699231210e409f82330916294c2be4a6b8b9a173c5bf46cf8742578c13c830126c21b3c10c96408c7b18f48a34a598f4659b2516c4810801256e814901f0c6640224a2c3b92839246648c91b92365243e4a28a2d14b22dc4544890f183200fc5358a912b8e4fdc362895b150209b41cc89630db6216a535cb71151228b452c8b752b0229ac4a2890f183200fc08393f72eae256c5408a8507320b7c4304b7596e20ec45444a2d8b6a28b25b8c5c314592dbe082817496774e944248829127d13263c084250dc6175c23d85232296132200dc01b20352bc600d8af0965f006c8f54b0d80362eda57ec01b2b79238600d88e095f3006cb70490f8036243a573c01b22ad2b4600d9358958f006c9ab4ab180365b02552c01b2c512a8600d9138953b006caf94a8b8036470253fc01b2bc129f600d923c8823006c2084a7b8036565253ac01b244d29c600d932294df006c8a04a6380362e1a529c01b256528f600d92b4944f006c9534a1b8036490247cc01b11f124ce00d89329413006c8e64a03803646f24f7c01b236d1a0e00d868293d7006c8af4037803600da045c01b0115279e5b182d115c9278e750828920391da63b691b90ed1277e379823693b7052409649d18922335202ec03d00b90c6e376831a8567014c15949cd86024222267c03f099d23ae3b088ea93930ee453849c38ef25b5a1f7c47f07dd26ee1e18b6e929b1d844a6493f828a24fa1cac4470729269e1cf90148043117c01049a38482558a4cec0d729b90c961e78324932f14a4bd145e58bca316a4c9c1072dc5263e0839328931b041ca0d4329820e0ca2197c107065d0cae083832a8bc3178467a4989820e504a4c2c69f130925fe36196be90c31d8443047838f06483a4bec1071a2d25d6083914c9217163c48549718f3e5a724b6c7a32d35259e36195b692c71ad4a19495f8ec241324a7c7612bbd25363b995dc8003052c00049498082544242bc24710ad251e00d846d04ca490249fc101023d0ace07282b2813703d4b2184a305ea026ca334921828a04042a48011295522367f083dd211d21ee3c696988ee31dc42dc87d18b6a29023b8ca250b86299a3a7c6910d2e13a2380c53b0202051488546bb9ee613047bb46ad9ff63b0c2608ff48cfb18047fd462d94d216d4521460b975e4a4c13285090d8e1bc423f964d095e03cc2018069238a0baa196c1070659182604980d71046206441d93970b9a05da2b6c66d2305142e145829c8967006c62c41438076050a008c81f114603240088426881b0fcc223840c892b0594a9d437f82ca462a16bc75f0ece33ba158c4690c11032e14680b0818b0374a9a407d82be155c2cf407b8d5e1ddc2c3860a80f31ddc2c3944480ef01dc7f483db1fad01de1f3934480db163c2c08c448093052c0974047834a067c0ef404385864ed400780ca8073006c02b9252804315840898033087d007e01784852f6651e425b401da50a4834890401b8072006c4c68047132d006e01c899700361d9401c801d12e201ec00f823515f225d45138685122a56fa00ec04300362be401c89750736007417f850b132e0d9c3af8047131a47f4495892511b244ac970898f00422cbc4bf837d0e6a1e5c3278a7e8043006c57c803912ea0e6c17f850b06ce265c0218047131a48742b683ad0041011e00d804315f200e44ba839b008e012441c93270d5a1b0c010897f00ee53c2021caf9007225d400e8947008e01241db89710086263441c86910d8601163f596fe8087006c01c8af912ea0edc4b8899705fe142c1b3801d073647f449588d925c2263c379970b0b72262201cc03915f201b45ba894e80732dd40368963008601b449f80388087006c02380490d5a20e435d403980361d7c1dc839b04de01b402280430072011ca78979112562494497807711b244ac44882d705aa0df417b873505f60bf4285836707d61e5c3cc845902aa45ec40188011052212c407811f041652f4733406d84d6006c1cf86bf003a2be43cf806d00f20ee41de89df134e361430691fd13a224b449289e72ef25a6c47695f9139a276c56389e280f301b4168801b073e2be403c89df243a0d9c28582ff134e) (ReplayFast.packedGroup 6 0x3244a8c8e97096239c47138d4d1d2512c697a84690a364944368873d0e8625644cc857c80ef0fec0cd86fb226a2dcc7388d4d00ee3a5c6ce8c5a87f7066c1fd8b731d0d0fee0cd8b730df644d4923817d02fe124425c8fbd08ca168403880771b8e34c431d899909622a94550821507f60c0c10240778ab2075403b4e878bda12ec6e3cdc70922491a6e3ce971d263a1a03bc07720fa35246e34ebf83aa36ba757d06d1eae0ce482a4e9f839a36be03b8dae9d3b3d5c5888f149cef54640684d958bda139a5b9c6fb1b2929ae53585d50b9e2dca0ffc5f91ced04669c181ff02312f460498bd09d3316d42e18b9e9d2f500c8424e93a8ea0f9c9df8e989d1f3e4c78a907729de41c2744d5b9017a491a743cec5277e3a026cec6051b3939fe6078d429cef440491b90849ce34bd423284b52db937fe1e083bb169d326e6ff9053212e0f7c7ea4c999932326a735d0bf213e0f8c7fd4e53850e0a2c73b4e4da58208f4181832899434fec3814c9b9942326a715ce270c0a38aa698cd311d2e394a71fc0db01ce3b5a718ce4d1c612a860be817f154136d671f903c918b1ac4ac488c49b1b36346da4c5b9ffa316c8014e67829a051c77e4e61829a054c78c4e5f88d212e2726cf7920820cec8504e4794f60cba721c0d701ba399271fc33b1ee90ff61fe85309c730fe42984af395e6440a25ac4b90da24bd425a8481082d38d60a2814f1eb938ce71990869c171bec7058dac9b1b038c6c64e33a05a18cc83b46fd8dfa436a718d07d208242847bc8e311dd90e4e06c83929c6303640a483929c5f0cf419d90989bab0a7cb474d9f9b3e3752716c33d2635233e4679086908b1bec309861123262112715cd9d20f938a6936919a9c4f45547e54e238df61faa705d2bb0b722afa05fc1491c15026604c80be9c4303440f04e1d806a14c270cc2df27ad237646e8ed29c2b1a4c35184ae9c270f6c7e04deb8d261a8c25b4c5998b20caa558d46b031a2ac262ccc59064d1d563ab87551bd5383e13b86829c1b0424bad4beb8eee1de43ba8bea9c170cec1c94e0786060cb2702c053009e3d0a701c16b2c4e549a4efc1fb13bd0a961529282854f11fcaf64297852e0a9c3554e01931a58f264cc65d0caa32623cec45f08811e6e3cd872d0f3937fe6ff83db07ce3f9a6ffd06b07ba3f226fec2a92ac937d62dc85c5192536ee7f18dbb07ce0f7c84942a3835a0a8c0d74d4f9ff63afc2638ff09a8f353ca088d46974f2df45cb8ba709922e7a6e1cdc31be937e6029804f1edd37dea0295929b87038c6e14df59b86039c06f8e7e9be700f401f803b1ccd37c616c940e956f2afc16c82df0b6e2ada6f7c45f24ad13a623f84e89bdb37b48498f65067640e26f6cded1eb20cdc7a74ded86720cf48174deb823627ba6f4c05904ae022a663c545198d379ea9593971ce1379627e84fb13e12c9e2ff860720fd195e59386569bc7038406a8eec824700f40914de1a7de2672488cccf122136e60728db89bbf3aa41718eec9bbb533c055808f1dc9376ea8e80be9baf01640454dd59f96374e83283e320a937466e89103089a43aa6e8c457089243da6e3ced7277e3a526e2c25d04c60c9a6e1cdc301ba03947474dc39cf203847e24db59b6a3ae406a8e789b8308441964dbba09e0f7483340e980aa03a40454db981ae3bb26d8cdb1202536de12e8263065921e623188789b6b037406b8e609b63539c81643878d621d7c1c34dafa0aa3f2c1ee906c9b5b3f2c6d5c60520f92afe16f82d9157d21e607a887892b3256428d4da9a3fa1d948bc4da585be0b645614da385be368616c8ab69b3f0b3c95583e507c23f5a6ced0a107ce3ff26bec14d1af9366e33d8d070115366622490ee88b7016c22d808a9b2b0ec43f54d9184be0cba601ce6b1e92300c79b4d8f82ba363a6bfc0591afd363e1a781409b1b036406f8e5e9b0305746c04d8b820204c26c4c6031e61360e15e865e9b0300e41b981409adb0af46b64d7f94f600dc0fd832e9afb05440a28f449af7051c0aa8efa92970b7c16c894a90f3547443c4d798c2e1a4c3ab9351065904de0298136978303bc5e04d7781ea146a6bac78b05fe0d725ddc15f0b3d2e8602092f88fdb173c2ea87ed199129ae5358ba0879335d45dd83c916a935d61e283c7168535c662883b717f52ae604883f3157135be3e987e490431304aae8821072935b6145865e9ad73f547e483e11fbd357e14f96429ab30d2cbca4d57a7e602fa6aac2532d492ac69a080368d971dac365946925850c1e1838ab091eb2fdc34588f517390e4e15d83929243112425f89209aa30b0c32f4d4d9a9a126c24b8ea49a9b437424f8ea89a933b5c26090769a63394c26184bf1dcd278e125824f202527564ea8e8913c5345e3d2826f0dbe582cb694d058dc650825e0c4630a350e761ce826d0d7e2f041be4cfd85be2aea67ac1070c261e3ca0c4cd582ce03e42594cd38b6e55aa668c6bf1aad006e02a801a999f05440aa81571e0d1a9e34e86a709d110a6260955d104210a2666c03d2965205e07a84632a790cc64538816852707ec198805908ce188c8b7829314065452663c101294132f6018802b05012c967c08339214d2c6e58d85cf0ba62c3a58dcb250b962c6a624cc490b963142573d5fb15cd32ee02b805906b532ce02c825b01151a4634b869100aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36f660f8d0f99560a845e64c0f8ee650043cb4af18ec21e5a43ece9d248d01e603c8af100f21d0434987bd1b9a36f47088ce71a1e01a4201887d1bee3d246078e1511aa1c7c2f9906f07ca3722708c0791d3a37de03c87410d261ef46de92469b9b1f9c6734dbd965e01e2687ce110c0636f2673ce550c063732343c1830b61147e1448fb480f35d1403c409b8a3e339c2c385811a1d01e604d87e71e2e3d3c73f80790d0e179c0c18df7035e367c18e8f431f2a3cda7a4cb0b073230f2343c09b0fce3d3c73f868700f13d0e1f293ff1e6d1a1e2f386870a2523fe35f88fe9e5f44cc3fb839c8cfb060cb5844a39e9219f204dc09b1e5d0abe288850f0115026e3f28f4f055e01e43d585e7030606c40d78817094603d42d887430eb214bc296809b0a1e5ed401b8f430e3a0b746cf4f43aeee3e0c0b1831d13d648bc7a14f839e2e367ca1e8f8281373d3c78b938d0112026c6cf8f37063a0f947cacfb720020a1c2834f43a22a0812795c08727953756a2e8bd094ff0f4c0ef493384ee00da157c2af1e5516a686b86031fd10abe7a18f2f0fca01e40c181af1e9e179c0d8938d010e0abc2358089102e16a2157c6c90d421c3c6cf831d055d16a60d886c912661c8c2d4829f1baa3e0c1bb8a7f161a0d44af34f839ee64b6480090051fde3edc29a947a9ee7180c7b7c3e321493d967b283d707aa3efa7b2cfcf07c23f0a7acc3d921ad3d3e7ca90010c023ff27a1c68700f13cbe3f28e7e8cfb3d0c33e8ffe9cff3cbc73f4f498bea17e42fb8ff89e87180c30290f896ef04145bb460b81ea2a2203ccf2b00f2182c2e185b9073e491c0c081b1017a2c02305c60b00f2491c3f38181036202f495d82ed1e6f3f2c30190828c171f9460780791cfe17cc30592469cff400c3019106981f303c73f8d2a80f321f403c8c4f0b6a30f203cc0791e5539fe2e58e7e80f321f479b87e51e5e01e279bcd150b6a3392797c5f50bf2400203cc7e500f2350c69f83bb0686161c883900121ae17cc0f681ef03aa076c0ee84bb1f563dfcaa48ef080f31f942da8d110b6a0e641dd877d0f8a24dc46c80791a1a491c9eb85872de217cc88340798732343492393d71a1201e42088cfa9e571f9478b487d8b72170c61985c30b7233cc2e185b919be0e6c2e9887c9e2f4314787c6031fc121f61dd91e310fa24d40b791330fee06c41ce9247017a4f5a783c0ef27093a4e3858e929dff1b248e74efb854209cc6854ed38d2e1a7c3934c5f98be170c2e28c7698bf32a42e08d0897cf0dac5f34c098d16317c1a18c089b830c0c6e04b7b8f1a2dea761c2510492090c8034ebd9d7a33bc2db8c789d7b16d42e08c929d3b01a420180bd1bd53a669eb82d1013d3a4e38a86aa9aaf03d46ab4e8f828e0414062923b025d3a267ba8f830c663d4a322c6ed0cda19123e0cd3f0f82350a743c46d08d21ca272fc4651cbd14862908d669cef19b49b34e7180aa016c2734e618dde5be2174c07300de0baa173c2e705d2022a726c183153134b66388b830d7a27ca647cc8f080e34b2715c6c72e59389e1dc867e95d72d9c5754e198d6e2ba2705d56b279a198a03bc0770df648449fe85a09b8f130c25f8ebc9b5b36b47fe85f9220136b62fb8605200536a695082b9057a3b32214c4490851369e1f984470855241e1d6916e8023241c00888349b3b0414a504d6988e635a26c5c15f298535ee04893c49ad32cbc923401f816e007a23bc77508ed354699a8e4c922305344884c918d6e36a2002c0dd0009309e07b943c8e671acc39945338d6214ca404c3c110112dce0a28d8a93bf05346bd420d84820832360c6f10d81265e12a89de864b17a41924487890e265a4c4c6311ad1211610c96068dfb1dd44c4414381ba050a31dc6fd21a507fe6a8906c819b022c53d8c2680ef033418c8076819b07fc03b80cd03725d4c0d3816b0b4211a423283b10c7507fe5b9807702d655342d0808908d2041c187884503fe14fc2ae917318b7365c5888da683ff07fc71340cd80ee05ac06681a70b4211a423283b12ece18ee25c9246819b01dc0b586fb0c7603342d0808918b65d9c74483b11c15033631d807702d606b42d084650972060c0664c5b8fd25b24a93463ba98a01da04fce99171a16e45c14077813e06a404f81a716e6316c03b863b1b3a027a31dc63b16e6316c04f80772ea61bec23494771aee4af426c85a102d2324231dc09f034e01dc04f8b7318b61bec31d8d9daea63a246ce463b88d24af42d081690c753676ba98e0a9923124405e8e191f9639847474c5b813e069c5b992f5013e1bec6ce8c5b0da21ed439e87431b5a1bec6488e2a9b5b11a495e84d90b4217b4b674d9d96e64bd403b863b0df6324489a8e2a8c7717b431d81e098b70ecc21a409f813e01dcba980cc954b0594aa6409f954a027c0b2918b09712a96076809e954317bc8f249598f125b6a04fc09f00ee5d4c1d89247097206b423282b6813f027c1fdc169298503361d89246813f06b403bc1a10306067c03b81b916e6072c0e9809f019a0fec4ac44b18e7a5c721fdc6fb09620fea4acc53f16e601dc0e583ad1c323a721fdce712b7212e455b8dac813f01dc04f8e7680ef060c0d0951900ee17b41fd81690b4201d40448af887f701dc1fd863b8bda04e42b096df0b410fee03b85ed16e60fec25d86fb25ea) (ReplayFast.packedGroup 6 0x1ef2531c6110c2634fc30e86531a5d291e34995c70c2618441ab89ef165e18744fdc653247233ea4f7cd0d0b722cbc67747558c2618441ab85838eaa17042db8583165e33a43298cea8eab01a430886130eaa16d42c18b2f13dd160e5978ebc86af0d5c8c18dca86af01a420185831c2a0d5c6734583a9220d5c6b4413b8c22184c50089fd0ca627ea085c05b00ae19dc0858a47027601643098a0113fa1d542c18e3693df323c3298c8c8eab184430994a68e93061c72e46a581f611a453a41878c22184ca5486110c2653420c2c7490d461a9430b929913de1d5453181870386061254aca9500d14616131871f2b25460e3018e50948f01a430889f71446101c523517d84c20ca28bcc07500de146a07ecdfd01f945d614f943c94ff52c453f4f718b2e01e26ffc6c5287d30862c78c3084b7096c1b0435b85fe45d48bc835a96db37fc5b683b918413cb63778afe9da7120c7694e058f1645d2276d2a31e5a13b26fcc053009e37e470286071ee145e63c796930659458e083874d05fe4e72882c56f1c1940a68828c3c9c0f07f47038280995f40a465744d38de21aac26987269fdf03e48ac4ad1805a008c015827b15a11c3681d8e2f1ed10a9638682a49d9f431430090c09b9b5a8c3da4aff8e522bfc3934dbd9fde435a6cccdbd1959325e22b84551b31312664b8c491b9a3f4a558c79106c110f68b1843c83232ac40c880369afb35f476751778ee650ac3cc50bd848e04da845c58f200141360ed8daea06b436486b85fb21a533262ea85cf19912086410907c9fdb36a4836902d05863b5a7f5d5190cad208683b8ed720e220847c94fdf8d3249ba6a0cd410b9a336a769ced32f26346a7edc7270e521bb4bc34ec98c7e2ca22bcc7590af135f615c8ec893bf42f47ed8fde8557277c6be429b85360aac3554dc79b4a1a2a2afc55f24ed353e6e38d4e9df317ec7e34d7d9afa41340a58ef8999f333c7fc84511fd5333e22a844f1fd924464888ccf2069325e0aa8c9689bf034414084dea06b40d47e94ed1898612fc7685035829e054c7864edf9dbe417a7b0c13f2e2d3b7e8458f611dbe02fc81a451f9cf6147c7e04ec9857a3b2236cc3bb0db145b613b8a52a2c32e345a5827316b5169e2d38d08a2bf2d5c5c48273168d3f6e2fe85fb1fb542fe22e8518916705244594ecfa8de3b3a6a2c45d2b2d0b2e2f882ca99830f4c86c48e385da35123efc7810fbd15463ac851d084a1e0445e88e30aa131a685f8c6909fa330285fc4fb26f940a62c090289fbf42fc3038fde831f063c5d243a9879e515c3a683a8a2af1d7ca295155a35a46ca8a7c65506d60ef4b088731268d45261b59148a29b0f04b94917d24b935161e08d4494b3183c3728a58a29700d421f5149877a0fa25a1c3c1077e2d0a8a3c3bd0dca4d228a2cbe919be09cc6894d0199de0a845ed4b059a02597458251419e6614ec871446fa84a1c0c054846f23c12efe0b782d907725a24440912b230222248c28bbf07d144f6273846120c1153e693854f19c944ee9088a6ea2730bfc1964d479a8e58da310cd3f0c42350a89acc6f04e62f122a0c3b70a81448e3af8794a23b05749ce46d987821b6260bca37182d15063af8540a20b34341508be493870b3cbd649459102389a340d1630881150617c854106410b261dd88ed230209bc16c96d32f8a12f416445418d021a142a088711385234e17c836b12891db6aec91190d8115462a8876c8dff234c37f4927832a249a872d0c51ec6151486350df8dda1e3c33595a308ba55da852c64f040e3fda84bc9150fee424e8fe87b10d7e2ba2846c36b1375422683084ae9ad705946f74cc3998635aa7e6c8e109cd1a6e751906d01be3f3205fc0d9017d061634d818509dd418634b869f0e413f368368f691dc6426405f903a985330a4bea463b8c7641b2661cfcd211a0f9c8304caf995e163c6614e918bea3a42839c0d52a9141be800904fa1ae0f74852504d93be35f478650499c860354762502f8126036c7ca8bd109ea53e229ec2a505d5149629e85c30a493586817858f1ac140e612f835aa05f5f746865029996e161c657502387ea541a80fc7591459406e80c85c10b8a33942c3872aa0333d9480c4c319876161c618501998de163c643453d8a7a34227dfcc110b8a30f2156c31d0559195e80c86571f7d406632b9000a02b0e64a5d50118ce219bc045500f88c64c4a804c46307ed0e2604880931cc9046e8a2838904fe046c01b50078d2e1a7c3925005a60245b4a6f4fff9fc629047f185c1140d3fc628486f12a5252027f7c60121a53f9e17f832a9fc7170c2e289f49f9b0f941f190529f7f400c2fd8ffc9f7b040cab894ea9ecb161c2c08c789c273d947ec8e131f992a6e54d906507b241b27dbc71f0fcd3e5606a8e0f97a251749cb49db8f5612247078efe86730ce44ed4e63812602447314f8395160caa7adc53b1e613cfe86f91050c36408a64bc14b02ae3cfa624c153028e3d6a437c86f2032325c82f4a29945231227a1c52308f65162748d07f0c063f22742c4830912144a72ac0832be1386622690e49c23041ca0c486f90de3a44146900e90df0a2c1438e8486df0dbc4378d109bef2fc42c08be49b9b05247a24b819702163c2c08b9497032e2c2c38b80842308441944dc98d7e386207ec6ab013a07f205dc0bb01f9)) (q (ReplayFast.packedGroup 6 0x3df25b1c37b16dd002e80a800a96bb041419e812c82b30cf40ac950495db3ddc84f833b207d2b96766833b1d692b262e58225208d196622e92248843108432c93988c530c74314453b820214ec090428f8d7e35ccae6828e93ef455c4d349e780ae4a924c0c4ef17821392469c73311a525b62a98596928b0e6c13789810e5e1cc44b68944933f515c1e7874d075658524b1c6b32cf5247e5778aed1592150456948d38db61ad41cc826d030a0b7c98e896307d21c0c1f6824b08ae054c0a148c58f7e24a21c3c3f92cc50cfe19f810716f2247c644433fada20cfc1c347058db60b7c35a83bb08cf09b43e191f711f6596c3028702867f2d8c3828c850dbe0b64643899f118a234c19f8c872286119c6408bc50d5e1d8432e94ae91a723144cf8c87190a1faca1888d3178923164cf8c87190a1b7c16c8397075632243f586b10ebe2314a788c69125e1bdc448936d22922f124cfc38707623214609859705b2364c4cf82ed2032417a4cfd3f7070d234eb688c131b26234a382c7e12dfa321c5ae87e128b5119e1d59430870f304c5b18c891afe0e1c6408c870d6e0e6ca7889f3125a322c47695f9190a1bbc6d04387991235fc5b189e71912321c3af861918260e6c1dc826f070e2b944d386bf133e1c144968925125e5e44062885f22562244408828f1c4e0fa4423824b05f6083a1c3cc87182632241cd8a370c9e119c6418669190a1b7c1c34467946e4c9c233864f05fe321c6448c13073627dc3728387190a5ad4148837505cd279e6448c131afe321c5b182cf05b2279c6428a370c9e19a464187751b520d9cb634da98ebe0e6c4fb8797122a44cc71382f705212dd689987f716ea389a6bfcc1316c62f146438d1d873609bc903912b11120ee4190836b18ff180c1f5433f9a3a0cfc609832518fe16e46444d1d9afe304c5b183b9076244d46c983d11a3935fe3f083251afd0cfe5b18c8907361d7c1dc8da9178a0dac3bc82f90d0a234caeb89bb10e232146408c83067e19a4b2a4da999125cf46d0d70b0b7231fa6c9c39907362b949fb8c889aff2d946374d1d8b2e42c42c78c6e96f3170c6374afb8382128a1acc35922092bae6f88aeb09ea2bec1688b7892670c0c68e4295852a24ca6bccda920d935ce35f87b08fff1b743ff4b4dadb254cc21f49338db22d32253c27b1265128625384a10d5535a60a5810127a5355e98d8f3291a311b483088d09a9f1bc42754d3d97f234fc1398c4e9a3f041caf44b5da26a304a5a6cb4d076e2d7268ec21306513406706832a900f201c0d54cfd8746263a5cdcd0118652afe55f8b9a96cf2d9c6d08aea99f3304463c83431785339e16c8cfc8c7318e43454c8f973e0b6469d4c8d99ae0b645be4ad18ece1d9467c406980d22b42614c0691a3d2cce0349162854b01a415244d380d2134a2afc0690abd137e03484de853701a414d4b2f80d244724edc06913b514f6034853c852f01a414b460b80d2182a55cc0691d252a560348efe951301a470840fd80d203f2531c0691aad04660348118948f01a49ce49fb80d238024f7c0691bf90a4e0348292931b01a454444ad80d212b21a9c06906a51946034865090fb01a48ae485b80d2563204ec0690139045e0348116905701a4a91480780d254322b4c0690ad11e06034898c8eb701a49f9410d80d20432184c06906111d5e03491728d5701a4355475580d21d6a3a4d145188110ae1f9842a8e831a6435087208d471bdc280973922321aa4bb24693805e00d424686828b4f169c3454191a8d60642340c8071f1119de69e8bf50542312a32dcd7f2bcd18e65f08efb1871185e2e48d4e8c2b174c93046138dd24532308cc2909cd12de2bf8e9088e74444340443dac9a4012201cff10e510d5e1de9348856b1c7489d42b181524122104c0d50411061e1cd9760830b0e6442d413b89424022001c14b0005042e3c0863880d3061403a80710b42061409d806908061a8c3498741030e1ef48f481a5033612dc54a9201021616dc5124187830a04ec03484031ffe1dc46f581992401061609d806908061a8c3498741030a05a415881870f7a47a40d2819b096e546499b85a108e62384a6184451b2639246b98e3b1b6614ec55c4187827606140b494c3165e01a42018e15248d061634995c7030a0ad41588a95165e04ec03484030d46184434986130c2a491c30e84911bd623540cc843d030e27ec4f7418780d239446c98db31c760544a774185856a2a5409d806908061a8c3498741030e185c1ab87bd23d2066c25b81850a250d5e3f583568c2f0ac472886011c910d5e15a82b1152a1d2215acb2f027601a420182b485631a4cae38b2f027601a420187570c22185c923887d1bd620ac4ba413b80d2100c30886130c2e0ac4039805900b619dc09d8b331b9629b48ff821b1a3a2a3c2e28e9d13f904ee158867700e201cc03a806908061a4c30b83570c0604ec74e93510b4219dc02d805900d218443098dd91c6e186c536413b85620d5c09d85c12995160e29f859c86af0ac433b807100ea16848c142b180d2100c1ab82b11c2a11a474e94b9266e168432d816b1af10ac615884738c22184c2c142b186ae165ca8c93370cb6372c3028e4908d24e142d0913702d6491c23982b128e10d5e03484030d261d041ab87551bd6291c2e185b5152a47b49008a630352) (q (ReplayFast.packedGroup 6 0x27ba0ffc1431dae3d5c2489077004204140498159039241b419c8831101e20f4ab58b6316523a520acced7012600847ab81491141050e0108f570292124483b8367038e07140dc90851d5e3e4c2a48105026620c441e85f720fa026474a80e920e253bc0d18f1481333e4c048839080cf41dc6a484bf038e4212010d05502b23f2c6d5905504ce008403381591f96097c809803f0102022404289eb205a014411f80e920e2233c04c938d257a124425586fb0ada52c476b80d70286561423983f10816180c44b9083100215840a38f568287421c83b8e3307e61994474840a8133415412f8267004203a4467907100ce05647e590870102022404289eb205a12ec04c851b0922050c83b83f325fa53fa0a1d055004203a404081591f9602648ac81138bf2421204cc4bb04be099c8388067202600fc0408089010a27ac8168051210e08fc94986f128fe026424e84351f263b5c9cb881d11262014a7f814702aa41dc7ab8571210503a640b94770de203a2033d08708ae114c226907d20e241dc40b947707ea100a010d05502b23f2c12f9013007e0204044808513d640b40288267210e3a540108067022642140ed81d503ba3d5c7c98ed70286115c22c8453089a41f4841907120ee1564193414381ba08fc04080890fea556c0a1881920fa1244a95819b89761452089d05502b23f2c2fe93372105019e7e58067028e05540a68f5721063c540ed81cd0696075c084837f210a3e4c70681131dae41c429f90771c6607fc2638331085900860ac8fcb1d2a097c809803f0102022404289eb205a07dc1339087047e41b40cd8ed70042089c7ab81d9039642147c985fd21061364115814d1e2a0dfc83888cf03fe204442394e689b3115c229844d20fa41c483b84d907ea1584a92422b83363b5c06e902d00a21fd40a1884d092217fc1de822b20fa2e147194227847e0204044808513d6099c12f9013205a07dc01f81591f963a54836819b1dae03748438147067a4cdc841937b106a04cc5ae85451f26074c8424021a0da05647e58e9501ba097c809803f0102022404289eb205a07dc0288267210e08fc0108f57028e0cf4113884d10aa1fd441b845908a65324841907104530dfc78a4021847e0204044808513d6099c12f9013205a07dc01f81591f963a54836819b1dae072c7c9802102aa05348418f1506fe042483881ff1022214411382290666044c71941ff9d2a024406e951a804308fc0408089010a27ac133825f202640b40fb803f02b23f2c836819b1dae072c7c981d9210a03748438021102203142fe85ff0922420c83e938529f62e1425d95210c9241dc71988570ba62ea2010c05110a22014a0382270452116483b83330c620084841419b81ba40b40289087011e0b0ca82881d10a24ed41148333067a18c47198f570042420c0aa97bc82b30204044808513d640b412f8159037206640dd819b1dae3a544ea81fe82b3166c0218f570102022404289eb205a3e4c42181a5034e3c5474a8145012205648428cb30b4a3b5c0bb81c5107e41b44198b5c82b3010c7ab81c703923b5c83680d502b1210e7c980431eae0204044808513d640b44218f15263624fc19e882320da20ec0e481c5210a3b5c2d28bd090873e4c2cd825f20260204044808513d640b4133908703463a5400489d501222d0c9d293d71086168ca9c4b43a0ca4bd492c8ca5285122862d590848b37010c7ab810502022a547c945439e2a1114234846308ba420c838944f20ee05441f984c70a86109c9ec88a087233e4c84285a502ed010e0e081bf1dae2d0c78a805720da010c0db81c31f264214081809303e632cc832837b02ea20fc4208827103e572c82a859b0976130c263907d20ee335485f91d9222a0e4414a459ba72e0184a754043866641b45a18f15036e070c09f8f93210a040c0498cb320ca0dec1ea8c8b02ea4154031883f10820d3c428881f205a010c161859b0ba22d4a659cf930126040c0f981a71d2a03545d585a520fa05dc41f8841104e207c40993b11bce55ac84184bb09224e12645c37b07aa05d482a8841069e207ca82902c968707048368b4320aa06941ea90649687070483681971f26070c8428c8b027e57d4bb385a516865aa2645c1bf1dae04240e0906d1b1e40b416181a3034a3a5432f831d13a932262358cb2893b037406b8e95086a3b5a249d56b0cc654ac0478493093a44bc0554ba1811208fc21d83f117412ca60d39064952b065c78a49ef83323a52338c49b272202b21fbc5a501222ab2193c4d7260109dead68276853705acaa642778aae1d52074c4a908c60fdc2548463083637ec07a84a908c6322454a827713de404c25d97ad05061864bbd8671165240b4106884310320a6c2b280e900ae3b5c7ab8b3b1e2a068c0ce8fcb1f26035c9cb429b9bf603d4254846319120a6c4f78c8b02c2059c1934c8b9bf627bc809829b0506322c78a8b3b1eae05746cf4c8b9bf60a6c0b18d9e9913263436195b0990f012491d8cd2990b378c6ef8de31bb9320e286913c8d771aec75946078c0e428a640c5ff0bfa4272634cde32225304e38782f28dff1b7c32a86ff2d212f169c58dfe91df1bd48e386ab11de5aaa471c6c50fc25d8a3f1c7bf0fc6238a135c22505a209acb014bc19416290c2dd8a6881e703cc8ba4b79a44216b25b7c5490a86) (ReplayFast.packedGroup 6 0x3b5c836809300ce40b419e8021103a206c419883d29923c545b181a520c900860218f57013242140e381bd1f260724836802100ce40b4074908302d23b5c161853f29ba38fca8f907c81d30cf476b82c30a7e052c2a38b5d20ee20dc41a8855103e53740318e3f045a41f4318954680cf016404c9085038e3b5c0de8f930006019c84180e9046e18c40cd846908ca117c0ac40e980ce420c02c80210a7e010c7ab8099210a06f47c98105038e3b5c0e4804f000600d40fa830b03f6404c01f80e904665d7483b8afd012611a4232907d20e255741f992c881d3026484281c920da000c074823a82b341dc83e907107e610a2033c099210a06f47c980431eae04140e4906d0006052c0338835067204b482a8333046a4cd418580e9a4320a52033c0210a7e010c7ab854720ee019c843814b013242140de8f93020a072483681c71dae000c40f815901d2117483e8e3f26f6404c0fd8227258103a608281c9037a03a411a82278666237c096883103ff20f42f985a317a1056676b84bb09ae4e5c71f907c81d300d4185843f243208cc14a406788c23b2431f914a8043026484281bd1f26010c7ab810500ce420c0248831004241f40e38ed7106a207c0498e3f019213d40ff4021813242140e4906d038e3b5c074815900b200820acc1590337000c57e415980863d5c04c9085037a3e4c08280672106012441a88a3038e3b5c049804f00060562074c0431eae026484281bd1f2604140339083009220d445181c71dae024c027800301d20566222846b08c61174838907700820fcc21580190c6238cc0a9c1f5046d03a604c90850bda03e40218f57037a3e4c0828067210601244188515092207fa033c099210a06f40e3800302d2056403380f9299a022a033c099210a06f40e381590006019c02d8afc80cf026484281c720fa38fc0218f57037a3b5c83b882100ce112400882288133000c04c908302d203a476b801b27bd03a604c908300863d5c00180e90a9241dc02d845f15f903a606081530132420c074815988d2119422f882081d3000c57e815300863d5c7c981050132420c02d9077098e03a441a822b20aa056497340e9903e228ca95955d072a3a5483e80e920e10566021805b0b9212c40a98f932ea6169450886910f6a1dc20a9ca9503723b5c0a9907d098638fc04c908302d2010c7ab8003028a0404490907700b6117c47094fd1d2a54ac40e883329c604ba0a9c1bb20da06e476b8099210605a42e480431eae000c07c846911c2375c0459077205a1524161833d130e21ac4b9409981323e4c0cb81f102a502660218f570a8a172408280491062209441e819b01323a520a9c1bb20da06e476b80431eae15142bf85c900063c5408085fb20fa03e42a1808b1bae279c010d02d0586261a001c00300860082001c4030006420c0a98f93037607547e585fd2109000e0018b930ac20564010cf5702a63e4c01083670376065c757931b1e2905660018b930ab242140428fcb0bfe12aa0a9d33700420d9c84181531eae010c7e585fd0661054e0a984910042420c0ac86031f950566082815703fe20c409783390a8a05620ffc80f104a20f40cd8e952ad63b5c0e380988337068c9d88f1482b3089c836415382a63a5c0a98fcb0006020404481590a2a36aa0accfcb09ae36aa0a9c0210086166c7ab81531dae071c0e2906d067220c4412883d01323a540d195cb1e2902662cd816f0131054e01080431eae05242cd8367047e0204044809302a63a540ac9085039241b4757833920e620c441a84bb101e106428a956b09e641f20acc0431eae02040448bab0b4a41f40cd8f9482a7010c7ab814906ce068c78a931b1f7a3abc2d282268007008483b81ff1f26054c7e580431eae04141158831107a000c74a8159038e072476b906d0126069c5b1906482b341dc0ff8f9302a63f2c01080431eae041411580031d2a20c441e90850b4a05640e2906d034e043c1bd90648007008483b81531f9607fc7c980431eae05240019085028702442d540038076008483b81531f9607fc7c980431eae04141158835103e050c1b3823f038e072476b8eaf01aa4e5caae8003097641f4a8b90828457010c7ab8149067204bc8368549044f07248424153844e3a5406e803b03fe00840a98f93028641dc11f8085010201cc044822b1dae181483e85150a3612ec9cb959f103a41c4a0390872022509a115c2271d2a07fc7c980910042054c83b822b1eae16ac1ee908503ba41b2115c02103d60d9c1154227844e3d5c01081eb0695089e010815303fe3e4c0a190770722089c923439183fe050c0449755271a36aa113c12900a608fc040808925ea56e4ad8849d086a41c476b8041088e089c8bd85b710822f420ffc02106ce41dc1c88f57029210b40ff44aba98641f2216cf57033206e40dd81bd1d2a3b5c7579085098e1524548440380420d9c6d7439180420d9c0218e9e8287050c0218fcb00420d2e1b385f906634134842422b83ae36ba0a1d07702863f2c089802106ce12447ab81491f9607fc7c982271dae07746d742279eae08fc06b82271b3a1d1c1c18831097636ac2da880f1292031483888171d29089e7ab853f0a8e2e4c84141ff80420d9ca018ebf2109050e0108f57029241dc1b381431dae07fc7c981bb037a3abc8428549098e04cc41a881f2a56)))) (q (q (ReplayFast.packedGroup 6 0x39947588067005201d420b8eb100ae3ad449f8829116a016476680991d8e01ac76d8311028a00fc762839700b63b9c039805f0c324d843118ef7048e18cc2268bff0cca000c37d970680cf015c75a80591d9a399404c8ec7007e3b1402d8ee700de009c0398ee5088e0fcc083893f00ce20a4141828b1136086c001861908160bd424c8c0d2eee463c776406780b63b9c772844700ae3ad40a28e6500d624fc4118829105a227c409889b118632140338ef10a8e14e427685950856187c206406780b63b9c1f9844700ae3ad40a2810100e2019c88584912a2e12ec074842680cf016c773844700d63b6c02c8ecd00ce167477b853f0c6610aa04cc28d167500fe02d8ee700b23b3402b8eb500e201bc0398075007e3ac404c8e4301c636e400181591d8e2cec14188790286376a0acc05b1dce015c75a8071004601cc14f8d5f10f2050e24887011dc9026602b8eb5007e3ac449f88291136204c412803d028e01ac76d805b1dce0164766802900be42f477b81431d8e056440093e31dca026430c80670819026602c8ecd0486000c013807304364e8c1418e65013232120acc05b1dce00a4223819a8287015c75a803f1d6224fc4148849007a051c02d8ee700b23b34038807300be09040fb876f041e0acc8bd8e650c323bb4223959b1dc900fe02b8eb5028e01ac76d805b1dce0164766802900ea0c747638143007e3994146876f099e211c22388111dca553c059403f82860164766806b1db60c747638241007e015c75a814700b63b9c014805f033a2e6475b8fff0922181477695551dca111c4a484cf100a16d41cc883f021d050e72180e300062e647ff806f00e64e82086c93f279e23da035c05900ae3ad4572815900d60434758406b843e399401d805b1dce01c40a18ec5056201ac226844b1dee5534778406b82b2016402b8ecd1d6a0524035810507c63adc0cf8ee0828739940ac805900ae2b9475a814900b63b9c0d281971dc23adc1c48143020a3bd40988831107a2d8c0e48ee2843f068c0d4821f1d89088e1f08002843f0f8c770419ba7c63b920acc0571d6a016c77385470b063bc2089c2f30005043699c8b7281d314fc2a3951f1de1026611f8243000603ec38e82f280d7091419d8a9280cf14e414d8ef0809b1c3c29e40438a8e26c2010c3f30082014c126806b114e221cb1584f52a9654c200dd2190f39006672f85a080174b749cb4003803200847e58dab0042002c76b8003003605ac6d7800b1dae00847e581dd0225002e0108fcb00163e4c02181d50225010e00c80211f9636bc0b594c31b5500660108f368017087c7ab80211f96006404980d70006002c41f88411066207c6ce804301920ccc026809920a9013625d83330a7e008400183670676367c8168323046a404c01a8363088a107c0cd400b82de0304010821f03c217247ab81051f96051c07483b50032024c06b804d17a205d42d1837900161d1c9cb95490a7e1e14291881d06660be442383d30faa019c82a8d9f07c60da4191822d2025019e0838dfb021a000c18e83130632404c3aa906507320562005c0211f96087c7ab80d7020a024c0ba837917a2168c0b780c103c203a400c80030976019c82a8163063241941cc93b9001505669d2902d07fa08ea005c31920ca0c748098313020e3d5c082816f00423f2c0018043106e20c4425880f274a002c8168e95069229fc11a823b0bde00c41fe915080cf019c3758107043e3d5c082816f018200840f080e9076a00647e580d71bf60d9c0ac83e31b3e20d418a83232026278c1b184f920fa088c1b8859121061d5c2b9422384de0cec714920682b3010c17c815907c6466c936867e83ff051c06b833307a2010caa48831097607fa10fc0211f9608a4074c01900ce05bc06080211bf641b40f281df058640b40748dae83eb0c543aa40e986b20424115401980ce024c0108fcb1e2a040c00c8f5703ea208c304883b210a05d40ed8b1880333c5408180211f96024c06b8227103a20fc064817502ee0064418882501d10066033826f0dd605bc06080210252077c1da81031f96053401e809301ae01346ce80430f0a0be42e388290032466cb01886507c6521a00cc53f0976087c111917b0032111420f83f1033710ec83b406780423f2c4ce881d104e019c7ab8147033653ac78a419b833641540108fcb133a206c1f190650646278c80980671eae20744198043066a36743c2816f0182077c1da81e10b9204140a3883d0126035c0268bd102ea148c116c53f108e00fc138880506fa161443f9083117a12542a5844720e1066e0108fcb133a207441980671eae010c199800301330c4c18e83191a3d019e033819b013200840b780c103ca36bc1ac81091bf608ae1898d8f0ace041c3aa419b80423f2c4ce881d104e066a0acc33b008502660108fcb013240b40ac9055066e0cec8368f570453076c089415980423f2c4ce8159103a08a44238319020e36c43dc8603013e420cbb3837f2a86233a114c81d044f209c0fac02103363f2a0acc0211f96267440e882702b2066e2e38f1482b300847e5831d0646374a04cc0211f96267440e8851205a268c8098099076a36bc18b8a9a81d316d49f0409980423f2c4ce881d1066010c7ab906d00cf076c84280212805010e0a393b68043010c7ab8099210a06f40e381c91f26) (ReplayFast.packedGroup 6 0x575c5749737226e0ac42df8660851f0a3c56142f7859a0acc15381e501ce1afc16882f724e2484c49794f10b8a2da217bc0e716b21de41b589a7125623648938b50859b0a9c0f28d85059a0b448b08bb0859b0a9c0f280e715be2cd41398b0a85970e7c162c5c5123d0ace15381e5275e0a9c0f282b3073e0e6c2e28ad285670a9c07381e505662b7c1398f4885670e641688b5a85632b6458e908d16410a9e12082978fc217c48f3873d0d8a1ed2120c2270102039c6c2899f0d16457c1688adb046b09cc583408181ce1bdc0409269226e5be411a8da505b20ac211ac6fb01020bb412085f10dee1ea411a8435052e0a9c24595a114c63652153c4350df610bc6bb8fa3131a54641004297886a07cc4c68fa31a8a3c9211ac6fb044e02041769533048217c411a81f3038a070414b94fb1a8a569a14bcfa32b8d08d637d8201266e546403b94fb144e06c40b281d11f9901b60368c30810317c404082351f461becae38226846b020414b96d90be2165c0e284a281031bec14b8241054e03bc3d486fb044e17c41208297054e020472a80f91b0a1e1c62a876b148e078417685970402060c55b4201896e41fc2fc8fc6810317c437d82271b0a090414b9311054e02043c386f70f52191c91292c12d5608d4268864104021ecc68f42a78a362a1432c42978b2e090437d82270be2039c6c286f705da19f44cf82c5052e0a9c27584e50d9619cc25181c505665482153c5f10cfa090455b86fb044e267c2f8867d05da165c12080e71b0a0b2c1d892eb2d0a0a9c3398c9921010b2e37b85f10df6090411382c5133e19f417680e71b0a12dc6a284ef038a54841539018858b1bec11386972b8d0ace1538c992032368c84042a789fa1acc37d82a705621bfc60c8b6516090ac637d8b65157659745a842a78df60bb42cb8dc7054e2e745ca8b8127350a9e37d8dc709fa1acc36f870311f649ac1de85b711e90a5e88c8980851f09cc55d42418df60a3a073c241052e039c2f88d850cfa02bc15385b717962d945e142a797ee2d945ed42418be219f46c280e717c2089c1d885f10d162d1c0838bf516ca49a49b48bed26e60bb4566859704810a5e073828facea089a123c5ff1df10906168939a81cf09042f88d850dee1ea407382470a124a5c69b86c1019e09ec3f081e5051e54cc3c48433038a08b42aa84a2851f2d2c60086e518161b0420e86c708fe1db488c8bf101fa161c23b883917f909ee94b847f0dee1ea45d7929324d209949ca82970ed9091e1238c37048e1d2c2719246848f17c41208d8523ce091a138d65f264d039e6c285f126221f8412080e7048f2f342e08be481cf17c498887e11b0a090460596d9252e1b0498a81d1083a2fc407388bd272656ec5fc40e78be24c443f082411b0a5b643c38b4b020e0c6c4338c0b262a2fc42c39297038a075c06086c10a1212444e289c1076a1bec25d8597133205ec1388ff904f63d147e98ccf01ce0b5445942418f5e09046c285c3167d09066c285f10b8607945dc8be307361d7c1208bdd0d6e47f4bc8892b02de22f446c824717b22e94327865317be489420e93932d622f6a123cd850be2089c2e181e517720e6c1208bdd23fa24ac46c8be30ebe0ee435b80990e6a0bdcbc8816f04de12ec29f942d2a6644c45ed824717be4d9c73b84310872193c38c8ae7054e05941474247a3fa24b447286b70dca194c52c8c9129ee18d2120c5c31b0a17c41138be303ca091c3c495332e6e2f7c3ba85b917b6090489885272895091e11385c31b0a17c45f181e517b21ddc2c385b904832f8c3af8bb904de26bc5ed82471596041c12042a795e20d9c4be428f88722bec2ba427b9f8e0b1438d96c484e307ac2514247830601a2120c39f05a227dc852828e844f17c437b8227047717c439f818503ca36142d3818503ca17c46c2823b0b860e6c5f08cff1712575c942889d19ee220416888e52f162c1a11dcc431872083c2c087eb259906162f88184845b041c53d8754845702f4153422980aa016c7388d3922f1089e3f591e4843f1b54355827b22d9029e05a80a684333544815420f879a172c62541e58dee5be41e785f11b0a5b2c0c0820f03c6079470681ad086a0b2c28486a311a9083ea2b874d079e06041c78325034e0b2cb26924680d31b243d5806913b5066e0ff83d2830b1fac05741598bce5bd20a1c6dd08e213dc26640e98db61ad416f826d0f860e640c288fb08dd02c6176800281330b343d8406b8c9e270a033c6db0776234c8dd403f807e3b840358edb00ce0c64758406780ae3ad403383332635019e0358edb00e201cc1bb403f81320e6c04c803f1d8a019c0cc80b12bc602f42e289ce816302641cf803f1d8a019c0d18eb10332016c77380571d6a01c4037807300ea376c4a884912d4e1c04bd88ee50006252c43c8fdf12c1026601f8ec500ce068c75880571d6a2e640cc805b1dce01c4037807300ea02641418ddb09221c047728879016227b4b5397b11fbe032e95d800281630e6404cc03f1d8a019c0d18eb100ae3ad45cc80591d9a00a403a8b3b12d23b1c10c80bd14ee10545038ee5080e2902033ce65007e3b1403380991dca127c0cb8eb7071201ac76d80591d9a0c740658ec6813300fc7628067032e3adc1c48e6500d63b6c02c8ecd005201d418e8ec708260a3424880b080cf)) (q (ReplayFast.packedGroup 6 0x2d942db89f4854f28942e089f884f709ec15380430fd217a452f85b72cea2802153c27b00862a7c3f38d070f9e2a3c2f48a67054e089c2f78a1f14aa1324158c58114810a9e02d805509f613f450f84e9140d09ee55387e1118a2aba120c767261908d602d80552122130476c42198ebe1d8c520404380aa016c27380430432287c120807100ae01d413d8a0f046a16e450896f7030628342cc89f10b0243e47778fa91ef613fc70742358b960a5c50840438482086402d8057046a010c2e894cd0aea291414bd6f71ffd010e02a805b00ae1aec120821900e2016403994cd2e0a15d4abc83770c02439c5768042846b173402d8055046a5334abc4235852e016c02b857f0aea08d4511429780b60154a6695790b02161c51c424184320a9c2dc829704822aca153c219054e299cb7a8ffe854f170c51296f51fc50a5e02a805b09ce0a3e50f85c3141909ee03880750b42279a10cc05500b6139c02c827b051e1f845108297054e1c6c10c82c5207e3ba415d89a4854f015402d84e714420a5c02c8649152e0a9c15890e7058b13d4159d67514150ac602c80550c663b2c260903e854f016c02a90f31de6130487f428f80aa016c273807100de015c0398075051e288450b8d071b36284c50c8655054e53342ba8a0f0b0e2dbc87742a780aa016c2738a171a0e284c039807500b22624b3a8de4852f17442e68a572ece29a2147c7e9052e341c0398075051e016c02c8a83131213d4b3a89fe852f0a3c038807300ea341c02d805900aa015c27d89890b4228bc2ba82352af10a3e038806f00e601d46cd85d10b9a0a5c153828f14a2178452f42a7949a178452e428f89f6195414742979a0e29242f08a5a851f016c02a90e9098e3baa13dc7bf00aa016c27382410fd22834038805b00b2015c03a85a1143215d43b9858f0ec6283c2e9904321da4cf44d6820f1426480c31994428483016c02b807100ea16842ba80550baa55e411a8a390b0e288a11ac58f0b02294210cc05b00aa04f609e9074841f016c02c82038dda56d2089c6fb00de01cc16c811283fb1b748c3417b82f64d3c0af96e682f74d9caa6852b0e864d9c8e3878d0dea5a64540913700fe05ac0b4817b09ca4d547c68697141207ec317967303fa1c6c10191e7248d080e27286970fca1ef41d583d3193617dc6dd41fd9fb6491cb8983b30f6d05ee3a19367226e05ec98a87190e261ed4923417b8ea21d0c9b3967318aa11fc36688ee827b3b54260907a80d70a5c0f280cf0be200740738d850dee1f5c3ee92690e960ed4271813d072e01ac0fe8d271762356c0bd8d3e83fb0e5c1cd8c4518322d64626817b9aa22b22035c06b073630640bd839b18420894372839b0ebe4d6c31b891b11ca4a2c2e2864f182d05ee5aa85bf169d01ae1b5806b172e2e7c2c385cb220e380c853406b86d608641398d0305f2318c0359346827b0a0c09e817b06d6083c10c820303f9086660c8c47189e08942e59784841f2e5c5cf85cb2f7e431a101c9bb0b6e34d20fecca31376307a0bdc13d0b8a0cfc2dc8541182904f66fa8cab0b6e34fa067d6f1003b17c437b87a9003a0fbc04092970d8e216c36080cf03fa1f840f284df040604f400e80810be24a5c06787a90dee0fbc36086c703fa1f840f284df006a3614917937902f638aa0fec081003a17c4988827a82f72d3472c817a827b07f41948e0703525932040c2272cea007607385f1027a020410c8397178a1a2c1b582ed048200746c2828f2db20f3c10783990469083e3458c430b0e083c8298e0320fd0a3e2f8813d04320e5c5e282ed003a000c07385f1027a020410c8397178a1a2c1b5801d051e0f3c153941f0cfa2d9461c42a795822b6c6318b2a851f04f42f88219072e2f1417680810d16090400e80e70cfa267c5b28c39076e0e648358b150b962c7a10cc5f101020a9c14782192db20f3c60d867d0b6e312a10cc2a705da0a3c09e801d0102039c6c2899f18322d5c11283b104310a9e2f882a702790a3e2f8813d01020a3c34582a787622f12147c0e7076e00741b58273283e0fa44459133250a2aea120c13d003a020407392690fc21a2c89b8b65048204f493487e1226e02043458b650dee5be461c4241a83e2c1a09ec13d226e491a09ec28f0be2079400e80e7027a4c4412093af054e2ec444e8d5a848317c409e931101ce0a3c1db801d06d609041588541058a0cfa158c0e7003a0a3c2f8813d26220dac120941f158a2274596424187360e645628c63165904f6073828f076e0be40f2801d1b0a04f41b58273283e0904158839b16150ac616283e9158a222c8998e26827b039c14783b70be2079400e93af0cea481c895888907da07ac09e42a78b86171463c413d8b2e080409e84a2851f07940738d85051e0acc153828f05661d7c073836b0562079400e9533076a0b2c5a7933115a50b2e1b582c5073e16fc56c42c587d2475c89042b3851e079415942b1851e079415882b38b8a3072158d137051e07940738d85054f0a9c3af80e706d6079456b933116a50a9e3af82cb0b0e4d6c48a87f7134e4484120428f83ca511a120c91f067d007615381e51b0a0b3417b82c505ee0b3415982a703ca039c00e8add15a6448449588d92fae2b5200ec2f7059a0acc0738241067e2c5c00e8abc84830bdc16682b3054e079412080e7051e) (q (ReplayFast.packedGroup 6 0x282c1e08978846b001c02191d90be2001c02192650f16030c50c89ad2d7a274c1398a0c8443030c00386fb0086016c014805500ea00fc86990cd089208d479182210922125c20990ca846b001c02190d300b643342248055007e036c02b8f690002030c37d893f105222942e285048443036c28288af1162206440793972ad63e7c0ce8ea28003030c0038043115208d450f805500b61d3c37887270c221a9c01f90d301b6016c86680592076015c7b489a100de01cc1758285138e083c65d8a8f0442000486b9497059a4c9c1d682ff26c21e4424a428580b240ec02b8f6900e201cc19983771c5d08d64d083bd07820a1455940c380b6010c0038055007e012c10d82c3046a030c4d0428f80aa00fc02d8057051d08d6003804304690a3ea638f74846b086c02a803f00b6012c161820c843326941dd8976841b170c4c141578b72262a025d0d309824332003c043000e016c02a85c91a62139c50c85c900e2016c02b8075141a16842c785751efe43c42a48a0e800f010c03980750096055c10c82351a0e083450f800725ea19e2106c04b043208d402180c3154e5bf410689c6850b5bf44e3423581862aca10dc055007e016c02c903d0982410210cc05b0086015402581570432288469881c90436178c2dc8a688437010c03880750b3e3d3a10cc1570086016c02b82190bc2086c50785e921ea329c2ce91068437016c02a85e91a61086602189010086055c10c821b143228443af96fd079e26b4b3589d28437010c03980751a0e3cb402a803f00e201bc02d8d3103925bf42cf92ff06ee0bac13d83e3075a4ac2106c055007e01c402d807306660ddc106421980b601545078a51007e01c403996fd06ee0bdc106c36b04f5055e025804300b6015473897d50912055c2f88d37141616fc534415780aa016cbea84890c2239c469b807300ea055c97a8bc11a0e19e20abc5f11565012e021804b076a34dc02a805b0c22193cbea848902ae083455385c5140108369ba8773043224dc46c8795041a163c4fa85bf144908365038a670b7629020abc05500b61844378874f00b201cc03a92f50cf2193439e87b48097010c454804a8187010c454404b8086015401f83b500b2015c0398075051e476c49c8937126a239446c80c3046a055c0258a77041a13047bc90410676271c1078679058a2a3a106c05b00b2015c6da8903138e083c547404b8ee61fdc46d86e70f42010c02a803f076a016c02c805700e601d4106821b0c9e19e4891820f0dda21ec14284c108aa38f481e8db5048a26d44a086b700950a1602d805900ae43ac7bc90410a8e1d1210dc6e70f42015401f805b00b23744324890f14da183435b8405009643ac82084c511e20afc4c8404b80aa00fc02d80590096015c06d84c1097a3dd481e8db511e2052415f917e841b1d7c47287a10086015401f805b00b2012c02b807300ea18c421092cb0cf23a240a482c512860a9c18a90eb01b612f46aa880310222074425820d0436424a106c04300aa00fc02d90eb01b6016481e87290c1e009c141820d12b64e8c2498ea68437016c02c802700e6372410d8ae92d060a144ad4315898218cc82042a7854e4e62162c65312060a9e260910282af010c061823502ae2a9a11ac3b523b624d43fb893711b21b9c02a803f00e2016c039827b046a2a9c1538a87041e0dda153ca730eca1adc038807300ea18c43bd86790e5258c45e983cb13d108d61da807100b601643b982a70ebe303c327872920c2192416796310f8e0d144d3839b046a4b841e589e0846b257460c976b261e08d2153c05b00b229dc57892e10c9e192454740c3876a476c49c88e50086030c55382c504320a9a162c043285e2a3c02c805706ce0dac4e382ff2d6a2ac41628bc914a9030e021942f076a476c49a87f701862a1c3af82a706ce0dac4d389b92d8e2572153c6e700aa00fc037805b181e09ec3278729146e48ba061c3b523b624f444886e70086015401f805b0186055c13d899b00e201cc1da8377079627a41cd89f311fe0fa435e8965059e5a1c50041579336010c02a805b1a62072497f81d500de01cc1f183e700060bac0ab89f32bc627a20abc6bd14024c8415340c3876a476c49b88d9127223940218055007e01bc039875f01860c540ab82c505d6193c00182bb12190c563738c0f0c9e0b120abc04325960ed4210877b285e186402a803f00ae0b1432789192732448c48684c10846055c7bc833b0616408400a90dd026222542e2840a826320bc426911f02610c2ea7393d113450b16037807305d61ca2061c3b523b624dc46c89392cd2030a13dd0a10982426a061c04308421d7c3bd860f11ca1b9c02a803f00ae1e5c48c9399224624341b392cb02ae13042bf8f790676030c02c8057130e0b14558897281870a0c0218055007e0164025805701860afc71884cf12e24084634829f1d5108d652d85bf13f9010e13d87af0fca010c2f4827b046a0a9e2dc8a5e846b010c13d82a70bde1f4c3d487cb059a341c2e496bd19760bdc11a82f90b72277217bc5b9136508d63af879f00b2015c1b58ded046a274c508966b141d08d611a83b71832277439d89d8859b01c4039837709c22a22153c5f1008509ee021827b054e1f942f48770859729a44ee83c713150b1602d80570e9a15e2153c517008659d43f485e9054e) (ReplayFast.packedGroup 6 0x1cc7d540278b72001c01182ff0f7e1f9402d94cd00b2015c1b083670052009c02581f90666001c01f8a5f2ed201d4528403f8736015401f805900ae4ea41f483eb03da180c7bf83932089016e01480070f7e008c3f2804b0e961e4402d81f900eb01c4000951f000e174c0c385c3147201ce02a803f000e015c30a858703924004037c1ff1efd016e2dc8a450b8a315c19f4029804e001c02a87bf00461f9401f82ff01860004038805b00ae4a547cf90cd1ed21e44049951f21ae010c2a385b91559009e00387bf00960252011c04b00461b6400340238046012c000806f00e6009c03a80290e1e0bd2014c69f0d3a001c3df800100b6016402a802918521bb438583d3219a40ec86d8d790c662642014c0070f7e1f9c014800280eb000403a83ad0226477203ac06f00ea14543789178822701bc0398c12804f008c02580070f7e0f4c01381131351009e0ab877f05f2009c10689a0804f44a41cd802682af271c4b985b9146226cc35886bd137a21f44d540238096001c3df800100b2015401183ad0db20f4c0138157135225cc1cd90b720663b747db82bb20ad055e003804b0f7e0f4c36c811380e2016402b80730fca0ddc3864027822627b2011c04b0046009c140404b81865a9c354804b26be01cc03797b10746001c3df91df2ade0862025c0c32d4e01cc03797b106024b7c1d180070f7e000402d8055043656842e4815712d226841688c2b23be000c49c89c70fce012c8c09147151d055e0ab805b01865a9c02a95a10b9212ec9af83b500e601bcbd8830125be0e8c00380570dd230ac49c91810b72255c1cf82d1101224c47aa8f9103de383a10dc0c306024b7c00387bf00aa015c10d85c9253629ac0f081eb1012173c4ab421b800e01bc061935f2d4e01ccbd883a306f21efc8ef821b03921f9402c805500ae00fc7d78003208e3e040498b772b39086e3df821980e201cc3f283771b3d030e0618219041f083c000421983f2062c3b841f993ae27b2014c94b00522582061c001018607e4107cb992cea571c38a917883f3001c0b781f90b720864003816f0b86083a10cc18312ad083e1cd83bb0d7e4c74909892f29e228e20fcc3bb12d20e6498e870524262a7c49e91c9151e083c089caa70542271a061d3f703061dc204ac3c10431012e02d80590e321922003c04b000e1f9452185c10565012e003804b000201bc03a85190be208a2025c04b0fc21dc2025c00100de016c02a80750bca5bdc28a4025a06e0cec8474007804a001a021c2b114a9009602d8055004a17945cc8770804b0094000806f00ea14640218a1f1a0e2a3c02d80592dfa240452a8425009640f2021c00100de01d428c86ef0a2a341c03995b925ea19e417595a8804b1ebc14b8770800f18b40008007004a142450585c11485009601280c3154500962e18a42800f000403780750a32145436384830306373452185c3156500060218001000e009408989a5012a010c0008007004a044c037807305e6262c001894b058a01d405e85b9096a268204ac0430002001c012811300de01cc04a82f312f2000c990894a812b010c0008007004a044c04a897b0bce39c204ac2210506010c0008007004a1acc0898055007e01c402d805900e634c4147821b08e213dc2e48e4b21d60254b3d864f0c662644b3e897306760ddc13d40958db61e8447e88fb11e2446c04a81f928c22aa4901822f0776214413a422180860004003802500de01cc17a82208187030cadc8ab2818701bc03982f512de0b7c001402985a22652012c02517322a7a012caa300b600940118027005201540618a151a6216e452e85e3149a46cc49a87f7046a27fc9908961048228ca11ac5c11465030e73885e714ba16f4519404b81862682003c0010086012c0038235054e285a11ac0af0bde08d42f7859700b6015c0e485f11ed2433492790d6846b165c32b85f10469030e5478225138d012e02180012da2001c02d8055007e012c02d80551a62341c1428a8313ca17bc1e880c314990a1602a805b1a620a3c10d84fb00b643ac02a803f00de01cc2f7859705e6000c92690fc846b044c4bd40c3932a21dc4de400780b2015c1da80c3000e08d41de89bd0f1626da11ac007076a341c03980750cf60a141de8234850b13843c042359a0e016402a89bf050a26e2110c94b0005001e4cd8995054e25ec68380071321030e683805b00aa01cc03a80c30f5e088433d8235132a264432a803f21ee440c260822712f508d60398d0700ea088433d8055046a0afc01f82c3043508d61dc89e48443266c1dc89e88187030c11082348187030c68380250046009c014807300ea19ec16582bf054e285215fcd07057e19541538a1285970a9c4bd42c5930616ec4bc42bf876a016402a8aaa854f17c473842858caa2aaa061c0c3046b25dc08989e48187030c110c3b91335030e11080c31a0e08d4003c07300ea19ec0034235ab722a3a110c0731a0e01d433d806f05de030c003899112ba0b4c00140c387722652003c05b00aa1954579803e8003010c00380c30002088411a828524ca47643c582a70be226b44bd83c313a50a9e932874d00e6341c03a86ef15fe4dbc174428580b6015415386f1184a0a140378073225a0baa142c05500b60a9cbea84890b7e0b2a11ac221018608d414282a794420f044bd42859a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac63b422f85ae2d8463e82ef18f608bc6088c750dca1dec1e091a906020c1c57186cf074231cc37e8c78860f0b5c5b08c7d05de31d4372877b078231ec8d489350fee269c63c42f5874607e2177cb6118fa0f0416b8c75239224e48c082e718221b941778ae306ae5cac5e142ef98fa0b9c174d5e518210b5e63b82d718f60ba44628c7c85d30b5c4718c7a85af31e437682e905de31f4b768e6105ad0bbe1178c110f1a041c18080e918450ba663c875f18de1ddc13582e918fa0b9c60881952bc62d84ba48ae285d309ac63c86ed064a5c2c16bcc11178634745b0426b8b720112117c26b18ee08bc16b8c7284d71ac413542e7918a2d8463d8a310d621adc639822f18ed0b5e35b826b94622d82117c22f008a145c2dc8c7a845f09ac49a83bb06f21efc8e48c75045e041c4b3426b877644cc3fb851718f6248c1ce816f15c609c4b28848d0b6108be3c78cf8844b0eb45834173abce044a022c007008a33cc177817319e101160038cf1044a30cc1178ced0dde33bc0228cdf0bde5bbc5c18d1d17b508be003822519e208bc6194007876209ac678800727ee2c02003c26b19e2001c6798cef05ae33b43f087ba85af09ac67882d70da231c416f800719e60894619826d07325604674965d0cba1d84430960917b6081c447891b176e0d9c1f4968b0f360ed467595b312150b5e13593f519e1001e1358cf1044a30cc16b8ced0e66001c63842d784d633c436293f482e708940b98c3284d70894619826b045e33b2135c2d719de09ac5808225186659dc5ed804519be1ebc17382e884d733bc0228cdf044a30cc1358ce90d6e2e0c68e8a3117b60ba667986ef2dd909ae3d782e8845f2e0c116c6b107360ee416c822d111623f41f686052da508b61cd8b74844b560c5ed96d119e61dfc5c1822d2cea0c0408383a32e5e2c0467791d10c2624dc11288d919d609ac9ad8181045e242a116d5e519e22c041168cee84773f7c15a9114845b2e0c1d182d1073e269c49788912292477c5ed404597060114679875f047608b45ed836b17364cc4183422d99e608b48ef8c32845b1ebc1cd822c8477011467987af072e0e8c619822d85ea33a435b817394622e0a022c53f121605cc3798787008a238c678822d2dde47545ed8321186508b60b9804511c633c43af890b19be1ddc2e4822d19d25b44619854107362f6c8fe83d10f0224ac28e88bd11b215343cc812906ce3812116c173008a238c67885f10b8a31c4334922526024d4a0b9c90b19be33ac0b98cf1045a17242f88cb111d617146748c7104765b44619423b99e21d7c2a08bdb07a208ec495930d041a2c0211dc78b0aa21e020b9c8e302e508b64858cdf19e21d7c11686ef2dde2f6c2a0935b186624543fb930d060d08b6678875f19be33b411d92f319610116022931102e61faa022c6f319da337c2f88cb100f633a4116864f244a599c98092c319e2171463886cd0c560114960422d996233b44858cdf0eee05cc6789123286a14ca0b9cced170633bc11681731866560c1e78bdb2b660c520b9cced170633bc1168331196213ec3c483230dbe0ee40b98b010d6a0e64b2e838d17b607ac17f83d1027e2efc0f1417399da2e0c677822d066232c43c486d3075e05cc5ed82ff2dda0f442bd86a1132e45a4434417399da2e0c6778107077209bc16c86df06661de48a7836b05f233acb0186f3108a59d410e8c710c9a05cca9f932519d10cc616c86df003a0ea40738c330ef2453c1b583bd05f209bc675830d861a580a116c32319de337c2cb890b045a4fdc00e422d99da2e0c16c822d19610c8e6768cef0be217bc6588cdf00f64bac6744315a29e33aa135c76119d2450c13587e885cf33c418a86bf0d7a1adc58082e718e10c56678875f0ee62e0c67886e9078228c4b908c33060f579458042f78ba62e949d3920284d71b14135866919d65d8c3f08cf30dc2361c1d283af18660bdc580426b8d8a5d8c3b591a504d633ac89f89670f1e4b02135ca3716021f8467986e104d60bdcb958c3285ef1cc43968399284509ae67986e119de1cc43968bdb077e0dac1358b8285eb2e0c6788cd11602083469642ef99e21afc35b8b0119d20ba6106924685cf0834674417b887205ea16ec45508b243a2169c2d9000508b627d85d121f24ffc83f4001800208b210fc001043d01a60008068859b000425342cb80021a4a0c8c00103210b160008f82857f000435242b580023352159c0011ee10ac600082b48237000408d42af80024042153c0012f4901e6000807885430004157429780020b9a066c00101990a460008e46851f00044a34285800212ca13dc00105b909d60008b0c848f000457e424180022be211ac0012c5908be0008ac6845300041834221800225fa10dc001052108660008a9c841f0004545420d800210420ffc00114e907e60008a70830f0004537415780021592089c00114a503a60008a3c8187000450d4095800223e2045c001140501d6000868280e700048b84037800200da038c0010115016e00083a3139901663ad84a280af2c9c83c40558d8e21f4b0c86aa80972c9c83d40439902181c84f403f9e622c447bf40299f92091c7e240278dde1aaa011c6db1941001e36880e88003083c0138023000219443e88a668003000406180070f7e008c3f28aa7005201c4a8f804314aa) (ReplayFast.packedGroup 6 0x3f8400590e51ec6005c78f8101028a00f40278049106220d441280e522f600ccb9181208067118c01940e5804a43140058f63002e3c7c08081450b1a0482069c5850b1a4f52019c23f0066059c03840d1838e009478b40c980163d8c00b93d51e3d031e6f093e0804b005c78f800b1ec6165c00dc53f1621005e06380d100163d8c08280170036009485c401b80364304072800b1ec61254862804927ce439419390ba804b031c0d18ea10122005c0058f63020a006c86080e5004a203441d81770b4a431c064801b2182031c0d18ea1093e03e4072816100163d8c027814b27ce114429a90bb08ba135c03883691741009624f80c700163d8ca8d956b00c2037c770812d025e419401281c721c9009600d90c1018e002c7b18469057e030c01240178036430407280c7002e0326ae290c4802f20c441e80171dc2002c7b18105018e068c750809102ee16940e390c6802f031c06480d5002d0326049800b1ec6052c41a8831020a031c00d90c101f2058402780c920ca061c864937b203a0974038846308ba42e485d804107e60d2c85e87f10c62054c81b40c980163d8c0a5881f018e006c86080f902c2567481b8c89219211641288419002d006e0fb8ee101b6034c7cd800b1ec6006c86385a50986383a00dc1f71dc2036c0698f9b012603dc072800b1ec6125485c801b01923a84a8d938f17a1006e06381f71dc2168c00d9559002d006e06380f703ee3b8407284bb098217cc85d81c9003507de06381c700163d8c0698f9b020a031c86385a503460cec75040f789e23b3a072c0c7032e03dc86280e502bf17d486340e580163d8c7cd810501ee039485c853f018e068c7508091218a002c7b180491062203c1b4951a81ef03dc23490c102be17dc863415f81ca03dc23490c1018e065c7cd800b1ec6068c7508e5f1a9a01ec2da902f06c503de15b80c681cb0dfc06380170016039486390c50a7e031c7b1819707ee3e6a072c0c91d42431429f80c701a2002c7b181050122012441a881f018e05840e381c91dc242dc06a86632a0a0af481b906501ee095c6eb845b08c642eca8190c081a7065c06340d1832e3e6a064c1a3018f3c5c0b28fe10c0a031a005c1f7218e002c7f080d102be002c7f081f7218e17fc063d4c32181025e06e80971d41002e0fb90c7001617d4862401783463a82005c37108d229f407c830b036e3e6c12585630ac214fc0ad81f7218e06fc0e08ee1216e093c0058f1f02f2169406990b72176423c072828f1bd251b48649037066e18cc5f9400b9dc2024c85d811d1b8a000c15e80d9018e002c40e844d104e432415a95cb211d002e01e8ee1012608fc02980c90016207400b8805029e423c133826304b243246be8857206d0dc60fb90c70bee4302185c13f0495093e0fb90c70976131c52590ba849707dc86385f72b8a43020fbc1c31fc207dc30190c483ef07dc0e781ae83ef07dc08481db1c1a076485b83331dc222346c78495206e0c7485c82c32a864074864861b061500ce847824b00664072122c81111320d620fbc55d1e2d03961ed800281a7097c0fb40d18bfa431204bc0d71dc2025c07290c101a603442fc84db218d00ce8478e17048a093c129903720ca00cc864436981aa0d8e0e38ee083ef407412c903703ee022404a8003032e068c7cd8ea113aa0a74408884711ed0d461a8863c86b30fcc2238408817f410c7778f7b20fe02fc851435782c201c2149c2610c4656449f14033a7c600cc149434ba7ce140c2a38da684cb09940ab40c384ae030a005c4c700150d1660290aa867702440708670866b20a4007896a832314bc01b418d831a0642198c1fd11f61e8c23d87fe86471f845b24315862a2d442e1892916b50c5618385e92dea2d3c2e08b50861b1d7ca26930c860f2d542da8b5085d316d4174425584aa40e2177d16b2e35010e0218fd31fa217ec7ea421786e6085c5db42e98b6e01ea173c79115110b5e2e085b7008909c68008f6f218908be2f4920a83cb17bc3c493272ca209c4a9f840f0afa5e9cb66408187760f045a8407b80d61bec03d8b6105b2020417687e900050206174807b05ce31f203dc22f00d631e40f28c6f0b2e1bec80c808100f62f0c1b582d72926428c2e585d1008a19f463342d798f201ec5e1836b0102079480c8597212a0ef45b0408180f658f403586fb26f2146c11787eb27ee079480c806b0b2e1bec6d18081221a319c27d907880f70794117806b0df61fac63c8c6f1b0a319c03d92eb18e508be03581e50b2e1bec80c80af0be2319c28987ee83cb0794633822f18f107960f281eb00d62d8416c85ef0df612ec27d851305ae5d9c02285cd20f60bb490896cb0766304473583b92c620f4486842d780d62d842f78c7b045a30441e78927248d079603586fb18f208bc63384fb0a260792117c06b16c20b6436f878901ce515c1de836b0ef2453c6088c7504de0be418641e580d617bc63c8b6105b21bec0f29767008a173483d921127fa025407b85a1213e0bcc87c879304ca43fa0f2c5ef1ff61734bb3804480d731dc11786ef00d65c2cb7f87e1248d01ae63b822f0dde2d8416b8c75178601ac3f08c7918f6347460881e518ce0bbcb7c833e80d70b5c63a8bc316c231dc11786ef00d6319c1778aa1067d0bbe4a9887711ce30443fe91472d962b8a035c2d7045e)) (q (ReplayFast.packedGroup 6 0x4f5a270c00724a9137e00393aa89b7001c95d44d9800e4a6a26bc007253d13460038a1c899b001c3f244c5800e1faa260c0070fcd12fe0038a64897b001c53044b7800e354a25ac007140912ce0038a3e8963001c5fc44ab800e2fc2253c007173d12760038b968933001c6164497800e3312249c007166912360038caa8913001c66c4487800e349a23ec00718c111e60038c4688ef001c69f446f800e313a235c0071a2911860038d3488b7001c6884451800e2e32225c00717a9111e0038d5a887f001c6054435800e2ec2219c0071acd10be0038b7c885b001c5da442b800e3482214c0071a55109e0038c648847001c6924421800e301a20dc0071a9510660038cd6882f001c5d64415800e3372209c007195910460038d64881f001c62e440d800e332a205c0071a8510260038d3a880f001c6364405800e32a2201c00716d510060038c9487ff001c5e643fd800e307a1fbc00719450fce0038aee87e3001c59143ef800e2b7a1f6c00716610fae0038d2e87d3001c64e43e1800e314a1edc0071a190f260038be4878f001c67d43c3800e34221dfc0071a050ece0038ce48763001c58543af800e30f21d5c00719710ea60038a3a854b037c9254205854a5dd2077c2190b5a03bc2d7920b0eb2489435483d104090e96a5881aa8743115c22c8e18873b001c94f8d2a872b14346a7439386f601b213ec3ff0a5e09f21c8c0070bd25c121c7c2870b8616d400393d70732313a1bec007275d0dd6003924686c716e45fb43579596001c2e18ace8677001c7114323959a0b4c55a4033800e00ca143c00706c5032e06583231d1a0a1c7414323851a0a2c80640cba02e415c1448e9a8097001c3f380ca805300a402585fd00ad001eb3a82e9000d0bf62da807a831f1cbc09ec5870eee22fc48d818f0a95001eb3a82fd064604f40038c930b820112003c7e9027a001a191c7e112510bf6454813d27ee0dd2003c323000d0486081928702410636b0983df03190bee709833b06ae0f741f39056827b24a42f4813c859b0bb45758002818b09b41cc87a50dba13ec16f91a70d6a23f4482913310ba1cdc448931d06fa55f4238847908fa0fb417e82fb2d5e031204dc3bb013500ae01582cc871b1f943c487da87170f246b843858b8a170c035425baa1e096c33c415382a63d6c870430787760f04183437585da2afc00142d385da0b4a011c77d0bba008a09ed2092b8d045e98d8f0480eb0dd409e402b806200ac08b807486eb3b4446e43718df60bb21b4cbc71ac90d8e7a4839b073e2b52109c3032bce084c19482591a3d0d5e1b3839707c6384a1a5cbe906d6344a102d33504090cee7098fcf07b20f7c825433997120b44583433786021fca193c3ad05d50c3e2ab82e684ef042413b41f5820e07d2185c3772e0a1f9216ec105067109de13b8e0c807b01c4222803c856f041c1878754856b067c03c404b80963f22108c303042109fe62885cd185d03460688d0084fb123c01b427b99923502130c7ed17f617345eb424b9da616ca11dc7e9001508a63f59218843f13c457b85ff0bf63c320f3c7070e221aaa0b0c07104f645f2089c145007903e607c80150602041c3d681130eae36b2089c59701f300547a740659aae3e0200ac1610602560c6118065222a11ac00a80f904761fcc0898328802b5b4400a82b500f106361eb8fdc82c31c54b68830a822709841ab40e995d2194c58940159cc200546114065860203ec14797b0802b005412581070d320b7200ac10704520054b1886990d420ddc13387230602097c19794e52c7a4de413e827f0fca0494bc080370a2a106c24340158602041c042807f064e308c354827f04fa08a407481130f1a04e40b0838b1a3e5ec488a8015056e058c0b38065090e1004acc856b03c1058609c8301020e03a43c6827f04fa044c11482790d5201fc0c68337131e0ca40b0821f03cd0cde09c878d0d5201fc042810702ce4eec91781e7a22a005424384010ad6079a193c7150617041c16ec7bd0fc90ade093898e856b0c0407694c506550a3e1318b86849f0cac197825f2a4d092e0c083012e5e0ca412580f3184e06c2125c00303024dfc180972f03f23a6210fc0fb287907de1b9837500e100f6027803d1671061e1c185b527a90616363846508da42220bdd0290a41009e3d4802682bf1b2417741538a6e2bd208dc7210d9240c208cc295198104062f6843902f6569a065c2ed019501961c2806481ef1d4410f40efad622de2072c44b05b9036e37d818481a705ac8c540d18ea62cca064c0350231025e3a5855080cb0e2c08d4063964a4362019cbbd0a4100962e78a8c802f38840678226802306b418c81b08017004400580971fc1002e012800b019243941b18025218a002c7b180c90a8e42ec872853f0022019403180171e3e051406d80d921824194193845d09ae3fbcaa390b9012a456c37d86310a764324baf8666802300947678025218a3c3c008803301a242ec22e8025218a002c7b180171e3e04040a280f90a2a1244064853f0b0a4c0421d90b907e242a2068c025218a002c7b1854701930324019c025218a005c29b8f1e802300cc7708025218a002c7b180171e3e12ec06880d32176151c00840d3804a431426b815e81a3009486280171e3e002c0698f628067009486280d1218e17ec86080ef0bfa) (q (ReplayFast.packedGroup 6 0xab418e83ef051a3eca009c1b5000a00347e0800b098a1bec17d8e7b055a004c0108289063a3ed2010cd8303963aea009ce7b1f0e024406f80131f6a092414480ab102a21b417283bd05720d5c1a78fba80270c740d5400f8e321312006c005001a180c0c6400d83da00141ec83df1d16037417d816b001a0a6c82e90630bfe115ca288def01a6416c82c80211aba402a002c005073e003c3029066801f001482b8003001a41a40fc8525098a1c2c4ac84cc801b531417d4005873e0bec1f280e31d36002c0028f5f001a003c065901700260c4c78d810d066a24fa009ce09020e0cbc009811f215e113c22a8449215642c4856855f0929004e1978163088a041c0b090b5098a11342298ff7215a2664855400f888a097c007828300a2047c0fb84c52a4e1c6407f400f863a3c6c49f88291026208c41783111d36038c05980ab053a12440478f991dba003c857912508ae112485a90232159003e78d8445023e074c0fb824f2166331c858400d828e013c1f2800b1d3638240718107001e0c74188800d1e36094416d8243127e42d4819882906a2204c262875501661c64248912507f2541a007ce9b0196405c124800e800b0e7c1f2800b1d363824071810705f6082c00980cb202e02b40028f1b02120c4c05d90b102aa003c2678053206642b42b48d8e81770c4c083830f04ed0016071814d000a003a056c15d015a0bfc1899415035642d40bf844d08a60a4485683f5215502b6222815d1c12041c19780bb215e047c0b081f7216a09dc05640bb88aa112485885712159004e17d839f07ca002c105810704be0c741888013001a11140fd8039023e02ec0e581aa801b0f9418e8f1b029a3a6c071800d0506003a105c15d04a2090c85a9033069e50520fdc25f088a00e4028811f898a1c64a8c80ffa16a02b622c90b080a342bc22b844f216a0a4c855400d87ca0c7478d814d1d36038c00782d10019004e704805300a242b48198569069e07eca398643165d0036071831d1e36044c7af814d04be3a6c01d810702462ecc5ff8805109a20a4408811f01fe003400980ad0922082c8588345052654fc85a90ad204e40cc8b7834f03f651cc6c786250c4d082e248815d1c12530ca939125070e0d4a007c03b054a200c666800f10963c6c105831d202d0e7e7ec81b51f863fa42628e7d051607e417d82ad09260f14377839e878b13347f4439f9b7e041c18983b10b1e3f9457085970eae443a15ac19705690e6ebe28939174509fe13683c484d71bec0adc4c1220103be077822e81a3056c0684173820e20ac1a4817283f309acaf281f9073e13920fcc26b072e07e2135c5b904d61612012c02504fd09ae135839b0b560c541e085c3187d16ae2d585e10df60e1410693212bde143c02e8c568bc30e6c2f085c318711786b1785ab04d60e6c2e18c3f129e1ce4b348c3481ef14ac04580f68b7f16e42c245ab8b860a1a135c5c3073617141fe96f704d516666af897481df059c1e88317282a4de4077430f861e165a017c02f25510bde3b0865305ed0f161e28b3d232100ae36487a90056009a190c36b064113e62e785d308d5121e15d8eb28133121c2cc80991a5213e46228cd11729166658b80991a52166427c8c45090e2e544f986b70d7a16aa2ccc4f9188a0e6c243409989f23114243839b0b32344cb7b8391067e2fbc67186bd05f20edc3b38099172916ae68c820d067d16662dc848689f3121c27c85b91a2513e6192818b090e578c1d18b17073e136a190c5ab0641132eb688959066614e220fc5b50791031e4ac85970a4a031c24384890ba204ac23b83250bd2358c23e412b8b6a0f6a063c9590a4a165c2cc83b3075617442df804509be031cb6883ae818f1bec292836b0b6e01ac363847b0766174425985970f520de41db90d5212a387c3e593792c7a202c0838761165e0f1c7b394e5025601cc9978f211fca07bc10682870762507c938826d05b60b4444088850246031c45584f9083e132a2dfc3250bd2358c1d7459992b21494beb8273122622e42df83250bd214e424c85010ba216622e3c5b5081916fe2da85bbada2169a2d5c75f07360edc342888b18fd169e2ae804484cf099c99743a18736227211bc2371fd9039664b83a101ca43ea2cfc4c50b3d0ce667383388b3f06049b542f19fbe0bc43a040f9874603e22cec3cf225a1314058459b8b8a0cfa2ccc7df183116562e1807a87fb01ec2e183fc8b1b102c2c2c5c30089136e266800a8163136c0584583892a0ad22bcc46d02d601c22bac103250e53aa298c7590a625644197456d8bd2178c03c456b874658ea008c183002106463d58191000100c601680310cb513ae7368f4b1ed632947be438d870a13aa003c00707190c2e003830a86d3001c1b4417b800e05ea114c0070451005e00380168acb001c2d34227800e089a06dc00701b5158600387e28abb001c69e4557800e323a2a8c0071919153e0038d988a97001c3e04543800e45822a0c0070ff514f600386208a77001c6a34539800e153a29ac007248514ce0038d0e8a4b001c6b04521800e3efa28dc0070a491466003901a8a2f001c62f4505800e1caa1b7c00706dd140e0038df6813f001c04f44ff800e2e9a27bc0071add13ce0038b3689df001c30e44ed800e5c120c9c007032513ae00397d289d3001c48e44e5800e) (ReplayFast.packedGroup 6 0x7e426d405380a616e4055405381720114055868b0ebe032c029937300d60de419283cd267a342a035c0b901964dcc2cb8ce1008a014c1998639044e17a465a89d12dee01aa065c0b9008a014c05581f902121304005811b06f206541e680ca823702e41998638821302ac05c8325021230e2029c053023602e43288be080a7014c08dc0b90089014e05c8be100a602e41c88d0a80a702e467080b9015607e4262800b02365a8413c82ed00a5046e05c80ab18720eec08d89351e5e089208dc77d01725cec5c4410986421a2a065c4c10bc6474ca2091311d0a0e9c166815a8173170c055c0cb0156060c08480ab0bc602e429384e308325e3420284f50a26056a05cc0ab0172060c084c4c52e0102e60558527082217542718418815702ac05c8183081102e605c81090846176408d40b9821202e408dc227082102e6055816f0236103c1dd842301721024441931d07da042434593750d1224dc49a8913117a231ca3184750256101208dc18101550426055816f0846106408d84110bba04247a18408821304240c580aa8237046c210859f02131064055816f0846103c05c84090bae11eca3188c9119624ec0848411023610841e884230f02025c1148c9e82131df437383bb0f9102e60c180ab8236108405584110f16108c1e88227083213140c9841726e2165c212810921e102ae05c80ab0812056408f40ab88461df42e980ab0f8a24dc46c88bd017216dc20287bf009604ae106841b02361084211868b27261d845d2841d0c9e5adc29d40b9882e1efc20c811b084202ac0958131081e050421185dd099a579c05c83ad042e002c0a681f305e6000c01e82bb0392071477a414d82820eb4b8a811e82831efc0254131823610841e5960f082e09e42b083ec8257087421185dd0efa046c2108769193e08cc20b87f907da02e411c840e8173108c2ee877d0ff20fb408d84210ed2327c3c786e70f9224e448b80c10a361eac67a852d032202e420293652d5a106a091c5cb0a461ddc1b2835d02520d9c2a693c11395046e08d81230b3a1042091c11b0f7e5794025411f880a17041e1411b86661592085c4250dc6042a08bcaf7043e3ca42fe8f0a801b0ca44378a790bfa0034729851e822305744fd93791b2201c2086c16511c1042690c94e90886110401a808927fa08da07fd2cf219903c61ad8255227103662da83ae807b000c01e8ea3051603fc1cb8a9b1fd2008486b816703e6036486c80f1037e06e47b48f9f0a8a052c285923b0f4d03c677182090cbe130c2638fed21a6433422e89ea81b33a8c01d802121ae059c00181bd038e070c7cf805f1dc60e247b4865f02960b547f682a5088a27aa01ec0ff072e2a6c7f4802121ae059c00180f1034606647918f9f02a24ec441188190bea43640e381c31dc63da406c94dd05aa3fb412c803c81ff088c84c40fba2f6048c41494eb0d01038e27e84fb080d0386390846312a903761b1843e81a71bc428688d10cad02ee07d8fea816b121c7a840a79f4a3eb479c8f011ce6038422b811280a70ce4001402187f607cc0538597004257d4b6a836702d2041cb5e80bb09b6014c39481ff04c658c423284310ca20bfc2bd9777043a07e405a84f301a60df205ac15f017a02d42cc40d381a616d4230972507d5034e1df9725078d014e26d80212d7a07cc1b3857f00a607dc328846501a607e426d80dd01bf04ac23b40dd820e037422d85b50815037636d80dd008a11bc3b183bb22ed03762da85cf050e4d2c1aa83c681a7136c0fc80cb878616d420440bb80425af405385972bea5b541b3857f03d60e5c03b83ad2ece034c394868b0176302433b83690b9e1dcc1868be7064502eeb6a80a701a61ca42cb81a700425af40f995f503ee0dcc2328e5f0176032a069c1f304c60c9a065c2f30a2e2db431d40bb834e3532059c3bb07c102b629a83150782109a055c3c1082d029e01084c5099a1bbc4ac8596804307cc02980a707a2133426d81a703ee0dcc19383ad08d2119472f8e870041029e0b480a709ee4cdc18540a78b2e02ac0b481f3037607040e481c500a60dcc0fb834d06920904470857908d2192c2be8d310ea2029c05680031d0e07e42a840ad82364ff2053c69f0df21ca481880a702e502ae0e48b4100a74cdc9974021800635345b34013898a000a006c1b11f820c7473c8fb3051a0c4c08380050026074400640139f66204442393a51f7209641a493ba801b39e475c8d8d05c50016009800d000a0bec01093792c7a014c0b182ad063a27ac0568f410a3e02ac7dd40ad87ae39e479e8fb31f720a34055c33d06ad014e009800d000a014c05683d71e7a02ac78240ad80a6004c00680051e823c24055d31b076e0ef418a40538042004c006800528d60c04439824f031a0aac0298e7b1f823d047848fbb01be24fc15c8243067a208c0898b490b1604c2029c3d71e7a3c147168fb880430ccc009800d000a0bec01083d70156001400683d700263cf417d931b00a63c12055cf3d1cf20ccc1468fb3063a045a010c3330026003417d8e7b1f823d04010800d00263d0417d931b1e12014e156801109c900861448fb5063a4c6c7844013800a004c1eb800300420bec0ae805306e605740e7830a80a704440a081cf000d01460ae82592aad0086009800507ae00347c2837b1cf207e417d93430356)))) (q (q (ReplayFast.packedGroup 6 0x224449a9133126e24e4476885f0ee612d4033807b01de1fe4201400b875a0cec00580e500f503be46c88bd116e445c15c863307ed03961dd81f9072e123429987730ec6293c4a782ff126e0fa446c8a372c024b4a06fc107042a095205dc54b0fda173420a40a79d560a248124031806a00c2046d6f7001a036c00684fd09f6101c04f813080ff01ec1d983ab22aa258a03ac3ab0b02125a02bc08d0b7e01a4292805700ea16d427d83b309920efa03ac5b50755015e379807f00ae1bcc3c385bf00d214940468075013e138429c80af0a46172c2db847b0b6a1a3403d83c7041a139435a826d066202ec0c740578b7e015c05340bb89f61b7445588ed261502be1d582730895029e03a809f05b2150a046c5bf00d201d404f804508d6169c20688c100ae118203fc33b2dfd01d606f858501be01d406d85bd196d01d62da86b1013e30ec4a28b8a80d317bc19d80ae80af0f44114404387460cda01cc1ff03f601c2016c2d307320e32006c5e9001900a62a18434803b0adc403400d8306482c0c6970b03060034014801d15323834162401d805200340c180ef029200743a587cd02ce02ec6cf401d83c200740c687a90fae128c015c2db2b3202841494029830600740778149031a1ea401481e109460b6cacc85b301421d2c14987d6805300340c1801d031a5c2c07781490f52075c86187430e96149c5238087244200a4657802b0072010c03a83e7005900e60c1801d2dea3caa016c6170d5900ae0c6874b0fae05cc251402982920634b858183003a075c86185270e961d0c3d48a4701de003470689110b4600a47608f8b1e1a024c7de402980fe0214add8f2b00860f9c1938056801b060c00e818d2e161ea4b1e9379020e2a64107800d063200a46ac8b2f007204543e68db7049500a60c6970b06320c5c9bc818315320b2c00e843b020e58f407781490b461ea40f081671c420aaca58874b005a023405180a11be61f5c97d82050526079c99a922f1bf2045c07295670052370c7de8ec3014e03ec40281130bfe2044601400d83060634b85820f15320074088800c803b01a400e400d831a060c077970b2c7a059c3a587d703c2083c54c810726f25b4416581490f52388491094b1014602840d580270526079c01582a7063a00340c089df2ace00a4574850709d607a479f854907ca3fca0b3ca2b03123882088ce0d1ab2045408840ef8306052411696b10b5e56ec0e084ed038a03bc1e7817902ce58f49bc82672c62145414b417983e616bc2d6827d0eb205e4add82110652084c1758bcf0a320b4c1c683991dbd03be1168149030656ec0bc85af0b5a0714276827d0b460c9407781eb034e06940f9851905a60e142828543075a3704193838d13920b447318f1320a2053c7de422d8306482a0f4c1f90a710526bb3859681cf06b4151964280e71d7c5684009801201ca003c0e703d2001c0a441e981ce0524117859721aa078e2df85248293133486c40e783c6039c29f8007099a3e7c7b485a503d204be08284cd004242640a493c5025e02444188ea3104a068cae58f2283d313342fa90d6800f001cafa40e7845a08bc07385cb01d616142a040eb81560dd2073c22d045e078c0f480eb01ce5b442dc85c518820cfc05582e3031a52c411a42e3a21e2fa4190809881cf11ac2e684970dee132c073422d83c608b4add96b106de135c2e9859a845b07ac171822d0b72173c214422d960616345c8846b1012171458d833f119a089c1168a2885c70b8c1728f3485c7151417682e3099a435a176c5491f3a0b962d285d30b190b8e22f8cbe85b7028c26a959885ab180c77842c3a08e43641618ef485a70ff42e08520802b0e8c00a40b19ffa3bb47bc8fa71baa2672009c013067602c2009c0130b86339a009c371002504c61fe822d16bd014e0988052813f1bec04f404b8df6012a069c0d300a50386070805280271bec00942cda502014a015c02b00a503e607c8052818f031c02940b18df602c2101c20300a508161028052802b005402941e783ce014a013c02700a5042608480528497092c029423b8df608ea114c6fb0451015602a805280d301a402940cf819e014a15cd77f00a50abe37d8556855b134c02942a5aaee014a150d0df00a50a7621e805285370abc029404d809a014a14bd00700a50a4e55c8052851b0a84029428b8c8a014a141c29700a509e65bd805284ef1becad742638d82014a118c23100a5096668d805284ab3fdc02942518862014a127c6fb13a1092618f805284875ea40294241a766014a11ccbaf00a508de18d8052846b1bec4c24233846a014a110c22100a5089eb788052844b21f402942238df6484210fd26300a5082e94b8052841319bc02941ff8cda014a0fdc66b00a507de38d805283db1c6402941cb8e2e014a0cbc71300a50656387805283271c2402941918de2014a0c6c6ef00a5062e3648052830b1b1c02941818d86014a0b9c71f00a505ae288805282d3143402941618a12014a0afc50f00a5056e393805282ab1c94029414d8e42014a0a0c72900a504aeb68812a8263579461180f903e60bc2095c12b03f20e8c26d412b85ea129c2da8450823f129c2db8402813f0c9404f84c500a65b2c169411b832e160a084c4690309033e64183948197062c2b540b983f253c2055c0cf044d01563a8805480d7) (q (ReplayFast.packedGroup 6 0x12c01a809504ca09740c28107065a0954182801f00f500d60258013030a01740d980b7094a12b414080fd006a0a4202ec1eb002606141cb810700e20d9c13389eb29ca05542788077013201743af9703212501de043854100ee020c2c3807f20fd020e244843f010611f2043c5b9010e34cc59080dd189a2e7416883a0810f161c3bb875f212e1e62038cdc1047a01c42df8541017e161c244843f08fa10d4041c877088d01c604c8071069616e41b584aa80e30e5c02e85b90ebe2c3c620967717d1012e05e804a80cf1e1c145400f815600ac98083cf002606343d48059095212840da81ad03aa07340e88e7f02de0e5c05282690026016427883d1031a00341da83ad22ce381c1408367278e461400780df0c9a080403380710a8201dc05a807f0a8e180c7fa407f9dde0aec8214077886a161c27f4071802600346e485b900e20e0490984e5125e0b4405c8b9c80e30c541688ad880cf02645f5805d0ebe424c495892511b244ac3cb838101d20b4418a405d88f210ac25589bb0939016625184f71e9d00ae1e78013031a00343d4805d005613dc3ea81d51e9e06bc0d683ad016e1d6c65e8e070502387415b402b80ba015c05583cf002606141e8818d0f52128c73f802b0f9a07b4033810726a6007c03881ad2dd201645978e0680e302ac1e78013030a00343d4817d039a01dc0388473019253cc10f4077830a4d4c00f816b010a01dc03d847313d6087a03bc16b001a1ea403d825f00ee0cbc80f829080f706146e08e070116009a038c01302d601c40f0816d02fa05fc9a980770a6228b4000407783420adc03ad61929c1019e05e80e280bb015c05583cf00260f440e481f103e6017414e84b929c2120424283d100260034066922500ce13bc0f185bf109e01ea033c7490b7214e202ec013030a02f405b81a70fe60c14181808b0502009a02bc013030a0f440c6808301124de40af8057097212bc05e82eb02b60a5c3e982090946069c62c40578106004c0c2815f0112021c0c68157049205543e982eb094602f40dd804b875a06ca011cd4d0015004e046805700960234009837900ba01d402b8589004610b416c800305c2088c10684b70866168413b858f0cba442202ec0130046023402e807700ce16d403f86b30d5e002c10683ea80ff008c00983bb00ba023403b84d9155224e42e385b511da0abc0fe406787761364554893d112224d4899893911da217c04f806700fe134204fc5b507e101de02b808d0096027c23f80bd00ae08ac987846301b601dc07283ad0361039608d80e3875a06d203bc0570b1217b473f807706fe06d206dc05d0026015c011808d048e16d41d682170a79027e1ba805d80ae008c04685c10016017402540138026015c046804b004616d4237805d00d3170400540578046023404f80692dee015c062c5b508dd02be3ef846080ff16d425e84bf018a0fc202bc08d013e01a4b7b80db00ad008e0468023075601fcbcb804480ff01fc0468013075e008c1d580db0b460eb422d83bb04760dd410683c7129e0f6a03fc08d00260ebc01183ab01b6116c1dd86db07620a1c16f86b508cd008e04680230762004c1d784b3075203141dc84508047023400983af004601fc022847b015e01a410683c709f618343578d1708a102be022847b075e0f2422d94610bb61dfc49c88ed015e08341e3860d0d5e0e6c22840af80165cd4228407f811a004c1d7802307920edc25d805d01c6554c005806900ea1754be1826b0d66162407789391c960b240574023875a12ec0468013075e0394022805d0ca2038caa9800b00d201d41d984d704d61acc11d84cd0776008c077807f03920f948a940e585fe12ec0468013075e168c23d805708b60eec51a893911da03941b383db129a0f1c106821b11ae002a072c2ff00260ebcb5a83c70c1a1abcbe284508027579400940b182560c52046c5bf01625bdc04640cb8e9a1d6413a85b0816307e411d83ad002502be0c185a303ba076c0e480b0811b1714005405da64257bc2318c57041a017203ac36f00d3002c034808d01b6038caa980750bd2047c0058069011a036c071955300ea17a405780cb0b921acc1dc80e480eb0f4406d8597221e1b5c07d8499085e01d41dc90ce81f7165c088847901f602ba088c4710a02165c3598111093a10ac3078d168223093c2e885811c8a434422887a508e21acc13782c10d1e48540a1408d86ea01a42cb800b011a11e407dc0db0bd212641d78581049d02361ba808d00d2165c00586b301b617a4aa980fb0a0601d423883b7022216042e880e508a1044600585c1076503ee00586b31c8203ec24b849d08e2345a07dc00b049e17041d540e59a2e392c70d87d31c89032e2388475081902be2db846e80f7126405784888017002c2ca841300f60cfc726837480f71654005841300f617a4072407b8b2a002c209807b01b6101c2e8955301c614fc2cb8f6521f101ee2ca800b0826014e0068374802b0054029400b8b2a002c3df854f00160ffc03d88630b92173c065840080f7002c1ff893711b21234beb807a81df554c07190d28017002c072c2fd0801002e005958307f9002e2468651067e161c2e987bf099a0eec9ba893711b203941f983ad042e002c0c5807b0b2e585c15c80ef208a0d9c8b5893329b10396328833f0ba612341dd9375127a) (ReplayFast.packedGroup 6 0xf547cb4029800a069426d81a3099a024c1bd80351efe39bc1bf802901aa35b4011881b2a0a000c23480c31ea500d60498b63020a20fc4208833103e1e9c09a8061077a5372019ceb71d6a3bc41c48b63004220fc76d883305b900be00284db0a7e133402f802f1d6e3ad41c48016805f001426d853f099a004c0178e751e76180401d808f01aa35b40a58fa7000606540e582b11f621164019880f2ad6546c24880e11f4100ce4188801026608fc129833306ee3e5a017c53f0026024c1bd80171cde180406a8d6d1ef2000c0e58029103654147a997131bd2095c12882ee8053203c41e8cd3021d005e5b1814b107e20cc3d34009800a068c29f84cd00123e7c7b48ea30126041400b90d7190e2ab200bc00503461334751853f025e15641bf85b70b6a334c86682452195003e00281c3037a071c0e484cd0b465d9c0078333002e00247cf8f6917a2041441f8833025a052c2cb90d6802f00140f897672e1e168c26680130196005c0d285970346136c014802d1f563dfc755902f06f635b487e82d300060a3c146402d800a026c03640299d6e0e4c7784017800a0ccc26680171d6a4c6c7584017aece07ccb878016803b004c0164017800a165c26680ad01e20dcc03581a7064e0c5c00182bd1702029c6c18eaa801f0014bb381c92e1e070c0de81c7099a007426d80170b2e07a49bc800f09ba03fa00ec0050b46011c2cb8295000a13340048f9f1ed2435c791809302963ef200bc00501965d9cb8784cd0026136c195859703d2068c00790d701fe003414e8518801f00140fc8032801b435c6de815f0a31002600284cd1dc5001602580091b0a00141d58013001a00bcba583af003a14fc1ed8045031a0f443ec910f0b9214942cb878b09be0eb417f821704420f1c01a88eb02460efc10e813d230211441dc826f0dd642c416382cf07ca0a841238fe4800b004c025800d00ba00246c28013009600342e38013031a002400e853f07a21f6488785c900961494006802f2e96137c0c585b508de003c43385c1001602f400b84610462129c1dc826f0dd60eb44c9828d059a07ec0fb82470009005e68281710c9e28dc1f5400f80260634004801d0a7e0f4488785c9009614943c5800d117a5dbc0574009805e012c009800d2bca169c20f800900960154009800d005e57942d385b507560f6c00e853f00a602f400f8029076e172c292859709be393c86a9107109e202c3e683bf0eba08dc01a400980a6003c0e48008801f00a402583b700aa007429f85250026165c0c680c721ad002601780bd0922012c00e853f0a4a165c00787d3002e09c4b1e93790011014e009805280ab004c00680ea805300bc02595e50026003406c85a6803b012c02a83b300260634b76804b005e5794014804b00aa00bc1d980570096015402c83ab0dd6004c006804508f600bcaf283af04de0f6c1e482f9076e0dac1e380350f060efc00e8013009601541d98251005e0034af283af07920be41ed87790f1201143d1818d0f520eb41098279086e01c4000817f00cd01c6306851d01ee216435c800a80cf00bc1d685ef0f12004c0c5818d0f5215dc0009519266e043404e824703550076009804b00aa0ecc1e4802f07b60034af283af05f20dac1db83c70f060efc128804500b20eac2f7818d12b2183401a86eb08f6173413787790f121e8c3d481290382073409c8341050621d443888f32266242435c92070a3a002c1cb80bd003a330a02cc04b00aa00bc00995e5075e0f2417c83b707b60dac1d985eb2a6649a402c83c70f060efc08093670872075c0f684e680b300bc025805500ae0eca02ac0130096003402a802f0026012caf2818d001a5bb42da855c80ab16d4235402f80b2012c009818d2dda00bc006807308d500be03896d10026012c00680c500260034025805900e611dc0388d85081a0fc4b68818d2dde1724b76852507a21e2c3d48375020e1e04017807510ce019c45c89132c2e0d9c6ba830922ca015203ac78b00260034121809708c1019e1368013001a36142068477031a5bbc2e487df116e118420e8203094e087403340738b6a01c6b68805907a236143c5804b07620ebc1d582ff00e604a403b8365043a01c2039c01300b201cc398804b2da200341ed818d2dda0ecc3bb8287075e0114b7785c90a4a01d203bc01300b201cc01a818100965b441ed818d2dda0bfc08382870a4a165c1e8878b066604a498d835f06ce1e6c327862904aa0c5c78e4075a3de22ec8998e2708a101ce02c804b00265b4400683db031a5bb41d984df05fe1e0408387771b0a0eac1d7804507625bbc2e4852507a21e2c3d48123043a01c43cc8ba506ce193c702830902524ddc08582a5077d01c6136891b23021144033c3b905a249e202ec5b508ed016602580592da201741ed83b1075e507c168802880bb16d40258013001a16ea02cc04b0792004c00685b50961015e10681e48097004c00685be804712e4011403589d201cc1e3402b8d2a1a740a64027871616d4aff401fa6020a740af84b8802f0f4470680ab002606940cf805902d6057c00f80171cfd007e00981a500b206a400687a90faa07d40928e3900e9003e2cb800f0015005e0c296e9002e028c0508026801f02ac1e783d10026063400687a9076a015c0159301001e07240e081f103e606ec12381c500ce))) (q (ReplayFast.packedGroup 6 0x16947558ea9270a5714b7a813f0715003600281c12d7a00240d181a709b60034b7a82190062007200fc005099a3ab47d790d91dea068c0d380931e66136c1bd8575029e05448538021220d006e0028009099a36b46c58e7e801b0014581813f0019004600284db00120b147f3800d83f202ea000c00d0001003ea618ea8800300140f58009099a36b473f846918d6205c9c680b70bf2396c7c08571177601f45168563000100360028009099a0034007819d18d5003e0028009099a2c442fc8f32801b001409481eb001213340f0800d09b6003c0049718801f06a4635400d800a07ac00484cd001a36b47838e7e801b0e5c0f58009074a00140f584cd002639fc08494b88013001400485f30036154c5bf857f0a7e0034094800f099a004473385c900260dd42df81ef02124b9400f93d507b6365c78c836b05ce0f2200fc0050b6a163425e840d08ee1dcc6918763126e4cf446c81330f321e5441a931b06da04dc793401b800a00242f9853f0022003c00684cd16223622004c0050022003c0068009099a168c0c185e3035a165c7a7881702a6180c00281af072e3eac79881052b924f549ed8823066620ec08783ad06862d14584827f196d0046002800f001a002426680131e2200440c185e30252165c7a790011ad21464976815f09b90046002800d003617ca007c0050012133400980f9001e06a426d82b30bc60dd405e838e801f0014004800d001e049c266801301f204a42e48e81003e00442d185b50b720dd400c83af08b60eac1ed8f4f20020d0c1dd877308f6164c2c884f1051a04cc456823f10a500460028009001e049c26680110bc616fc00c8045211611da008c00500261334004800d0252003c00f8e810be600a40c18011189235ec7c7401f8a7e00a480092ed003e1462007c005004e003c0b280230352136c00484cd0b4211a41f197da804f00140078aa5004606a400482b312da156c0028165099a530c009802b02822a24b18400f800a008c0d484db001e003400484cd1e9e01e440b80f50a7e3dcc0b1831d050a009c06b94b105a9009e0a3804f0c063eac870902522120414020824d08a64c62011c005099a003c00481b10632009c01182d503ba180c8374023800a13341bf81652986008a013c0050012133400980f9000a003c004800d025203040ef84cd004e14fc014802d0c063eaa016c005033500a62b9837f0045009e002800f001a051c26680270b46178c1c186050c063e9c2b98faa804f0014266800d001e009c0a38e750c0636741c185b51d5620c42db8d6b06fe225c75383591d49009e00284cd024e180c1ba801909223a3c7d5400f800a060c0ea819f033a136c0028603099a049c00c8f58801b001400484cd001a003c0e78f47004e3bf2007c005001a13340078efd00123d1c013c6050c063de40768f7e801f001400484cd03b2076c01a800f005206b40d880270be60044301904e804f009c3018e568053001400784cd00123c4400284cd001207640ed803520023fa46e781b1004e17ccb87802c804f15bc2b381f4801f0014266800903b2076c01a80271e2206a40074027800a133400481d903b600d400781a91b11003e00281db099a15b403c813f0ade16a402d8026801b001400484cd001a003c01481d903b63b1401a82d480530014266800d001e00247a38029000a1334006811d001206b4007c1cf03a63ad2006c0050012133400681d5039e3d1c7b483df0006001426680091e8e18143018f791efe0afc1ee8f5c801b0014060811d0012133400784db005e077c01980351e9e205c0a9800d0be6011409f856f0b72016c0bd400d800a13347a780f50182077c006808502ba0c9c6d7400d800a5c3c3d584cd1e9e03d4009800d0326065cbc98285013a02f47038224801b0014bb3970f0f5613347a7881702a603040ef801300761a1c3ac852f0a5a00f40018037271a003404082bd171d00de07a8013016e057c14680371b02370201ec013054606540e5860b1b6e0a3201dc48f0906039c12c4035aaa2077a019c11d001206b2017c005023a002426681db1e8e06b4014c0051e76040c08e8e670c0a180c7bc8f7f102e03d49c284691eda1244a768f7516fe156426e400f800a047400484cd072e06ac00781db1e8e3cec733809307c63d741f2800329d615d441483790732212407983d31e9a0d249d28f52801f001408e8009072e06ac06084cd03be003c7c783d91f3d003e0028397023a002426680291fd20f8c84c800f007900a6002810301260e5c060811d001213341bd8175107e209cae5802907b23f5a014c005099a01440078fed0161003e0ae9631068e03cc1974009800a070c0de81c7039207c42668013001e17cc29f8009005e00a40198f6900763c8a014ceb51d6235a40148ef08067001400984cd03e206f40e1853f005e024c0198efd006a3dfc0108e35008e136c0d38018808f0dec2ba4035800a040c04984cd02a24ec429b88231052048441d881306f605dc66984db034e39ba019c005002613340f881bd038614fc0178093020a00d426d81a70066011c55680491062203c6b48cd31cd1011e798803b828a061a019c1f1003300641ba402f9e763c0c6b48fab0053168408483748013001400785f30a7e13340e381c3037a07240f981f1034a068c26d8009005e00cc0148fab0042) (q (ReplayFast.packedGroup 5 0x1bc77840098026001c07c80030b2e149400890d68007000400380170bda002400985ed01a6000c09385a11cfd000e009813f0f220ccc2f6853f0322005c0068c5b00ca0b9c2e7852b0a5211dc022858f007e15549728263091608cc0014009802603e400685a70b9e003a003c0010026005c003823906e9001e0098017000206440f981f1053600e40039541002a071c0e181c92d7a006c7128dbd001205840cb8285231e3224305869a803700341dd80b308fa11e417b8c18802b07c4aa08017001a13e40f19106800f004c0f981f100720a6c00685ed000e560c3c882ff027e096c067816908da07141839034800f004c00a80070b4e082c1744017af2e000200ac0130029003600b8069001a0564000400d8b6a0032004c0130012002c113800080130b5c1d6801b0062086400485df000100260c183ad003600c410c87ab019606cc197832b26c202f414f82a9040e0a641b3800b003a17042e2960d00320f6c1e3895f055a002200dc001226e165c00f9754800f0714b5e81bf038e06e40e2801b000d001600280ac803f001415a401d800a0dba00dc0050529006600284cc802f001422d400d800a102a001cfe705fe44e4483836080030014266800900020034001800b06ea127c24d90c321c6403c8804011800a0f4a001c00500125bd424884cd001a396c00080a9002616fc008816b02be000c2cb933700324b9429f82470272059496b81b51f023ccc9ea914102760132001c005001200342668001220e39fc292853f000607040dd81c51f023ebc77a814b0f4e48ecab54003800a07c400680010012133486c8003037e06e47c08faf1ad202447998017034a136a008cdad220207c43008019220d000e86c8ef51c160af41618de90005003e0028118801b0014007800d16e21632006d7670019003e006800f2ece1362007d7670b7d0036002800900262c0cb7a800d070a0e72006c00500122c0cb7a85d306dd00060028009099a000429f800d1d5a17442e98cdb0b0e165c755400d800a003400081a3034e136c008800f0ba2174c0fc84148023560c021400f800a13340068009034e136c0d180010a7e003c01091070b0e0df405e8518801f00147f380d100ca0f4c031400d8002001429f8009099a165c73f4001800a002426680130002003400790031d0236b473f8f4701ea4e14b7a8b0304f603e458880251e220d0c0ce8f6104c1003e002800d001213340078ead1f02068c5888f32801f00140f8800d099a003c0d181a7033217d40088021007d004667e8010801f17d42fb800f1d5500360028009099a006c0f981c1037e06dcb5e801f001a3a8c73a85f50bee) (ReplayFast.packedGroup 1 0xc80130002000c2e282410015000e009800701f2001400b800d000613e400380090b2e149486b9001220e07540ee81db1f56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36260 : (runProg 6 (evenMask 217) (s36260,get4 s36260 0) p36260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36260 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7482 u64 64),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4504 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨(R u48 (R u46 Z2465 46) 48),Z6510,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩⟩,⟨⟨(R u68 Z169 68),Z3594,Z7680,(R u68 Z169 68)⟩,⟨(R Z1070 u87 87),Z4693,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1903 117),Z5674,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R Z6792 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3829,(R Z7841 u64 64),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5149 u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u48 Z2047 48),(R (R Z5780 u106 106) u124 124),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2881 u64 64),Z7065,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4215 u87 87) u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1471,(R (R Z5268 u87 87) u106 106),Z1471,Z1471⟩,⟨(R u48 Z2243 48),Z6078,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z3013 57),(R Z7291 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3390,(R Z7556 u64 64),(R u65 Z23 65)⟩,⟨Z924,Z4552,Z924,Z924⟩,⟨Z1771,Z5531,Z1771,Z1771⟩,⟨Z2585,Z6594,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3644,(R Z7722 u64 64),(R u65 Z213 65)⟩,⟨Z1115,Z4718,Z1115,Z1115⟩,⟨Z1951,(R Z5699 u124 124),Z1951,Z1951⟩,⟨(R u117 Z2745 117),(R Z6847 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3866,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u90 Z1330 90),(R Z5169 u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2906,Z7140,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z686 78),(R Z4248 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u90 Z1531 90),(R Z5291 u87 87),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6210,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7376 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3446,(R Z7622 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z4584 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z5551,Z1816,Z1816⟩,⟨Z2658,Z6653,Z2658,Z2658⟩⟩,⟨⟨Z281,Z3722,(R Z7758 u64 64),Z281⟩,⟨Z1143,(R Z5069 u87 87),Z1143,Z1143⟩,⟨Z1984,Z5721,Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z6941,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z543,Z3914,Z543,Z543⟩,⟨Z1364,(R Z5213 u87 87),Z1364,Z1364⟩,⟨Z2193,(R Z5836 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2932 121),Z7192,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4361,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1562 32),Z5443,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 (R u46 Z2359 46) 48),Z6318,(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,⟨(R Z3232 u64 64),Z7424,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3534,Z7649,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),Z4641,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R Z5584 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,Z6719,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z347 4),Z3786,(R Z7811 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),Z5114,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2021,(R Z5757 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2817 53),(R Z7000 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4176,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1391,(R (R Z5248 u87 87) u106 106),Z1391,Z1391⟩,⟨Z2224,(R Z5869 u124 124),Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7252,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4400,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1617 32),(R Z5469 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2439,Z6410,Z2439,Z2439⟩,⟨Z3292,(R Z7452 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3357,(R Z7500 u64 64),(R u1 Z10 1)⟩,⟨Z871,Z4510,Z871,Z871⟩,⟨Z1734,Z5505,Z1734,Z1734⟩,⟨(R (R u48 Z2479 48) u64 64),Z6536,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3614,Z7688,(R u68 Z173 68)⟩,⟨Z1088,Z4701,Z1088,Z1088⟩,⟨(R u117 Z1911 117),Z5678,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),(R Z6805 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R Z7848 u64 64),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5154 u106 106) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2059,(R Z5784 u106 106),Z2059,Z2059⟩,⟨Z2891,Z7072,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z634 78),(R Z4222 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1484,(R (R Z5273 u87 87) u106 106),Z1484,Z1484⟩,⟨(R u48 Z2249 48),Z6106,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z3037 121),Z7299,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R Z7566 u64 64),(R u65 Z27 65)⟩,⟨Z940,(R Z4567 u106 106),Z940,Z940⟩,⟨Z1788,Z5538,Z1788,Z1788⟩,⟨Z2608,Z6606,Z2608,Z2608⟩⟩,⟨⟨Z228,Z3683,(R Z7732 u64 64),Z228⟩,⟨Z1121,(R Z4725 u124 124),Z1121,Z1121⟩,⟨Z1963,Z5703,Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R Z6873 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨(R u90 Z1336 90),Z5182,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u121 Z2123 121),(R Z5815 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z7158,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z695 78),Z4316,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1535,(R Z5306 u87 87),Z1535,Z1535⟩,⟨Z2332,Z6234,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7389,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3493,(R Z7632 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4604,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z5558,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z6666,Z2662,Z2662⟩⟩,⟨⟨(R Z303 u15 15),Z3737,(R Z7768 u64 64),(R Z303 u15 15)⟩,⟨Z1153,Z5090,Z1153,Z1153⟩,⟨Z1998,(R Z5729 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2783 117),Z6961,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4122 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1372,(R (R Z5219 u87 87) u124 124),Z1372,Z1372⟩,⟨Z2207,Z5856,Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z7209,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4366,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1571,Z5449,Z1571,Z1571⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3237,Z7431,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,Z7655,(R u4 Z157 4)⟩,⟨Z1023,Z4648,Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z5654,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,(R Z6747 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z361 68),Z3794,Z7821,(R u68 Z361 68)⟩,⟨Z1224,Z5132,Z1224,Z1224⟩,⟨Z2026,(R Z5762 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2821 53),Z7024,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4184,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1399 32),(R (R Z5255 u87 87) u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨(R u57 Z2954 57),(R Z7264 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4412 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5473,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u79 Z2443 79),Z6430,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7460 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,Z7509,(R u1 Z14 1)⟩,⟨(R u90 Z892 90),Z4524,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1744,(R Z5522 u106 106),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6550,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3619,Z7698,(R u1 Z180 1)⟩,⟨Z1100,Z4705,Z1100,Z1100⟩,⟨Z1924,Z5683,Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6824,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1316 90),Z5159,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2072,(R Z5788 u106 106),Z2072,Z2072⟩,⟨Z2896,(R Z7081 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z639 79),(R Z4236 u87 87),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1497,(R Z5277 u87 87),Z1497,Z1497⟩,⟨(R u48 Z2259 48),Z6150,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z3041 121),Z7333,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z7585,(R u65 Z31 65)⟩,⟨Z952,(R Z4574 u106 106),Z952,Z952⟩,⟨Z1799,(R Z5542 u106 106),Z1799,Z1799⟩,⟨Z2613,(R Z6626 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R Z253 u14 14),Z3690,Z7736,(R Z253 u14 14)⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨(R Z1972 u110 110),(R Z5709 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2755 53),(R Z6900 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,⟨(R u90 Z1340 90),Z5188,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2131 u106 106),Z5828,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2918 57),(R Z7166 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4336,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R (R Z5310 u87 87) u124 124),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R Z2346 u110 110),Z6274,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3180 u64 64),(R Z7397 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,Z7638,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4612 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z5565,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z6682,Z2667,Z2667⟩⟩,⟨⟨(R Z330 u87 87),Z3762,Z7784,(R Z330 u87 87)⟩,⟨(R u32 Z1184 32),Z5101,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2004,Z5743,Z2004,Z2004⟩,⟨(R u117 Z2787 117),Z6975,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4136,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1376,(R (R Z5225 u87 87) u106 106),Z1376,Z1376⟩,⟨Z2215,(R Z5861 u124 124),Z2215,Z2215⟩,⟨(R u121 Z2940 121),Z7224,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4378,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1598 79),Z5456,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u48 Z2406 48),Z6354,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3246,Z7438,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3574,(R Z7666 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R Z4683 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),(R Z5664 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2705,Z6767,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z371 68),Z3803,(R Z7826 u64 64),(R u68 Z371 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5137,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2030,(R Z5766 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2835 117),(R Z7030 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z618,(R Z4194 u87 87),Z618,Z618⟩,⟨(R Z1418 u26 26),(R Z5259 u87 87),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z2999,Z7273,Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4472,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1659,Z5479,Z1659,Z1659⟩,⟨(R u79 Z2447 79),Z6454,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3319,Z7468,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,Z7526,(R u1 Z18 1)⟩,⟨(R u90 Z908 90),(R Z4544 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1763 u106 106),Z5527,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,Z6570,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z206 65),Z3635,(R Z7704 u64 64),(R u65 Z206 65)⟩,⟨Z1108,(R Z4710 u124 124),Z1108,Z1108⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z6838 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1326 90),Z5163,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2081 u112 112),(R Z5804 u124 124),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2902,(R Z7127 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4243 u87 87) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1502 32),(R Z5287 u87 87),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6174,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3075 u64 64),Z7353,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3430,Z7599,Z35⟩,⟨Z967,(R (R Z4580 u106 106) u124 124),Z967,Z967⟩,⟨Z1808,(R Z5547 u106 106),Z1808,Z1808⟩,⟨Z2639,Z6642,Z2639,Z2639⟩⟩,⟨⟨Z264,Z3716,(R Z7747 u64 64),Z264⟩,⟨Z1134,(R Z5062 u87 87),Z1134,Z1134⟩,⟨(R Z1976 u110 110),(R Z5715 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2759 53),Z6934,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3884,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨Z2151,(R Z5832 u124 124),Z2151,Z2151⟩,⟨(R u57 Z2928 57),Z7185,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4352,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1555 32),(R Z5421 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 (R u46 Z2351 46) 48),Z6302,(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,⟨(R Z3207 u110 110),Z7411,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3521,Z7644,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4629,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z5579,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2674,(R Z6706 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z340 4),Z3778,(R Z7795 u64 64),(R u4 Z340 4)⟩,⟨(R u32 Z1191 32),Z5107,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,(R Z5750 u124 124),Z2010,Z2010⟩,⟨(R u53 Z2807 53),Z6983,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4166,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1387,(R (R Z5232 u87 87) u124 124),Z1387,Z1387⟩,⟨Z2220,Z5865,Z2220,Z2220⟩,⟨(R u121 Z2944 121),Z7242,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4388,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1609 32),(R Z5464 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2413,Z6382,Z2413,Z2413⟩,⟨Z3259,Z7444,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3581,Z7673,(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),Z4689,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1883 53),(R (R Z5669 u106 106) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2716 u124 124),Z6781,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3823,Z7834,(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),Z5143,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2035 48),(R (R Z5776 u106 106) u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2857 u87 87),Z7038,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4208 u87 87),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1447,(R Z5264 u87 87),Z1447,Z1447⟩,⟨Z2239,Z6062,Z2239,Z2239⟩,⟨(R u57 Z3003 57),(R Z7282 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4484,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z6490 u64 64),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3335,Z7474,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,(R Z7487 u64 64),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4506,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨(R u48 (R u46 Z2467 46) 48),Z6526,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩⟩,⟨⟨(R u68 Z170 68),Z3595,(R Z7681 u64 64),(R u68 Z170 68)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨(R u117 Z1905 117),Z5675,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2723 53),Z6797,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,(R Z7842 u64 64),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5151 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u48 Z2050 48),(R Z5781 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2883 u64 64),(R Z7067 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4216 u87 87) u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1473,(R (R Z5269 u87 87) u106 106),Z1473,Z1473⟩,⟨Z2245,Z6090,Z2245,Z2245⟩,⟨(R u57 Z3014 57),(R Z7292 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3412,Z7558,(R u65 Z24 65)⟩,⟨Z928,(R Z4556 u106 106),Z928,Z928⟩,⟨Z1777,(R Z5532 u106 106),Z1777,Z1777⟩,⟨Z2602,(R Z6598 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3645,Z7724,(R u65 Z214 65)⟩,⟨Z1116,Z4720,Z1116,Z1116⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R Z6855 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z3868,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u90 Z1331 90),Z5170,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u57 Z2095 57),(R Z5811 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,(R Z7144 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z689 78),(R Z4250 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u90 (R u78 Z1532 78) 90),(R Z5302 u87 87),(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2295,Z6226,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7383,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3488,Z7624,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z4588 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z5555,Z1817,Z1817⟩,⟨Z2659,Z6654,Z2659,Z2659⟩⟩,⟨⟨Z291,Z3732,Z7760,Z291⟩,⟨Z1146,(R (R Z5070 u87 87) u124 124),Z1146,Z1146⟩,⟨Z1986,(R Z5722 u124 124),Z1986,Z1986⟩,⟨(R u117 Z2780 117),Z6943,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z546,Z3950,Z546,Z546⟩,⟨Z1367,(R Z5214 u87 87),Z1367,Z1367⟩,⟨Z2194,Z5837,Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z7195,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4362,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1564,(R Z5444 u106 106),Z1564,Z1564⟩,⟨(R u48 (R u46 Z2360 46) 48),Z6322,(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,⟨(R Z3233 u64 64),Z7425,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3536,Z7650,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),Z4642,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R Z5585 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z6726,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z351 4),Z3787,(R Z7816 u64 64),(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R Z5128 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2022,(R (R Z5758 u106 106) u124 124),Z2022,Z2022⟩,⟨(R u53 Z2818 53),(R Z7008 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4178 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1392,(R Z5249 u87 87),Z1392,Z1392⟩,⟨Z2225,(R Z5870 u124 124),Z2225,Z2225⟩,⟨(R u57 Z2949 57),(R Z7256 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4406,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1618 32),(R (R Z5470 u106 106) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u79 Z2440 79),Z6414,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7455,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,Z7502,(R u1 Z11 1)⟩,⟨(R Z885 u26 26),Z4512,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1735,(R Z5506 u124 124),Z1735,Z1735⟩,⟨Z2507,Z6538,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z174 68),Z3615,Z7692,(R u68 Z174 68)⟩,⟨Z1090,Z4702,Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z5679,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6819,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R Z7852 u64 64),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5155 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2060,(R Z5785 u106 106),Z2060,Z2060⟩,⟨Z2893,Z7076,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z635 78),(R Z4224 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1487,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1487,Z1487⟩,⟨Z2250,Z6110,Z2250,Z2250⟩,⟨(R u121 Z3038 121),Z7302,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,Z7568,(R u65 Z28 65)⟩,⟨Z941,(R Z4568 u106 106),Z941,Z941⟩,⟨Z1789,(R Z5539 u124 124),Z1789,Z1789⟩,⟨Z2609,Z6610,Z2609,Z2609⟩⟩,⟨⟨(R Z249 u14 14),Z3684,Z7733,(R Z249 u14 14)⟩,⟨Z1122,(R Z4726 u124 124),Z1122,Z1122⟩,⟨Z1966,(R Z5705 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2752 117),(R Z6877 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,⟨(R u90 Z1337 90),Z5183,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u121 Z2125 121),Z5816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z7160,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z699 78),Z4324,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1536 78),(R (R Z5307 u87 87) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2342 u110 110),Z6238,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7391 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7633,Z88⟩,⟨(R u4 Z984 4),Z4606,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z5562,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z6669 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R Z307 u15 15),Z3739,(R Z7775 u64 64),(R Z307 u15 15)⟩,⟨Z1154,(R Z5092 u106 106),Z1154,Z1154⟩,⟨Z1999,Z5730,Z1999,Z1999⟩,⟨(R u117 Z2784 117),Z6968,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4124 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1373,(R Z5220 u87 87),Z1373,Z1373⟩,⟨Z2210,Z5858,Z2210,Z2210⟩,⟨(R u121 Z2937 121),Z7210,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4368,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1591 79),(R Z5451 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u48 Z2402 48),Z6342,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3243,(R Z7433 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3543,Z7657,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z4673,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),Z5658,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z6758,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z365 68),Z3797,(R Z7822 u64 64),(R u68 Z365 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5134,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2027,(R Z5763 u106 106),Z2027,Z2027⟩,⟨(R u53 Z2822 53),Z7025,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4185,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1401 32),(R Z5256 u87 87),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2232,Z5982,Z2232,Z2232⟩,⟨(R u121 Z2977 121),Z7267,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z758,Z4414,Z758,Z758⟩,⟨(R (R u32 Z1629 32) u64 64),Z5476,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2444,Z6442,Z2444,Z2444⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7462,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R Z7511 u64 64),(R u1 Z15 1)⟩,⟨(R u90 Z895 90),Z4536,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1760 u106 106),Z5523,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6562,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3620,Z7699,(R u1 Z186 1)⟩,⟨Z1103,Z4706,Z1103,Z1103⟩,⟨Z1928,(R Z5684 u124 124),Z1928,Z1928⟩,⟨(R u117 Z2738 117),Z6826,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3858,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1317 90),Z5160,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2077 u112 112),(R Z5793 u124 124),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2897,Z7113,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z640 79),(R Z4238 u87 87),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1498,(R Z5280 u87 87),Z1498,Z1498⟩,⟨(R u48 Z2261 48),Z6162,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3072,(R Z7342 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,Z7588,(R u65 Z32 65)⟩,⟨Z958,(R Z4576 u106 106),Z958,Z958⟩,⟨Z1802,(R Z5543 u106 106),Z1802,Z1802⟩,⟨Z2623,Z6630,Z2623,Z2623⟩⟩,⟨⟨(R Z254 u14 14),Z3691,Z7738,(R Z254 u14 14)⟩,⟨Z1126,Z4732,Z1126,Z1126⟩,⟨Z1973,(R Z5712 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2756 53),Z6914,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3881,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨(R u46 Z2141 46),(R Z5829 u124 124),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2920 57),(R Z7171 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4340,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1546 78),(R (R Z5311 u87 87) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2347,Z6286,Z2347,Z2347⟩,⟨Z3199,Z7399,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,Z7640,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4614,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z5575,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R Z6685 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z334,Z3763,(R Z7786 u64 64),Z334⟩,⟨Z1186,Z5103,Z1186,Z1186⟩,⟨Z2005,Z5745,Z2005,Z2005⟩,⟨(R u117 Z2788 117),Z6976,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4150 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1377,(R Z5226 u87 87),Z1377,Z1377⟩,⟨Z2216,Z5862,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z7226 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4380,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5461 u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u48 Z2407 48),Z6358,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3247,Z7439,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3575,Z7667,(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R Z4684 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),(R Z5666 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2713 u124 124),Z6776,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3805,Z7830,(R u68 Z372 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5138 u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2031,(R Z5767 u106 106),Z2031,Z2031⟩,⟨(R u117 Z2843 117),Z7034,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z619,(R Z4196 u87 87),Z619,Z619⟩,⟨(R u90 Z1422 90),(R Z5260 u87 87),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨(R u57 Z3000 57),Z7275,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4474 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u1 Z1663 1),Z5483,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u112 112),Z6462,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3321,Z7469,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z7528,(R u65 Z20 65)⟩,⟨Z913,Z4546,Z913,Z913⟩,⟨(R Z1764 u106 106),Z5528,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z6577,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z207 65),Z3637,(R Z7717 u64 64),(R u65 Z207 65)⟩,⟨Z1110,(R Z4712 u124 124),Z1110,Z1110⟩,⟨(R u46 Z1939 46),(R Z5695 u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2742 117),Z6839,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,Z3862,Z436,Z436⟩,⟨(R u90 Z1327 90),Z5164,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2082 u112 112),Z5805,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2903,Z7128,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4244 u87 87) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1504 32),(R Z5288 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6194,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R Z3077 u64 64),(R Z7361 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3441,(R Z7604 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u87 87),(R Z4581 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1813,(R (R Z5548 u106 106) u124 124),Z1813,Z1813⟩,⟨Z2646,Z6646,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z268 78),Z3718,(R Z7753 u64 64),(R u78 Z268 78)⟩,⟨Z1135,(R (R Z5063 u87 87) u106 106),Z1135,Z1135⟩,⟨Z1977,(R Z5716 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z6936,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3885,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1349,(R Z5208 u87 87),Z1349,Z1349⟩,⟨(R u46 Z2154 46),Z5833,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2929 57),(R Z7187 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4354,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1557 32),Z5423,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2353 46),Z6306,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3208 u110 110),Z7413,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3527,Z7645,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4632,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),(R Z5581 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2675,(R Z6708 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z341 4),Z3780,(R Z7796 u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1193 32),Z5111,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2012,(R Z5751 u124 124),Z2012,Z2012⟩,⟨(R u53 Z2808 53),(R Z6991 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4169,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1388,(R Z5233 u87 87),Z1388,Z1388⟩,⟨Z2221,(R Z5866 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2945 121),Z7243,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4390,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1611 32),(R Z5465 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,Z6394,Z2415,Z2415⟩,⟨Z3260,Z7447,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3589,Z7675,(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),Z4690,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R Z5670 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2717 u124 124),Z6783,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3826,Z7835,(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),Z5144,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2038 48),(R Z5777 u106 106),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2859,Z7048,Z2859,Z2859⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4212 u87 87),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1450,(R (R Z5265 u87 87) u124 124),Z1450,Z1450⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨(R u57 Z3010 57),Z7284,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4492,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5487,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2459 48),(R Z6492 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3337,Z7476,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7488 u64 64),(R u1 Z8 1)⟩,⟨Z859,Z4507,Z859,Z859⟩,⟨Z1720,(R Z5503 u124 124),Z1720,Z1720⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z6530 u64 64),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩⟩,⟨⟨(R u68 Z171 68),Z3596,(R Z7686 u64 64),(R u68 Z171 68)⟩,⟨Z1081,(R Z4697 u124 124),Z1081,Z1081⟩,⟨(R u117 Z1907 117),Z5676,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6801,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3832,Z7846,(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5152 u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2053,(R Z5782 u106 106),Z2053,Z2053⟩,⟨(R Z2885 u64 64),Z7070,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4219 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1475,(R (R Z5271 u87 87) u106 106),Z1475,Z1475⟩,⟨(R u48 Z2247 48),(R Z6098 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3015 57),Z7295,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3413,(R Z7560 u64 64),(R u65 Z25 65)⟩,⟨Z935,(R Z4560 u106 106),Z935,Z935⟩,⟨Z1782,Z5534,Z1782,Z1782⟩,⟨Z2605,(R Z6600 u64 64),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R Z7726 u64 64),(R u65 Z218 65)⟩,⟨Z1117,(R Z4722 u124 124),Z1117,Z1117⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R u117 Z2748 117),(R Z6862 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z3873,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u90 Z1334 90),Z5171,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u57 Z2100 57),Z5812,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,(R Z7151 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z690 78),(R Z4252 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u90 Z1533 90),(R Z5303 u87 87),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u46 Z2299 46),(R Z6230 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7385,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3489,(R Z7626 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4592,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5556 u124 124),Z1818,Z1818⟩,⟨Z2660,Z6661,Z2660,Z2660⟩⟩,⟨⟨Z297,Z3733,(R Z7762 u64 64),Z297⟩,⟨Z1150,(R Z5071 u87 87),Z1150,Z1150⟩,⟨Z1990,Z5723,Z1990,Z1990⟩,⟨(R u117 Z2781 117),(R Z6945 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3954,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1368,(R Z5217 u87 87),Z1368,Z1368⟩,⟨Z2196,Z5853,Z2196,Z2196⟩,⟨(R u121 Z2934 121),Z7197,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4363,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1566,Z5445,Z1566,Z1566⟩,⟨(R u48 (R u46 Z2362 46) 48),Z6326,(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,⟨(R Z3234 u64 64),Z7428,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3538,(R Z7651 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z4643,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5586,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2689,(R Z6730 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z352 4),Z3789,Z7818,(R u4 Z352 4)⟩,⟨Z1205,Z5129,Z1205,Z1205⟩,⟨Z2024,(R Z5759 u106 106),Z2024,Z2024⟩,⟨(R u53 Z2819 53),(R Z7015 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4180 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1393,(R Z5250 u87 87),Z1393,Z1393⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨(R u57 Z2951 57),Z7259,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z755 79),Z4408,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1620 32),(R Z5471 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2441,Z6418,Z2441,Z2441⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7456,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7503,(R u1 Z12 1)⟩,⟨Z887,(R Z4516 u106 106),Z887,Z887⟩,⟨Z1736,(R Z5507 u124 124),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6542,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3616,Z7694,Z175⟩,⟨Z1093,Z4703,Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z5681,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z6820,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3839,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5156 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,(R (R Z5786 u106 106) u124 124),Z2062,Z2062⟩,⟨Z2894,Z7077,Z2894,Z2894⟩⟩,⟨⟨(R u79 Z637 79),(R Z4230 u87 87),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1495,(R (R Z5275 u87 87) u106 106),Z1495,Z1495⟩,⟨(R u48 Z2253 48),Z6138,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u121 Z3039 121),Z7304,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R Z7577 u64 64),(R u65 Z29 65)⟩,⟨Z942,(R Z4569 u106 106),Z942,Z942⟩,⟨Z1790,Z5540,Z1790,Z1790⟩,⟨Z2610,Z6618,Z2610,Z2610⟩⟩,⟨⟨(R Z250 u14 14),Z3686,Z7734,(R Z250 u14 14)⟩,⟨Z1123,(R Z4727 u124 124),Z1123,Z1123⟩,⟨Z1969,Z5707,Z1969,Z1969⟩,⟨Z2753,(R Z6882 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z514 u15 15),Z3877,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u90 Z1338 90),Z5185,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),(R Z7162 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4328,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u90 (R u78 Z1543 78) 90),(R Z5308 u87 87),(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨(R Z2344 u110 110),Z6262,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7395,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,Z7634,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4608,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z5563 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z6670 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z316 79),Z3741,(R Z7781 u64 64),(R u79 Z316 79)⟩,⟨Z1155,Z5098,Z1155,Z1155⟩,⟨Z2001,Z5731,Z2001,Z2001⟩,⟨(R u117 Z2785 117),(R Z6970 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4130,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1374,(R Z5221 u87 87),Z1374,Z1374⟩,⟨Z2212,Z5859,Z2212,Z2212⟩,⟨(R u121 Z2938 121),(R Z7214 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4374,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1592,Z5452,Z1592,Z1592⟩,⟨(R u48 Z2403 48),(R Z6346 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3244,Z7434,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3550,(R Z7659 u64 64),(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),Z4676,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),Z5661,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,Z6759,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z366 68),Z3799,Z7824,(R u68 Z366 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5135 u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2028,(R Z5764 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2833 117),(R Z7026 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z595,Z4186,Z595,Z595⟩,⟨(R u32 Z1412 32),(R Z5257 u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2233,Z5986,Z2233,Z2233⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7271 u64 64),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4416,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5477,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u79 Z2445 79),(R Z6446 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3317,Z7463,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,Z7519,(R u1 Z16 1)⟩,⟨(R u90 Z899 90),Z4538,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1761,Z5524,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z187 1),Z3632,Z7700,(R u1 Z187 1)⟩,⟨Z1104,Z4707,Z1104,Z1104⟩,⟨(R u46 Z1933 46),Z5685,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2739 117),(R Z6828 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1320 90),Z5161,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2078 u112 112),Z5794,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2899,(R Z7117 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z641 79),(R Z4240 u87 87),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1499,(R (R Z5282 u87 87) u124 124),Z1499,Z1499⟩,⟨Z2266,(R Z6166 u64 64),Z2266,Z2266⟩,⟨(R Z3073 u64 64),Z7350,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,Z7592,(R u65 Z33 65)⟩,⟨(R Z964 u87 87),(R (R Z4578 u106 106) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1803,(R Z5545 u106 106),Z1803,Z1803⟩,⟨Z2634,Z6633,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z262 78),Z3692,Z7739,(R u78 Z262 78)⟩,⟨Z1127,(R Z5058 u87 87),Z1127,Z1127⟩,⟨(R Z1974 u110 110),(R Z5713 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2757 53),(R Z6916 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3882,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1344,(R Z5190 u124 124),Z1344,Z1344⟩,⟨(R u46 Z2147 46),Z5830,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2922 57),Z7179,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4348,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1553,(R Z5312 u87 87),Z1553,Z1553⟩,⟨(R u48 (R u46 Z2349 46) 48),Z6294,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,⟨(R Z3205 u110 110),Z7401,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,(R Z7642 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4616,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,(R Z6686 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3775,Z7788,(R u4 Z335 4)⟩,⟨(R u32 Z1187 32),(R Z5105 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2007,(R Z5747 u124 124),Z2007,Z2007⟩,⟨(R u117 Z2789 117),Z6979,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4152 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1381,(R Z5227 u87 87),Z1381,Z1381⟩,⟨Z2217,(R Z5863 u124 124),Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z7228,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4382 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1607 32),Z5462,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2409 48),Z6362,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3256,Z7441,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3577,Z7670,(R u68 Z163 68)⟩,⟨Z1044,Z4686,Z1044,Z1044⟩,⟨(R u53 Z1879 53),(R Z5667 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2714 u124 124),(R Z6778 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3806,(R Z7831 u64 64),(R u68 Z373 68)⟩,⟨(R Z1234 u96 96),Z5139,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u48 Z2032 48),(R Z5774 u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2844 117),(R Z7035 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4198 u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u90 Z1423 90),(R Z5262 u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2237,(R Z6026 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3001 57),(R Z7277 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z811,(R Z4476 u106 106),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5484,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 (R u46 Z2455 46) 48),Z6470,(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,⟨Z3323,Z7471,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7530 u64 64),(R u65 Z21 65)⟩,⟨Z917,Z4547,Z917,Z917⟩,⟨Z1765,(R Z5529 u124 124),Z1765,Z1765⟩,⟨Z2581,Z6578,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z208 65),Z3641,Z7718,(R u65 Z208 65)⟩,⟨Z1113,Z4714,Z1113,Z1113⟩,⟨Z1940,Z5696,Z1940,Z1940⟩,⟨(R u117 Z2743 117),Z6843,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z440,Z3863,Z440,Z440⟩,⟨(R u90 Z1328 90),Z5167,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨Z2904,Z7132,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z683 78),(R Z4246 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1509,(R (R Z5289 u87 87) u124 124),Z1509,Z1509⟩,⟨(R (R Z2292 u106 106) u124 124),Z6202,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3078 u64 64),Z7363,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3443,(R Z7617 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u87 87),(R Z4582 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1814,(R Z5549 u106 106),Z1814,Z1814⟩,⟨Z2648,(R Z6649 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z274 78),Z3719,Z7754,(R u78 Z274 78)⟩,⟨Z1137,(R Z5064 u87 87),Z1137,Z1137⟩,⟨Z1981,Z5717,Z1981,Z1981⟩,⟨(R u53 Z2761 53),Z6939,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3886,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1358,(R Z5211 u87 87),Z1358,Z1358⟩,⟨Z2160,Z5834,Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z7190,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4356,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1558 32),Z5429,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2354 46),Z6310,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3209 u110 110),(R Z7422 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3528,Z7646,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4636,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z5582,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2677,(R Z6710 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z345 4),Z3783,(R Z7807 u64 64),(R u4 Z345 4)⟩,⟨(R u32 Z1196 32),(R Z5112 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2014,Z5752,Z2014,Z2014⟩,⟨(R u53 Z2809 53),Z6992,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4172,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1389,(R Z5234 u87 87),Z1389,Z1389⟩,⟨Z2222,(R Z5867 u124 124),Z2222,Z2222⟩,⟨Z2946,(R Z7247 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z751 79),Z4392,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1612 32),(R Z5467 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2418,(R Z6398 u64 64),Z2418,Z2418⟩,⟨Z3261,Z7448,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3591,(R Z7677 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z4691,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),(R Z5671 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2718 u124 124),Z6784,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z384,Z3827,(R Z7836 u64 64),Z384⟩,⟨(R u57 Z1254 57),Z5146,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2044 48),(R Z5778 u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,(R Z7052 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4213 u87 87) u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1469,(R Z5266 u87 87),Z1469,Z1469⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨(R u57 Z3011 57),Z7285,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4496,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2461 48),Z6494,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,(R Z7478 u64 64),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z7499,(R u1 Z9 1)⟩,⟨Z864,Z4508,Z864,Z864⟩,⟨Z1729,Z5504,Z1729,Z1729⟩,⟨(R u48 Z2472 48),Z6534,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3613,(R Z7687 u64 64),(R u68 Z172 68)⟩,⟨Z1087,(R Z4700 u124 124),Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R Z5677 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2726 53),Z6803,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3833,(R Z7847 u64 64),(R u1 Z404 1)⟩,⟨(R u121 Z1274 121),(R Z5153 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R (R Z5783 u106 106) u124 124),Z2057,Z2057⟩,⟨Z2890,Z7071,Z2890,Z2890⟩⟩,⟨⟨(R u78 Z633 78),(R Z4220 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,(R (R Z5272 u87 87) u106 106),Z1476,Z1476⟩,⟨(R u48 Z2248 48),(R Z6100 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z3036 121),Z7297,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,(R Z7565 u64 64),(R u65 Z26 65)⟩,⟨Z938,(R Z4566 u106 106),Z938,Z938⟩,⟨Z1787,Z5536,Z1787,Z1787⟩,⟨Z2607,Z6602,Z2607,Z2607⟩⟩,⟨⟨Z225,Z3651,(R Z7731 u64 64),Z225⟩,⟨Z1118,(R Z4724 u124 124),Z1118,Z1118⟩,⟨Z1962,(R Z5702 u124 124),Z1962,Z1962⟩,⟨(R u117 Z2749 117),(R Z6868 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z3874,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u90 Z1335 90),Z5181,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u121 Z2121 121),(R Z5814 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2909,(R Z7157 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z692 78),Z4314,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1534 78),(R Z5305 u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2321,(R Z6232 u64 64),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3491,(R Z7631 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4600,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z5557,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6662,Z2661,Z2661⟩⟩,⟨⟨(R Z302 u15 15),Z3735,(R Z7767 u64 64),(R Z302 u15 15)⟩,⟨Z1151,(R Z5072 u87 87),Z1151,Z1151⟩,⟨Z1995,Z5724,Z1995,Z1995⟩,⟨(R u117 Z2782 117),(R Z6958 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3963 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1370,(R Z5218 u87 87),Z1370,Z1370⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R Z7201 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4364,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1568,Z5446,Z1568,Z1568⟩,⟨(R u46 Z2365 46),Z6330,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3235 u64 64),Z7429,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3539,Z7654,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),Z4644,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),(R Z5653 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,Z6734,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z353 4),Z3792,Z7820,(R u4 Z353 4)⟩,⟨Z1221,Z5130,Z1221,Z1221⟩,⟨Z2025,(R Z5760 u106 106),Z2025,Z2025⟩,⟨(R u53 Z2820 53),(R Z7021 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4182,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R Z5254 u87 87),Z1394,Z1394⟩,⟨Z2228,(R Z5872 u124 124),Z2228,Z2228⟩,⟨(R u57 Z2952 57),Z7260,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4410 u124 124),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1623 32),(R Z5472 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u79 Z2442 79),Z6426,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7458,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z7507,(R u1 Z13 1)⟩,⟨(R Z888 u26 26),Z4520,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1741,Z5508,Z1741,Z1741⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6546,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3617,(R Z7696 u64 64),(R u1 Z176 1)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z5682,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6823,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3840,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1315 90),Z5157,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2068,(R (R Z5787 u106 106) u124 124),Z2068,Z2068⟩,⟨Z2895,Z7079,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z638 79),(R Z4234 u87 87),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1496,(R (R Z5276 u87 87) u106 106),Z1496,Z1496⟩,⟨(R u48 Z2254 48),Z6146,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u121 Z3040 121),(R Z7306 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,Z7582,(R u65 Z30 65)⟩,⟨Z943,(R Z4572 u106 106),Z943,Z943⟩,⟨Z1796,Z5541,Z1796,Z1796⟩,⟨Z2611,Z6622,Z2611,Z2611⟩⟩,⟨⟨Z251,Z3689,Z7735,Z251⟩,⟨Z1124,(R Z4728 u124 124),Z1124,Z1124⟩,⟨(R Z1971 u110 110),(R Z5708 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2754 53),(R Z6883 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3879,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u90 Z1339 90),Z5186,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z7164,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4332 u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u90 Z1544 90),(R Z5309 u87 87),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2345 u110 110),Z6266,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3158,(R Z7396 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3500,Z7637,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4611 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5564,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z6677,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z322 79),Z3756,Z7782,(R u79 Z322 79)⟩,⟨Z1182,Z5100,Z1182,Z1182⟩,⟨Z2003,Z5741,Z2003,Z2003⟩,⟨(R u117 Z2786 117),Z6972,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4134,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,(R Z5223 u87 87),Z1375,Z1375⟩,⟨Z2214,(R Z5860 u124 124),Z2214,Z2214⟩,⟨(R u121 Z2939 121),Z7221,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4376,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u79 Z1595 79),Z5453,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u48 Z2404 48),(R Z6348 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3245,Z7435,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3572,Z7664,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4682 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z5663 u106 106),Z1871,Z1871⟩,⟨Z2704,(R Z6763 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z367 68),Z3801,Z7825,(R u68 Z367 68)⟩,⟨(R Z1231 u87 87),Z5136,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2029,(R (R Z5765 u106 106) u124 124),Z2029,Z2029⟩,⟨(R u117 Z2834 117),Z7028,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z599,Z4188,Z599,Z599⟩,⟨(R u32 Z1413 32),(R (R Z5258 u87 87) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2234,Z5990,Z2234,Z2234⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7272,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4418,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5478 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u79 Z2446 79),Z6450,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3318,(R Z7467 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,Z7522,(R u1 Z17 1)⟩,⟨(R u90 Z901 90),Z4540,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1762 u106 106),Z5526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3633,Z7702,(R u65 Z202 65)⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨(R u46 Z1935 46),Z5686,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2740 117),Z6836,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3860,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1325 90),(R Z5162 u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2080 u112 112),Z5795,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2901,Z7123,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4242 u87 87) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1500,(R Z5283 u87 87),Z1500,Z1500⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6168 u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R Z3074 u64 64),(R Z7352 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R Z7596 u64 64),(R u65 Z34 65)⟩,⟨(R Z966 u87 87),(R (R Z4579 u106 106) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1805,(R Z5546 u106 106),Z1805,Z1805⟩,⟨Z2635,Z6634,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z263 78),Z3710,(R Z7740 u64 64),(R u78 Z263 78)⟩,⟨Z1128,(R Z5061 u87 87),Z1128,Z1128⟩,⟨(R Z1975 u110 110),(R (R Z5714 u106 106) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2758 53),(R Z6931 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3883,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1346,(R Z5191 u124 124),Z1346,Z1346⟩,⟨(R u46 Z2149 46),Z5831,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2927 57),Z7182,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4350,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1554 32),Z5420,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 (R u46 Z2350 46) 48),Z6298,(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,⟨Z3206,(R Z7410 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3506,Z7643,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4620,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5577,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,(R Z6688 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z339 4),Z3776,(R Z7790 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1190 32),Z5106,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2008,Z5748,Z2008,Z2008⟩,⟨Z2806,(R Z6981 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z566 4),Z4160,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1384,(R Z5231 u87 87),Z1384,Z1384⟩,⟨Z2219,Z5864,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z7237 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4384 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1608 32),Z5463,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2412,Z6370,Z2412,Z2412⟩,⟨Z3258,(R Z7443 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3579,(R Z7672 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4688,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1881 53),(R Z5668 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2715,Z6779,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z377 68),Z3808,(R Z7832 u64 64),(R u68 Z377 68)⟩,⟨Z1235,Z5142,Z1235,Z1235⟩,⟨Z2033,(R Z5775 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2846 117),(R Z7036 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4200 u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5263 u87 87),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2238,Z6038,Z2238,Z2238⟩,⟨(R u57 Z3002 57),Z7280,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4480,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5485 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z6486,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3331,(R Z7473 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R Z7551 u64 64),(R u65 Z22 65)⟩,⟨Z922,Z4548,Z922,Z922⟩,⟨Z1770,Z5530,Z1770,Z1770⟩,⟨Z2582,Z6581,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z212 65),Z3642,Z7720,(R u65 Z212 65)⟩,⟨Z1114,Z4716,Z1114,Z1114⟩,⟨(R u46 Z1942 46),Z5698,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2744 117),Z6845,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z3864,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u90 Z1329 90),Z5168,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u57 Z2086 57),(R Z5808 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2905,(R Z7136 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z684 78),(R Z4247 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1515 32),(R Z5290 u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6206,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,Z7620,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z4583 u106 106),Z970,Z970⟩,⟨Z1815,(R Z5550 u106 106),Z1815,Z1815⟩,⟨Z2649,(R Z6650 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z277,Z3721,Z7756,Z277⟩,⟨Z1141,(R Z5065 u87 87),Z1141,Z1141⟩,⟨Z1982,Z5720,Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z6940,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z538 79),Z3903,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1363,(R (R Z5212 u87 87) u106 106),Z1363,Z1363⟩,⟨Z2189,(R Z5835 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z7191,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4360 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1560 32),Z5430,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2356 46),Z6316,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3211,Z7423,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3531,Z7647,(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R Z4640 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5583,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2678,Z6716,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z346 4),Z3784,Z7809,(R u4 Z346 4)⟩,⟨(R u32 Z1197 32),Z5113,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2016,(R Z5753 u106 106),Z2016,Z2016⟩,⟨(R u53 Z2810 53),Z6996,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4174,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1390,(R Z5247 u87 87),Z1390,Z1390⟩,⟨Z2223,Z5868,Z2223,Z2223⟩,⟨(R u57 Z2947 57),Z7248,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4398,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1614 32),(R Z5468 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2438,Z6406,Z2438,Z2438⟩,⟨Z3263,Z7450,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3593,Z7679,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z4692,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5672,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z6787,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z387,Z3828,Z7840,Z387⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5148 u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u48 Z2045 48),(R Z5779 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2880 u64 64),Z7053,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4214 u87 87) u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1470,(R Z5267 u87 87),Z1470,Z1470⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u57 Z3012 57),(R Z7286 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4500,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2463 48),Z6502,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3341,Z7480,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36260 ok36260)
