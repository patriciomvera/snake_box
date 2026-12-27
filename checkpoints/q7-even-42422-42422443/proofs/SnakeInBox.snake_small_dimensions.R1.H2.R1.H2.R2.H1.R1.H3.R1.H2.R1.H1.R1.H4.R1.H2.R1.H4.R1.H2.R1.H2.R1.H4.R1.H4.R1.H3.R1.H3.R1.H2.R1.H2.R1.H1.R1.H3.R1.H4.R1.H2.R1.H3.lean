import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s25718 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 12282306727) (lf 9371783757939645825076) (lf 12282306727) (lf 12282306727)) (node (lf 14564270277) (lf 6789077440436839301140) (lf 14564270277) (lf 14564270277)) (lf 1958125)) (node (node (lf 10403029131) (lf 1008900883591462956) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 1080963974181027894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1153025968546758682) (lf 1712209) (lf 1712209)) (lf 9445818463007429755056)) (node (node (lf 3556974613) (lf 1144016568389681159) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 8486484171881704013902) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004269683425430) (lf 972880885953790008) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 9445872513900345131196)) (node (node (lf 12684894349) (lf 1144052852273938437) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 140750239850558) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3277089))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 9298140896832749518900) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1153018271562596372) (lf 13893198019) (lf 13893198019)) (lf 7315497005)) (node (node (lf 13758505101) (lf 837768495797583924) (lf 13758505101) (lf 13758505101)) (node (lf 1071961176731369614) (lf 8855364999165921312826) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 972880884343177248) (lf 123709085573321) (lf 123709085573321)) (lf 2056439)) (node (node (lf 1677910037) (lf 981897977524863054) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 8855446081551400173658) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 140750643232836) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304359002337)) (node (node (lf 10403111055) (lf 819749698234925100) (lf 10403111055) (lf 10403111055)) (node (lf 4228259873) (lf 7674566187574735667212) (lf 4228259873) (lf 4228259873)) (lf 16443580613) (lf 3506477))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 3959775243) (lf 8043618185729653817398) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 1153049057888632852) (lf 130306155323533) (lf 130306155323533)) (lf 7449927759)) (node (node (lf 5435957263) (lf 837769595174993974) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 1035930176930496570) (lf 132503030833297) (lf 132503030833297)) (node (lf 745555) (lf 1153018272770555942) (lf 745555) (lf 745555)) (lf 2023543)) (node (node (lf 12416458905) (lf 119855693889626) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 1080987063925211232) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 1153043563551637572) (lf 69825498701915) (lf 69825498701915)) (lf 3211529)) (node (node (lf 1318945) (lf 9371873825534146887724) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 1153002877996924942) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1108016365787996326) (lf 3473723))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 11068532859376786292748) (lf 927841586850152502) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644899552838074382) (lf 1153040261929697302) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577312605488510795824)) (node (node (lf 14027202705) (lf 918836587625283642) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 981896877006602316) (lf 12550824099) (lf 12550824099)) (node (lf 14564352199) (lf 972880885416919088) (lf 14564352199) (lf 14564352199)) (lf 13872496543863466033208)) (node (node (lf 12550627467) (lf 1144037459110920197) (lf 12550627467) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 140754333843470) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 14967070927) (lf 3195157)) (node (node (lf 12013854883) (lf 6863008549512073887796) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 846777894545326094) (lf 1646665) (lf 1646665)) (lf 132506789404841) (lf 3260743)))) (node (node (node (node (lf 286731) (lf 3244383) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 9298077846437966217268) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143177) (lf 6789095454835348815892) (lf 15638143177) (lf 15638143177)) (lf 2056431)) (node (node (lf 13624270987) (lf 94566053412869) (lf 13624270987) (lf 13624270987)) (node (lf 12819243175) (lf 1144014369366933558) (lf 12819243175) (lf 12819243175)) (node (lf 44535523155985) (lf 1153011675298037792) (lf 44535523155985) (lf 44535523155985)) (lf 1007735)) (node (node (lf 810731505810817156) (lf 981896877879017548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 9371927887421373104206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967257) (lf 7969849224932702535736) (lf 8120967257) (lf 8120967257)) (lf 2089087)) (node (node (lf 103364831690892) (lf 6715425585324827770924) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823216705591) (lf 140752387334238) (lf 69823216705591) (lf 69823216705591)) (lf 141302345490641) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1008905280631341108) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 7969822183543728963604) (lf 14698504331) (lf 14698504331)) (lf 16175177901)) (node (node (lf 1215980696489771014) (lf 1008905279020367879) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3288703017) (lf 8265123232001670463546) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556937) (lf 8191246169420499304480) (lf 123709085556937) (lf 123709085556937)) (lf 2056371)) (node (node (lf 2214797333) (lf 1080977169327194190) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 1035947769116541018) (lf 100617327796375) (lf 100617327796375)) (node (lf 794715) (lf 140752388063326) (lf 794715) (lf 794715)) (lf 141304291885280)) (node (node (lf 14966546575) (lf 8855274919476792344620) (lf 14966546575) (lf 14966546575)) (node (lf 175926021586976) (lf 1153018271025725452) (lf 175926021586976) (lf 175926021586976)) (lf 134156258181284) (lf 3309873))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 9297996782744185028662) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697804) (lf 7969786155846221561878) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16175194319)) (node (node (lf 3288604689) (lf 981884783385329718) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 9298239979323086733370) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1153025969352065062) (lf 1728707) (lf 1728707)) (lf 8523800679)) (node (node (lf 1269787) (lf 1135026961187028999) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 1144037459111116896) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1576329145255452762) (lf 1153049061244076102) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3326217)) (node (node (lf 1319065) (lf 9298140892434703007788) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1153006176531857422) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3350935))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 8486484158687564480566) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945543) (lf 1153009475872096282) (lf 122609573945543) (lf 122609573945543)) (lf 141303419347153)) (node (node (lf 1812111379) (lf 1008908580172857402) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1008918474770874444) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967054487) (lf 1153029268558086192) (lf 14967054487) (lf 14967054487)) (lf 1040507)) (node (node (lf 14698111123) (lf 1080990363332509798) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 828750299010629664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2089183) (lf 3211543)) (node (node (lf 10773096719422698307588) (lf 8264961099116549947444) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047028807) (lf 8560117990604973473806) (lf 7047028807) (lf 7047028807)) (lf 909421) (lf 3490127)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 8486430114392524308532) (lf 2751782949) (lf 2751782949)) (node (lf 5302214723) (lf 1153009475469443092) (lf 5302214723) (lf 5302214723)) (lf 1663147)) (node (node (lf 1155085) (lf 1135001673023848492) (lf 1155085) (lf 1155085)) (node (lf 16040468623) (lf 8486421110491804434490) (lf 16040468623) (lf 16040468623)) (node (lf 101553310987325458780586000) (lf 7969786161343779700768) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 811091)) (node (node (lf 1252030384833748998) (lf 1080976069681348684) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 34638441930791) (lf 8855473096552094679118) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 7674737348549831868472) (lf 15101272265) (lf 15101272265)) (lf 14093884496544365527102)) (node (node (lf 12819112091) (lf 8486313016404165951532) (lf 12819112091) (lf 12819112091)) (node (lf 1564859) (lf 7674485122781442850828) (lf 1564859) (lf 1564859)) (lf 141302345441441) (lf 3227943))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 9371981916323250487348) (lf 15637749925) (lf 15637749925)) (node (lf 5436448837) (lf 140750106034196) (lf 5436448837) (lf 5436448837)) (lf 16980484301)) (node (node (lf 13892722831) (lf 1080962875541815348) (lf 13892722831) (lf 13892722831)) (node (lf 7583703057) (lf 9298140900131284402234) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 1153040262600785952) (lf 132506252353681) (lf 132506252353681)) (lf 991349)) (node (node (lf 5972959257) (lf 1135020364855738446) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 9298239996915272777818) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1024091) (lf 1153035866567475262) (lf 1024091) (lf 1024091)) (lf 3162371)) (node (node (lf 14966841495) (lf 8043699245025388494892) (lf 14966841495) (lf 14966841495)) (node (lf 4765294659) (lf 1153025967607234572) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3473717))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 1400971) (lf 8486421108292781178934) (lf 1400971) (lf 1400971)) (node (lf 44535523139655) (lf 855787293360242710) (lf 44535523139655) (lf 44535523139655)) (lf 1958119)) (node (node (lf 10805715087) (lf 100063611633671) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 9372080998813587701818) (lf 3959840787) (lf 3959840787)) (node (lf 729171) (lf 7231952435987167510576) (lf 729171) (lf 729171)) (lf 2089207)) (node (node (lf 1270064574753816586) (lf 1035951068658057312) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717040758936) (lf 9372026979807314968678) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101321435) (lf 1153049062854688862) (lf 15101321435) (lf 15101321435)) (lf 3260685)) (node (node (lf 15100813465) (lf 9371954890327439704108) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 8191075022739054264334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755017) (lf 3473729))) (node (node (node (lf 1646761) (lf 819749699107340332) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 9371927874227233570870) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 1153018271965249562) (lf 131405666967695) (lf 131405666967695)) (lf 141303419314353)) (node (node (lf 12013707411) (lf 102262634921991) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 1035940072535146572) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005335) (lf 8191291214212866113584) (lf 14967005335) (lf 14967005335)) (lf 2089211)) (node (node (lf 10805797013) (lf 1135033558995271782) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 140749300523056) (lf 12685107381) (lf 12685107381)) (lf 6510338129) (lf 3326231)) (node (node (lf 12148056227) (lf 9371765743541136310324) (lf 12148056227) (lf 12148056227)) (node (lf 5973352521) (lf 1153029266276384782) (lf 5973352521) (lf 5973352521)) (lf 909411) (lf 3260753)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 8265123228703135580212) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 7231916391796985692180) (lf 13893214411) (lf 13893214411)) (lf 7584194637)) (node (node (lf 9887797121270128132100) (lf 1144008871808172039) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583311) (lf 9371864826031473524794) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 7674674284960909033504) (lf 114912858317001) (lf 114912858317001)) (lf 2023669)) (node (node (lf 12282175639) (lf 1135019265209892940) (lf 12282175639) (lf 12282175639)) (node (lf 34638307581975) (lf 9372026966613175435342) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 1153035866164822072) (lf 6376087579) (lf 6376087579)) (lf 9445881521099733975230)) (node (node (lf 14966595735) (lf 9371756731943835041836) (lf 14966595735) (lf 14966595735)) (node (lf 17114325175) (lf 1153002877862707212) (lf 17114325175) (lf 17114325175)) (lf 1153045214564843680) (lf 3375405))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1135006070466347060) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 1153030366190682132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7584211047)) (node (node (lf 1187857) (lf 1135006071070359604) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 1008908579166224442) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 1153022670682914852) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958517)) (node (node (lf 12416393367) (lf 1008926169741606919) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 9372081016405773746266) (lf 3825655861) (lf 3825655861)) (node (lf 8389402701) (lf 8191291225207982391364) (lf 8389402701) (lf 8389402701)) (lf 3514795)) (node (node (lf 999903581619568790) (lf 8043708252224643252268) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13624729795) (lf 1153035863212032012) (lf 13624729795) (lf 13624729795)) (lf 108203214755541699262988326) (lf 3424567))) (node (node (node (lf 1253511) (lf 3473789) (lf 1253511) (lf 1253511)) (node (lf 26941055131661) (lf 9371864823832450269238) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232104501263) (lf 8191246163922941165590) (lf 52232104501263) (lf 52232104501263)) (lf 1974385)) (node (node (lf 11879456909) (lf 1135007169977434119) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 9298086866831360507980) (lf 12148170899) (lf 12148170899)) (node (lf 729157) (lf 1153022671488221232) (lf 729157) (lf 729157)) (lf 2023607)) (node (node (lf 1269899) (lf 1135030259721961477) (lf 1269899) (lf 1269899)) (node (lf 32439015923739) (lf 1144046255204139120) (lf 32439015923739) (lf 32439015923739)) (lf 15101321423) (lf 3244303)) (node (node (lf 2886000675) (lf 9372026947921477763116) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 846773496498749454) (lf 13893165251) (lf 13893165251)) (lf 13282160193960348811304) (lf 3178821))) (node (node (node (lf 1812045835) (lf 918828891043889196) (lf 1812045835) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 9371954895824997842998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 8560117997202043240474) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9445818464107210014896)) (node (node (lf 12013756563) (lf 1135009369000722439) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 1135019264605880396) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577519767) (lf 1153043562209460272) (lf 16577519767) (lf 16577519767)) (lf 1711436586065756268)) (node (node (lf 12684845205) (lf 138547391594616) (lf 12684845205) (lf 12684845205)) (node (lf 139100905971885) (lf 140749837197368) (lf 139100905971885) (lf 139100905971885)) (lf 53332689952801) (lf 3277083)) (node (node (lf 56628540153895) (lf 8486340042399976734772) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 1153040261392826382) (lf 14027399367) (lf 14027399367)) (lf 811051) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 8043699249423435006004) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 1153003977911222292) (lf 15638012101) (lf 15638012101)) (lf 2056429)) (node (node (lf 11476770955) (lf 1035922481221517356) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 9298239977124063477814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 1153030366593335322) (lf 44535523156041) (lf 44535523156041)) (lf 974965)) (node (node (lf 10182836929063844724740) (lf 1144016568994218042) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 8855419053356566134862) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568620961942) (lf 999902483718062136) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1153060609606975676)) (node (node (lf 12684796045) (lf 1144052852743716988) (lf 12684796045) (lf 12684796045)) (node (lf 4228341815) (lf 140754334236734) (lf 4228341815) (lf 4228341815)) (lf 123710025179345) (lf 3326241))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9371927873127721943092) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 7010591491709087449108) (lf 14698537163) (lf 14698537163)) (lf 1974509)) (node (node (lf 13758734477) (lf 981883683873701940) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176731336846) (lf 927843785873408058) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595529) (lf 140750106132512) (lf 132505178595529) (lf 132505178595529)) (lf 2023635)) (node (node (lf 2214797335) (lf 1008919575289135182) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957927) (lf 1008926171352268890) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331803290) (lf 140750777450566) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304358904033)) (node (node (lf 12819062935) (lf 9297978762848117375020) (lf 12819062935) (lf 12819062935)) (node (lf 3825606689) (lf 1153009474932572172) (lf 3825606689) (lf 3825606689)) (lf 15637979301) (lf 3522861))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 10994520700901422022666) (lf 8264979114614571089974) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062963875027697860) (lf 1153009475603660822) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8523735119)) (node (node (lf 2214731789) (lf 837769595309211702) (lf 2214731789) (lf 2214731789)) (node (lf 1080961228892078224) (lf 9298194943326812946490) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586627) (lf 846777896155938854) (lf 6107586627) (lf 6107586627)) (lf 8523817079)) (node (node (lf 14563942553) (lf 119855828107354) (lf 14563942553) (lf 14563942553)) (node (lf 8120639529) (lf 9298240000213807661152) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701903) (lf 1153035867104346182) (lf 69825498701903) (lf 69825498701903)) (lf 3227913)) (node (node (lf 6509830169) (lf 8265123224305089069100) (lf 6509830169) (lf 6509830169)) (node (lf 13758931139) (lf 8191029986742780477454) (lf 13758931139) (lf 13758931139)) (lf 1071984270166769830) (lf 3506491))) (node (node (node (lf 1384581) (lf 3408255) (lf 1384581) (lf 1384581)) (node (lf 11068532857727317475340) (lf 9298086854736732602422) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300615) (lf 1153043560464629782) (lf 114912858300615) (lf 114912858300615)) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850316) (lf 927843786880041018) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 9298140910026889052236) (lf 12550824083) (lf 12550824083)) (node (lf 14564352151) (lf 140750106263600) (lf 14564352151) (lf 14564352151)) (lf 13872496543862660726840)) (node (node (lf 14698111115) (lf 1144037459580928096) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 140754333892628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 17114587355) (lf 3227925)) (node (node (lf 801734203301724323) (lf 7527091336166825705524) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 4899528773) (lf 7305739393590442262542) (lf 4899528773) (lf 4899528773)) (lf 16175145161) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3277151) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 9371864822732938641460) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1153006176934510612) (lf 1663051) (lf 1663051)) (lf 1958091)) (node (node (lf 11476885643) (lf 94566926450732) (lf 11476885643) (lf 11476885643)) (node (lf 11879637135) (lf 9372080996614564446262) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 6789194540624220913696) (lf 62128917192783) (lf 62128917192783)) (lf 974947)) (node (node (lf 1237015) (lf 981896874993221639) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1008919574282502222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 1153025970560024632) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529118)) (node (node (lf 103364831641740) (lf 6862999537914772619308) (lf 103364831641740) (lf 103364831641740)) (node (lf 1432213954964701238) (lf 140754334498910) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 123710025113761) (lf 3260709))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 9298167918430513791028) (lf 15637749927) (lf 15637749927)) (node (lf 8043708269824413548682) (lf 8191183112428646236180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2072813)) (node (node (lf 9961593089371192508422) (lf 1008905281637974068) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 8486484160886587736122) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579145) (lf 1153030366995988512) (lf 132505178579145) (lf 132505178579145)) (lf 1728691)) (node (node (lf 3825410069) (lf 113258758340686) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 9298194960918998990938) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510305357) (lf 140753059151976) (lf 6510305357) (lf 6510305357)) (lf 1157564759124345056)) (node (node (lf 14966841499) (lf 837764096744439852) (lf 14966841499) (lf 14966841499)) (node (lf 1441185969377509408) (lf 7231952416195958210572) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 129757942939812) (lf 3375413))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 9371783759039157452854) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 1153018271696814102) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1974511)) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 9372026955618059157562) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1153030367398641702) (lf 1728659) (lf 1728659)) (lf 8523800631)) (node (node (lf 50031738707987) (lf 1135026961925505114) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717040857256) (lf 9372081019704308629600) (lf 101717040857256) (lf 101717040857256)) (node (lf 12913288357932669026382) (lf 1153040265822011472) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3178765)) (node (node (lf 1319057) (lf 9371927868729675431980) (lf 1319057) (lf 1319057)) (node (lf 56630151028807) (lf 6493974567954688507918) (lf 56630151028807) (lf 56630151028807)) (lf 66528037642343) (lf 3375425))) (node (node (node (lf 1646737) (lf 3539327) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 8855419040162426601526) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 6789194537325686030362) (lf 114912858267791) (lf 114912858267791)) (lf 141303419347121)) (node (node (lf 1812127763) (lf 1080966174210916410) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 9298167931624653324364) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667271) (lf 8191246178216592326704) (lf 16577667271) (lf 16577667271)) (lf 1007707)) (node (node (lf 12550627467) (lf 1080990361923141639) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 140748226584608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 17114587343) (lf 3227927)) (node (node (lf 10773132748219717271556) (lf 8486322028001467220020) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416069) (lf 1153022669206519822) (lf 5436416069) (lf 5436416069)) (lf 893027) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 927840487338524724) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 6789149498030877360148) (lf 6107553867) (lf 6107553867)) (lf 1126030764565676202)) (node (node (lf 42334217707533) (lf 1135001673158066220) (lf 42334217707533) (lf 42334217707533)) (node (lf 11476983951) (lf 8855355991966666555450) (lf 11476983951) (lf 11476983951)) (node (lf 101553901283135817486237712) (lf 1153018272367902752) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 811059)) (node (node (lf 1252030384766599174) (lf 112159112495180) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 34638441930775) (lf 9298194954321929224270) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272217) (lf 8191246182614638837816) (lf 15101272217) (lf 15101272217)) (lf 141304358756543)) (node (node (lf 14966595739) (lf 8855247897879028072492) (lf 14966595739) (lf 14966595739)) (node (lf 17114325179) (lf 1152999579327774732) (lf 17114325179) (lf 17114325179)) (lf 141302345375905) (lf 3309863))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1080962874669400116) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 1153025968144105492) (lf 44535388872717) (lf 44535388872717)) (lf 16980484269)) (node (node (lf 1171595) (lf 98964972961844) (lf 1171595) (lf 1171595)) (node (lf 11216124826914660876304) (lf 9371927876426256826426) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966728) (lf 1153043561135718432) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121131061)) (node (node (lf 5973155865) (lf 1144027564110495822) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 9372026973210245202010) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389353549) (lf 1153040264614051902) (lf 8389353549) (lf 8389353549)) (lf 3195139)) (node (node (lf 14966841487) (lf 918828890037256236) (lf 14966841487) (lf 14966841487)) (node (lf 13356277955) (lf 8191237151226128269324) (lf 13356277955) (lf 13356277955)) (lf 57731273252903) (lf 3522869))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 8855355989767643299894) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 140750106050582) (lf 52232238784583) (lf 52232238784583)) (lf 17114718415)) (node (node (lf 11879456911) (lf 100064618807350) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 8043708269816829296716) (lf 12282405043) (lf 12282405043)) (node (lf 5973368853) (lf 7969822198936891752496) (lf 5973368853) (lf 5973368853)) (lf 17114783927)) (node (node (lf 1270064576834265106) (lf 1080987064931844192) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101716906541208) (lf 1135033558257041510) (lf 101716906541208) (lf 101716906541208)) (lf 15101321423) (lf 3326221)) (node (node (lf 15100813457) (lf 1035922480349102124) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106405347334) (lf 1153009475066789902) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 66527500754985) (lf 3506497))) (node (node (node (lf 7379454317793767374980) (lf 819749699241558060) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 8855446061760190873654) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 846777895350632474) (lf 122609439662223) (lf 122609439662223)) (lf 132506789224625)) (node (node (lf 14161191059) (lf 102263642062906) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741415444) (lf 9371981929517390020684) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14161600663) (lf 1153035865627951152) (lf 14161600663) (lf 14161600663)) (lf 2056411)) (node (node (lf 10805797005) (lf 1135039056553410672) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 140754334122032) (lf 12685107373) (lf 12685107373)) (lf 6510338081) (lf 3162395)) (node (node (lf 12148121765) (lf 7600896326860307644468) (lf 12148121765) (lf 12148121765)) (node (lf 7047094345) (lf 1153030365788028942) (lf 7047094345) (lf 7047094345)) (lf 909387) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 8486484157588052852788) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 7674638249566820237332) (lf 13758980291) (lf 13758980291)) (lf 7584194605)) (node (node (lf 9887797121270329483268) (lf 1144008872412823596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 855780697633505422) (lf 8043708259921224646714) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573325) (lf 8191183119025716002848) (lf 123709085573325) (lf 123709085573325)) (lf 2056437)) (node (node (lf 1237139) (lf 1135019265344110668) (lf 1237139) (lf 1237139)) (node (lf 65424633159703) (lf 1135020364117508174) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 1153040264211398712) (lf 52232909905947) (lf 52232909905947)) (lf 9445881521099197104318)) (node (node (lf 12819112079) (lf 6863008545114027376684) (lf 12819112079) (lf 12819112079)) (node (lf 2089151) (lf 1153003977374351372) (lf 2089151) (lf 2089151)) (lf 9445746397715736690848) (lf 3391789))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 1144013269855305780) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082885) (lf 1153035863748902932) (lf 114912724082885) (lf 114912724082885)) (lf 8523751535)) (node (node (lf 1140973581) (lf 1135006071204577332) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 9298167921729048674362) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906933904) (lf 140750106165284) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2072821)) (node (node (lf 14563877015) (lf 1008926172358901850) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 1035951067651424352) (lf 66524279136309) (lf 66524279136309)) (node (lf 1024077) (lf 1153035866970128452) (lf 1024077) (lf 1024077)) (lf 3547567)) (node (node (lf 999903581619568782) (lf 8265069181109560524844) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 14161633475) (lf 1153040261258608652) (lf 14161633475) (lf 14161633475)) (lf 108203214782563297027211302) (lf 3359035))) (node (node (node (lf 1384583) (lf 3506557) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 8043708257722201391158) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 1153030366324899862) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129454063665)) (node (node (lf 14026940557) (lf 1135007170716205110) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 9371873843126332932172) (lf 12550856883) (lf 12550856883)) (node (lf 729109) (lf 855787295105073200) (lf 729109) (lf 729109)) (lf 66527500640313)) (node (node (lf 1532059) (lf 1135030260326170720) (lf 1532059) (lf 1532059)) (node (lf 11585104751532957909034) (lf 9372081028500401651824) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 17114603743) (lf 3260687)) (node (node (lf 11208532131) (lf 1135001672419835948) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 7674638246268285353998) (lf 15503777987) (lf 15503777987)) (lf 16175145191) (lf 3227973))) (node (node (node (lf 1812062219) (lf 927836090298646572) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 8855473083357955145782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 1153022670011826202) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8892402629997261095088)) (node (node (lf 14161240211) (lf 1135009369739460666) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1144026463994839116) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568621060294) (lf 1153049059767681072) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 141304224719037)) (node (node (lf 12684845197) (lf 138547525812344) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 140749837393976) (lf 16980091061) (lf 16980091061)) (lf 6510288977) (lf 3178785)) (node (node (lf 10846928731713944436742) (lf 8855274923874838855732) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564270279) (lf 1153043559927758862) (lf 14564270279) (lf 14564270279)) (lf 1007659) (lf 3342681))))) (node (node (node (node (node (lf 90119) (lf 3162463) (lf 90119) (lf 90119)) (node (lf 12282290339) (lf 8265060178308352278580) (lf 12282290339) (lf 12282290339)) (node (lf 14564335817) (lf 5903651739295679725588) (lf 14564335817) (lf 14564335817)) (lf 1941707)) (node (node (lf 13624254603) (lf 1035922481355735084) (lf 13624254603) (lf 13624254603)) (node (lf 12819243179) (lf 9372026953419035902006) (lf 12819243179) (lf 12819243179)) (node (lf 53331750412365) (lf 1153035864151556122) (lf 53331750412365) (lf 53331750412365)) (lf 958547)) (node (node (lf 12147925139) (lf 927853682484691020) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 981897976518230094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568218308758) (lf 1044938479991849016) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1153060609606910140)) (node (node (lf 87971266199692) (lf 1144052852273938439) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341883) (lf 140754334302278) (lf 8523341883) (lf 8523341883)) (lf 141302345490649) (lf 3178789))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 8486511179185817124916) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 7231952420594004721684) (lf 13893197963) (lf 13893197963)) (lf 16980517101)) (node (node (lf 7527046280383705464964) (lf 1008905279020367877) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176328683662) (lf 9298086856935755857978) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353743) (lf 1153025968949411872) (lf 132506252353743) (lf 132506252353743)) (lf 2023603)) (node (node (lf 3825410071) (lf 1035941173053407310) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 9298167939321234718810) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020317460381850) (lf 140751448539216) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304224686305)) (node (node (lf 14966546583) (lf 9371765739143089799212) (lf 14966546583) (lf 14966546583)) (node (lf 175926021652528) (lf 6789194529629104635916) (lf 175926021652528) (lf 175926021652528)) (lf 16443285669) (lf 3244337))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 1417387) (lf 8855274924974350483510) (lf 1417387) (lf 1417387)) (node (lf 936861435992506508) (lf 846767999477399574) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175194343)) (node (node (lf 3288473613) (lf 918834388602028086) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 9371981919621785370682) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 855787294433984550) (lf 6107586579) (lf 6107586579)) (lf 8121147495)) (node (node (lf 14564139161) (lf 1135026961187028997) (lf 14564139161) (lf 14564139161)) (node (lf 8120639513) (lf 9372026976508780085344) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451407) (lf 1153040265150922822) (lf 69825364451407) (lf 69825364451407)) (lf 3260681)) (node (node (lf 6509830161) (lf 8855419034664868462636) (lf 6509830161) (lf 6509830161)) (node (lf 13758963909) (lf 1153003977508569102) (lf 13758963909) (lf 13758963909)) (lf 1108013067185733798) (lf 3522875))) (node (node (node (lf 1646725) (lf 3441023) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786243596) (lf 9371873831031705026614) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122609573945547) (lf 6789122479731647971354) (lf 122609573945547) (lf 122609573945547)) (lf 141303419363561)) (node (node (lf 1204243) (lf 981886982408585274) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 9371927886321861476428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967054535) (lf 8191210149419573297200) (lf 14967054535) (lf 14967054535)) (lf 13872496542763149099064)) (node (node (lf 14698373275) (lf 1144037459110920199) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559979) (lf 828744801452490774) (lf 105016045559979) (lf 105016045559979)) (lf 17114587343) (lf 3277077)) (node (node (lf 1351717) (lf 7600878312461798129716) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 7674674275065304383502) (lf 5436416071) (lf 5436416071)) (lf 16175145129) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 8043708256622689763380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 6493974571253223391252) (lf 5302231115) (lf 5302231115)) (lf 1958059)) (node (node (lf 13624369291) (lf 94566053412871) (lf 13624369291) (lf 13624369291)) (node (lf 12819243151) (lf 8043699252721969889338) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434513) (lf 846773497706709024) (lf 62127843434513) (lf 62127843434513)) (lf 974931)) (node (node (lf 10256632912558071889926) (lf 981896878013235276) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424645268) (lf 9298167932724164952142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901657) (lf 7969876246530466807864) (lf 8120901657) (lf 8120901657)) (lf 14093884496544902529086)) (node (node (lf 10805797015) (lf 8043591158634331406380) (lf 10805797015) (lf 10805797015)) (node (lf 12819325111) (lf 140754334580840) (lf 12819325111) (lf 12819325111)) (lf 141302345441489) (lf 3309861))) (node (node (node (lf 106501) (lf 3408241) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9371954894725486215220) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 8560117993903508357140) (lf 1679437) (lf 1679437)) (lf 1941709)) (node (node (lf 1216014781417381894) (lf 1035926879268028468) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 7583703085) (lf 8855419042361449857082) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 8191291205416773091360) (lf 132506252353741) (lf 132506252353741)) (lf 1126035163149123762)) (node (node (lf 5972893717) (lf 1135020364721520718) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 9371981937213971415130) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402715) (lf 1153029269497610302) (lf 8389402715) (lf 8389402715)) (lf 141304291786976)) (node (node (lf 12819030159) (lf 9297996777246626889772) (lf 12819030159) (lf 12819030159)) (node (lf 175925618933792) (lf 1153022669072302092) (lf 175925618933792) (lf 175925618933792)) (lf 134155989450916) (lf 3391797))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 1400995) (lf 7600977392753112088630) (lf 1400995) (lf 1400995)) (node (lf 1062963875027648652) (lf 846777895082197014) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114718439)) (node (node (lf 5436219409) (lf 1080963975053443126) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 1135009369001230394) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 1153035864956862502) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 50031738707979) (lf 1144034161046044762) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717040857240) (lf 1080990362460094566) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101321435) (lf 1153043564356943952) (lf 15101321435) (lf 15101321435)) (lf 3195149)) (node (node (lf 1843361) (lf 1008900882584829996) (lf 1843361) (lf 1843361)) (node (lf 56630151012419) (lf 6789122473134578204686) (lf 56630151012419) (lf 56630151012419)) (lf 62129454243913) (lf 3408193))) (node (node (node (lf 1384601) (lf 8926461959) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 981884782378696758) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606508239) (lf 7010555466210603302938) (lf 131406606508239) (lf 131406606508239)) (lf 132507057660081)) (node (node (lf 10134659219) (lf 102262634921989) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 9371954907919625748556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564253847) (lf 1153030368069730352) (lf 14564253847) (lf 14564253847)) (lf 1007675)) (node (node (lf 14698111115) (lf 126452763656294) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 140754334040102) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1843297) (lf 3277079)) (node (node (lf 99517413499043) (lf 8855256909476329340980) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 140750105985038) (lf 5973286981) (lf 5973286981)) (lf 1007725) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 9298086853637220974644) (lf 3825541159) (lf 3825541159)) (node (lf 5302214667) (lf 6789194534027151147028) (lf 5302214667) (lf 5302214667)) (lf 1941613)) (node (node (lf 9887652990688889487364) (lf 1144008871808172037) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819193999) (lf 918836586618650682) (lf 12819193999) (lf 12819193999)) (node (lf 101553901350691461298454544) (lf 846777895753285664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 679987)) (node (node (lf 12282175639) (lf 112158239719431) (lf 12282175639) (lf 12282175639)) (node (lf 31339772698647) (lf 1080977168320561230) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866572952) (lf 1153030368606601272) (lf 123159866572952) (lf 123159866572952)) (lf 9445881521099734106334)) (node (node (lf 10805764239) (lf 810742498980167724) (lf 10805764239) (lf 10805764239)) (node (lf 1564855) (lf 6493920523659648335884) (lf 1564855) (lf 1564855)) (lf 1013431976446263456) (lf 3326247))) (node (node (node (lf 1155205) (lf 3539313) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 9298239976024551850036) (lf 15637815465) (lf 15637815465)) (node (lf 5436448781) (lf 8191237155624174780436) (lf 5436448781) (lf 5436448781)) (lf 15906480301)) (node (node (lf 13892706443) (lf 98964099989511) (lf 13892706443) (lf 13892706443)) (node (lf 11879686313) (lf 8486511182484352008250) (lf 11879686313) (lf 11879686313)) (node (lf 8265082710607389065360) (lf 1153018272636338212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1024117)) (node (node (lf 10268893333) (lf 1008926169741606917) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1135026961187274842) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794701) (lf 1153043563148984382) (lf 794701) (lf 794701)) (lf 3293443)) (node (node (lf 855771900466610318) (lf 9298077842039919706156) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624713411) (lf 1153029266142167052) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918) (lf 3359031))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 918834387595395126) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1153025968278323222) (lf 44535523106831) (lf 44535523106831)) (lf 2089199)) (node (node (lf 14026940559) (lf 1135007169977434117) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 8265069198701746569292) (lf 12550840499) (lf 12550840499)) (node (lf 679957) (lf 8191183127821809025072) (lf 679957) (lf 679957)) (lf 2023655)) (node (node (lf 1270064576834265098) (lf 123154228772960) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1531963) (lf 9372081023002843512934) (lf 1531963) (lf 1531963)) (lf 17114603743) (lf 3162383)) (node (node (lf 1335331) (lf 9371981911925203976236) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 1153011674090078222) (lf 13893181639) (lf 13893181639)) (lf 66528037642313) (lf 3522881))) (node (node (node (lf 1138699) (lf 837764097751072812) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1008906380142968886) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 7674674281662374150170) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419117745)) (node (node (lf 12013723795) (lf 1135009369000722437) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1080976068808933452) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966907031) (lf 8560262124484747264048) (lf 14966907031) (lf 14966907031)) (lf 2056379)) (node (node (lf 12684894363) (lf 1144046255673950320) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 972878681226281016) (lf 16980091067) (lf 16980091067)) (lf 53332690018385) (lf 3195163)) (node (node (lf 6641602578041397330052) (lf 8043618184630142189620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 8191291195521168441358) (lf 7047159881) (lf 7047159881)) (lf 909355) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 8855419039062914973748) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 7969786154746709934100) (lf 14698520779) (lf 14698520779)) (lf 8389501005)) (node (node (lf 13758472331) (lf 819754097153851444) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176731369638) (lf 8265069188806141919290) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178595533) (lf 1153022670414479392) (lf 132505178595533) (lf 132505178595533)) (lf 2007251)) (node (node (lf 1499287) (lf 1144026464464650316) (lf 1499287) (lf 1499287)) (node (lf 93696104730989123407855654) (lf 1144027563506466894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 1153043562746331192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9408965512754617893054)) (node (node (lf 14966595727) (lf 8043600165833586163756) (lf 14966595727) (lf 14966595727)) (node (lf 4228325425) (lf 6493947545257412608012) (lf 4228325425) (lf 4228325425)) (lf 1153045214162190496) (lf 3440941))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 3020251147) (lf 9372080995515052818484) (lf 3020251147) (lf 3020251147)) (node (lf 114912724082829) (lf 1153040261795479572) (lf 114912724082829) (lf 114912724082829)) (lf 7584211023)) (node (node (lf 2214731791) (lf 1144013270325116980) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 9371954898024021098554) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1153025969217847332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16980549813)) (node (node (lf 12416393365) (lf 1035947770123173978) (lf 12416393365) (lf 12416393365)) (node (lf 8120639543) (lf 9298194964217533874272) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 8191327254005001420868) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 999903581619536014) (lf 927836089292013612) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 945866985711370435) (lf 1153043559793541132) (lf 945866985711370435) (lf 945866985711370435)) (lf 128108608413863) (lf 3391803))) (node (node (node (lf 1646727) (lf 3539325) (lf 1646727) (lf 1646727)) (node (lf 11068262641749675245580) (lf 8265069186607118663734) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364581849158054887438) (lf 8191291199919214952470) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 13577312605488510992464)) (node (node (lf 11879587985) (lf 1144014369836744758) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8265123241897275113548) (lf 12282388643) (lf 12282388643)) (node (lf 5973254165) (lf 891816092124102704) (lf 5973254165) (lf 5973254165)) (lf 13872496543863466164312)) (node (node (lf 1794203) (lf 1135030259721961479) (lf 1794203) (lf 1794203)) (node (lf 11585104751532957909018) (lf 1144052852273938552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 14967070927) (lf 3326223)) (node (node (lf 11476967587) (lf 1144008871808794668) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 8191147080333092323342) (lf 15503843527) (lf 15503843527)) (lf 15638257865) (lf 3162439))) (node (node (node (lf 2885804043) (lf 981879285827190828) (lf 2885804043) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 9298194941127789690934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 855787293628678170) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 1144016568389681157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 9372081008709192351820) (lf 134702859493557) (lf 134702859493557)) (node (lf 999917878626533526) (lf 855787295641944120) (lf 999917878626533526) (lf 999917878626533526)) (lf 141304224653501)) (node (node (lf 10805747853) (lf 139646903238776) (lf 10805747853) (lf 10805747853)) (node (lf 16980091053) (lf 140754334187576) (lf 16980091053) (lf 16980091053)) (lf 6510288929) (lf 3211553)) (node (node (lf 10847144904496058220550) (lf 837768494790950964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 1153049057485979662) (lf 15638012103) (lf 15638012103)) (lf 614443) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3211615) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 918833288083767348) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 6493947549655459119124) (lf 15638077641) (lf 15638077641)) (lf 1941675)) (node (node (lf 10403045515) (lf 1080958477495304236) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 1135007169977974838) (lf 11879669903) (lf 11879669903)) (node (lf 62127843434573) (lf 1153040262198132762) (lf 62127843434573) (lf 62127843434573)) (lf 958515)) (node (node (lf 12147957909) (lf 981896874993221637) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 9298140911126400680014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 140750106329144) (lf 1777753) (lf 1777753)) (lf 1139548161054703804)) (node (node (lf 103364831690900) (lf 1144052852877934716) (lf 103364831690900) (lf 103364831690900)) (node (lf 8523341879) (lf 140751447810128) (lf 8523341879) (lf 8523341879)) (lf 123710025179297) (lf 3195173))) (node (node (node (lf 1597603) (lf 3539307) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 8855446060660679245876) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 7674674278363839266836) (lf 14698504387) (lf 14698504387)) (lf 16175177933)) (node (node (lf 1171471) (lf 1008905281503756340) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9371873833230728282170) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 1153029267484344352) (lf 123709085573265) (lf 123709085573265)) (lf 2056403)) (node (node (lf 5972893719) (lf 1080977169192976462) (lf 5972893719) (lf 5972893719)) (node (lf 101717107859607) (lf 9371954915616207143002) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 140751985410136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304291885296)) (node (node (lf 12819062927) (lf 8043618180232095678508) (lf 12819062927) (lf 12819062927)) (node (lf 175926021652512) (lf 7969786150348663422988) (lf 175926021652512) (lf 175926021652512)) (lf 134156258181316) (lf 3260721))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 837769594302578742) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 6789194535126662774806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114734831)) (node (node (lf 5435957261) (lf 927841587856785462) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1080966173204283450) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 140750106181670) (lf 1794259) (lf 1794259)) (lf 8121147447)) (node (node (lf 7969822190145161576596) (lf 1135026961791287386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107974297) (lf 1135030259722158176) (lf 101717107974297) (lf 101717107974297)) (node (lf 1576312652513886286) (lf 1153043563685855302) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3293449)) (node (node (lf 1297089471455625232) (lf 981879284820557868) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 918844288368394372) (lf 6789095451536813932558) (lf 918844288368394372) (lf 918844288368394372)) (lf 1108016365720617126) (lf 3211583))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 8265123229802647207990) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 846764701210902554) (lf 114912858300559) (lf 114912858300559)) (lf 132507057856721)) (node (node (lf 1543675923) (lf 1008908580038639674) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8486511192379956658252) (lf 1482805) (lf 1482805)) (node (lf 16577716441) (lf 1153025970023153712) (lf 16577716441) (lf 16577716441)) (lf 1024123)) (node (node (lf 12550627475) (lf 1144037459715145824) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 140754333909014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1827023) (lf 3162391)) (node (node (lf 29140078370853) (lf 8043600170231632674868) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 8191183109130111352846) (lf 5973286983) (lf 5973286983)) (lf 1080992019110232232) (lf 3457359)))) (node (node (node (node (lf 548883) (lf 3342687) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 8265069185507607035956) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 846764700808249364) (lf 6107537483) (lf 6107537483)) (lf 2056395)) (node (node (lf 7453250302387237781643) (lf 94567060668460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583345) (lf 8265060181606887161914) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192781) (lf 7674638256163890004000) (lf 62128917192781) (lf 62128917192781)) (lf 974899)) (node (node (lf 1252013892092182534) (lf 1008918475777507404) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1499191) (lf 9371954909019137376334) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987383320) (lf 1153029269094957112) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 14093884496544902398014)) (node (node (lf 10805797007) (lf 8264952087519248678956) (lf 10805797007) (lf 10805797007)) (node (lf 12819325111) (lf 5903597691702104670220) (lf 12819325111) (lf 12819325111)) (lf 123709622460577) (lf 3162407))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 8855473082258443518004) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 1153022669609173012) (lf 44535388921869) (lf 44535388921869)) (lf 1941677)) (node (node (lf 1187983) (lf 1035926879402246196) (lf 1187983) (lf 1187983)) (node (lf 7583703081) (lf 981886981401952314) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556881) (lf 1153035864554209312) (lf 123709085556881) (lf 123709085556881)) (lf 8389599349)) (node (node (lf 3825475609) (lf 1135020364117164039) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 1080983765390327898) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745549) (lf 1153030369009254462) (lf 745549) (lf 745549)) (lf 141304157569248)) (node (node (lf 14966513807) (lf 9371783753541599313964) (lf 14966513807) (lf 14966513807)) (node (lf 1597507) (lf 140750105968652) (lf 1597507) (lf 1597507)) (lf 134156257886372) (lf 3424565))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 1532075) (lf 8043699250522946633782) (lf 1532075) (lf 1532075)) (node (lf 1695823) (lf 1153022669743390742) (lf 1695823) (lf 1695823)) (lf 16040911055)) (node (node (lf 9731956877) (lf 100064484589622) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 1144016568390189114) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 846777896827027504) (lf 14698569875) (lf 14698569875)) (lf 17114783975)) (node (node (lf 1270046982567772170) (lf 1144034161180262490) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 833265998702641304) (lf 9298240003512342544486) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025195727) (lf 1153043564893814872) (lf 123710025195727) (lf 123710025195727)) (lf 3244301)) (node (node (lf 15100813465) (lf 9298167914032467279916) (lf 15100813465) (lf 15100813465)) (node (lf 12027628456416746422278) (lf 7674566188674247294990) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 62129454243881) (lf 3440961))) (node (node (node (lf 1646745) (lf 810742499852582956) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 9298140897932261146678) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945487) (lf 7969786158045244817434) (lf 122609573945487) (lf 122609573945487)) (lf 141303419314385)) (node (node (lf 10403094675) (lf 102263507845178) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 8855473095452583051340) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16577667223) (lf 7969930285327948841008) (lf 16577667223) (lf 16577667223)) (lf 2072827)) (node (node (lf 14698373275) (lf 126452897874022) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 140749300326448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6510338137) (lf 3293463)) (node (node (lf 11611185315) (lf 9297978767246163886132) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 1153025967741452302) (lf 7047028805) (lf 7047028805)) (lf 892971) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 9371873829932193398836) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 846773496901402644) (lf 6107521035) (lf 6107521035)) (lf 8389533805)) (node (node (lf 9887797105876965343236) (lf 1144008872278605868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819161231) (lf 9298077849736501100602) (lf 12819161231) (lf 12819161231)) (node (lf 101553901350691461164236816) (lf 7231952427191074488352) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 111830139851395718072385586)) (node (node (lf 1253527) (lf 112159246712908) (lf 1253527) (lf 1253527)) (node (lf 34638307680295) (lf 9298239990318203011150) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 8191291218610912624696) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302)) (node (node (lf 12819112087) (lf 9297969755648862617644) (lf 12819112087) (lf 12819112087)) (node (lf 17114325175) (lf 8191020978444014092300) (lf 17114325175) (lf 17114325175)) (lf 1153045214564909216) (lf 3244331))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 9372026952319524274228) (lf 15637881001) (lf 15637881001)) (node (lf 5167947789) (lf 1153029266679037972) (lf 5167947789) (lf 5167947789)) (lf 1957999)) (node (node (lf 1695887) (lf 98965107179572) (lf 1695887) (lf 1695887)) (node (lf 11879686289) (lf 8855446063959214129210) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 7231952429390097743908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389566517)) (node (node (lf 10805780631) (lf 1008926172224684122) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 1144034160576233562) (lf 1515577) (lf 1515577)) (node (lf 1024097) (lf 7969930296323065118788) (lf 1024097) (lf 1024097)) (lf 3416479)) (node (node (lf 999887088542466190) (lf 9371864818334892130348) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14161584323) (lf 1153030365653811212) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886) (lf 3408183))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 9298077847537477845046) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 1153029266813255702) (lf 52232238784527) (lf 52232238784527)) (lf 1958095)) (node (node (lf 10805715085) (lf 1135007170581987382) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 927853681478058060) (lf 12148170915) (lf 12148170915)) (node (lf 5570600981) (lf 8560118009296671146032) (lf 5570600981) (lf 5570600981)) (lf 16577781943)) (node (node (lf 1269907) (lf 123154362990688) (lf 1269907) (lf 1269907)) (node (lf 34638576115755) (lf 1135039055815180400) (lf 34638576115755) (lf 34638576115755)) (lf 1843423) (lf 3211535)) (node (node (lf 2617548835) (lf 1080958476622889004) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 1153012773601722382) (lf 15503794375) (lf 15503794375)) (lf 66528037642281) (lf 3547567))) (node (node (node (lf 1006739467) (lf 918828890909671468) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 9298167919530025418806) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 8191183115727181119514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445818464107210014928)) (node (node (lf 14161207443) (lf 1135009369605242938) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 9372026965513663807564) (lf 103915996995749) (lf 103915996995749)) (node (lf 16577716375) (lf 1153040263674527792) (lf 16577716375) (lf 16577716375)) (lf 2072701)) (node (node (lf 10403094669) (lf 1144046255808168048) (lf 10403094669) (lf 10403094669)) (node (lf 12685058221) (lf 972878682836893752) (lf 12685058221) (lf 12685058221)) (lf 53332690018337) (lf 3244315)) (node (node (lf 1368103) (lf 8264979113515059462196) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1153035863346249742) (lf 13490512069) (lf 13490512069)) (lf 811083) (lf 3227993)))) (node (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 981883682867068980) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 8560081965106489327636) (lf 13758980235) (lf 13758980235)) (lf 8389500973)) (node (node (lf 11611021453) (lf 819754097288069172) (lf 11611021453) (lf 11611021453)) (node (lf 1071953479747289230) (lf 8486430117691059191866) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858316945) (lf 855787294031331360) (lf 114912858316945) (lf 114912858316945)) (lf 2007219)) (node (node (lf 1253401) (lf 1144026464598868044) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 9372081009808703979598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 140750240579646) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304359002353)) (node (node (lf 14966841505) (lf 8264961094718503436332) (lf 14966841505) (lf 14966841505)) (node (lf 4228325409) (lf 1153006176397639692) (lf 4228325409) (lf 4228325409)) (lf 843875) (lf 3457325))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 7600896327959819272246) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 1153043560330412052) (lf 114912724033677) (lf 114912724033677)) (lf 8523735143)) (node (node (lf 3288473615) (lf 1144013270459334708) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 8855473085556978401338) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 1153035864822644772) (lf 1728595) (lf 1728595)) (lf 2007221)) (node (node (lf 14563877013) (lf 1080983766396960858) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 9371981940512506298464) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034767) (lf 1153040265016705092) (lf 53332690034767) (lf 53332690034767)) (lf 3178761)) (node (node (lf 999903581216882830) (lf 9298086849239174463532) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1613893) (lf 6789068429939049660430) (lf 1613893) (lf 1613893)) (lf 1108016365787996358) (lf 3440955))) (node (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292772) (lf 8855364996966898057270) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465358) (lf 1153035863883120662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312605488510992432)) (node (node (lf 14027071633) (lf 1144014369970962486) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 8486484170782192386124) (lf 12282388627) (lf 12282388627)) (node (lf 565269) (lf 936852088397889584) (lf 565269) (lf 565269)) (lf 13872496543863466164280)) (node (node (lf 12550627475) (lf 1135030260460388448) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 140754333827084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1827035) (lf 3178773)) (node (node (lf 12013838499) (lf 9372080991117006307372) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1153018271159943182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257833) (lf 3227975))) (node (node (node (lf 9597722763) (lf 1008900883457245228) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 9371981917422762115126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 140750106083354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 1144016568860000314) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8265123242996786741326) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621060246) (lf 936852088934760504) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1153060609606975724)) (node (node (lf 12684894357) (lf 139647037456504) (lf 12684894357) (lf 12684894357)) (node (lf 1135011022429913260) (lf 17181925564) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 6510223393) (lf 3244321)) (node (node (lf 10847144912192639614982) (lf 9297996781644673400884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399365) (lf 6493929535256949604372) (lf 14027399365) (lf 14027399365)) (lf 109412288176133264657432618) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p25718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a662a18541160d3a5e586854516493a56324841908f53a4e024804b06693a2e324849d0cf91f163e287d71d151eee37387ba8df31b9c37c4e918f621e7e419879e9b8f32ec61882eb1a0d36a601a803b095a11326aec649094a11f242fcd5d074d1be637c8da910bd1f9e41987e68f77371c3dd4df38dce37cc37c4e8f89c21ab2746c2c905d93a2e4358df09d1308ec7144e87806a00e415c824504f93a16163833906391f563ea85ff0fae209a741c64b049e0e341524e818c9619e273fc6470e2d39f632285c08e2b15a438a4e7b9b261f2a056c03f015939e631f85b48fe71fc441487808e8720fc3a180548f071fcc0e387c90f05392672480549cef04e40394e7589ca13b40de47f58fea1d9e42687669ce705045c2483990aa20e434b4e71838e397672e876a8ec3213c3b04e6f8a662bb2736c5330a5a243a735c53b15b92b8e073810e8e9b1d34294852f15d51d36592853515c5054e0a9874c9cd3011c025829e9ccf0e0c5454e6585920b2c4f74e63863e21943dcc8470f7120ee423883b0d2d1eb642a87ac8fef20fc3fb4e618ef61d5642687549cbf071c3fb8e5d907e1dfa72dc385070e292272cc52f15f9395e3f68e55909e1d32729c11d06612e360a18b8581ba01ca5b6cb8d16da16cc5c24e5181be01ca727c74d109e1da2726c0410ed2043a725c05503d21e1c3a04e498e8620fc3f74e47808e0a923c4c83f0f11391606a80729c8735741d24e41828a01ca71fc23b06bd38f615c8e3b8c960a82719c35f1c66147271cc15b1acf0dcc6b34e3785c60b841dd4ded8de219546f64e338f8a1f5c4014e2f8dda0e246fb48119c5e38ca3f4c8110fd138d63eb87c4903320cc40c4e2f9c6a38bc50f4dc18dda0e246e04e358a6618b45034e338c5628e242fc85f0f761c36374870d0d1e0d6a718c6e9070a1c32717c4c70c0618140ae85249c5b364c4284e2b8cbe0a9c14e4e298dda0e0c6e04e2780e20b0a712c6c90c7e1c2a711c15b1c43093c37a839106d5387e6a9823306a5387624e84789c3710642214e19880601ca70bc77b0ee721343b947458e8a015270ac531143d384e08a80729c23189c33b4e0f8c761c2a411c8230bfd1c5632387149bc71b9c6f14e0d8da21c526f4c6f50d560b841718de90a4d382e1c888538dea059429185210c221aac1b747378e6e214a704c4870cc1381e12786129c0b0eec3094e03816e11ea1b4c15b06d13806127837304ff18d413f44b986ea18ac37a84b884ff028c13f4dff8dea0e4c32a86d10e391c4637487109bfb0f7460d4dfb8c861c426c1c6f51b0537e642988550f9937de365870e86d31bd416d838f06d137d637a839106dd140e36c811d066913f628186a309f910862128421005137ce6e48df18dd21b2431f870c8b77167c2dd4def8c9e0f7436a85c69bdb0e4c38b481d872e1c5a400c22b044a16a239ec73d103a17fa39cc739100137ae42a87fc9bd3109c01444b98d761c1a1ddc41f083600a207dc4b90ff9023604683bb01f600a26f3c2ad0cbd379640b88649bc71ad437c47e590661f926f0c6310e09377e29e85049bbb18bc13d4ddb90a621544164dd99ab620aa6d0c6351b41375e31d8dd58dd21c326e9c2ad0cc136ae37a8391049e36aa6e8c6bb0c5616a26e7c62f1b41373636c811d065d372e051827c9b9336a442f4dc78e7a214437c4dc58d56141240bc847102d0d361a685fe9b87028c1404dc185960d6a6dfc6171b7b1b9c37c4dbb8c16182428f4db9898e1b642af811d0a091c2e374870a9b6f16a46b485ae9b6b120432e4db38a6e28a26d8c531147136be2978a069b5b05141a94dab82b60dba6d4c86110a1369e07681088e8b20a43a2432585be1ab407b832e861b0ecc1ef4305864a0d220aac3050d3e0c320a9c84f0ef903ce0aa800702a503c607980f10d59369616a83669aaf09443094c1b8dae355a60ccc1b087e30626d1c037027a01ca6d0c6f50492184a6cfc1450812319a6cec4190c2536661228d9884eb00d413a84410149319e025822900e530166ce8c050306319a6cec17702f6303a6cdc41d0c253666328829e9b2f01341fe80728fbb05c40ba830a8f0f213c3c340158096083400a8072800b002c002800100aa0f3c39f884d0fb912a625480729b2b1bbc31586bb0e0117ae2f585ef0d2e0d6c41d88470f7d05b632b847e82d305a40b680289ac7131c3798d630a4e109c1ef4d9390c21eea6c8c1a1066912e639b8862896712cc03584b89b1f04740df4d599ab2149a6c6c0b7054136263798d889b171bbc319837d0e5a1c126c3c15d0dde361a6c4c15d1b0f157c6c2c4c70a41360e1b4836b0d3e181c3834d818ed620fc3ac4d7f8db21ab26bec1e5054e097a6bdc6f3083a14926bcc86b07521cee39d87d49aef0f0c014455d8de6131c2ae84230a3d35d637984c70aba108c2934d738d6e187c37c4d6d8dd235ca3dec6e91ada1cf44288d6b0f7a1cdc4318d738e1e1c4434185e90df135ae1ae86871ad535c64318d6f90aa1ef26b6c6e90f76217c1ae868f0e1d35ae1af85ef0df135a620185e69acf09241b54d658eaa21343f54d638846131c293481f8bfe218c1a6c855103d0d2e1a6806d06953586357861d0df1357e35983410dc135763e58d5b90c2217a6acc4cd099e00a26abc6510416171a6aac6d30e39354e033806d0585) (q (ReplayFast.packedGroup 6 0x1ab27bec4190cae3d8a7bdc3cf0ebb1f8c3ae444d8ca20a72222c44d0c0a11123c1c0cb0f0612427bcc2e104a60db27bbc5b303f90c9e09c8229064e0d3a3cac5b303fa0f4c3f187949b3b0f1c3168d9c9eeb1d9c0864f738c0e18442244f718d7e16ba23ec7e30ee111de23b847c8f531d043d482b29edf16046a74e4b842e010c0eb8e4b03fa1e3c3c281e89edb038425e4f6b81b612ea7b4c10d001a07ea7b3c15d0a413d96300860b08913d8e31a8ef29ec31f2c1d34e4b806217347254f5f87d21d0a7aec6171eb71adc6de4dc58db204746e285029eb31b5c328820b0b813d5e3198f558d7a1c1a199c43d0882184a195c3330d4a0caa7a9c0e702193d4632b847a9e5b033c7964f4f8a323d127a6c007012d3d2e3c787849e8301dc7a04f499caa1d5a785c1031e16043a7a3c3b30a093d060558f410ead3d160758151021e1dac3bb4f43829206e27a0ce55012d3cfe0a887730e951c366ad8d930e193cf63e687cb1ade356c3864f3b8dda3ce441087c110ce1c3279cc68b0d263cde6ea8f359ae20d6a799c2c706720bb2798c1231e3e03ac797c7590ed6043a70cc03b1c313cb603f80a49e57106475f4f29901e1b7a793c79710813c96347835a9e4703ac0864c8f817e02f46474f21827a0bec1a94f1f80f602aa5e5c0cb01822f2a78ec13906a13c6e30f8de29e331ac435c8a3a9e2f3aa427f48298d9237c46f288289e2b1a94789c6ab09fd3c4640788649e1f00ec01a84469e070b6c7814f0d8c9e08242e34f0b8ec21da2784c7af05dd3bb61278eec9e0f08743a24f058726093c6f686a506dd3c0e1c68f01849e0dba77fc6c30e1d3bf610583349df70ce4163831e86cf09241b983669df3193c36a83dd0b7d3bde35e8700903b1b4c32a881c9deb1b1441d4ef3848a184a778c0c301353bbe0f9830a9d8b0dc416a8ec49ddb0dc46d24ead85aa3ab46d24eeb867a1b826b5c6bf1ad53ba624d84191d83193c7604ee78d961b1c5ac4ee583e616a2771c6d50b811b362cf86cd10753b8640786e09dbf01c403685149dbb0b2c1ae4edb8f661a5a76cc5c90b513b5e0a083509dab019c25e4ed38da21c7274dc3731d353b460f9862f0b5d3b3e20e8ebe9d9b21943874ecb8c660df43834ec9901e1efa763c2d50d593b16127836c9c9339242494d8386ea360a761c41d0a3d3b061ee8474876f0edc1e34ebf8c6a028c2244ebd8c3e36f275dc6b910753ae66e48dbc9d6f19442df41df83be07d20e9c1d30b393ad66578cab995611545e94eb38c561aec37f47f18fe22102758c62d078a169a757c73710853a8e0a285149d3709241b64e79846e179a739c233069138fe3a0879303f538ce12783669bef0b241ae4dc39d3633e26b5c1f3060d358e1118215106535660868ae38ece1cd2430c6551c191c6e32a871a90ab194c706484f8c621bfa426c6b10a121b72423c54d108b131c28f44778c1611da41fc6ed1c6517b63798d588bd717b42f5483d8dce35aa41bc04d1ac520ce2cf8ea2903b1bc440e483180822b8a414c59f1cf11c563788714904f08cc73948258dda38fa182c1390609208e31a8dc290271ba46fb45b98b3e16e21afc6ed06bd040e01781028b6b167c2da41e9806207a20f5c03103d50f0601983c0813300b404c4095805a025204bc02d012d026e016809a821f010408741138082044a088c04102210436020810c815300fc05440ab807e02aa0fec04303f907ee02181fa83ff010c0ff43d1808a0f421e7c045079d0f4e02283d28e1f1ba438745b78b3e16da3cdc8550f351e5e43087968fe3218440947b590c21ed23c5c8290f151d4641487508f4f20a43d3475b90521d6a3f0c8290fe11f7e41487e08fb720fc3ed4791907e1e423b5c83f0ed51d8e41f87628faf20fc3ef47b38fae1eca3d1c7d70f4520864198822903720cc418480f908e21123d7c8470f5d1f263e4880e901b1f2440d47fb8f921fea3f1c7c90fc51ea640687a88f2720343c9478d901a1e32399c84f0e651dd642787748e6321343984805909a20123c7c84d0f1d1a5e41e86968f2f20dc34b45ff904e17fa3a4c8250bfd1d1e41085fe84871e5c12140558e9201523a0c74700a91cfe3a080548e6b1cfc02a40138e6a004a399c73300251ff643188550ffa14726fdc6e91bf50d6e376835a86c71bb41b1435d8dda0d721b0c6ed06c135863738d608a3b1bac28e43b9809a0ee2231c04d08c539fe3788e7e9d2b127474a4e8b8c4e3a2a6d4c6271b51359e37a8d669c731bd471c4e3d848a38f2706c6f11c19369e01b8da6861b01341864de18dde37826c2c6f31b09369637a8da484eb036c13a420d809608321efc04d07bd1c6637887188e2f1bc438b471b8de21c6a38ec6f10e3935563788d548a471bcc29145218de614821b7c6f506dd149e37985268a3f1bcc28f45258de61492381c6ef0e05029601a80a4821300dc08441f5807207d21e3c03b078d0d9e37a836686d71bd41b5436d8dea0db26b9c6e71ae51c1e37787068e0b1bbc38247018dde1c0237fc6ef0dfd3a7e3738e9e9d0f18a474347318e62004a044c0890c253ab612a82531d571ab4754c4c9099600a2753cca31a4a16046934ea59946341c1d18ce29d4718fc2db446388c60ee61dc83de9d430b6c1c785029d3f1bac3748b389d3b013427e4e9b9a3a0e8c6594e979d2e) (ReplayFast.packedGroup 6 0x2f2e0668bca9ac71b246b148338d9220ca418c12110611c56368871485cb00fc172456b873215aa768c6bf1da1118e1fc8462861b0fdc186509b8cae02dc1524fb987123ee46e0509984760e241ad50718bb61cb240fc59f103e37c216cc2d920e10db61dd8e3702be0db284bceb91f8d425619e86de9f4b1acc7d250938e3e3652848c37d0e09423e0e581c900e542366c9835aa117178c758424b8d7e07cc4118fcd0496091c01482d9020a0c2a844c37d0b493bde1bc8ef68b7f40cc2df4f378bd217bc79b50878dae171a842c4090a2939061198e40a10708b413682c2a10308b40fa507f90721edc18e507d8c621c1a2e2c6d50b8941ee10b907983ae07a21e7c56709f9002e1e7800b015516f62de83dea0ef195c23c50758c5219ea839c60d0c2211fa000c001000605423d3c7a70f01414e06d9052a0e30b5c014506f88de41b606a84b4a0d7192420c86270c25394609b8e50a0d31b4473f4ec78dea3b1a38bc65507361c5a82fc2d705b2108281bc2ad1d7a1a2e6ed86608d13417c1e342a39e3e03ac81b429b8546183414d45ff8d161a242ff50678b3e18e439e506594f2306c59f5063849e0daa2d2c62b0b4941864318d6f1db9417e7b98d9ca0bb18b422446818d5e1a02422c55f1089416e0c8819f0a4541661f583b108a60f3a3fcc7450ff2143a82bce55205d415631185a8a0a710fc05250518eb23fda827c435209b01dc05d8096a09701c428a502d88a640b2824c5710a32151a823c1d703f5411601983eb0e893cc603d80bd02463cc47a2853f2055410e1fd8072a01f01ec8075039805a032c091804120721cd27efcfdf012d41063a28781038d40fe32c84b2a07b15fc0e3475f82063dd43af42838286145213cc2790c0e0a0a81dc7691fb540e63b3810ea06f360408640d78286035a6b2cd6509293f4e7e981c6a06b01dc054503387660fdc1e35031887e12d2817c079012d40b61f283cea057048c738810ea05308dc0395027817610cc22b8f40a04b01dc05d80aaa047188c33c5021828a0d4280fc3b1079d365e1188d96a03b1b4c38c501b846e0d4a7afc0451ebd40661f284530921405e21b8096a02b019c0358514a027101406f84b4860320e440a85ba810b042417a83010d59020e04180850c25404622b80aa844b032c0608bcc83b708940ed500f88aa02aa1e8c3b10b660f4206bc03501ae01ca806c46708e2184a805cf4502a2013c804c7790ea2025a803c65708e921563578dbc8e1b0e1411d870c8acb159442a50058d960e1c19c8e431ba93d5e1bc8f568e9b40143a64e6b9cb22ce23a6c74d0a6e39aa802c5310e99400e14382910c25099607482eb0205097612e85ef04c940061fe85bd07713ffe09180eb1ce204327fec21103ae07aa7fdc237045e16a27fcc4bb096a189c2254ff780f602a27fac0b3011d3fce02e80590a293d4e0908f529fe3101428a4281807200d41404fef818601e404a4fed827e14527f5c19d05493c467888df09fd30fec28a4fe78eda043a7f2c06900ce0d4a7f1c06f00e20d4a7f0c0bb0e893f7e0a981c69fbb0cf44f44fdb8246043a7eccd6f06b53f5e15f82370cf13c761ff80db087e12f2772c8631ade0d7276bc0db096939ee3c78734970b0ae433c48b5880e19cc436c0e109751b6e1be85a58d761c1a2b5c6530ad6355227cc3831d1239ec1d443d78c761b0c6ea43298d7e3b92172c04106522f120f0c1e105c90ca6194804517e613b45fc84f9178216945f886bf0b420f5c5fe45a589f22f040228bf309da13745fc44f9865213ce35f8da687af0ca40218bd7064e2fac36d88b509ba0bac5f885a517a90ca60228bf309da13e45e9813717f2010c5eb804517e6012419484f30b7a2ff41eb819717de3c7476b8beb073a1b6c5ef886d170913ce0218bd7008a2fcc5b084f3032e07845f7820d1e3b089c1148bdf073a2faa194c04317ae01145f98b61065213ca27cc04517e62d8478e84f389e613e43564f1d80862f5c7eb83291fb23c745f54fd987460e7c5ef828917dd3f5e11382291fab2f7c1d18bea9fa71df43b081029b4f04d46d341db83b607d27e8c227046a17127e7c5af0462169a7e6c62d078616ba7e5c049008e06fa6f4c16f0bdb37a42f64fc9883a148a2f6c16f0bda0dba6f4c6ab1bd117b6308825304aa17b2770c38710260cf477088649f8f1b2c6ea4f839f0621027e2c75b0ef11a0675c870a8cff1a04300867e9f87189c25686769f833af46ed8de69f7f3abc3704de98a4e10a46f444fb87ba1b5427d4fbd90ca203c36e4fbb9ab638927dcce3510d637527dbc54d1b093ed639b8dbc9f670e1c6ea4ec38a9a3b0a7d8c567023a13f27d7cdd51f5b17d41ad44d38f5e203c41d82ef09a61b827d5c6df1f53203c4174fa7855a097a7d2c3411d19379e30d8de69f4717e41ac88389c1b176c32286768c8f191c7064fa19e2237527cfc341059220e442186de9f3b3ccc1638eda9f370b1c3cb4f998c760e1479d4f97870a08ec79b4f95867a0e0c7448f939cf60e92378c6f10da63e4616986ac9f1f07942d74f8d855a0e927c5c23b06b53e262e482a70cbd386e24d8e1a9bbb07cc6ee4f879e5221927c2c7a310693e0e6ad870a9f0305942638d7a9dcb18bc7724ead8dea3ab27bfcdd90cb903de07b85290a6e272207bc9c30a62273a07ac0f701ea))) (q (ReplayFast.packedGroup 6 0x449c39386fd0df626bc1878a990a5e2acc01080931aa62e940ed822d03ea0b0c013802305ba01ac8718109078e1b5c60d8c2509da0cc25d2c5a90b5e08d48198c1b1ad1024e2b68c1502fe05e46d38183191631ac6238ba501263ffa60acc1519a6137c2c28cd121724442010ca990a5e2acc4818fe31fca3fec6d1835303a242940fa8021014a05740c250a58b5e0ed61e383b7076a429270dc6630cbe120431b863d0d122a9a5b2c5c90b46197c70d8b64a1d317d432f4b658c7a2a9a3eac4870cb91e8e122827e8bff0e5486845fba24e1964393866b225e17ec4d28a4b055a169489a90e913e23e4c1c090f70cb21c9c37d86fd055a43a44f88f93039a0e04164823b0ada44841b0814921a2299431e85ff082629c42a88fc88bff08ec4f882c921d244841b0814906961bb4156861b0faa17fc12f90dd03ca024406185a9030a3ffc2e48da716ca43222ffc6b10f3a1e8c3d7880f0bfe2da688c82ee8fab0eb45b487d4a2430b24156823b0c361ac43e087bf0f3e1ebc407825f05de079426d85a90b921b9287bca591f5214bc5384fa9839a15440ae91309f273e4c8504ce1905e437421a86628bf744bc89386590e4e0cf489b91010df61bf46709121133244a489181490f7e38a42fd84c11f6e272a670c6b1224e19ac4d78a01055a43dc1c081cd0aae44e46708fa90b92172c2d48ac503b644ee3288ee2a2732a64898815d0a5e2aca898c1b90376369c7968184a1ef43dc0f29130a203449c32c9100a26f449c89ac6590e4e44ce1bd85a499c318dc31e8aa70ab202dc6705131867a0e943e785a9101e172484a512fa24e19648448726a25b167c36290daa16b0b5c85a51278ab63b4e32a839b1da5448e1c19125074a0ac416486b1224d17ee1c19125074a0ac489486c705921bb435885f90bf61a5c7ce87b710861ecc891512b82020bba894c2c90d620e0c8928edd074a1efc15891278f5e1ee44078fa522470bbc08091228fff1bb43ff8803107638d42fc8362a24b1b1c16483410dda1f3c3e684d31ade17e471444d38d62134a891c6c7212a392c742511188020f1a612d111184942d612390b499c310646705121855a3e5288fc2ad0751355632a83971aa943be3e683a4885f10bc33050d39ee216a420183c69ddf10642244e598d7e3bba335d0ef0e4a1c8c4c189870722434c88e8e59057219ac338815b1bea1a7c17090810b51396659c83910c96093c4c3898305420a74059815b1bea0dac34f82e105c600a41b9864b049e1bd40ed8e590c260ed42d7511d87223bb288dc6c70d8a2a2c7ac8b549b37189c6cd511989b61b8272cc6271cb1444e2e485db2225445e36a8e7ca22b036405251138dbe1b145aa50ef9bfe43ba888c4db09be3432612cc2509b230a2680cc950b22136c680510f88261472704c63d1c1136de2e5865e9aef35dc51c8339150d35de19e8db699ab31ac28c8cd499c3126c23d4c17982e3382672c6bf1aed31b6672851918d93c061c98f0099a7334c26d8c14a21b1614680510b8832380a87bc3391e6643dc1d2510984660d42883cb370a5e2bea882c73b1095440e26c8cd2a1df43bc880c5a50e4d35de31685a71aee16a287fc1f10051305e26d8c16a1fb0ed41e34da5872236921fbc5a90b5a0fdc1d9862d078d43ee5118341166d43e62e481e50b5143de3d687cca1eb43a451d8339151138e61c08e38a1e704fc08450f1809a0f6c01450d5854a08b486a50ef86ea1c9a876c20b08993bf636b8efca1d70b0c15050e986820cf44f850e78092011c0de50e581c20b0a723c04b1c8d438e1e38fcf9f9e179c2d350e182b60daa86fc6c50c72172c2db87f10dbd437630d82609f53379c7d49094a1b71bac26088389b6f0d044f74801900236da6ffc55b1bfd43667d486dca1af0d4418450d581a60b0a763c15b1d8d434e0b785510bd943462ac80b7037535de0f88d76a19f16bc7e781f4a19b056c7814ec785b60e3c1b74e038cae380a0b5c2d51bea05ac1c88ea11b9a1b6410282fd1d523b1a865c3871f8d37d61278df4a193379c39e882aa18f18a433e41ed85a607b485f4da5849e3692058c0b108ed43162aa8860a187028c0e68188a1831b2c6ad8d931baa17d471450bf849a08140f150bd8aa205a685c81690a42148c26790bb885200a285cc4cd084e147a84ac6c7212942de01c8063006e01841a88154a16b07b40f150b38a0e07042ca44af82b60b5474d44a9895e12a2858c629049209ea857cf8707ad42b631d82ad200942ae19c838319f938ae3288f590416172471550a99b7a21446c983850d9638a42fa8eb8a11b21442fa908ca14f091431486129e57126c7954ec3898e3b0a7d5cfab0cbd42962a8851ea1471e8c42e4eb99d723752850c2c91f15427e19d86c70dbd0c062cf8300903f1ba440f50978c2e425a042c13d01093b863618ee08f2b0fa43ca4fb98d963ee2125c377049540de30b90369e6303ac798502b81d640aa340c6c30d0140e607590389f47048c0e345fb8bf63e8a79cc5f11e71426616590989f8f18ec7e3509d824e3c8a728c0491ca109960958264a01f03048075011818240421e8c3ef07a1420e093810e9faf18a47eb4f4181763d027bbc2171eed1b6e31686da8b7b036484143fd87fa16f27aac37b1ea9404e2c790129c1b188c7064f0d8dae3c32647c0c1191d) (q (ReplayFast.packedGroup 6 0x1ac42568627054e192c33d85c9146e2a2c00283a1073a073407181cd070212b445f898713061f4416986bf211617940398347020e325c2d1830881c7028405780e28fa30efc26f8c050889001659c84c10d6212b431382a70c9619ec2e48a37151600142dcc149039a1f42002c6b10c4e0a9c325867b0b9228dc15482ab04760b9c4c08985085a1bb41af87c10f7e1e7c40c880f0bb6444c5aa83450b3e1b1436e883b0a160b3c39a87410e7e1e3c3c68e5503f607ac2db85b90bd219041318005012d28de7448ec9212928c615384ad14170ddc0518f7304fd27061c18edc936f06ec0dc80af1c2525de0a487d1872a22523a3c3470bf7041c08c81468a430d041c1912507490ed61d291052225024e33591270042008c0498101076a1c942908af712ea25dc37782c9068242244ec823b0c421aec31587d1166605a458c840d0bf6172447e8691a142175c3df45fb85920d0437686b11eb21d1c5a8868d0d2217ea3e8c52f15ed1e760f28fa48e8f0b243768f590b522d440f2859f0d8a3b6c7d2452195ee0b241a08a851dce1cf43df8e890a42276239ec6b10f5e203c5b445218c660df4297870716661a740ae85510a4117ee32084d30e8d024e893802101260b4c1da86ef0e4a1af457b852f16661b64231c4c70d590ed68938afd0a5e2ce418ec15d1f6d09e6320873c83e707342ca409f86ee1afc768832903e639646b58ffb080609e404f8da2812744cc049413989a21b82049c66b224e008401186b115fa2a2c19e86c705960e0c2978b390126277c74487bf1b261ee440787cb063e1b841d3810b0a0e07042a684c709fe13f42ca851f0daa118a049c3830125040651e8725146d024e16586c7067a261c4c18093212a21043da831d03ee42d485e40938b920ca2011cad10e4a2b2a010d137004217ec89380230f3a19643938631085a1bbc358856d21120ed41a082c90d76024c3e883810272186c11d81cd136e1ebc40782ef0dca0404285889502920d843e08d9310361f2c6f38663075a18f43c149b784760c963df8a1682730d0416480930fa20e0432c81cd02721efc19285ef142d22fe0a488958aae0f1608e81b8864b20bc87488948273225c44d8adb0f5e3e940f285af0b520c941e28138912b1efc41783610cbe052431e90d113811f461d288950f9a17bc7ec40938b92024c2d4861b03ca26da1dac6590e4e422431886ef117a22fc1da899904761aec50587c10fa2212456d839514620cdc1924adb804e0f0c8674a318d620e941d686df070207043478a178aae04747a183609417186c3cf881b04c2379c33180910c7a12042248419142d0c960e686d90aae04746e6832503720b740ac80288273387c7fd83531cf243b409c8251049a3bf44eac2df005126de11d825f1d223e9244cd0d91bcd1e760119137004217ec893879d113122561d287d10f9a206c6b78fad0cbd1e7632c872721120b241a088950f3a26dc2eb87cf11fa0e924dbc34101263e4c47ec3811f5122561648341136e23f411d8f930bae0e043df882f06c2379c0e681490c7a434456d479d8592186429789cb112a08ec2eb879d19c122660119137004217ec8938a0b0c320ed445f88bd0dda196439386ef2112266411d862b1132285c0b48a23081e37f4518859f0c7243220b4c6570846153c0b4824d0c2522665058619076a18f420690c90cbe167c41686bb14621e6c60d825f20663e3a44ac5c90b9617fe7ac8b2c876b17242e58f591461008e89386590e4e0ed431882ad226e00842fd90891332169415680231d86272a011c2ad0046270420c849b089205ec0c085fe8baf1ac42eb402385920d041568093112a226415882af054e1ac431e841315e61b9436f850b0a1a136c362873505de27543aa87b10f56306c3f38d930792008c28c8ff708c12bce20982c9054e212442187e71ade24044ea8c1b04160f241ca90ed053608e405383610a321182480c6b1225923f62e485cb1eb22bca3eac63d0fa9175e3d7880f05de136c37243b5855a44dc01085fb224e44bc4db83b50a5e272a1dac2ad13320b241a08093054e1ac41da81e505da1eac3d98d9310961b7c01181491f6d0ed632c87270c561aec2d485af08060ed22eac395066916f63188f54812717242e58f5913a9008e34786c506ba0d844ea8381047243b2010d1270cd644bc4d79137140244041a086590e4e1bf437d82ad120623fc2fd86ef0042008c2ea8d530126076c11685bd210212a416181dd1eca034c1ca82a4812726bc30d86590b52024c11a80a1058517564d78a010c36175404985d70b46335c2e58f591589175e2228cd10b1a440a049c5a90b5e100c04945d5830605ec66985851f92335455940238cb217ec89791270cd626bc1569101226e28041a080210e4e1bf437d861b120623f4480830f0dde15b47f18fe51c3e3fec6d18353023e074409c81450046024404981db03ea0b745b285a30baa303460e8c1f0186142c2eb90408bab136c6248c9119ea3d4c06185d50bae2b8a5b2c6590b4e3f3c5b286d7106a0cd439d83810749024e3588fcd0b5216bc2e48e1b105e1ebc40786e50dbe136c34782ee8047186c2b68093004616bc2d381e516ca3e1412e4093974e136c5ca4023877e05ec21f802309b630646068bff180e01ae065902a804731246488c6f19de032c7ff40218cd6) (ReplayFast.packedGroup 6 0xbf4755493792b614c449b4e1f9706184a38cc5690e3137b63688dec94e71b9c6248a2714e620fc42b8e1b90aa14c430b8b209b3f1b4438b48fd8d6223f46cf4e138b9239f26dbc6d3073239fa6cfc93712763af412589c29afb1fbc41c4d6b8bb619ea47ec6b111fa299a6b4c37719c1133e0ae8fc8899b10746bd8101899a133c08086129a03019401d803500be3fe47874cf58c4e12747774cef893a10642234ce185721e8a66bc33d07063054425873b074d1d7e07381210ebd27064e08ec9182932866508c1499ab0dd41b44cd3848a208a650c841192f1b1c7cd4c918dda0b2c3638f271829322e3198ef2913318e42e586c5113131be35d862b0b5d31b601d80390b5d31ae87f90d298930d047ee4c198da2305e2b480938caa024a60ac6c71dd530167f18ea296cb2d9429a852f15512d9654785291519282e284850c800b00145058fb6942f0b4c5b24a0b82ba001213fc13d021100166028723182e3054256800504fe0d5435a86f7141643ec51182c9076a0dfc4e5823b1d7a215c42887af1b260bbc1b080ff029207340c343b58c96189c15c83b50cf5282e60a8c050e46305c59b84ad000a09fc35a8c4910b2215c3cf880f142e29c41698a0b139608ec30f8c19039a0e542ab8dcd0b2a0cdc28386e49833192c2e486bf1831282e15c8a0a989325344a78ebd0496272a50bc383142d311e1ca90ec983f176c7ac4c1d8b3e3bd260cc6230cf6303e6be85a8981b1b6472946718122062213fcc050e46001460a8c17156609fc1c7867084ff2acc4a6894f166e12b435a8a710d8e0cf413f8a23058e303439e89cb10ae3af2606c2491d7e0dcc41181ef06d909fe55986b504fe272c75e885710ba203c39d8a710c4e12b4607864b1819305e298800484ff0dc412482b904fd30566028723180e0012338c15b0bad027e1948671013d1436285850c981f0e047768ab28a1b14348204c0d867a42541d285c9054e19ea603c53b0a622b92602c0050dee008a5ffc49b0b292e9e1b88368974b0e547154b9584162cb25a8c55916a12d961bb8d6a8fdf17e4349835a8e631cc43a543bf87e60efa1e2c3f320810efe06387ef012d0e362e483bf0b4d0d9e1ca83c485b70b6c1c6836696a3126c8854b198722434257bc3a507520fcc1118af3819604bc8204a89a23a288a542ce2d1d7917ae206882082731ad409c88fd0bde215209cc6b5067a1b1c1658e2911fa1efc42a880f027217aa518c4530b69285e35a88fc93b3012c02685c692ff18e46db48fd90a2364c42b880f0f720cf436382cb138238a4370831f048214347a2483f8d8e0b1c26947ef9cae12423e8c6390b961b142db43219d7a37e47c642cd863e0c8416680431cf607f23e7c1651f6d1e7628386e08f0739840e3469180f2030c7ef468981d2040a335c0e902523f4a331c7ef0fb60f022fdc5cb0d8a1b7a2ebc1cd1129024e1cd871c800b449c00280930e4a2d7222ec0a708b905a609783f30f05024e3359127000a2b3c0b48a3b16b2024c5ae85d70d221b6c4ee85fb0702073444a823b0c360b244be897f029205640ab83610f821e7c12f81e50d763f3419280288bf7277411d861b147618c437790a10f821e7c40d86bb04be437456d81e5012216a42d785c90806197c33186370c7a12043448b1c82d3449c0028b59012616f45ae40938cd6449c0028acf0126008c51d82c915f618644be897f0dde17ec3ce862b211205a44ee8b1d047618f42438661105a35bc47e835a8f3b001489391068d2319ac8938005159e28ec1648f1921ea0d2c5448383074a3e4c3e787cd13ba1ebc6b7837d05de270407f8d01029207040c345fba24e00142ebc2ad21122772009c79300250c9616e90be82030944126802881c7108c7014093a24e001401186bd06f61c1c3028847220d008e893872680430e5477e400581260014318866b224e00840118f55020218c4392908913b2038c2e485fb0e4a1ac4318908913b2038c2e48a37150a08ec1a08381039a0b242eb83248bf70b241a0869081c7276411d82c906821bb4071838107062a140e68f5916a2167c36284d30649038e85087bf0d761ebc3ce85a8800b449c33580210046001408080e30a422a2c1a087270c960b2404984ad130e1bb42fd86710572446c7ac89df16aa08ec7c9859f0702134c3df81cd142d17ee313867b076a0dfc6678fe31fca406c11b8da3028a305a071d1270042001408080930e4e19ac01184ad0c4e192c153867b0682261c35883b513be0dfc2fd83a1039a038c64a8fe3203608dc6d18145181e136c65045fb868242843df880f22250ed6051835f9ee611142d1827c828f0e546e64005a24e1c9c1af80050cd6008401182b913be3e5454582bd0576024c4c389830d7e422c03981d1068e041c1ca8115028e0cac2c2828b03790d7e8938727000a024c256866b0042008c50589df1f2a2a2c16983b506be3b0c59c43b59f2a2a2c25686270c9619ec4c18381039a038c2ab8dcd0a06367c2ca435fa24e001433580210046024c39384ad1416277c7ca8a8b0476189c325867b0b92261c4c186b10d7e422c1da85db0bca0cdc5aa86c506be05240e6839501c631b403985850bf50d7e26086b106be1efc6c9880f0f961b741d485070382165429e8553107e104c58f40058126449c393866b0042008c51889df1d86)))) (q (q (ReplayFast.packedGroup 6 0x22a46248c190d62142c36187a9070e23f44b182c71552127c55a86d51d660b1c1c386c30e5a289c39e85f110ca375247ec9f714320b2c26086968f5322a404d89e912c6290a285c365013622a46248c190d6225944b08a2d157a29e459382c90d8e0e0c26085250f6e1f344218eb3063e1cb429083a7182a425439e865901920884091850b0f7e3a243d4436586ca3e0459f4365813622a41a58c4918321ca459086c3167e2de45bd86b11a0e0dcc1b2838713d229dc4cf8ebd02b637d442b82c509a50d9604d88a918920d2c60c87291a0e2cfc1b988fd01ee2cfc04d88a918920d2c60c87291a0e342c1b28b2116fa2d148358a73145642b45a14a73813622a41a58c4918321ca45bc86b1064229ca5a2cb210d86026c454834b189230643948b7916f62d145158e57107e3b325a2c6c3013622a41a58c4918321ca45bc8b7b0d623af46d288570c8620fc50748fd91fa299a59fcd891cf222a45908963145614c450c4b2198323a42454d11d1151289e260833d0d861ba435890db20fe210c0fb8e1321291a5e37486969153362445448e79e6e42a2422c41d108922a647385bd115239e426085bd0d620e14513853112b225740b58c9105960cf41c286c30dd21ac40b590c120fe1f2c1d283a704262cfa513c09b11fb14c453b48e791522aa41c285bd013623f459248a998322af460c809b14f20e0c2de8b4b0a6204e2453c61b1ba514963768d6f1af904060808524914b106424e8e028bc318ec30b8eb88137362404d411386fa338204dc11319aa026a180cc190cb20aa63968eb28227306408986590e5a3acc04d411f858a0d6a089c11301361b64358811f0d860aa455488e9156e239c260864b0bc20e0408e88a5156a0c047f28fe3180a229c37482c50d56307427f88650a7a3892453c63f023a1b6428181f7045208146338da30282229c0ac8ea91e2e140429e83c91c4a37942dd48a78c621bbc0c281b5013a0a4c75480fd1c090c0631f811d0d861ba436c8dcd06560b1435581f7183a0c0443283c91bbe38922f0c64b13ee0d0447388e91552026c1ca88a50bc22ad2452c395023a18c43778c1b1dfa0b7416f90f10776355a2f0c6c30c621ac46f8849f10ca0b1440785030dbe172435d86db03b616a2154c963144e0e144b18a1909820e5408e86c30136306435882a90bc2289460d8efd07ba0b145078e7d0ffe443a2f0c3851be2218c6b788250db6263a154c38512c62c847f18fe51156229c1ca811d02920aa424f8a251eb2306c77e85e120360b7416f8da3028243c404e8184855305247f18fe5066e258c45588a7114a22a41ca811d070a1b0c35882c506b2140c77e822918ce28946d181411be218fc0c388651e7a0df440783a5074e263c37082a9167f03242864b21872a04746e6832b058a082c24f8a2492c70e1436186e906820b240b584d310ff1efc43f469782d61a5c41d8e3510ff21947d7449f9be22404431416b8bf23ce208fc1130136306455e8b45164e192c60c8a2d023e0e0424f896312ce18c4377816b10fe140a0b5c11d05920d0426086ed0d620c8c0b5859f0d8a240434b88430f662da249bc4db05dd127e4b189670c621bbc43f8dcc823f306451682c90682130437686b1023a0e5408f8fe51fc624dc2818efd093e2cfc0a48c1d0f7e37da49bc96312ce18c4377887f8d3e0b7416f870707760df4309825115b600a224fc2c90dda258c4b382290416319c6d18b3f0282061c60e837d0f7e42844e8411f85921bb467e832b06fa082c4e88b3f214230743df41138b7a026e8668c190136044c1ca811f093e2aec1c28b4a893f026c0898395023e127c1c28e78893f026c30b8113183204741ca811f1d3e0c3c3588abd12ce258c5938a2d1eb613041648857183a05ac59f906505ba0b7c1dd90f102b2094404e8ff4823f306439486b11702047c5928abb14562d2c16486c307ae126686d8862823f1ac430b811f183239fa089cba7023a0b4c04d8c190d62044c1c085031b9a07dc19b90df02d63bf455a416b87020e1449b411385a6026c358816b0226026c60c87290d62159c20c82d30db20e5432b8e031d262e0c2818dcd1ec6126424f8229066e0d1c039832110fd044e04d86591832044c72b8e1b10a2356c1eb8e7e926f3bf459f411398320b4c04d86b1022605ae08e83950a06373477e81f7066e437c59e411f8d8618ec75c41138c2e39fc31d868081372c840b5893701363a8402586f50c4e192c781824f040a059c702409b823a306473c8729061e0e54755842d18aa347c089837f0ed2028c12b82b91caa2ec467380c50135044e08888310226047c61980e502113aae1c28e91969639fe2988b269cfb28645168545141d381e3258e069cf7151454e42799a4e348426e8c3082d724dc13c816a9b4b187c75c416b85a61b641ca8e931cf205ac6d24e79955214c455d4e579d2e2d2a13cc27916432c842988b4284f3395c13c4e5992be14c449d4e57926e107c08e82d30db20e542818e93040a0eec754810502ae03f2729c64b214d09e660c89370e521ac413c4e1f880214526b4c69d0a090bf627f84fd09920f7a13cc11d0c4e0b4c74f86d90c9635a41ca85031b9a3a4c77e820505fa0e145a58b3f164e274475e861f0476214413c8b0f093a256e2b38e0284f3167c209827885fb387c5c18d1f04a2) (q (ReplayFast.packedGroup 6 0x3ccc87c8f088a130e8468540d981b20b0a268c6270cf619e42568728820304e4775850902020dd450041018a123bac187834b0202172416386b1067a1b1c2668f330f561ecc4258c151e86026c0028b7b16f213443cb44cd83ca3742080c2c70dde1ac409c909510861eb479981e506ea240c47f862b0d7616a42d784031d66001439690710cca2b144808ab302ba040426690fc8a133c2c775830f06960cf409c85090dce2de42858a01107e215c29b8d6101362a642988ec31565142e19e8b790dce1ac41b9850b107e215c75e853713a214c43e789ca8a170dcc35889991d7a215c4078f4301361f3c2988a228a133c2c187834b02722b4451e850919420b1c358833d16f62de42854ca189821f3c59c4509930e260c358833d01362dec5bc85091942130459c839102dd3bae2d28f0b061e0d2c7754f0b800a1ca2775c33d1a0d3a06294809a9c6f189c6fa8e371c0d384624e86491c21303e3118b0d0bb6303a542ca851d11377612282b906ee377270dc40f104117066e881db0b81381e37a8e0695b718b456d4d9b8de6366a21cc623087134066d48d008b771b242dd47198da21c62677c62719dd322e3778c8a81c715840714e098c4a3d5266bc6270cf1324613e84450b4641d261bc6d50b7d2ffe20284b4946f18cc8484203840644ea4e0c49d08e91ffe24084488d7b0dec35e47b78c5631b23dac4d9186d191e05b816c8aab18f4245865c8a4b01ec7a2435d8e460d72290c55317fd0c7e090831e8273306409c436382ba06da1aec5550c8d04e609c87b4863f039c785413982723a4400287b682730d7418f83831d2204e459c435d9d220014358835d0aa214921aec3630c4a3a4400286b10a420a9c1ae8a370b923a021aec31f1d22001419e830f06b9148618f8e91000a3e5429089c086c70d8c3da4525870614921b1ce91000a43141b187b48bef1864704436386c617dc39387b787061ac42a885259c3614921b1c7b50bee3a441b18cd716710d8e2fb87270d6213040e6855706c51cf60a490c286c70e0c16585970a0e305464888430bf22e246b783628bef3e243da4525867a1f3442183a7182a070478c435d9382272c173834b06fa341a18fce910a52145c39e800509820e0c19e86b10d8e0b2c37685250f6e1f34421831f074e0e9460a81c10192141c81587ff06ba1efc2cb883b0a7a17dc28e4cd7870604e23dac7b5013527064e58eeb14451ed629482cb0d8e0e0c19e8f4310821ed418f88431ade14243588cd713820d6c09182411e893e3660c872c9f133a440028eb29d431b547504f85968615045984f81857241d27b1c19f1fd52e16314864b17093d0e28486b1182911e632484789e73122c3304d6b891e186433044398c8a35aa1c6c65d071a10e2194c3291f1237722f5c61d0bd51c0e305844a8d7b1af43814f198a0e165a787c56709f53c26359909e9def1bb411d861b10413bd6407887e9c1f1bbc7074ef3894a15642cc4eeb8c663bda766c6571d993ba66c08ff69dcf0fd43a14edd848a192c15c829c9db7184414f4ecd816e0a7a70dcd6f1c363eda755c50901353a861ee85049d231ac41c486c705961a5c43f880f0d62134460a4e7d847639f2473c2cb0712239a73fc245053d39f631d8fb881df03bc87945c38c8a170a73cc4ad0b31395e2a98ee8820b056405981ba81fb18b435f85a7078616a40f88ce51d520b640828157023603f2710c09d083e112247ec6230d7e23f270dc1491db9384e79b8eb89c1f195c6454ddf8036377a586c6451619381631d90969a03189c01d803519de34026efc0590211374e01d80350895368e78488569b1f14542804d7d84763ee22dfc6250d7616fa6abc11721092c363118b0c992f101c25a4c6b848a37721b1c51906c5307611d8f1b1c5a0d6a5c1c24f0bdb0dd48704499970212620b7c16f0abe17b25bec5cb0b692da63618e0e96cb14f42914b458a7a1c3a59fce030c220a82590c6bd06f61c02586c5db0cf12bb632586f30c4e133255ec5c90b6d29ce31185a68a4f18a413e44278d56275421385268a3f42e485d851e8853356c6c98fae82c7058c21485268b7718fc2dd4a2d95d62c342438b42944f1b64263811d0abe13fa4eac2dd13a90a06140872d0e090a0631986f3048a192c15c8c8b1cd209ec31986f30d7607bc35682df0501289605e81c68f7b0e143de42818c22109c21482810051286638687988137026c0ae809b13ef157c6c249e98722342a4cfce2d1049263e3218da49153188445448fd98da31aa3f7cd6f0fde0d321dcc50507f60ee2185c039006e0c2a454c643081a3cea422c61f21511bc635e86d686cb1af4378409b86ca026c1ba809b02b6388404d47a982b60e446b345bf8c8a16fa36bc7a90e0504560ba81bc8137045404d8b64822b1cf436186b1070a258c1b288a9108a267c50c88fd0982103c4f48697058a04541be898e822b08ec3108f3b0c7e0e545128efd0dae082c7ac811520360cb24cfc84506f60d92422c73d06ca22a4297884492cb082c1ca850292c30e546c745bf8bb616fc2d34937816e0a6a422cd9512c6211450c48a992c6026c502837b1b2a026c4b18a05108b1af438487a98e5a1894383473d98322c9c04d852f15d9051e169814686cb1d3404dc84501360d941ba85a506c9142e64b8ca10f5624da04dc3650136) (ReplayFast.packedGroup 6 0xcb40d18330884b204c6f88dfb15022d346fe8b14872f10647a8436b9be2379441943658f5e21fa046c08d1b122c8a104c209210d07862608eba81eb1b541ee864f1d421ab42e3811d01ea0782046cc1916920e5c1b58ab9070a02345a384c106ca30645a48545161614f44ab89550d921b2c59d8a7507ba3c343278ac31d5202d621280b508fd0e5e1b58ab918322d241c2852f15d211742608563072d11760468b470a5e2ba42de8a2906d62ae460c8b49070a0df422e89cc8ac730645a486cb14ea1b2459d808d168e41f434f896488bb428471a886b0e710e5e60c8b49011a2d1c1b58ab906cb14bc57485bd14520b2435c869686b31eec1b043078d7e0dec36b408d9832255c4aa808d0c3a187c57489cd060e092c514430786d62ae404685ef0bd22d247dc8a75070a1a141838b4105921adc34b86c9183e2cea046cb4906d62ae41c2836b157202341ac89cd06ca29d41bcc2cb18390d965a4808d0c862c2c31f8dba86b32d2431f8b3b060e2d0437b82b90e522c32046c30716822d2437b836b15720ca411c85fd0476273431482b906b221445a48d5b1be22cec325808d0fd20dac55c87290cfa12048608a751836082c6fe83c9053e1174585435986d62ae411d89cd1eb62c82183cb4906d62ae430b863b060e27341abc23b070a0ca637c83290d0e3cd2194cdd50d061be2183cb49065228a47ae885910a2206c6ad8245060e29d431d861706d62ae41c28df1174a2cea194c95712aa092c29d8ae8860f0dac55c863b0d960e246ea88630e6e3d745148d6f2132273430b837710ce206c6e082390651044e1c48fc6811b02345a3885b02262d04170c6171bc507b63648ab4811b3064089872d06d62ae4046823b146e2732046cc19169202343e1836b15720e141ad408d86d62ae40468357022607b41658a750d262d04376830716921b4c1708b0b0ac618f44018b22860f02341b58385157107b65a0861b0c2e18644e681ed168d023634381131682216c2df8b491b7e2d1c04683070c3618644e681ed8db62ba2046c36b15720b2c53a82c91452255c4aa823b06b2273432a839706ca0de464581ed011a31f2183c5bf1692216c0898b410d0e36fc5a3836b15720b2c53a86930dda195418389cd1916102c3a4863d0ad62c2a183c85b02262d043438dbf168e0dac55c82c914521afc16287d30f420ab47d383a503ca0cdc1bd83068b7f1a3c0898b4110d2375a089c81d168e1a541be88690f860dac55c8113212637745a48a29070a16fc1648fae903b1a543e1885b06d62ae44ab8955103a377451482c91eb60d8430e814915d22bb47c3481d8d2a2074590cddd145120762f7885b1eb51a564e68695139a1f0c1b58ab91d1229d442d881d16920e148508f8b14521a1c75e8b470c4a2c8234ac7c306d62ae47448a7510d2216c34a8b490e3e3c6c5a3480388261d2234ac36b15720e1434a8df11baa2cec3218c1b07ba2c2a39cc36b15720e14775436f8e7221a44018e351f1d0b861b58ab9070615ac53a425385c2094c1b7436b82b6093c1c8836b20520dd4835cc190e5140a60ad8f0314ea37d416a8a2906720d2c1c890291a15419643186b921b5416e1e1844a9dd737ec71288131dd540a68668a75070e30645a44ed98dfa3b6432f45bf8d821b242df8b3aa03b0ce468344638de6118a34ac6c916761b2c53a870920e23d62346c6590e591a1634a868d0d0a406e1c28e139e6e384c8468dbc9fff107482d4ffb8d7e00e401b83089ff31afc0318039006e018486b49c1883227027faca8302722b226e5c6351b953fae34a851c9fcb2b4409c8a8a906f289c6dc83fb106d3ece7d982f29b6b36d47014fdf94b63a4454d4fdd95623a445374eb9870a3ae2560c39515813c461c38f1121293f662a18a9a9fa718ec361885910ae214440d880f1ab6197c36f839d07ad263e1c3898e9f9f07340dd4fcd870e0cf41d24fc9954a3a445314fb39d2229f27d6ca831d222b227d4c7f309293e6e1c388129f2b37c45944ac38ace2b0a7c7c3851e4937266e487109e4b1c4438785f51e493e2615382a09f0f14c459145638ac6024a6abcea11aae3be278cc4ad0b393c3e34e86990aae141277ec5451bf5256e20c895a9dd72c2c53a8dbb9bfa2cea6bdc63b0e2132862988b36946328c432e471d9b761c72473c6cb11cd2cfe002872e958b192c6cd4ac39df23c3c6ab8ea0933f267c78d4ac19dfa13b460d4abf8c4e381a55ac6430a8a1c2a1ccc55b07312aae0e68598953f1b0c7c38b6895330d041d24a9188aa317a4fcc407205127461a086b30dbd240621186468f670ab42fb43d982ba35ea1ccc39920390bce1ec8ab518322b1456086c312022aac3d98ac305e63aca4ccc6c30e1524061ec831d156920fe31286fe87b30f642948aaa87b314dc6c38ac281bb0b1c35c88388117047436c85670cae02dc1ca8961037a03741ec8205040220fc78b8fb109fe022c1ea86ab0542209c197483f828601cc1fd84cd880a11da1ecc3950ace3714281909b07b209444ea40dd816e195c06f80dd167d0bce294852f156a2a4439285bd157e2b044fc86b1068220fc43287af101e1b8436f84db0b921334179483f96d2151441f484b8d963eca41fcb51153d1ece29d853115223b0c55546658cf619fc31287288b5333dc61084dd19d1142e35987af101e))) (q (q (ReplayFast.packedGroup 6 0xcea1a7c035007200ec65b8bab04b6334219dc06100be00dc01d806300ca0cec00b88d7069e237426c84db18690d3e46b834f00c6018402f80650676005c01d8437086a161446e8d408b0b161469e85891a6d16162c685851a710d3e030806512f20bf43848035069e1454755872917750d3e031806100be019419d8017006a00ec1a78bb311bb14bc2a68946869f018c030805f00ca0cec00b8037006a14bc26f89470a9a2e5a19dc97900c2018c1c9889d069e0cec46e82fd0e12018403285151d561ca468d48dd92f20e4c29787cf128d235e29a87d2917b01046ac489d85aa3fe244bc5430d9d16be31185ae86170c2c85b48478fba22cc19c88ce8fbb0cf41a0889c8f4318d413e42fd98321f7417e884706f6260c02f80370076018c29d8531123a25341bb841d1a02225c3d0897505860ab42d448478fba018c0308c1912fa22f41a98341006e00ec1fecc2f09be343a17ec7dd05fa30641fe830b117a25f4030806306a60d0468347dd800a0bf460c83fd00c2019428a872912fa018401b803b00c62d0445e8353068230923d0c06100ca211c28a4425816e41cc84d439391ae04e447b42fd80c6018417e90cd06a20e4c7768e2306ea109446b88b912f20cec35c82c71bda1b1c03080370076019400285150fa63aac7a18b77185234345ba87239082135c3cb442585fa056c78284250e46175629b87d2884b1bdc59f433b91ae22e419d897885fb0bf47818cd502ca260c298894c85fb23744be82fd02010ff646e897d027223fa1efc07701762b2c81a42fd92fa23747fc813905aa23fa00bc5d500e60bf41fe853d002e0e5408e87a107be140c169835287bf14f400b8395023a1e846aa820b07be36e41a98425123a14bc4a64425802e082c1ef8db91682109429d853112111e8636c832f06561aac10583df0a0910964968545128d0ff608e83950a7a02dc0de81cd0a7a02dc4b08395023a06f42ea807300720ff217ec5d500e604741ca8035007614f417e8657016e33bc4b081bd007205d42128cd321d50ff636c811d0a2a13fc34e86ab0fba0d4c6e642fd8db204741ca85d500e6005c01c803b0c5a31b42d5869f0f420ff428140218db2047427f82fd0d5600825a3c6d90d7e0b4c23147b78d761eda5a0c37b06151f163e290a086171afc169830a866b012c02486ab0d460cd259dc04b008e184430582a48bab013402580490a7a1b6428286ab0ba92bb606a8aec82cf059c1718df495db0fe423584b6807f00b401f8fe08407080c5764b2f80f23d3a591c3e90e892c866c08f52962b415c39f4b0b846e386257ac7831fed2bb6235830c95d336044184acb9e920252563c5570b292b0e061902a957301240268500956f03ac0874a818ae63e8a53ac13f1fe128ce755850e945302f47fb49d780f2031404a49cd84423d7a3fcc077012914362bb850d0ff1266605d903492af032c0e34955842a0c540fd49279af237c2475c65f1bb636fa43fc57d0fa521a61f8849690c3214c5a5485b8a562ce2429c8530a5a39ba429cb270a722b9241fc0050e5520ce80a881f880a12ea33cc6070c1a19e240ec6bf06163ab2409c4051c89200e79488568b7738946f285ba8fd332245d1825b19251f4e04d808c8f87187c42a47a18d3a018403285011e1e145238ec57f0afa352a36dceab0dc11b4e4ea8d7e8c9b1a6434e867c8bcf20fc25b435d91e61e8438e88e90da6013402485070d621934471835d0bce240c47284c7108e141430286990daa1b6437f82f311861c9447585cb1e2119363d0871d11d21b4c026804708ee163475945e791e61ac436d835d12062ad4432852f101e238437085bd068222821aec8f3009a011c02d805d0e4219341ae82f30bce23ac2e58d5117fa11646a447a18e3a23a447d87a11d8614c447247a18f4223ea3ddcbf708b2350a3d0c53b11c11d266a68d4708aa2fea39cc653083211fa38ec56d1fe51c1e71282f28df31924026804708323872378c53711d11b6e36186c51206193417946d38aae3fca367c6431331193632686cf13b11196324860508ca19da34bc3fb080a11d234ac6170d5e3f4c42a46938072365a342c6cb070e3a1233ec049009a141232ac929124e00a2310c6210a7a214c1c886218c422b2c18e8ab70a8615745504621873614f426386d10e3916fe21a84571e8115ae0938f448ab70e8468f445d809a410a212c6110c0e374a183c6330e0d03d607a83071b0e2cba07acb570a6e03d2183c0f51832156c2b683071b16275a183c45d158e03d460c8b590a820c1c1c28424860f117456380f518322d642ad856d0ad60c1c519456b90c635bc2b1c385214111762ad8375183203d42b686f10ab633545408375183203d42b68a330e5a11722adc0f50a5a2d5a07ac08d01ea2d642ad800510c103d604680f516ae0c742988b2e81eb15ac0a48563158e0e1407a88631ade16fc2de8a332142275c1be90c28b7f0c742df8b2e8bbb18fc11d8621103d03d62b1831d165e37c42128b4d0a7a151458a8e570c9e1b541ee85c71df21bbc35d862b211217747aa80f503b60edc2d7456b8ac62b1c1c2831d165e15ac71a886b1be210945a68545162a395c2dfc52f15e915ae1c28df7104a28cc7ab89d68ac743342b18dff16b1158e1c88a81097244745198709070e0ce4393834b1a1511761a5901c865b) (ReplayFast.packedGroup 6 0x338a01dc33d007505060a080df09512d66317861287730ee446747e384760ca2331c52b209900ae023802a83bb07740fa450f81d60fc4755850e8923036c1ff903087d70fac33184908ea71f8c3a94b5781c219cc20384b6969b039c7ed40d381a601ca5a4c04900960caa253c04b045601ca250c4a7094201ca5a0c6050c02011c026847e967f3dbc6a64b15994e2e8c8138bd295eb2fdc4cc8bb895c715e42bb8d4a8c0f181c3008e4695971adc4734a818d86274250cc6571b19244e164835a8ac315844894113a0c2044a36dc6b10db510be31d823b055a0e14386896d1e7620ac21749f980de3b524eac3851baa35c46fb49b7805a03143a24983808242741f38ae28feb049c1f38a328a1f049c28787f52105217e1c3885f1f3525f6075815092f30c4c088497588ae02b2235c0bb0f0626621fcc3f908d641b24b6c23b0c760ab450c90dc92d304446c090248107020c052494d880e12f2009c043002622b2375c6eb1c3522d607088b51d6212ea1dec41b0779095631686f50c26368412a8adb005112c61ff84b683a712c40e949478c9619da4a0c3871be124b676d907685e303c4879426384760b240168031005e158c1c287c10f7e1e7c3d7826305e21a0c79b481381d6053a015c02b10252476015908e88bb00ac22e46d380561b4a045c02b011524660158e3681fb00ac07e4913805637a2488c02b13a9147e015851e82df00ac0b744278056109a484c02b21e124060158ce491ff00ac4db48f7805642f2477c02b1ca10db6015836c91bb00ac82f424b8056092a16cc02b05b1235e0158e40919f00ac78b48cd80563aa2460c02b1719209e0158826884300ac21043bb80560eea1eac02b18cd00a6015802880e700ac03942a199be337422a8bd8839f2ebc12d8cba802b00ac32484a50aae0bbc0458e03016e184415082a51aba0aec15e83d5002a073c08b81bc917337246df48b3824a0432030c3f100c1078637581e0903b030c54042d585aa2072177c56705dd20de2af88368207048408148b187c6407a456c211208d22762b089008d371a6c34e86990109027e311809e8bd71b9c2f548918c363e9a445c6c3215d221e1c390c08f2b085c3ca48838056102411a8b8c90ef40442bc87828207039c081487188660aaa437c12101ce002c7f340618aea0182423cca3073e341a406c7371ade0b247ad85ef06b51f7e21190768fbb1b544ec47b7809a011c34a47238a5214dc4a54695883241da323c059009a012402e86990d3a363a2f8c131025e1b822eccc5908aa31722c2c04d008e32b45e8845519510c2635f83088a13397c51945018aae371226bc02b13aa140a254c02b13f10ff6021801303f90e4e0168b14869f02f457a400b8eb61f7c00542f5845204f417a8348867704fc70f430b8286161c28a42fd8db2047428042ef8056195c36a83dd0b8e191c05a820708423aa408d850485d33dcc7b28c90859b1b0c3648b288557030c817412d825a32941ce8c9c825b0e8c284406580623c1a031c02b09523afa030c12d14661fd4418405f8056012473b405586263d4a01dc387055a390c86540399c861c4201bc63b0cbd00d631d8de6805700d412b82fd06160bbc35786c30dee1c24030805f006e00ec03180651d7a215c428880f1ab600ac00b8b691c4a3bfc02a85c90dbe1b741a0839d0a0e00e439382c30b5100e631180390076307c7b888ac80ab00e401d8f5912d2188c2d5402b85fa0c2c17780350d5e3af442e873b10ae203c3dc861f0d8600ac174833b067a0e1c84a8c151f9a37cc1d383f50262088415585d9059a20340208054867700e401d88cd0c4616ac7b885c90fba1b7a174c06300c20d4417e830b05de00d43578ebd10a2356c12b86f70e12017c32c863b055a432c39382c30e1a3364460889d0fb900d618582ef05fa00e401d803506761a542e485ab0c5a0ba219dc03505fa0c2c17786af0d86018402f80390076018c0328887067616ac7b885c90bb621bc44183411e221b7c4388841002e3eea19dc035110e0c2c31382e98a7621da01ac30b1d0e00d417486350a762442174ce87006a0bf4384830b0dee1c9c17786af0d861ba40308037007200ec03185ab1da217241a988b1068230bc36f8b791a1e32e41748722806b091417e830b05de1abc01a8039007618ec30b862f04fa0a9c6df88591036197c2e485aa85df0c2c35a82fd00c2017c03180650676222c75e88511ab6364c17780170726093c7c788ee85df0bf418586b50676222c75e885d0e76215c3d7861f0dd2018403188cf06a21b2c854838711de369444e85f11166211c16382ef074a20ec15384d7069d0e4e1c980f50c960c2c1fe853b12250ff66cd853112810e4e17e830b0d6a0cec4458ebd10a2356c030805f00c6019431d8fc1219617244678f59002e38944b6433b86161ad474380f50c2e36f41858e8701ea185c17e863b048a018402f806300ca2164428881b1ab6432c46780171c4a35ec4b683811c550c2e3db830b0076224419d8ed111710cee19d82fc86170bf43db897900c2017c01b803500c6019418588f70726258c1c2801711723bfc169886310d63fec6b7873b066e20941d3814903820612185c7b707fa22e41b8830a87fb0bf43db833b867624644bc870900c200dc01d806305ce0d041a983fd0e5236a4393433b8f6e)) (q (ReplayFast.packedGroup 6 0x91c0bd817902b62e3c38c84e915d209bc66f89c120791c6638c81bd10da26ec3a4811d06ee2c3c52e8a0f0c7640125b0c11516c2111454e840103563fb40c24b618126196406cc0a301b2354c8254a9d822a21b43e949bb837a1d24436811d161e26ec54e8e7d14b921b64368caf0ae63532436c5710afe32ca137ccaf1956334a08ac659012610144368f6d083204541378514865b1b6428286ab065a06da57ac285051e184a137ce0f1aa506fe659839f1a39045632c8093080a21b413788dd0ace02dc08a81be84df1964049840510da113c7b6842d194e3fc46a9828d04de3df45af8f4116c12ba661d8af515d2317a5a6c07b10ed2c5672e8b4c956f15e40e349c18ef61df43b38e55138241344ba8bc493832e644188b9a934b1084803497985d61d7a4bac77b0efa1d9c72a8f4d021d23fe72a82aa884f03ac7ed416382c6109a46ec13b1fe121de0658876917318ec45c4833818225d2397c131156d19ae0918978885f1864217465b842241e2317c64913810e3630c838c8bcf1aec76c4393909e179a1b6c39511fd0ba631782e88603030c1c942f18c220db20f7c477182e11ec02688dc812707bc04982fb180907be0f78093028a421428a8c0500e2101420082e72042196c187811d0ebe2dd20f7c0930cb21cbc1bd8c04825b2d8c18f8b668127024c0c18093030204b44fb830105e2024c67280f703de20cc1568c5683df024c0c0812d01260bc4180865903de27dc67289f7179619ac12341ef880a3dac28a814303dd20ce0d688328cd70e4407b874d04fa0b9c156866b19e520ce07b874d072209f417382ad1a191b462b987d283df159c0f781b685e3324432c8698812720cc09689f70e9a3acc37d80930cb21b4437782f0906720cc049813f1c3e1112419ca7501250ade2b3847709da06da049c2b7025a27dc049874d088a061440fc4010505024e0498eb2856f0adc266c1431fe1024e15b8093033a3242049c2b70cb213340cc84ef01261cb2266c4cd0cb204b40df86998ad21cb2273c7231cb1133615b819f19210ece1db90330a090b5e06f84ba856f04b40c24247836a13a40dd412d82f605740bc812c83e31a646b4412d825a02dc2738eb30cb204b43a6881f088a021c0d081a9008e07c415b824683e3056c1bf82d706121a940f842d78b46091a0f8c6ab1e8e0b62096c15d02f604b20f7c567022e13b42668514825b04b42738eb2825b05d40f7817909ce04b20f7c1750cb220cc27381ef034a045c276851508022c520f7c17909ce1964419874d02ae056421684451ee6100428a8059172226943a4830d0766417448481ef048e07c480082d703c52e4627281ab1a9104b62b3844f134a068c3a6844f085a04b45c849a5934a10b43a649a59a7a34044d24b15962a2eac3a48d011a8d35260968d4799e62e5c5c84d3d99f2312c5d48c2119262d3472e881c9a7306ac6874d3799ce312c1898cd89a23068c687c12d18ad3436625831f1841207e06a881e89cf139c0d48c919da61a32273c17509cd305e74784768da31b4439644e789ce19641cd872c89cf305c27384ef0379305e32c8c170e5925f603d897c8c073bbc7b286031921334e66989a49a033f541d18f411759339651b80a30e9926965e98f411745255e2bf895686bf26bc09c89a4806f375c6ec8036856f18d41af42b5856e0ad40394bf5819602f45fa4b8d83063a923ddc40519c91d265c687bb0e9124060bd8ea4883703040668bde848f055c0ac862d120207bc20d905a83df056c1bf815702b207bc123802899df03140638cf299cb035425b468b8c2e1a2c6df4b15995e2c546594cdf8252048c6014cdd880a1112669cba3086a32ba668c0bd01862e4a661cc71069e2f7a617ce61201d1c0e3818cfa8cd730846498c710afe19aa13ec27d030d1c0e66085b319d909f60c280a306fd091e31a824704f91806300870297972f2c6174cb786320c546854c41921e246c295894a921f243c4af85331275196e6108c410cb630ea178c37b05e132b661084df19d132a620284bc85ef385c0a841df85ee077a653c6590e5d32462228f73083210046ce83b308e9323617c86ac81030204052441f8afe0f12047c41f011d29861ce8c8c81a708d406946e586722982224c63508911b8e37186830dc9298e53b848b14c5323e6268cfd0632330a645c11d069531f6094812f184d096612c83de83df056c0ab837f03de00a2624cc49011931b622c8d10979703245e54c2f979603346174bdb82c200a24f5c5b313d52e763c381ea844f012c1138072967f409478f8b9c95c72b8c59f4bcf81962f6a069c04701a521c66388ba910e233a25d0c04b00e52e465ef8f4117510556116823302a92e3e5c88ba1018e03045c74ba1974202ec5e74b918186032c05e8b9098cf048c2354c5d873606f25fbc047019e01ca5edc0bd17ed2f2e6478bcb17b531662bf8cf291d7185c35788ea98af3364649839f19cd30d64d98487137902261288089053d30be05f8bce985315f461e4b23808a2c8a60ac0eb0ed63f6a5fdc76710612f662a0854317a33f7c58248b196c20f7c5af475d88aa403c3ae88b0976f09b488a4bb5866602925d9c3e508a621ba5d5cbab086a10c45da4bab9a7610dc5dc4b9797be11546764b8d8e92115c2298bf296ef2e4c22a8bb696eb137c62b41cf839e) (ReplayFast.packedGroup 6 0x283c28b8d6f1d1226cc43287b90d960e14384856d15ae281c4898efb1bee077c12081c31e892b5e1bb8f570e52157c69445438a82150c570855d15ad2bc61c28df11f3637ec5788a551bfa2b5a1e2c0cb0789371621a869080a301440e3410d81d60c640864b2186322c840544dbb97ae0c545e245f18a0e13121a2c5f1068a0e9a1e5c3cb0ba220a26dcc6c30ac63b244e84da98b3a165c203846f096d097e30f8ebd2146097a6d1c0491d39224621788909b43186c1568d8f8f3e206c6c7409b8aae026a49bc0bd0196117a423c639108d224631d861b047625b4156882511220e9433083a904360fcc097830083bb07740ed822d126d36762e485cb1305178635786c30bc1366e31d82ad0c360e1411d870d1e7a20ac88f857f0cc1170632285db0b81365e1c28ae49b231adc6d18d729b1f22440f285e69b1b0c3424d90328017030422a800a9b171d7c61f46978812181434b4d8194de2cd409c8ab09633056c58c48eb870a23aa2c5c4cb040e162a261c385098535fe8658a4097b7057c5ed42098c9e3b0427d83dd0412132c2104d7995862ea2518c6c5146135c61698330969f18ec31f8b4e9ad3190c7184d5d961e2cda6acc64b1f0135567fa80f499cb1b141a185d30dbd294e5298e9115252df67d98b548fe31fc44d2c6c50c722df24c1cf5905e5200e5518487152919f636186de8cdb1b0c401446588ca11da0b1c6ab02c5162e15b89a4872716341c942d78b160b5a24bc0910cd90c8e3618496853f194414f42f586460bd221dc43b19c9036613580d8877319f41dc450982621422093c12713050e4e20283928fc7187c3f148d781c2101446b4d51846e3c82620c2331e41243e4878c411cda14e44864d4784ae0f7a686c2fb1bbd24b632b892c93bb017402b84bc86bf0d7c4ee4cb788aa3432236ccc9196e315216bc46d05ad315e62b8afc86631b641984cc58d863e8437046c78cf2149a24bc6c7092d323e7558cb098a306c468742bf989243d42a08543157e35d415f43138626323c628831519893116668866d1745308e2a1854116091d763ae8cf298272ab42a28aa09803150c2a08fde8ebb33b45ef8ce90eba31c258ecb370a7e2c72189cc8f06260c4462247f39802304c18c8c22892f1b1453f42778fe6125a134c26904ee184a467c4fd009a233a372c0c108ae3c7a15fcd47057e1b92699cd33143d352636c8d489a970e1c3658e631095297652e8a789a9304747898dcc8a1f16042874d47857e284a69ec3ff05ad10a6361834105920e142148f609693016c02c8353169134ce4fa813913cd20060ed88009a1b0f947244abf957e279c19e8a1e946318f42e58a3095c70d2c6858abf86822afa07dc51d01f637ea192c325040a09ac6c8829a957f287c19c8a6c91d70e1c51f4821960a04e452d47ff987e137c6a0465d8a8a19723f8c7f10bf51b9e7cc86610122102c3ff465d88260dba14fc24d053d183e72d8e66898b1abc36e44c3870e2902212c6390b961f442da81f7079210921b7c36f1fd6183a246c9ef1d2228e2228cfc916350d862cf86e70c2e1abc2e586c51b7e23ac42c88571032206c40787d10b6a19742fd86dd04260f2c246845102661d044108793047e04e40fd40138b961b142cf86ed0d660d0416489d1157e437c42184c3098a35bc3d6836105da090411f8012957f1acc7cf491987222afc59d8918908f172c47544438c0a110a33bc64b0572431a307c3851dca1c42305c8471a3d182644383391ec11816302860b0ced11ee304860f08f511962328478854702ec151497d996234cc1cf8d1a8cdb334405d8bd2890b01ec0608cd312fa1214804406f8cda2bd2033c06f00ce12ea2f2c2ff06a515d62f28ae30ae917965718cb08bc717942f180729a030ffc1db4ce587fe43f266ec07900f62e4a047c251011d1c16312870499af19248114caf8806129a64fc0e10ce625322baccb30aea32ba530cc9f14c232522adc55b19c51cae33a872a99a702ec4be8fc51e3d32ae18988b290d31f8443446a99cc23c7a350c4df18790cbe35086a9065d07760ed81dd213522d645a84b2994f1afc7c8429f840e0a7a648c13914f9315e54b8af91d22295a61dc6c31f061b7a1abc6170c760d5a60bc63f1737187c1ab4b8f9a6615f4652471d8e3a32c42bd8cae96cf2d9c5c74b9182b606225c7ccb30afa353a5b3c56f0ae632c23c1c0bd0f063c7a5b1c0d517fd2d861c8816e961f29c409c8ab295d32a347488a4e953b39ec5544a5d94ba15145334a0f8a5214d457049c1823a0cae1ca832a93771b0c1c282c91dea357a42fc0db1769207e09180eb0556393c08743598c3e0d6238cc6430d010d6611d83588c07192423f45dd966a3f7459c42c18802337215fc33d0682279215ecfe516b90aee31f8eb8856f011c0268476837f06fc69a4291881e1772143c2bb057a01ca137c2bf058201ca123c64b19ad077e19c885e81b308b40ef409381b2024c32c837d048d04568268f491331036606c80b7050e05ec0ae811501b2159c137428781b2045415b818101b204542b38d7504df180c3a642479aa64054713851481b303646c4874c81b304540498659048e0a1c148828b183209bc7b181a901b2111419d818484df045413786590e562a72123c115194e091c137c181103e1112123c093022a10b41538b611cea))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc1178cb51982075c018810d19262ea4673807717be00240d08c710b3a04c40948cf718420cec67485a10e9e1e440fe84ed0e0516865d480790186405a2cec20f00d201c403683d5046e08bc65a8cc103ae00c40868c9319ce01dc5ef81a118e206bc67c80c319f600242ce877f0e9e071c15585770af210b467b8cf3016e2ffa2cec0430e863d7c1fa8ced08cf13b467b4077818633040218cfb00ee02a43ac879103f607f418c8703189613b467b81311dcd0436117810d031e05cc0ba8bdf1752073c1ef410d8a920c5c625806900e201b41ea8cc118e2338c0bf818118422ea409080790b3a33e4233851917be05440cd877719ce1dac086459d862e312c0ce819f17be339c05d8b208a973d3c67c4549862e312c07580e7040631c226ac40507fe16a2254cc7119f211c628c8150862f06545ef8317184206340cc8cf919c6119e638807b01d200240e58181175202ec2df851919e605443bc875b0ea2136c59f904d19ee113c2168bfe862f05fc671411b89863572004c11b001233dc09885488013046c0048c4b16e60734649812f02523364610826981da13bc271808482370024625811b18e2068c0e68c930b3a33dc0d28cf90ada06845ef8a250ef61d5405e8e7519da1164056411b839a324c0048c4b0b3a33dc2b685a10b0633e428c811b0f062f7c0d68ce7062e09a40e3877b0ee6201407983850a950c5e2b6859d19ee16842c18cf9023614640a4800918963edc08e8547100e20843ba80f284d3324c0618ba90012312c0d68b730936119c238854304d2156a08dc59d19ee16842c18cf90a3210140a481cd0012312c09d804916e62dc45b785d9035a035467384ed09de138c7db811b023a1c6c687833709520f5404287030b8a33046108a6916520c8c18b86b10dc2135479345d98b3a33dc2d0858319f200246258bdf08b213b467645a1839a324c0048c4b19e6166406589570ef61d540d78ff717bd16760e68c930ada002462585070b2e06940d78cc28a9307346494543818602f45d48f2d17bd11ae0948b4c80130734004444785f23082199c18119c50a5e8198ce8840705c4610416182e62ea2043c17118e100262ab8008804b060c2ad40099926048c020856d19f2165c2cc8009052e2f7c06a802519d200cc26f8c21027e05dc0bc802b1752083c061881d086e41043be83ef07c6395467d8ced1de21a4c0e74025852e2f7c2b68025010e2c5461040878876021c0918b73038e20745d4817b20a6156c14a816116b1009614b8bdf024604fc0bb802b1752083c01680c3103a1e041018ced164625d40128cfa840736342ef8202852f048c05e80d30ef61df43aa8e55052e2ea403b904d204a405c216845919d240cc67642978246034c3bd876702ee20c4610400998e203ac649858319f214640048ba9103a01e417b4075837206dc14a8299066500266498c710b0633e428c80db0b0633e4091856d16e6144c81584271e623d14171876f0ed21dc45ef807500121e4c3ba87c901e6151c2a4844f070a339c14a8297053233041998bb512aa1eec7eb8cd8880733bc03c8435012f3cfc04b42ff8a3201e42b5415782ae05ec671415799ee15f409881c11752030c0e3877b0efa1d5472a840302ae33e42cb844717be01dc812904d202e113c22c842d19d212cc6768b0d0619055e5d48cf7026215f406181c70ef61d9c0d281ab1896339c0ab866b19b1055e5d48cf7026215f406181c70efa1d8472a815705ce11ac0d281a918962f7c0818077184202540bc82ff039d11ae2018cf7026215f406181c70382165c223846b17bd111e3bf87f70342312c3fa8ced12ea10b41fc440399ee15f406181c119e616741e1c3f10a11055e67b81c102ae05e413fc4db1841055e0ab827f03150ede0918c21050233e42b982f9962a071a178cbfb0ef50b8e06580bd19e600ac5ef4281880a160c28a41df89de077a12dc297198109266108177175108d667b84e519d9077e27186ac82c302f414c8bde810710fc1ff90fd16e6036c21f8e530c46020a069c5731449009611a823703820094674843717522e346564025885a034c11a823719b208c465a806d00d2016c3c5878d0eca16842f18161004a30841758265020631c40d08c4a804b08d45b9823700da01c40e09111210a0edc012856d02123a940c1817905f22ea463886ad158613bc6254161846a08dc66c812f046232d4018822b1982010c1078069038233dc6d4894d19e60fc4065874081a708d411b8cd9046232d41158cc103ae083c0368069038207a40f5825705ce0bac7968c211752058412d8caf0806024402380d31616073c6498cc119b205e40978c711b4e0424625802501ca0c541e38f75085a1d2c15541619912058465a81df17aa011c58583a31971077e0b08cb5022a10d465f83a31972377c2544161846a377c70c415f82be2f9c68b84551a25057e0af8be308a62f920afc45718d9018e2ec8bc2805300a41b9815b1ef100a601482e302be3a6a014c37305e2380431a86f500522bd46b3402981460dcc03182f11c0218d437a8161005233847be8af5078638cc223869f1169018e1b982f11b9e09244118e01045a028c03181d10c0206241e18bda83870e14384856d0a862bc40e1886314aa35bc36c8a0f168e131c5038563101a26cc57c863306fa0a020e1cf9b10c6) (q (ReplayFast.packedGroup 6 0x33dc03a8087880a10041fd875c80eb000448e804d19da116418b804d0a7a07c40368c71001227dc28c892112762d0437f872280db080c0c78bdf00da33cc22b841b00c233dc18b8c4b000204840738bb319da01341fd80d717523cbc812406d8322063c0308cf70286000406f8405008501860368c7102e20724030406d862e312c29e80eb21061da43ba803f00da2ea2030c191031e0c5c6258001001230840308cf301be1354021cba10535000603a83ef010e308402183d319ee04cc0008c710322068c0d581a71926312c67c8bdf0aee02f417c408787a6000463880870177055c64940878002021a03ac00118e205d4671400187a600042168043066e33dc099807518960c5c093831719261a442bb846680eb010c67b8001085a0cdc03a8c930176395415581279752136c5c68c208177010c000842d00ea324c3b4872e80eb03ac0998e4d1caa1dd401f8ba9209a2f7c0ce806c807f05f413f40018002010c0348071001200fc649812f00ea2ea405d8cf9024e0fe467985790d2210cc14b4127992601e40048bdf10ee33cc25a844f0ae61e0a05dc0751752010c01f8c93025e00040348071001202ec25a8cf318b2371203ac075008600fc649812f00020cdc1078071001202ec76b8cf30196255c3c0824905ca411414b40bb9926113c234847319e62f7c5e586a912ad01d6021803f192604bc0a48cf90ae614646c28075089e1e0c05b8bde80eb002449a893915ba083c0388ed715fe33cc2448483208100fe02183170a92312c01f8bdf033a066c6738cab0ed21dd418c806d8a9205240fd403f80860c5c62581250a920cdc107806900e200241998ba900da33e40cf8ce71a6e32ac15187690eda113c72a803f096a41342418cf280db0c5c625806900e200242df851919e6143466940018002324c18c80430002324c11a8c71062e312c092806d165e33e2036c02d008633b40008c93046a31c418b8c4b01d601b43b6875b00ea0cdc107819d033e2f7c69b80bb1e3e403c093844f19e6404c67b406d862e312c092810e800300045d480c3005a08d4021812f18e201d4676820f00da01a402d8071001205845ef83b719e612d425e844f1e3e1d647af85e319f505860008ba9046a31c403c8043025e05846258f4f073e33e40d98ce682c3010c0e0833702c100060e08043066e000462583d10002312c021812f046a31c467680bd076e33cc041824719d10ede6178956848f010c09781c1066e083c25480328003010c097823518e201d40008247076d0006021812f046a31c403a8ced008a083c03880090a2e35d476b8cf318b20f94065895720821dec3b98000848f042c51b8f2d048e2f7a1dbc0090e9908d66768043066e0f5462581250a8608d44808ba8846b010c19b8ced07aa312c09285431926055c11a806d0012030c21b843519d233cc19d83b68a87312c0b9818f0322064c5d48bdf1a6e33e422c896887df010c19b8d0e87ab010c19b83171a2101d66768043066e01d418b83d51a2231c21eac3171926010c097842d066e083c1ea83ef095315cc233cc5119f10fbe18b8c930d22071c5d4877b0f021d543f0803319d2020c679900f20322f7c0d78cf88067011401983e320810f5618b8c93017a0f465ef8161835a343a03ac42d00862dcc625812502c2324c11a8c7107a233e42b9869120562ea4065807519e50f460218337085a312c0928c93046a31c41238bdf049306cc6874247989602f42928529205508d66258043066e08d469c8cf8846b324c0218125066e08d45ef81a71a1d08d605e80d305e225d412441618086312c0928ced066e08d45ef824718e206440c98d3719f21164088876d0eb640940b04247846a2f7c625842d008603ac123819f19ce32ac3b48e55209a0c661998ba8848f2f7c03d8043189604942a542358086312c0928337033a066c0c78cf91a6e31c407581110ed21dc43ba87c9021a33cc0fd8ba9010633a426f817d184107ee638807909510436824807799da2e5c229819d19f1010e66c810d192601dc11a8cf3019608dc0fd822f196a00c4034807100da0f546608043041e002462c9041024604c40948c4b19ee3084076833b0d3616b211accd9046e01dc0388009046a3b5c1238f6a846b336411b8077010608bc0388069001204346498235097a11042d5430182ee31c211ac44f045e08dc67481fb196a00c4034807100da0f54660804319f6083c74586491fae02042a18f2d18e22f7c78f87590fae1d0c1e88123026233b42338c4a810700242488f1d0c92020a0fdccfb00120fcc1f78cf319d2124466b8f1c80ef33640868c93045e32d4018806900e201b41ea8cc1008608dc67d8ba900ee0c640fd8cf9036206ac0d98c4b18e22f7c18083f507d208d2180c0c3041e01a403880090e6a40e4180875519e610b4812850d889e12d20fdccd9021a324c5d480c3045e32d4018806900e201b41ea8cc1008608dc67d820f03f633dc1e9c0091dbd0c66649800900a6048c0988129189633dc61081b1034606b419d8cf918e213b45ef8ce919da1c0c2d084590ea60f4a0fdc13107ea143203bcce7021a324c5d480c3045e32d4018806900e201b41ea8cc103ae010c11b8cfb041e002403b8c4b02460c640fd878f0f261cd43b783f507de3d4c67b8ce903fb0cec6104077841e01a4038806d07aa) (ReplayFast.packedGroup 6 0x18e42e58425102a205c1a6882f081636d2030c06100da3acc51c406d8a62287c18e8db280c301b450f8daf00ea28e40368a1f0a52018404640759c2a01b6036831d011901b62b68d8720d50186030899510221c9439080f51476019425c89fc80cb18ec30d82ad04761c344b6882b0dcd01866d8837d060e3cac5098413116e00a44fe86fb0e4228ec26083850a8a37ec4318deb0e7a147202acaaf068227d2029c21f0446197a028c6d915721b4a020c63b070a22446f3403f8a3620ea016c09d011d00ae5f6802b17d600b46868bc0805b01245e2802b17d6016402d802d061e1d7c1738352805b00ac5f5805900b60d42015c04b00922f146dd804100561d7c5e0402b80a22e4c016804d17e6014c24b802b07d20f8c5fe8bf10b4600fc5ea402b809601245eb8bc5024a00ac0758bc902f22fb2029c17f17d901460c18bec8083007402d82e700822f540fa805104e62fb2028c05b05ce00740208bd503ea012c0248dbb17ae08545e28125009a2fcc1728b93005a01445e08f530eda2fb41358001018a26dc59183e317fa168c5f8405185ce377a020c049178a04941758bc117da05fc0c1817917a62e4c6688bc919ba40ac2138f450ed214ac47f403f80962f5c0eb8049178a36ec4bc8bc11bbe0b9c7fe87850f1e2552015c215062a22f2012c2c10a29003e7bd8f1e80131dc43b387fb0ef601445194001807e324c000800902ae31c2004c06d17be014c67980d5007e324c0158ba9018600b40128e55000233dc0078c4b0246010400480eb055610b41fc8ced07ce420c561876d0aee1d1467c81b308de41bc2ad8c9707fe33ec67484dd00ca085c6108cb5010e3302029c00119ee0fc401f8c930b0200ac5d480c301b900ae01587710ff6000467b803f1926003c62581230012014c638850f19e6020c67483ed0afa28ca029c001017500ae0078c4b007e00ac6494025801e312c01f8c930ed20094015c831084e0c046104025807e324c5d480c30ed21df40008cf7001e312c091806d17be071c2bb8cf9035206cc6388ce700c201e41c1881301a21dda000c03f1926009462c803f00da2f7c000802b027e051466c8d0f184201b45ef81a718e2003c625803f19260004418831f0ede1da417382eb0f2639546718cb500ee076c0fa8cc103aa2552012c00f189601b45ef8001004a33cc015813f028a308466c805300aa3d4c673831504b5014e01f8c930ece1dec02980c31752020c6564053801e312c01f8fa31925009601f8c93001e312c09180cb088e00fc64980cb001e312c091806d17be00240298cf9035206cc19d81c70efa3954012887080a701b45ef803f1926014c63881a701a5014e09f803f1926003c6258d79001e312c0368bdf007e324c00080cf17ee11742008ced19d2416423e8426801f01b45ef803f192600040d78cf900ea308409a80b905c600ac6798579001e033c5fb845d080233b46748453076210c41f5400f80da2f7c0d78cf9034231c401f8075184202e46498135000200ac67985790a3200245d48dc5086a100c02982ab001e1d3c19d87db078233a205cccf701ae33cc1f880b900da2f7c0d78cf9007e324c2bb80dd8012142206bc0b900da2f7c0d78cf9007e324c2bb8075184204d402380010012035403983e10a1102e60368bdf007e324c03a8c21026a011c00080b9019601cc67983ff09b233a203ac07509b633da03ac06d17be00fc64981af19f20004004813b005633cc2bc87d280db01b4638803f1926002403a81ab0da233e203ac06d18e200fc649807501a705e42ad4075984201d43bd875500da31c401f8c930ab605ec4cc8ba880eb00fc649812900da31c40698c4b034a01d2069c0d300da31c401f8c93014e042c09181bd1a1e156c0a2817b05022ea4679904f02a6255a069c06d18e202ee01f80ba81a300fc60a8c9280db00fc6498a290eb21dac03684271895021e18181db00ef095c1398fef175101b6036803f192628a43aa877b16e601dc04381b119f2034c66c82f501ae33dc09880d081af03b434d81de81a71d543bd803f192604bc06940d18aee2892043c07700da00fc0a480a70376343c27b8b7305ea13c427986ac80ef01b401f8c9314521d643b18c2102521a241738077064e343a03bc03f19263084094834f001206c467c846b0aee33cc46e8cf680db00fc6498a290eae1dd43ac876300f6029c0008cc105360e6c1ca8077184204a40748689069e0544173806d189606c41828cf919b2150487a406d807e324c61081290eb21d8c34487570eea03a435c815109821dac5b88b6f1ea60c6c0368f9c80ef029c14d8395000201dc66c813d06a101de66080a7053600fc6498a290eaa1dec3ac876b025e021c03b8c4a810f0c540304077836201d60698cf880db1d5c3ba87590ec600fc6498b7116de308409480e90d1209940a78151098203741c190ee80c3048c791404380960a6a01fc3171896018467c819318e203ac0218cf721061db43ad819d17be266401f8ba88087018467c8193033e06740008143010e01b406f804280db018467c8193033a021c000806d009a2472036c06119f20674679841b062e312c0c98bdf001233b43ae807707ca21bc0fe40618002018467b814300da31c403a8bdf008e0344015845d00e633cc676840119d241643eb8809021901d6053806d00c2))) (q (q (ReplayFast.packedGroup 6 0x24b414d897112620e046f8848710ce350c40d81350fa9080e31d804d008e080c49887490bee14f44158d5b1096389446d8c1b12e1080e0c8814283fb05d402b805b0405040e028803d02ea015c02d810303fa080e1618001055a3acc44941fd80a2040c2168047005628dc79580a303f724c40f9c115033507c60ef8a37130d077e02b805b0586226c156800083ab015c026804700b60b0c00082ad0d2a21ea0cdc04d008e2ddc5dc41039d8614c43db892100a2040a0c8c54f056d05d60ba8eb312e505d6026801b0032007400f804702ea254c0a986550e9214b42af893e82eb040c4948553056d040e02680470aae1d2206ac6470e01018e0288d9e807b014403180d5007a41a4026804702ea24cc59d86071c0e0e14471403d81aa018c32c8051009a007c023805d005634c469783e5007a30cc0cd842d08620f1c696403d807a0b9c03180511a62013469783e5008e00ac060804918aa064406a865902061d943f084950a72124a01ec06300a234c40268d2f07ca011c01580c1009633240248c550322035432c803d003a016c6ef8c33005e048429d8493196e1fb410982111caa000465e904d03ea09b45d8419b8182124c3f587ed0eaa395478f904d190205dc5d8419181aa018c0288eb3008e01340ba893082672d244694125870a23ea06ac0630c0e2cec7038051008e00ac02680d5033604cc47d8125070a06420d1c0470056013402481a28337018c028819a83472a4462d419b808e01343a4855720d2011c015804d01aa1d242af8b3b0c0e381c0cd8967070a23a20cdc19b0a5a253a0cdc52d070a239206acd3108aa34ba031c05100c614f4555853d01a9035e06b8922824b25ec6db812511b5064609989868317011c015804d0096332c22a8ccc80c70134028804700c6054c1cd89330e9200ac024819f03563ad45e785570316115462f8c851dd2109a0c5c059009a012402e8c5b1a86320c28785151a890496023802b00b2013402d830f06a20cf409241538ace0ada031c05100c60e0415b8047009a11942e4847908463acc0a9897b0a62250a0a9ceff0d861ac4432880f0dba154c75541438a5e252a031c06302670144759406380a204cc031413588aa16cc666413380a204cc4bd81430d6204d20a1c04b00920cdc19e834111b635c445d413380a238341c08dfb10c61cdc099896f0d5e04d419b833d0f860d044658885142e22ba09ac6230c8630ec2e48946826704cc1c08dfb10c61cdc02886771e36223a099c623070237ec432880f10ce206402886af0266190c61d85c9026904ce0288d6307020f2c3648623008e00ac02481350b9220a4262836b08aa0f340998c5f13a20c540a18cbf0b4634ec0a987d90a760f020a9c7670f1e3da20a1cffd1e9622b209ac04d009619fc5b6860515e9049668c84551a29018e1c0892b12623bfc43187370f8619dc43d4051824a014437b87290ad2018a028c12500c6050c02885690e510146092806302a604d40284175967611e2077c04b008e192c15240518dde016402e85150c8e014438f818b0fa614f42af819106f603bc0ba852909850646323871f0dad062e1ba86470dad04d6031812502a61c7c29e8381026a382466a80ef82ea1b0c3878865101e03bc36d41758202237a09ac1531c12054c0318125026a006c02c8109033e06ac0c341358e3e1bbc1bd86fb00b601641a9805d0a2a14f40258019003e01242af813507021f4c32587dd0646055c0ba8eff120604e446f417590ca21ac407873b13a217243328161854e2a620abc5291145014600c801f066a01420a9c063024a1a620a1c97b024a02342948d87128504d619886ab00a104962ab806281df0d0419e889e81bb1c344158034811f17442e680f480c7306404780dd0a6203bc4c384c101aa15b4023804d0092151403184131b4616444bd85850d9e2fd481587fc81bb023c092894b023203744af4127809a012426387cf12f6141447d81390db2236a092c0dd0fa61ad404780ef009a012c02380490232253c32181cd21ce06dc1c0815b11ca368c4a18507198a3a4419b832d119104660238049039a0d8a086c04d0092368c3e784c71d860d7428289171d221b6446240ef808e013423b893101ba248c298831d124103762b680d481af15046c38920811f023c06ac04d0092016402e851509f9023e023804d08ee015c02d872503e6141c2c8864d1d960b0c00280d70c8603542c2808f07420e8c07782ad01ba223a077c0f501bb1ac4662408f809a011c0478cea81af0134025892b125221ec36186b1055a186c44c89250b8a439c2e48381006d0356392805700b6193476582c3008e013402486430a8a439c0db831d0702056c4a1893f10fa23941eb82ad0476219c6d082a081a701340258645210d03463218b9a818b18f479c40bb831203bc0c540b18d863ef41eb407380e6355c77c9085099637bc36a864f13b202c423a8207084102c626586a71df237bc36a864f13b202c433386730176180c14f842081770a4c80640b18d4e37bc32789f9083218b423f82930c2501ce77c84091bde08ac36a864f13b2144c25080b100e502e677c8def0456368c08c84a10411023e5ee845519e1021e1bd806081070e946fc8d6080ef1afc16c86ac80eb011c02682b70e722772036c425102e20bc05b806d12fe08e47c4406d8b3e) (ReplayFast.packedGroup 6 0x6e025802b0206006c1c888a0803700ac25c833900960074015803d00b6016408183490036042400b801f00ba23a41ae8529184a23941e3843f1ffe0612025c01d005600f402b805b00b2040c1a4801b0212012c0248d8300ea01f4450835d0672342426d87f280fb01d400c802b003a00f402d805902060d24748807d06fa42ac030407d80323a4444780191d1238d44358e2f0a7a3f2a03ac02b003a360c081803d0032227c46189630265015e00c8381070e0e146c188c2807b00ac00b805900ae013402e80a50b7a14547d884b48057005c02b805d0056257c03a803d12e201f406984b5072a0cd41ec872281a7006400b849d1236013402580471d06227408688fb024a252c148889280fb01d400b805700ba12ec1ca865700f900f602b804d0096017484380d3007901d601580190e12236c1c3897b00ea3a441c888fa807b193c25d402b805600f4052c05b00b20d4c0258049065500f600c802b007a0e1405280ef95963a4403040a5913e234c35b82c900a31b0c709403d803a006400b8047009201441c08387036a3f2c461824f0079014600c87090e52016c02c802b06a601444748c4913d10146015805100321c24394852d1b1223941c88ae280a314dc455402b80a20e54015405180560b4c36c8e92807b012c023805d054a03bc16b402b80a200ac00b80570096011c02e8381054a03bc01e402b8056192c00b805700ba00f632b84ba8057014400e80190e12005c02b804d0096016c73482a70e5600ac16186730b8600f4052812711b502960318881112614b429c887d158a21e2031c6cb008e012474484f91c6a07044358b45036d00ae023802b002e015c02e825705720f7c25e84bb01462d7c7be403d807a018a028c24500a101d602c804b0092016c394835108d9014601e801900a201d447d4051807a0064052811900a2230c093c873182e232a08cc8e91102305c4a840518c2208e401e801d003204644318d6f00a2370443a4119870e1b2c6f8870f0a5a2d9449e40a58c1a1f72028c0191ade4264031403d9d8a007601e801d00a20294081c103002d014600e803d00a222ac450816502ad014600e803d00a204640ad88e9024e14d44704127807a006438486f90551046600e803d02b6006447188e911e61b0c44b834101ab219440786da814b018c0b284e680c71bc447d401d807a052400c801700ae0134025804700ba0e14031801d014a04646fb8e3510d637c406a810d097a12ec20c864f0b8e11fc3608b44823322ac45d852d02ba228a086c2450572192c73440d592e2254429680d4814b422400ec019007a1c2405282a9014a04343188063007a0072086c063014a00f400b89dd0c4a007600e86470dfd007600e805b03ea005c3378dd080c700f400b8063014a040e35e85bd1eaa19a44ee40a580320e1401e8149014a040c4cf8880820700640a4803d0a6e029206ac15d127902961c2895f112620946cd8e3512e621ac6f8897101a601d64bd8e9111b5014601e805080c700f47ab805182ba139a01ec017009a01242ab805109fa163401e40518aae052400c805100c624c432181271296056c2a2841306de23ea031c5310032014400b8da30a761ad408680631242250c25686430d86056c49f835d0c2e3ae2028c01709360144298853b00c70064086890c80a3246c2ae8142808735dc2988abe807b015c03186ff16820e4a00cc03d000a006401e8017008e012402185890b263172021c043002e015c02e84bb00ea194c389807c8087005c33a839b008e010a01ec03d218a014203ec04b008e016c14d82a5048a4392031c5830c990146759803d0aae261c01e811903e100f600c801700ae01742b28715097500666c4894f0a52259a00bc04d008e0144031801702a624cc3a4855f00a200f40318047002e054c499810312ce05d424581df04ae00ac4a783df1772028c295891e802f040c0268047014a005c34a801900fa2484296892280fb005c028803d02ea040c052801900fa028c023842d03e600aa03ec05700b60b0c00082ad110214b443e4019802e040c028803d02ea015c02d801901460b0c00082ad1126191c4274019808e013400b8695085a01440158eb303f5005e0818051007a05d400c813502a6005c03e891b0c66246c1be80d4826b029408186f7121d005e00b8904814b014401e804d008e05d405281350abe1d2209ac04d008e04d43ef8904826b3b3c0ea40a58206014401e8175009a011c216801900fa1f7c00bc6190c76016402b804d0096016c02e8923091e33346a180a5054e19844158d5b2196231c00b8c1b1c4a2492052c63b0096011c6cc829b124a0e046f885b31efd01f6216801904ae014401e81750c32011c015804d0e92062c20684870a7a2e1c03e80a50bed01f631d86e9105a20ac1a68d5b00fa07648658d7b1c4a07fc1c2879104850296028803d009a011c3a4853d02ea121c0c581a3085a006412b86190056012c15382b105360e040cf8d7b1d6a219c1ef81231036066c69287d504e6392c65f401980a200f40ba80470056015c026804b0032016c16180a500020ab4496887b07be066a081c05100c600f40818135008e01340fe8531121a064448285510e9107f6028803d00c6040c29d813483e314c44a7413583fa05d4023802b009a012c0f88a371236186410182a71b32)) (q (ReplayFast.packedGroup 6 0x2074694400d9dae00262ae874c800f378480a87051951000e00380091a42000c0b88c7f001a0fec2028d231a4a003c694905908a61f5c4049048801f00342028d250a22000c0b88c7f0016314c0be87d3175e14a42428222801b000c0b88c7f001234840058c5302fa2ebc21b800d061634a2006c07901d6146480540098006002c629800702e231fc07580090ada163c2c38d251a5200342758d2308a64124404880b0fae1dac3f0902d021e0ebc0279111085a4062006c003000e05c463f84010012161c69485190016314c2c78d2501d60ecc0be842d175e01e4063809680130cec003c003001e002c0038d291a4e000c629817105fe31fa003c007175e349c00180090016314c07590830eda1d6c001819d13322fb2004c17118fd001e0be80038016314c651800318fe001c2b680112055001e651800710fe349a001c0071a4e328c43f8ca30ada000c0058c5303522fb40bb8c67175d001e6518007002215b40058c53205631fc0bb8003000e160c6928ca3002215b45d781890016314c09181c70efa395482781a917d9001e3e9813f194615fc01e4003994634a42b987d30016314c65181230022071c3be8e550ef61d9c004813f205601dc7ed8c7f01ca000c003800d02ee16645d7901712ea348421691110212340485c82e7085a40cc6918d952222009c3be87870efe002c28286d501c200ac7af81eb1a56168c65d402b861e083c0fc820d198d00262cb8d27194634a40058c53024600ac0048d252106109c0038c7f02ee2ebc40e80c30efa25d42848e55085a10dc1fa80951a4234ac2d18c9f039d0046065802f1a49002e02f8d290016328c0088d270aee00ca008c13b0022002c651805f1a5200cc2bc803d9fe23492019c7d30023004402f800b0b310046005805f0b2e002c651802f0ada00440058ca316fe04bc0948d0704d230c2008c0110016328c02f8d29038e1dec3aa88050a8e146463f81a1015a2fb2008c05f1a52004401984ed1a4611645f681a1007900ce005803300be165a01ec00b030d00ce0058ca300be1b44694402f96fe032406180bd19c62ebc5f6822d006500ae06583c280230044005805f0056165c3e9402b8016017c6948b7f09da348c22c8bed035a09a430540118016328c02f85731a51002e0c68c7f00be34a428c800b1a4e15bc6c281cd023a065c5338d1f0e362c9c1c490631551003e0be8bae8017002c20288ef01be04740c68c7f09de13b409b805f1a5206540cb8bed1a3e02140078c311b0a14640158d1f1a46341c067809f044e3f446958cc7062216cc534400f97da01ec06f84051a4603fc0088001017e02a4007875907d21d8c69581410462341c1328cba8023348c119809f02aa089c01e8fd11a0e34ac6638dc7062227aa007c02f17da01ec10780450156003c3ac80110e8604ac6838237045234ac3ca8cc68017063463f84ed1a46017c6948d2507ca114c0ca8bed0016202c824408580be34a422c84ed1a45017e0cc8145010a13a469384f51a460f9c65181d70362155c68f850907423a9c671805f04f1021627b84f116fe03b4042814483af02f40d78bec828b06c430540cf873a0002015c22f005500ce0a280b71e5a18a45768d2303ae000403f82751976086406784b10f7612cc0198d20828b3cb412281d70002033c5bf827b201a08d469081451a562e141108aed0f7612cc69180339a4e15b40e68ca3019204c4019414583ae0004203823101162fdc65183a31a0e051409e8278846b12c42d18b8483af3cb412b807f16fe2edc1338271197640345ab82b9051634ac5768cc71a46075c83d8f4b1eed08b621e84412005088e0ce8bec805732ec1148cc700e200ac000817102fa31fc5d781cf13ae1d3c3c4865a843f063c5f640e18a5e14ec595403d845a00f202fc23307fe038402f421781962ada007c459001d08562e49054842318ec31e8b1e80bb19441058c1b12ca0a941ed80b300b9082631c8faa840f032c20f4203a056352a0ffc385047622a20fec9d11d5e35820fdc2b9048a149a0fac35506bd07ce0ad891883e3154c0a984fa83bf0dcc85841d98d5e3efc75e41d58a82151456a41a38a521f4a0cfca7102022cda0cdc5351405064605282f283171b0c06a8efe82eb1b64653416f848a0ae41ca80b71c7503c6078810881bb18ec06e416d8476097a0b2c2c9070a0d9474641638d0e1a0c7cb40b987ba154c0a980b909f9055e105839505a6140a0a9c55300e501de0918e71022101ce1ee8072802f005c03b4029802e00a20a1c01711ad050600b8140826b005c2f14133802e2d82093c017050d049600b826e8233005c15a410d802e058a081c0170ac103f600b84a081af005c12a4015802e0052069c01709ad029600b82ee813f005c441408b802e247203ec017011501d600b80fc80c7005c47e405d802e244202dc0170a3d016600b816e80af005c04f404d802e0db2025c01711ed012600b824a808f005c466403d802e2302015c017104d007e00b83ba803b005c1b882d4803730f418f8c60803318f41b040178032155c023801700320074026804909fa163c0db4019807a00ac00d80190972230a00cc103113e00644b188d280370064015801d007a015c00d8e91003e4224447401f803201340238e891afa018c71a86370c860a9c4358e691c5e184429e816d01ad) (ReplayFast.packedGroup 6 0xb1c04a8ab319aa29c204ac0091d01023e00481a2811300243e9402d8d8a00b2043c5ff161d01c668e851918f501b62ab859880d302543508d3e80cb037c4d3405b80e201a425b400980123aca016c5cb0411002600284b9005a113c392800901ea01b430d82ad00ca169437e86fb211218ec1bd8061215a291c043838100b6219c40d88a70902200c71085e715b6076c069405b80b600bc55781ed05e5021e47888ed0ada00d477e805b155d00d6156863b10ce21ac40d873b114e2bdc01a402d8b4a0dd400480651546002403288f111da01b439280f50ada00b41798087070e01f452340878d92186c156863b1be2249c01b886710d6023c2e7881b0e76229c57983a4805b2d4403685a50e4a002407a8dfd005a42b4043406d80ca1694844800906ea26aa032cd870e4a0024844806d01ea0abc15385a500ca0e1437e86fb0c761bbc4e380b9136618642078f990472090411f80b11bae219c43287e50fce206c3dc913300c227540a580890b6203744008ecc81bb26cc207863b137a30d42a2845f04b20e32044c9b30c32222431d89d3174a19444d086130d0a07dc1fe80891d9a0ebc21540b980121c9407a85a5211201b41538065070a05ac5a889bd1dfa21944318d6f22660184164891304720784058c6cb0d92268462389d280db1c9400480f50b4a01941c290890c7601b47dc89a10162271c06e868f0d920d6c4e98e35017221ac77e89bc81bb0e146eb88631ade44cc489806081633b0c058406d911a22241c2863b0ada17bc06e806c81631c9400480f50b4a01941c290890ada02c406ecd5b110e37c44d0802f13a502c64d98619111a22241c2863b00db1f2c415805387520e9432f8661025e014c1e24065870a1bf431d823b0e1a10bc0328da11e7a1e6441589150f82010202dcfb70a9a016c089403d863a271a01dc0dd0e1a10bc79e8f9910560ea41d2841302d2229a016ca47085e2952004c5a506f6422401d838502720024392803d12c626243588395005a222c05883370a0e04746e685571e2900f64b1899280770024392803d06ea00ea01ec03d06ea4224004898b06821acc6ce888b070205f43f8817121bd00f61ba86fd0df60024036803d2196142c432406da112266a01ed089131500ee84489a8805b17242e58f591321002600483751c4600260aa8725005a002452283870c561aec89989fb0a1621947cd8df1032200f2004c03b02ca0e045c1806d02ca186c31d8155005a16946d08867001101b60b283810c360554016823902e6219c2f6800996d214f41c086c30dd20c74004806d147d05ce0b283810c360ab431d815504ae1c9440d865f12fe17243158dd109720bcc0b98f5503b505ce32890d5089905961568155005a0f5c435873b0c560e941a084b91eaa27820aac3850476059431d82ad07ae219c0aa85a482cb0e140b5823b02720d5401686c30e4a05946ea886710c635bc2b189ed1eaa16f430a8a5303fe1bac52f855d14d505963928139005a18fc3218a7b014a297a016c16519aa05cc39281950dde0e541698175168e140c55682050a5e011c5498159016600b20cac16502ae05cc392819500fa2c440ff85bd15dd06561c28df110c635bc2dc882482cb33540b9872502ca0e540e6819513f60e146f888631ade22fc412419582ca33540b98257032a06b61c287c4832b1c940d685c9032906b635983410c7e30ec03e803c832b1aec31583950b62169c6e881db03ba0c34280416599aa05cc392856d02ca00bc517416586821acc0b282f31eb237f42e48aa1007a190c61d41658d660d043618385085226ec6dc826302ca3e4c064813107ea17240f390411eb225aa0b9c5a506ea169430d82ad0c761b0c0b983d7006e219c2e485cb02aa08ec4c141738c360ab41c0838502e605f601782f282e725fc4178817134a1f440b8c3c903ee14020aac61b1b1d0516721870e81f33064393405b8d560b7407c805a82833eb45ad4137870e0cf4662412b8c861972089c6d908c5043e1a08a2081db298467e83a1199d01fe03f8299052a217a073c6bf191901b6052865700da0bca072c0c5139a1552070cae915c1037e748899c81af2acc29f8aa6819f290452185411495031e0468c231639030e52e8bd914e214fc53240bd8e5a000a056c1490f7902ae6c58c62805f00bc4b28c1b049a094416f890880cf196403340a98a52149204fc62708021024221409790c2214c42d8afc812b136c3da40858aae166a039c3dd00e60f3a02fc1cd0aae165a02ec37f0005013e365898e808b0e24089403d8c42304a019c3550c1d008603e8020805f0e5402e402b839a2c62013c6bf03dd007e16e83248023011c1dc400f803e035a006ce5b0579002e2a08fd88013151426140078812129a001c0071a4e000c26d8c30800f001c0048ca3002215b40058c53000630c409082f880130734003c0031862001c2008026800f0a0c0038d250016314c0018c310242328c1788956800f001c00184cd030d001e0068173175e001c0058c53000630c40738121001210b408787691caa413410f40098012404a006c0031862328c006800f175e10fc013c4df1a41003e216800b18a6000c61880e70242043c3b3877b0ed23954826800e801b002c62980031862039c090810f0ece1dec3b6875b1946001c202800d175e2664007cbed0352)))) (q (q (ReplayFast.packedGroup 6 0x2acc0148a230d7e070c35787c30d8a05b442b81e5101e074c19b82150dbd074e0e186af01062acc0b681e50d8a05840148a230d7e0c24083905503861f0c42b880f02c2172442684c5164e141c0e98134833f070c59b86af02c2020c559823b0386187c0148a230d7e3af442c879f181d05860148a230386020c55982c300060ddc35a89cb150a29c40b08157165905860e1802914462ccc161800306ee272c1568847166d020e5448029833e272c041837300520b0c001402982c2070c0cf89cb010600a4572861d0d6e36f442b885d0f5e1cec0ef82db14e1077e19c8f33074a079415381de82c3067c4e58e390107070c35b8161047217bc2fa808316663d7442c88571036203c59b8d5d068217ec5d28b2c810719645598161047e17bc0cf89cb03862cdc1a0885510ae21743d7873b1f4a07940fd80a315ca0ae404183a70192086415987a50f1207a215ccab302c2067c4e58b37038617bc42a885706820b246ae85f9050e0e0476e8b950d8a134a0b0cab3033e272c0e181610f6221647ae8b33166e3e946b081e505b22b920b0cab3038605840f282b916663d7416b88568573079440c819f1396070c16e8e29122629c41c0864b05723b7471e81f7172a02dc2cf8b090c8217ac5728b37053e1b1455e42dd8f7e0b5e3d78fa5166d0586559819f1396070c35b82d7122638d46c9885d0f963d745998dbd02c218743088ae51d7e12b42ea41618386067c4e586b71b7a187457280a3166e05843d042d79036067c4e583810236091416e8b3305ae2cb42cf82de85af070c30b8e2b1bfa0b5a16fc1c31eba214430b819f1396091435b82870c72419c205807d161217ac57280a30f420a9c345848108910b760e181fb1dba05bc0518b9516122b942cf86410bd5067e1738257033e068c087800500b9067e86682e7033d0b6605181fa85af18f4584410f84f6000a004c009021d050600481408087002402142d5801239aa108c00904210b460048d548047002401142c3801220fa160c00908a10af60048d80856f00245be42b580122d3a157c00918ad0aae00485dc8067002401942a980121232152c00905790a8e0048a2c812f002404b427d801209f2150c00914c50a7e00484d085370024785429980123e1214bc0091aed0a56004874c81ef002407b429380123a62148c0091d2d0a1e0048e9e8507002473242818012396a13fc009125d09ee004872881f3002407c42798012261213ac009129109ce004894484e300244c0426f80122362136c00911a909ae0048a7c84d300245244267801229ba132c0091549098e0048a1484bf00244ed425b80122be212cc009163509560048acc84a300245a1424f80122c92126c00912b9092e0048958849300244ff4247801223e2121c00911e909060048b34846f0024558423580122caa119c009146908c60048a76845b0024515422b80122cf2113c0091695088e0048a8a8443002455d421f80122d4a107c009150d08360048b5c8413002457541ff80122c4a0fcc00915a107c60048b5483df002454141ed80122c5a0f5c009163d079e0048afc83bb00245ad41db8012277a0ebc0091591073e0048b068387002459c41ad80122cc20d1c00906fd066e00489ee832b002451e4191801228820c5c009132d05f60048ad882e7002452b4171801228220b4c009152d059600489b482b300244e44155801226fa0a9c009139d047e00489ac8227018408f8c190225047e0048153023e27fa0a9c009091a047e6c485311a6503f603981531bde3be408b8595045603f2089ca01027227c2076c4a503e237bc1ee85530b1503960728d8913390396004853113450036004800c80bb002402e40df80122d4c64882f281ab002415e85311ab9022635b82c92035021e004874d0f4603da004c0090fa614a404490891b0e00244e189c7010e26342de85351361023e19f912a8113023c06a85bd00121f4c60c80df1b0e021c51186c30d623aac84484b91d6634cc4fa872d04760e140448a1b0c7e37c43868cc510c6210419b8d6f109a047c2e48dd103b6303206fd0891b0e00240308b3709723acc557872d035a022459440d580121f4c04791331b0e066c7598d87010e03546c3808701be30dc59481ad0e3e2cda06fc0091f1902ce60c8b36808f0e542818205008e0564059896081bb00d46f840d589722aba069c48b08be116c0729050819f2984076839f0746336a05eca9503862bea05cc23b0dda18f424582ad114e186c41688351ade1e6c3f7873b104a0d6c86e840d082210541d482d1059e1cc415540b18cb202f2044c6d50b81021e60c808712c612e405880871b0e002405c80cf0112034c2948a4081a70d0406940cf98022a7205cc0870162361c35980090172033c05282f30c7e3aac09b40b98162021c1a080090172034e1c3818a817300246c38a410a52290a058c0091b0e021c66a809506821acc0588c3b153e18fc32182f31bfa3d642ed8aa0816300246c3808719aa02541a086c30b923d6417980d51c49025603e800b1539021e1a08009012a1f4c75586db0dc61b142e484b91b0e14a40434095812a00243e9852905ce002408088430f5a212440c83411b0e1acc5388cd515660bb437681e51ba231bc01785c9165a167c3628839097e01f4584830d0c820bf42db8c0503ee270204acd870592) (q (ReplayFast.packedGroup 6 0xb1434f838104a6059c02180fd055a0d541c589f103f6088c3e380f5108e36443ba885914fe03a432880a5029e003c532823d14b218f42f5404b84ae0ab400081d71ce601741c880431a1500b612b8003215a0ab4000805d0c3618ec0ad8df50d3e1a9406c8043041e1acc3618fab005a172413583f71d6d00ee2b681f9023e090c12382690c760a0401a884a806f00dc01d839b07020e441ca804b0d6a17847028a46809726bc52586b506420cf45674027816e195c23b84eb004d00de01d839b01f20e44025811f07020e54134861b055a1b2c01b85c900020a3c1448ee305e6172c12a404b872207e201dc39b0702012c01d868d072a01cc00081d7051a0b94078848101c6076c1388227044602e424784f903d6079c0e086951fd21c72071c48105ca04cc0b680e302aa0a5208ac42f022a25b20b6c63b1afa0a820aac63b072e14f4388886710c621ac3cf881b1ade1cec02041338902054c245848f02aa05942b3839681e304cc078816882670d5415240f18c76186c330870d105501ce0258395055a05a201dc0f1055a03c4025839b070200ec1ca82231d121f0440d813303ce1ecc0f5855d00e504ce2b68ec316a200a4029c27104f208440f5823b0c361bb420987ef0f9a20b4029403b81e215b40258381026605b431d823b0c3600ea0b6c63b04763ee41ca8266826718ec11d861b0aa20574291840b1e7503c6078804b026505a607281338272097a025c39b0702012c0b4863b026505a61ca82ad03e9012e1aa839b02d2012c1ca835e80970e6c0b48381058600041428289072a1ad460e85370a6205b416282cb14f200a40f281e3009505a631d838102671f8c0788fc710c61cdc17040f1872a0392066c3850bc102fe078818480a30b2435b838500a102361e5886b0e76219440788670fce1b0c6728345011a0f34399873f126e0ea406680bf08bd0236435873b10ce20643f385b50b76116c230820703760ea2021c08d0682044c0998042811b010c14b831d0a6e023207ec65902d100f632c80fc804700f4011422f845e008a076c0ed0045074e0e9802281cf039c01142f59ab2008a04fc09f00450b0e32c82c282df05bc01142f18d8e008a177c8a5004504d609a802280df01bc01142a38cb20a8a093c12700450496092802285db18bc0114015802a008a174c2e900450bae33c802285c729cc01142df970a008a16ece1100450a7e14f802285b73c6401142d99de6008a16bcddd00450b5621c802285a30ed401142b9a22e008a15acedd0045018e0318022856739e4011405780ae008a14cccf5004509467298022847f3f0c01142339d2a008a114ce3d004503e632c80f8842b19bc01141ef8c96008a0f6c64900450776313802283af19646a941ad895a008a0a0c49d004504f62528022821b12ac01141098cf6008a07ac7c30211023e35c808e813f101404f4073980e0b5202dc13d0429009e23d8026809f0e1c304401f872a007a026c55f144e05740868ac1106d008e03985370fa63064027804d063a01cc03e80230282271458180d1219a2ab2011c0730a620b6c12b8023000627145568377143a258c07a404d98320134039855d00e9013660c804f000a013460c807500e501360e6855102ba3b0c2cb8599080a016c026404f863a013a0a0c53100e5013e039853100e61ad45998a6b11ce2ab402787a91389013e03988e7155a013c0158b0281fb18d42248d3d089501ce03982511b1214a40d6407381f203f403981378aae0734023c395008d03f602f823301ea01cc2838399219a07744dd81d680e7155c07e81dd01ea05040f78073070e0e4469a40fd9bfe0b42039cd89035a01cc0f6854518320772039c53d1b1230640ee829901f201f40f780f501fa01cc15a805f0a0e1ac409b40fd867a042c0e680fd0b2e0ad42838d4b0d0e04da0b4c16901f21c5a10cc2b30f4e071a0f9c195055209220ddc213017e38fa0a3c221070a089a023c2d3028e047436c8503008e08a41a381bd0a0a13fc057845c81cf0e4411f815b1bea1a943d486f50d5607cc0b381cd0aae08640dd8f2d01cd08fe09981f3052905f6247848b02f908be32484a30d2e15d210cc1170371085611785e4826304c40e388690f0107ee1068133194107a6106831d1941077e2a286ce83a71f0c01e40d7a19a29b44a0884b1652190c0528b0480eb14c40144065a0661b6427e8401076500f601e800503a500f603285310079019618e853101ae1b0c35781cd095a189c71081df10ca203c032855700ea43342ca80430f39019636181df10c61cdc6b781cd00ca269c1c28977107901d60e6855700ea16542e485f083bf07cc5a889a71ad226e20e9c5570a62073473c831d01af14ec4d8400b8016035a08cc5130a2204620cfc80d10c63c947168d6c821335cc03040e7830a0624073810882d31a940ad8f0082c3206c3cf82ad0bfa17cc209841721ba229c1df8de6810705a42988537151e0c7454640298536020c559816114e20b2c08d81c30052288c0018377183a272a0b0c1610052288c00183771396067c153864b204600a451181c300060ddc4e58b370f86215c40786af033e0a9c16981610b92307c59686c50dba1b7c28383370746074c2d18309030605fc3f441d3800605840148a230d7e16bc1818068833f067c596802914460b4c59b81610106) (ReplayFast.packedGroup 6 0xc41d08013070a08dc13285450aae03e4659401380620e741d08c19063a0a1c0e6800f048a0a9c1ca90ed0f52007c01582c303f2004c0ca81f100522dac6e586b9059213040f28e8d0f561e5c362820c806307341ca830f0562008408e80f918aa01dc652401f801e0ddc1538c6a801f03e4010800f00be1f4a007c02b0062003c1aa838500ba007c01990cb07ae083a019c385004200ac019824b049a00d40a9403390ce00dc1c28b810c760084015831d006605a421781611ded007e1c28157026e007a019c385004200ac1398275006a056200fc0210056092c126815301ba08aa007c02b00423064007805d044204dc01d400f803e43341c88dab1c460144162800f0d72054c072831d21961b2c1c3849902b100c60158c1903b600c40fc801f007900c660c80210056089c18e802903b60ab4283835500ba004c5a8805300660b4c1068ac10d6222640f84021805630642b6868d00620d54010804100ba076c152820d1d561ac444c815703e10106015803106aa00840098c19003214a40144021806215b401583851b1200841488d7b10c635bc0208529010217bc30c8913002201240c8408180620e142b68d89005600841488d7b10c6219c02080810a52095c6b788650f5e206c3f3863b018a0a9c04380c5056209cc1bb808303220b2404780d31bed020629481ce80830e142b682911af621ac39d88631ade219c40d879f01020104049827e810314a40ac40219b1200c41c28c190ada1a340108037016e2fbc08a80f6804300846c4856d052900c604a8081012e0064018409780560254294823681033064015809503f215b4346811f00ba025c4158d5b219609a45a3802f0101025e30d82ad0c76229c6b580c5090200444ad8264812b30642b6868d0056056c00f8f03072236ac71187a90d56003c0ed80e5070e14a40ac83d90206035a049c52904e609d405c8158810717f420989130321008612b80b718322d44346802080eb0a9415584130581014612487a91c46003c0c5403d801e388a015c53101f21ad46df88511ab6019c8658051003e00ac6c4800306ee00f46bf835701c9019e60c8d8900e901466c48c1900ea362401586b500a236fc4288d5b219614c40338d7f019a29b2033c02b0d6a36fc4288d5b2196362402887a91c46039407c800e80a314c401ed0cd1b7e21446ad88591036206430b803d005e0bcc7128a31155d00f66df8859103618f430b83851d720ca411c8ba5059900ae35a8d89183214c40148dbf10a2356c8658051005600f41c280671bfa4334040c0950e0d019e60c802b01621a346c485310052130c3d4911d001e039201ec07d014a00f2028cd89183214c4014863b0c2e0142015cd89183214c4014863b0c2e00ac028c6b51b7e2164428881b1ab6432c52d90cd072a2a6c1c283291be608e47158b00805714c40158d89183200a403e80a502361ad401ec6171c0a37cc534401f895e007a010c0a311623df200fc0371dd9006676780a3083a1bcc0ae831d07b2157434e86a3007a019c02480be8027006460c8013144e0a92009cc19002615b404b4019802615b460c80930161004e60c82a51832089c09b8c19044e07e40ca801902920c3c18e81c304e200bc0f88013041900661ca85d7044d004600880191832079a00cc019063a175200ccc19180e004600880e70022433405e801901de0c741c38531149d006600c853d017a1ad400880e31c16004405e8e05219a293a00cc0bd0d6a22e2008c0e1039a01441ca80ad0a7a041408e8047005e01f444a81bd015e006400881a3010202ec0108d4880231b6415a82050402233c0088dad065e0942003c1cd072a04740de80af112a011c36c81050006017400f82df056a001c467401980a202f4017853101c20c740288083017a242c4838ae115be006403e8ad2815b038c070831d010602f438480ad15a6365c068819f1bf626c450188630e6e0b8416b40ad80a20e5407081cd010602f405690d081c714c405e40e181060e1407880bd010603840cf80e3140903c60288b47052903be07187d281c30384071c5370179038604180bd01c62b9c6f88863101a038450240e3805e0142070c051168e2b7403e81d480a3038404180bd01de038404189e3017a014452a40e18e12038c08780bd063a14c407040e3810602f41bb80e301ca1ad447340e38106038c1c483790179038e05e8083182e034452880a5149902f638480bd01c60aba06bd03f01ae34c205ec0f104121c2486680fd017904ce1ca82b481fb03f40b88963010503f65a380f10529038e07190cd02e503c60718173219a020c2ab81cd04b6258c023817081c71c2418782af01ce1c2418782af0f520594856911d02e10366297817081af05f415140738a7614bc15e405984f634d2025cc9918fa289201fc57d17f100c629a8082805b1abc359824880433f8c01040078a26001a007c25700ba4334025825700ba03f40078387020207ea007c257055a00040eb8e7300860174025815b1bea036465c8c7b16f2003c1c08031005a066a018c63b0062095c02e815b1bea0b1402182ad0002075c7398c7b16f22dec30d80f50d6a3f0442b821d00b201cc03089e70d8600fc34040738c7640dc156885d0e760eb406588511ab63f041f988571b2204a403988d101ae14b482040738d86134a007c15b1bea))) (q (q (ReplayFast.packedGroup 6 0x9e00781cd027a15640138594809b003c011403d80522abc4e380d1160900ee357866d1ac1007604082bc80172abc4e3884514d90026004803d0016007488e803a80130134005800900f201fc040c52f002101fe012800f0fa606b404d8aaa80f315b403e800080eb00bc0ff407182d2047a037c5370a520af2034c00f05ad016e2b3800080b3073405b800080a7306403a4051983207ca024cc1903d100a660c8028808f306406a400d98320032022cc190235010660c82b6807f3064191403d98320a9201dcc19020100ae60c829e804b306414d4021983209ea00ecc190445002e60c820c801330640e14001983209ec0008009001600740088295086e10d47b38d411a02353200ecc190002133c13d800b17160024048800f003a04340108edf004a3a8c045813f1a3a370c659839f00b21ffc21d806e80433064000800b04f61f4c6a78b671832002c000827b09b6010461f401d8fa621b46a681c90af600946a74017869600aa005cc1900161f4c6c480290a7e14b40f5400b9b121f4c29b829280133064000827b0fa6002400e801719662e8c4368b671886036c5ff84cf018e0084173911d063e002c608813902ee0d9c061402198321f4c000827b16ce21b406d8bff014600ec02e815b0041005e60c800104f61f4c0e4803f177a15bc2b880171775007660c800104f61f4c00e81cb032e063401e8eed008a00fc5d88b9f0ade15c428c8bbb17722ffc267811d023500fe60c803e808b306413d8044807b306400e800104f600f4022cbbd007f0604087403d803a06344fb8c19031a065c000827b023a0afc1a58bad00e2342c0c080291c46130a00ecc19000209ec3e9886d11ba2d9a004c01d0011005e7f88bb8801330640e0800104f61f4c4368b67080a00242488ed7013a1b445c58c6309da138c1de811d09de005c645802b8086347200ecc190fa609ec000801d021e05ec004401d9832042c0e0800104f61f4c087801d0043306400081b7037209ec3e9886d16ce06145b180a3072209f403f82e7025900760c180098ae62ef2000cc190abe008427285070002042c00e827b0012337c29e87d30a6e071460c8529005209cc0e782410d861b3c35888651dc2203c0888d5f0dc21b743b6875f06862c8c61c40219832002400e8001008a09ec3e9871d18520c7c418806905ce1da4248802b1caa061486681a900ba311401f82570ff215f45dd400998320074022827b1822157c60c8001008a09ec3e9831f09b60b9c29b85291962301412080091939007660c80210fa614a460c80450002007401e810704f61f4c2af8537004a323c120403d983209ec3e9803b1746011c0bc803d18d23274075807900860c3c45987691caa1dd40a7815106aa14ac02e82570131011e60c827b001e06245c881ab035208a402e403b9832008200ecc19003a00860c1810e803b306413d803b008a062401e801d0fa6008401f81b3008d00f600782fb1aa20d2c620803d05d63b1a023c57d12f900f600782fb1aa2016c62082f100b9008660c827b067604fc7f88020803b306401d80010216011413d87d3014e06d400e8355071e44741a5804318f62eb4075803d207500762af8c1904f6000401d801d02461f4c0548b9e803b306413d801d020e1f4c2be8295004a10b440f8c86807730640bc810e803b351c02e40019832011413d8001003a0694621803b1805007660c800104f600746018045188600ee3e9857f0afa317c53a8c6080633064087401d808a06bc0d88053183206c413d87d30abe047427b802b171e007401840018092011c60c827b035e01145e981b10076047408b83a1073e00048848bea808f306413d80451886011c60c827b009203fc0228185034a06a45e240499832011413d8049035606946218c550742000460c827b008a310c3e9857f0afa317c6308143073e313a024cc19014e03fc022827b0fa6012402880530e3a1244034405389d206d2028c0ff008a0612024cc1901fe011413d81b118860614023c7d30afe317c2488b74808b30640ce81c904f6003c6c4804500922f0426d804717f1012660c827b039206640248c0309b6318408781810049012660c800f04f607240c9804900f61f4c075810f03020144029856b21061da472a84db0cc62e62029cc3d024202a2028c1c9004b009414a40499816136c64380478a2a027c14a4045983201060bf810e807b39543ba866301e500ee60c827b17dd00de0d18d02804311140104035801e0bba019c1cd05b100c6294811a8057010c1a58c9d0afa346a010cbab0021007e00780e68027011c140400f803e004c00780f90002046402f401f80421f4a00cc26912c6083a009c0191832004c00787a900560a9200ccc1900620c741438013001e1ea4122801f054e00ac00c8269046e092486586cb058e130435c886510c620e436687b905e61a1432881f71cfe0a7476681b304ca03e42a28b888033007c0158013055200ac00989630032013c107401992c600ac009801f05060ac401083a3041e18ec00c40318026003c3d4801f0562008460c802b044e0884118822d0c760a0c19c804f0033080c0224013801e1ea4122801f054e008460c802b072a286487680130d1a089c1108147045608b45c080d70d9237c4164801910ca07841274013839a0c740078245054e0e5450c87a90056) (ReplayFast.packedGroup 6 0xbd200ac001063a0084016800f001a005c16f400d802a000418e800d05ce0062006c00d06d2006c00085310059006e000802d009a006c010c53b0021006e00780010052003400b8f59059a07bc6b9885d0e7621446ad8857101e0b9c0d6802b054e006c4c18055155e38946af83ad0a7a42ca00dc0011ae621643cf861f0d6e0b241ac823b029209840e686708033007c0d1401585ce007c02e400d801e039c00d800f0002008400a801905ce010c1a5801703de0bd40d18cfd19fe00340e6831d192a01142998011004e443411f4021802a06cc00782e70696010c00a81ab0042039c01940218002006c6398be1039a06c40178c94802b005401881a700320b9c021834b006a00846d3801f0066006c6398c95189a01ac67f40358002073400a8187072200ce0078019002e0b9c17a81a28063000418e801905ce010c1a58017006a07340db8599005a369c0188d1718ee2f9c64d8c2b00f604a407489570a620bda018c001001e006c0e68033178e31d46328c0918f2030422b812907e600c2019c01b001e00dc01d8c27185a030422b80330dc900ee000801b00f60734074803b0096146417b403b81d201ec37287570eea11c201bc001039a2f945f48bcd177e08941f9801b001e04a410b853b04ed00d6007801b00320b9c021834b002e056c17a81a3006e2f846828cff08ae0304419803387e6359200ac00f000200540e680e7001e0064173834b002e0bd40d180ce802b003c00d801500320b9c021834b002e00cc01a818f0342056c17a828b0346325467f8313189a032c03b4035801e000400c81cd0372165409d8511024d00ce01a8001001e010c1a581cd02b606f42ca859909da04ec288815f024a00940d188eb006500d67e780008067010c1a58cfc80633ea410b4015801e0054000402f869e048c6264021839a000200cc00f000206b4008831d003e01ca00bc0010042012401080170d961b2400c820f005e087a00cc01f0002003c00b86cb00420c7400c8531007a0b34536820b0265005e0008021063a005c00f80890a622aba00bc00100420c7400c82e7005a090412c8545156a219401880010aae433400b403180020c74120825505920e140b581e08043000418e80190b921acc0108009150221046ad801f000600341c28040800700243618dd50c86000c16040218002003c1a085c900ce2a0401d884300221cdc0d682d103a5006603e8021001e00042ae801900650086000800f0042004403c80a1039a1484289813480430004007861d00fa15742e4802101da378c4288d5b003e14cc0228f9501650086000800f03fa03b401f401b8ada0002001c0090c8618fc03a4001804200042ae8035003e00c400d87d3000201bc2968003009e0ddc4e38aaf1bfa305c594404f801e05bc02e4035803600d43e940318fa6006c018804f006b14b401440318fa600c429e8001003600d40294031801e00c4361800100361f4c02885e90c3a1c2c008886505ba050440785c9098a141c38e81810531014600780310002006c3e9805103020a64029405180a2006c00086af1b7a21446ad8eff0702159c0df40518fa6006c19b80510b92000400782dd00a714e400840518d5e19f461d88430bd23ed200dc00100fa016c00d804f0fa6002400b8541003e0af200dc00100a2013c2b38053001e1f4c2b3822f0036041c28a8b668037003c08e830f0ace07b4173804f00121f4c09680ab02ea150426584c904823aac00d84e105da02d40314053801e447415e82ef010101463e9804f0002159c03e800f223a016415e82330a560042027c55d000100e6007802d001603d44288d931ab6039c01c81df009e27cc84c8c1713ca00bc508404f801e00b400586c3039a04f42ac807d0086165428381d88073003c073802d001603d44288d9313ea426406889e700fa2832016c00f01ce00640058039049209540168041846e0204007834100121b0c1238243046e07740d681ef00fa0994321854508261b3c61d886710ca21ac2e487e7101e1cec08489831abe0a9c2e983ad126e282a01cc00b0082064400c81cd001201f41ca803904c5010600489630032090400481cd00fa0e5412c8039917e04aa00cc00f0012002c2b68043003e0af40068051007200643658f9b10ca218c3dc8d6f1df61a1402082551d12013c0a281230192084c10c4041801e0024006805100323e6c43287b90d0a07dc40782c71e12172424f82b901bd006600c80088073002400c800f058e002436585450582003407680df0b3e41946f84027801e032c098400b8016009c020805302b2015c5d3800b004e0104029815900ae056c01c405780120af411b8385104a38d4435802f1be208d2029c00f0016009c3d482bd05a6015a020c0270016052409b80399d8a0af2013c00f00160024173856d00d201fc0138081085a06b400f81370582014c26080710a8a3bf4041886510d6203c39d803904aa09a4358833d1dc2425428385c903de00ac15383ab03822b1a01cc00f00123bf4435873b10c635bc43387e70f3e15143218e89029a052c7c58163041e09bc13682cf011a010416a82a700720ea449b83a3025e1a440e3825d0efa086c5ce40838a8a104c07d407f8702002c7768137001901e60078298801704dc29886b50052007c261806900e6013400580110d862d446d286431fbd)) (q (ReplayFast.packedGroup 4 0xacc00180d90321000e000800f000a0024016801f039a155c00986bf001604f400385070566004436180030d62219440786dd0b92005415e811d00ca0b8a00ac00f0002001401681cd0aae0acc0404011801e0004002802d039a155c15980810481002e00081cd000a00b4036400780be0002002c00f000200140128557039a0acc0104005801a00040078557039a001429d8011035a0acc2ca800b0a22018401c80230146049417440058002144c00a8005001e00048668557000d0016007800d0002005c00c86b500c2005400d8011063a18746b088511ab6007409e8215000a003400780010d8600e401187a91eb200a401386ce805300344f982bb1421009e00685450c863ae44fa401d80020034007801700c2006400d80111ac221446c98d5b063a00540e885950a7a009401c86cf1f1e008c00f816f13e5006e0068001001e005c0308019035a3624012803905a2008a00cc00100320c74016401980020034007801703a20b6c008831d0a5e064200bc001002a07443a3401580020c7400780010032074400a80170016447416d801c8033000400781d1002a005c00c80690046187c6c4800b223a165c04282db002214f409e8533007a1c645e840199b1244740234017801a007c08940158a260002006c00f0002003400a8017035a) (ReplayFast.packedGroup 0 0x20c74006800f000207342ab8005005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25718 : (runProg 6 (evenMask 217) (s25718,get4 s25718 0) p25718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h46 h64 h78 h79 h87 h96 h106 h107 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25718 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z948 87),Z5339,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1859 68),Z7042,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z206 65),Z4164,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,(R Z5503 u124 124),Z1127,Z1127⟩,⟨Z2030,(R Z7369 u64 64),Z2030,Z2030⟩,Z2911⟩,⟨⟨(R u42 Z456 42),Z4419,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1330,Z5727,Z1330,Z1330⟩,⟨(R u107 Z2239 107),(R Z7692 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3206⟩,⟨⟨(R u78 Z692 78),Z4729,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R Z6597 u64 64),Z1553,Z1553⟩,Z2472,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z5395,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z7117 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u78 Z269 78),Z4260,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1179 87),Z5538,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2061,(R Z7448 u30 30),Z2061,Z2061⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z548 4),Z4524,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1366,Z5819,Z1366,Z1366⟩,⟨(R Z2344 u110 110),(R (R Z7747 u30 30) u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3293⟩,⟨⟨(R u79 Z742 79),(R Z5099 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1614 32),Z6787,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u114 Z2600 114),Z3533⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3858,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z5423,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,(R Z7172 u64 64),Z1966,Z1966⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z341 4),Z4314,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R Z5578 u124 124),Z1224,Z1224⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7577 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z2999⟩,⟨⟨(R u68 Z589 68),(R Z4638 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1407 32),(R Z5847 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2404,(R Z7816 u64 64),Z2404,Z2404⟩,Z3352⟩,⟨⟨Z758,Z5147,Z758,Z758⟩,⟨(R Z1735 u50 50),(R Z6900 u64 64),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R Z2661 u113 113),Z3594⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1100 u30 30),(R Z5461 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2003,(R Z7286 u64 64),Z2003,Z2003⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z379 68),Z4376,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5684 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2217 107),(R Z7647 u30 30),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z633 78),Z4669,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1472 u30 30),(R Z6100 u64 64),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u79 Z2442 79),Z3413⟩,⟨⟨(R u65 Z851 65),Z5313,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z6982 u30 30),Z1818,Z1818⟩,Z2699,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z5361,Z958,Z958⟩,⟨(R u68 Z1864 68),Z7057,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z214 65),(R Z4177 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1160 87),(R Z5507 u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2034,(R Z7410 u64 64),Z2034,Z2034⟩,(R u57 Z2919 57)⟩,⟨⟨(R Z490 u106 106),Z4482,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5731,Z1338,Z1338⟩,⟨(R u42 Z2254 42),Z7700,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3211⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5073,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1566,(R Z6705 u64 64),Z1566,Z1566⟩,Z2488,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z5400 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z7123,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2783 117)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4287,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1193 32),Z5559,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2067,Z7471,Z2067,Z2067⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z557 4),Z4540,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1381,(R Z5829 u124 124),Z1381,Z1381⟩,⟨(R u46 (R u42 Z2349 42) 46),(R (R Z7767 u30 30) u64 64),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u79 Z746 79),Z5111,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6828 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u114 (R Z2608 u113 113) 114),Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3862,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z5429,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u110 110),Z7233,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z351 4),Z4340,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z5582,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7604 u64 64),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨(R Z1441 u96 96),(R Z5851 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2424 u15 15) u43 43),(R Z7832 u64 64),(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,Z3359⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5170,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1765,(R Z6931 u64 64),Z1765,Z1765⟩,Z2666,Z3613⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,Z5483,Z1110,Z1110⟩,⟨Z2008,(R Z7306 u64 64),Z2008,Z2008⟩,Z2899⟩,⟨⟨(R u1 Z392 1),Z4396,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R Z5690 u124 124),Z1296,Z1296⟩,⟨(R u107 Z2222 107),(R Z7666 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z638 79),Z4694,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1496,Z6305,Z1496,Z1496⟩,(R u107 (R u79 Z2446 79) 107),Z3424⟩,⟨⟨(R Z887 u50 50),Z5320,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u4 Z1828 4),Z6990,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2721 53),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z5368,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1883 53),(R Z7081 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 Z2751 117)⟩,⟨⟨Z228,Z4182,Z228,Z228⟩,⟨(R u87 Z1165 87),Z5527,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2052,Z7429,Z2052,Z2052⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4498,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1346,Z5743,Z1346,Z1346⟩,⟨(R u107 Z2273 107),Z7712,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z734 79),Z5083,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6725,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,Z2499,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z5411,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1935 46),(R (R Z7136 u30 30) u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u79 Z316 79),Z4298,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u32 Z1202 32),Z5564,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2076,(R Z7482 u64 64),Z2076,Z2076⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u4 Z564 4),Z4548,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,Z5833,Z1391,Z1391⟩,⟨(R u46 (R u42 Z2354 42) 46),(R Z7786 u64 64),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,Z3317⟩,⟨⟨(R u79 Z750 79),Z5130,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u1 Z1663 1),(R Z6855 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3568⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5449,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1978,(R Z7248 u30 30),Z1978,Z1978⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u68 Z365 68),(R Z4359 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),Z5586,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z7635,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4656,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5865,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u79 Z2431 79),(R Z7852 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3376⟩,⟨⟨(R u78 Z797 78),Z5177,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1788,Z6943,Z1788,Z1788⟩,Z2674,Z3617⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4130,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,Z5487,Z1118,Z1118⟩,⟨Z2013,(R Z7342 u64 64),Z2013,Z2013⟩,Z2903⟩,⟨⟨(R u65 Z421 65),(R Z4411 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1313 u30 30),(R Z5699 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u107 Z2228 107),Z7675,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z679 78),Z4704,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1532 78),(R Z6491 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u46 Z2456 46),Z3430⟩,⟨⟨(R u114 Z899 114),Z5326,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1836 4),(R Z7015 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2726 53),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z5390,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z7110,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2756 53)⟩,⟨⟨(R Z253 u14 14),Z4187,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1175 87),Z5531,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2057,Z7438,Z2057,Z2057⟩,(R u121 Z2930 121)⟩,⟨⟨(R u107 Z529 107),Z4506,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1358,Z5749,Z1358,Z1358⟩,⟨(R u46 Z2299 46),(R Z7722 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3260⟩,⟨⟨(R u79 Z738 79),Z5087,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u79 Z1598 79),(R Z6747 u64 64),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R Z2504 u110 110),Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z5415 u124 124),Z1023,Z1023⟩,⟨Z1947,(R Z7157 u64 64),Z1947,Z1947⟩,(R u53 Z2807 53)⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨(R u87 Z1212 87),(R Z5569 u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2080,(R Z7521 u64 64),Z2080,Z2080⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u68 Z580 68),Z4623,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),Z5837,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 Z2362 46),Z7805,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3337⟩,⟨⟨(R u79 Z754 79),Z5140,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1698 65),(R Z6873 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2637,Z3575⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1079,Z5453,Z1079,Z1079⟩,⟨Z1995,Z7275,Z1995,Z1995⟩,Z2859⟩,⟨⟨(R u68 Z372 68),Z4363,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z5661,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z7642 u64 64),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4665,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1464,(R Z5870 u124 124),Z1464,Z1464⟩,(R u79 Z2436 79),Z3385⟩,⟨⟨(R u1 Z823 1),Z5189,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1802 107),(R Z6972 u30 30),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R Z2689 u50 50),Z3632⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4144,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1123,Z5493,Z1123,Z1123⟩,⟨Z2026,Z7351,Z2026,Z2026⟩,Z2907⟩,⟨⟨(R u65 Z430 65),Z4415,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R Z5705 u124 124),Z1320,Z1320⟩,⟨(R u107 Z2235 107),(R Z7686 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u78 Z684 78),(R Z4722 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1544,(R Z6529 u64 64),Z1544,Z1544⟩,Z2463,Z3446⟩,⟨⟨Z926,Z5335,Z926,Z926⟩,⟨(R u68 Z1851 68),(R Z7030 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2732 53),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z950 87),Z5355,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1860 68),(R Z7052 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z207 65),Z4170,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,Z5504,Z1128,Z1128⟩,⟨Z2031,(R Z7382 u64 64),Z2031,Z2031⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z461 u14 14),Z4420,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,Z5728,Z1331,Z1331⟩,⟨(R u107 Z2240 107),(R Z7694 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z695 78),Z4730,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1554 32),(R Z6600 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2485,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5396,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),Z7119,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u78 Z274 78),Z4284,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1180 87),(R Z5539 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2062,(R (R Z7452 u30 30) u64 64),Z2062,Z2062⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z551 4),Z4528,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1369,(R Z5820 u124 124),Z1369,Z1369⟩,⟨(R Z2345 u110 110),(R (R Z7753 u30 30) u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3298⟩,⟨⟨(R u79 Z743 79),Z5100,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1623 32),(R Z6792 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u114 Z2602 114),Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3859,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1044 u23 23),Z5424,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1971 u110 110),(R Z7201 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z345 4),Z4316,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),Z5579,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2100 57),(R Z7578 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z590 68),(R Z4640 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1412 32),Z5848,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2409,(R Z7822 u64 64),Z2409,Z2409⟩,Z3353⟩,⟨⟨(R u32 Z777 32),Z5165,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u114 Z1744 114),Z6914,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2662 u113 113),Z3595⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1101 u30 30),Z5462,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2004,(R Z7291 u64 64),Z2004,Z2004⟩,(R Z2885 u64 64)⟩,⟨⟨Z384,Z4380,Z384,Z384⟩,⟨(R u121 Z1280 121),Z5685,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2219 107),(R (R Z7651 u30 30) u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z634 78),Z4670,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,(R Z6168 u64 64),Z1473,Z1473⟩,(R u79 Z2443 79),Z3415⟩,⟨⟨(R Z859 u113 113),Z5315,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1822 4),Z6985,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u114 Z2704 114),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z961 87),Z5362,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,(R Z7067 u64 64),Z1871,Z1871⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z218 65),(R Z4178 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1161 87),Z5508,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2038,Z7423,Z2038,Z2038⟩,(R u57 Z2920 57)⟩,⟨⟨Z493,Z4483,Z493,Z493⟩,⟨Z1339,(R Z5735 u124 124),Z1339,Z1339⟩,⟨(R u42 Z2256 42),(R Z7704 u64 64),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5074,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z6708 u64 64),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,Z2489,Z3493⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u68 Z1006 68),Z5401,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1919,Z7125,Z1919,Z1919⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R Z303 u15 15),Z4288,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1196 32),Z5561,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2068,(R Z7473 u64 64),Z2068,Z2068⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z560 4),(R Z4544 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,Z5830,Z1388,Z1388⟩,⟨(R u46 Z2350 46),(R (R Z7768 u30 30) u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z5112 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6831,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u114 (R Z2609 u113 113) 114),Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3864,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z5430,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1975 u110 110),(R Z7237 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R u4 Z352 4),Z4352,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),Z5583,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7617 u64 64),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 Z3012 57)⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R (R Z1442 u96 96) u124 124),Z5852,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2425 u15 15),(R Z7836 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3372⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5171,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1771,Z6934,Z1771,Z1771⟩,Z2671,Z3614⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z5484,Z1113,Z1113⟩,⟨Z2010,Z7332,Z2010,Z2010⟩,Z2900⟩,⟨⟨(R u1 Z398 1),Z4408,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z5691,Z1302,Z1302⟩,⟨(R u107 Z2223 107),Z7670,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z639 79),Z4695,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1497,(R Z6345 u64 64),Z1497,Z1497⟩,(R u79 Z2447 79),Z3425⟩,⟨⟨(R Z888 u50 50),Z5322,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u4 Z1831 4),(R Z6991 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2722 53),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5370 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z7096,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨Z244,Z4184,Z244,Z244⟩,⟨(R u87 Z1167 87),Z5528,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2053,(R Z7433 u64 64),Z2053,Z2053⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z4502 u124 124),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨(R u107 Z2275 107),Z7715,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3247⟩,⟨⟨(R u79 Z735 79),Z5084,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u87 Z1594 87),(R Z6730 u64 64),(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2500,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5412 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z7144 u64 64),Z1937,Z1937⟩,(R u117 Z2788 117)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4302 u124 124),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R Z1205 u23 23),Z5565,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2077,(R Z7487 u64 64),Z2077,Z2077⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z566 4),Z4552,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,Z5834,Z1392,Z1392⟩,⟨(R u46 Z2356 46),(R Z7790 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3319⟩,⟨⟨(R u79 Z751 79),(R Z5135 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1689 65),Z6860,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2623,Z3570⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z5450,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R (R Z7256 u30 30) u64 64),Z1982,Z1982⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z366 68),(R Z4360 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),Z5655,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2140 42),Z7638,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u121 Z3038 121)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4660,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5866 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u107 Z2432 107),Z3380⟩,⟨⟨(R u78 Z799 78),(R Z5184 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1790 u43 43),(R Z6945 u64 64),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2675,Z3618⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4132,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,Z5490,Z1119,Z1119⟩,⟨Z2021,(R Z7343 u30 30),Z2021,Z2021⟩,Z2904⟩,⟨⟨(R u65 Z422 65),(R Z4412 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1314 u30 30),Z5701,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u107 Z2230 107),(R Z7677 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z680 78),Z4716,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1534 78),(R Z6492 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u46 Z2458 46),Z3441⟩,⟨⟨(R u114 Z908 114),Z5329,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1837 4),(R Z7021 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2728 53),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z5392,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z7112,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z254 u14 14),Z4188,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1176 87),Z5534,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2058,Z7441,Z2058,Z2058⟩,(R u121 Z2931 121)⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z4508,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1361,(R Z5750 u124 124),Z1361,Z1361⟩,⟨Z2308,(R Z7726 u64 64),Z2308,Z2308⟩,Z3261⟩,⟨⟨(R u79 Z739 79),Z5088,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z6763 u64 64),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,Z2505,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5416 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1951,(R Z7162 u64 64),Z1951,Z1951⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z335 4),Z4308,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1215 87),Z5570,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2081,(R (R Z7530 u30 30) u64 64),Z2081,Z2081⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u68 Z581 68),Z4624,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,(R Z5844 u124 124),Z1398,Z1398⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z7807 u64 64),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,Z3339⟩,⟨⟨(R u79 Z755 79),Z5141,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u65 Z1703 65),(R Z6877 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2639,Z3589⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,Z5456,Z1088,Z1088⟩,⟨Z1998,(R Z7277 u64 64),Z1998,Z1998⟩,Z2878⟩,⟨⟨(R u68 Z373 68),Z4364,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1274 121),Z5662,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z7643 u30 30),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3072⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4666,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1469 u30 30),Z5871,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u79 Z2437 79),Z3386⟩,⟨⟨(R u65 Z840 65),(R Z5190 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),Z6976,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u114 Z2693 114),Z3635⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4148,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,Z5499,Z1124,Z1124⟩,⟨Z2027,(R Z7352 u64 64),Z2027,Z2027⟩,Z2908⟩,⟨⟨(R u65 Z431 65),Z4416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z5706 u124 124),Z1326,Z1326⟩,⟨(R u107 Z2236 107),(R Z7687 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3197⟩,⟨⟨(R u78 Z686 78),(R Z4724 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),(R Z6531 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u46 Z2465 46),Z3469⟩,⟨⟨(R Z938 u23 23),Z5336,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1853 68),(R Z7035 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2734 53),Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3750,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z954 87),Z5356,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1862 68),Z7053,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z208 65),Z4172,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1157 87),Z5505,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2032,(R Z7387 u64 64),Z2032,Z2032⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z472 78),Z4472,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,(R Z5729 u124 124),Z1335,Z1335⟩,⟨(R u107 Z2241 107),(R Z7695 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3208 u110 110)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4731,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1557 32),(R Z6652 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2486,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5398,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z7120,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2781 117)⟩,⟨⟨Z277,Z4285,Z277,Z277⟩,⟨(R u87 Z1181 87),Z5540,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2064,(R Z7460 u64 64),Z2064,Z2064⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z554 4),Z4536,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,Z5821,Z1373,Z1373⟩,⟨(R Z2346 u110 110),(R (R Z7758 u30 30) u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3304⟩,⟨⟨(R u79 Z744 79),Z5101,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6818,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u114 Z2606 114),Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5427,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1972 u110 110),(R Z7217 u30 30),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z346 4),Z4324,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,Z5580,Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z7588 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z592 68),Z4641,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1413 32),Z5849,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2415,(R Z7826 u64 64),Z2415,Z2415⟩,Z3355⟩,⟨⟨(R u32 Z778 32),Z5168,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u114 Z1750 114),(R Z6916 u64 64),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R Z2663 u113 113),Z3596⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1102 u30 30),Z5463,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2005,Z7296,Z2005,Z2005⟩,Z2890⟩,⟨⟨Z387,Z4392,Z387,Z387⟩,⟨Z1282,Z5686,Z1282,Z1282⟩,⟨(R u107 Z2220 107),Z7657,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z635 78),Z4671,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1475,Z6189,Z1475,Z1475⟩,(R u107 Z2444 107),Z3417⟩,⟨⟨Z864,Z5316,Z864,Z864⟩,⟨(R u4 Z1825 4),Z6986,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u114 Z2705 114),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z5365,Z967,Z967⟩,⟨(R u53 Z1874 53),Z7070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z219 65),(R Z4179 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1163 87),Z5524,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2040,(R Z7424 u30 30),Z2040,Z2040⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z514 u15 15),Z4484,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1340,Z5736,Z1340,Z1340⟩,⟨(R u42 Z2258 42),Z7707,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z732 79),Z5080,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u87 Z1590 87),(R Z6712 u64 64),(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2497,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5402,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z7126,Z1924,Z1924⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4294,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u32 Z1197 32),Z5562,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2070,Z7476,Z2070,Z2070⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u4 Z561 4),Z4546,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,Z5831,Z1389,Z1389⟩,⟨(R u46 Z2351 46),(R Z7775 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u79 Z748 79),Z5113,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6838 u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u114 (R Z2610 u113 113) 114),Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5443,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1976 u110 110),(R Z7238 u30 30),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z353 4),Z4354,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1250 57),(R Z5584 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),(R Z7622 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3014 57)⟩,⟨⟨Z619,Z4646,Z619,Z619⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5863 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u107 Z2428 107),(R Z7841 u64 64),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3373⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5175 u124 124),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1777,Z6935,Z1777,Z1777⟩,Z2672,Z3615⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3963 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R Z5485 u124 124),Z1114,Z1114⟩,⟨Z2011,Z7334,Z2011,Z2011⟩,Z2901⟩,⟨⟨(R u65 Z415 65),(R Z4409 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1310 u30 30),Z5692,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u107 Z2224 107),(R Z7672 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z640 79),(R Z4698 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1498,(R Z6448 u64 64),Z1498,Z1498⟩,Z2454,Z3427⟩,⟨⟨Z895,Z5323,Z895,Z895⟩,⟨(R u4 Z1833 4),(R (R Z7000 u30 30) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2723 53),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z5371,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1887 53),Z7107,(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z2753⟩,⟨⟨(R Z249 u14 14),Z4185,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1169 87),(R Z5529 u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2055,(R Z7434 u30 30),Z2055,Z2055⟩,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z525 79),(R Z4503 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1349,(R Z5747 u124 124),Z1349,Z1349⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7717 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3258⟩,⟨⟨(R u79 Z736 79),(R Z5085 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z6736,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,(R Z2502 u110 110),Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3832,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z5413,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1939 46),Z7149,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u79 Z322 79),(R Z4303 u124 124),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1209 87),Z5567,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2078,(R Z7511 u64 64),Z2078,Z2078⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z574 68),Z4621,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,(R Z5835 u124 124),Z1393,Z1393⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z7795 u64 64),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,Z3325⟩,⟨⟨(R u79 Z752 79),Z5136,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1692 65),(R Z6862 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634,Z3572⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5451 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R Z7264 u64 64),Z1984,Z1984⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u68 Z367 68),Z4361,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),Z5656,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z7640,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4662 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,Z5868,Z1447,Z1447⟩,(R u107 Z2433 107),Z3382⟩,⟨⟨Z811,Z5186,Z811,Z811⟩,⟨(R u107 Z1796 107),(R Z6958 u64 64),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2683,Z3619⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,⟨Z1121,(R Z5491 u124 124),Z1121,Z1121⟩,⟨Z2024,Z7347,Z2024,Z2024⟩,Z2905⟩,⟨⟨(R u65 Z427 65),Z4413,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z5702 u124 124),Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z7680,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z681 78),Z4718,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),Z6513,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2459,Z3443⟩,⟨⟨Z911,Z5332,Z911,Z911⟩,⟨(R u4 Z1838 4),Z7024,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2729 53),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z5393,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),Z7113,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u78 Z263 78),Z4254,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1177 87),Z5535,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2059,(R Z7443 u64 64),Z2059,Z2059⟩,(R u121 Z2933 121)⟩,⟨⟨(R u107 (R u79 Z538 79) 107),Z4510,(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1363,(R Z5751 u124 124),Z1363,Z1363⟩,⟨Z2321,(R Z7731 u64 64),Z2321,Z2321⟩,Z3263⟩,⟨⟨(R u79 Z740 79),Z5094,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 Z1611 32),Z6767,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2506 u110 110),Z3530⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u53 Z1033 53),Z5417,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1954,(R Z7166 u64 64),Z1954,Z1954⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z339 4),Z4310,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1218 87),Z5571,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2082,(R Z7538 u64 64),Z2082,Z2082⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z586 68),Z4632,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1401 32),Z5845,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2401,Z7809,Z2401,Z2401⟩,Z3341⟩,⟨⟨(R u79 Z756 79),(R Z5145 u124 124),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1706 u113 113),(R Z6882 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2649,Z3591⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1097 u30 30),Z5457,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2000,Z7280,Z2000,Z2000⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z377 68),Z4366,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),Z5680,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2151 42),(R Z7645 u30 30),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4667,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1470 u30 30),(R Z5872 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u107 Z2438 107),Z3390⟩,⟨⟨(R u65 Z843 65),(R Z5191 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),Z6979,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u114 Z2695 114),Z3642⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4160,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1125,Z5501,Z1125,Z1125⟩,⟨Z2028,(R Z7353 u30 30),Z2028,Z2028⟩,Z2909⟩,⟨⟨Z436,Z4417,Z436,Z436⟩,⟨Z1327,Z5707,Z1327,Z1327⟩,⟨(R u107 Z2237 107),(R Z7688 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3199⟩,⟨⟨(R u78 Z689 78),(R Z4726 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1546 78),(R Z6532 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u46 Z2467 46),Z3470⟩,⟨⟨(R Z940 u23 23),(R Z5337 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1854 68),(R Z7036 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2735 53),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3752,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z956 87),(R Z5360 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1863 68),Z7056,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z212 65),Z4174,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1158 87),(R Z5506 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2033,(R Z7391 u64 64),Z2033,Z2033⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z478 78),Z4481,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,Z5730,Z1336,Z1336⟩,⟨Z2242,(R (R Z7696 u30 30) u64 64),Z2242,Z2242⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4732,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1560 32),(R Z6669 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2487,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5399,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z7122,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2782 117)⟩,⟨⟨Z281,Z4286,Z281,Z281⟩,⟨Z1182,Z5541,Z1182,Z1182⟩,⟨Z2065,(R Z7467 u64 64),Z2065,Z2065⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z555 4),Z4538,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1375,Z5822,Z1375,Z1375⟩,⟨Z2347,(R (R Z7762 u30 30) u64 64),Z2347,Z2347⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u79 Z745 79),Z5107,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6824,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u114 (R Z2607 u113 113) 114),Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5428 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,Z7227,Z1973,Z1973⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z347 4),Z4328,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),(R Z5581 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7596 u30 30) u64 64),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z3003 57)⟩,⟨⟨Z595,Z4642,Z595,Z595⟩,⟨Z1423,(R Z5850 u124 124),Z1423,Z1423⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z7831 u64 64),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3357⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5169 u124 124),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1760 u106 106),Z6921,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2665 u113 113),Z3608⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,Z5481,Z1105,Z1105⟩,⟨Z2007,(R Z7297 u30 30),Z2007,Z2007⟩,Z2897⟩,⟨⟨(R u1 Z389 1),Z4394,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5688,Z1288,Z1288⟩,⟨(R u107 Z2221 107),(R Z7659 u64 64),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z637 79),Z4672,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1495,(R Z6232 u64 64),Z1495,Z1495⟩,(R u107 (R u79 Z2445 79) 107),Z3422⟩,⟨⟨Z875,Z5319,Z875,Z875⟩,⟨(R u4 Z1827 4),Z6989,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2717 u124 124),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,Z5366,Z970,Z970⟩,⟨(R u53 Z1879 53),(R Z7072 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2749 117)⟩,⟨⟨Z225,(R Z4180 u124 124),Z225,Z225⟩,⟨(R u87 Z1164 87),Z5525,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2044,Z7428,Z2044,Z2044⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4488,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1341,Z5737,Z1341,Z1341⟩,⟨(R Z2267 u43 43),(R Z7711 u64 64),(R Z2267 u43 43),(R Z2267 u43 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z733 79),Z5081,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u79 Z1591 79),Z6716,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2498,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z5408,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,(R Z7127 u64 64),Z1928,Z1928⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4296,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u32 Z1200 32),(R Z5563 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2071,(R Z7478 u64 64),Z2071,Z2071⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z563 4),Z4547,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,(R Z5832 u124 124),Z1390,Z1390⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z7781 u64 64),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u79 Z749 79),Z5114,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R (R Z6847 u30 30) u64 64),Z1659,Z1659⟩,(R u114 (R Z2611 u113 113) 114),Z3566⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5446,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1977,(R Z7247 u64 64),Z1977,Z1977⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z361 68),(R Z4358 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z5585 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z7633 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4648,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1444 u124 124),Z5864,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2429,(R Z7847 u64 64),Z2429,Z2429⟩,Z3375⟩,⟨⟨(R u79 Z791 79),Z5176,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1787 u43 43),Z6940,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2673,Z3616⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4126,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,Z5486,Z1116,Z1116⟩,⟨Z2012,Z7338,Z2012,Z2012⟩,Z2902⟩,⟨⟨(R u65 Z418 65),(R Z4410 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1311 u30 30),Z5698,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u107 Z2225 107),Z7673,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z641 79),(R Z4700 u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1499,(R Z6489 u64 64),Z1499,Z1499⟩,(R u46 Z2455 46),Z3428⟩,⟨⟨(R u114 Z897 114),Z5325,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1834 4),(R Z7008 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2725 53),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z5372,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),(R Z7108 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2755 53)⟩,⟨⟨(R Z250 u14 14),Z4186,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1172 87),Z5530,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2056,Z7436,Z2056,Z2056⟩,(R u57 Z2929 57)⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R Z4504 u124 124),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1352,Z5748,Z1352,Z1352⟩,⟨Z2295,Z7720,Z2295,Z2295⟩,Z3259⟩,⟨⟨(R u79 Z737 79),Z5086,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u87 Z1597 87),Z6745,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R Z2503 u110 110),Z3521⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z5414,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1942 46),(R Z7151 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2806⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4304 u124 124),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1211 87),Z5568,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2079,Z7514,Z2079,Z2079⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z577 68),Z4622,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z5836 u124 124),Z1394,Z1394⟩,⟨(R u46 (R u42 Z2360 42) 46),Z7803,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,Z3331⟩,⟨⟨(R u79 Z753 79),Z5137,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1694 65),(R Z6868 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635,Z3574⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,Z5452,Z1076,Z1076⟩,⟨Z1986,(R Z7271 u64 64),Z1986,Z1986⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u68 Z371 68),Z4362,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z5660 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2145 42),Z7641,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4664 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1458,(R Z5869 u124 124),Z1458,Z1458⟩,(R u107 (R u79 Z2434 79) 107),Z3384⟩,⟨⟨(R u1 Z814 1),(R Z5187 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),(R Z6970 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2684,Z3620⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4142,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1122,Z5492,Z1122,Z1122⟩,⟨Z2025,Z7350,Z2025,Z2025⟩,Z2906⟩,⟨⟨(R u65 Z428 65),Z4414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,Z5704,Z1319,Z1319⟩,⟨(R u107 Z2234 107),(R Z7681 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3158⟩,⟨⟨(R u78 Z683 78),Z4720,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1543 78),Z6515,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2461,Z3445⟩,⟨⟨Z917,Z5333,Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z7026 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2731 53),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z5394 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z7116,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u78 Z268 78),Z4256,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1178 87),Z5537,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2060,(R Z7444 u30 30),Z2060,Z2060⟩,(R u121 Z2934 121)⟩,⟨⟨Z546,Z4512,Z546,Z546⟩,⟨Z1364,Z5752,Z1364,Z1364⟩,⟨(R Z2342 u110 110),(R (R Z7740 u30 30) u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3292⟩,⟨⟨(R u79 Z741 79),Z5095,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 Z1612 32),(R Z6778 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z5420,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,(R Z7171 u64 64),Z1963,Z1963⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z340 4),Z4312,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,Z5577,Z1221,Z1221⟩,⟨Z2083,(R Z7556 u64 64),Z2083,Z2083⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u68 Z587 68),Z4636,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),Z5846,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2403,(R Z7811 u64 64),Z2403,Z2403⟩,Z3351⟩,⟨⟨(R u79 Z757 79),Z5146,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,(R Z2660 u113 113),Z3593⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1098 u30 30),Z5460,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2001,(R Z7282 u64 64),Z2001,Z2001⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z378 68),Z4368,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1277 121),Z5682,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z7646 u30 30),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z631 78),Z4668,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1471 u30 30),(R Z6028 u64 64),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u107 (R u79 Z2440 79) 107),Z3412⟩,⟨⟨(R u65 Z845 65),Z5192,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z6981 u64 64),Z1814,Z1814⟩,(R u114 Z2696 114),Z3645⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4162,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,Z5502,Z1126,Z1126⟩,⟨Z2029,(R (R Z7361 u30 30) u64 64),Z2029,Z2029⟩,Z2910⟩,⟨⟨Z440,Z4418,Z440,Z440⟩,⟨Z1328,Z5725,Z1328,Z1328⟩,⟨(R u107 Z2238 107),(R Z7691 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z690 78),(R Z4728 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1548 u96 96),(R (R Z6568 u30 30) u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u46 Z2469 46),Z3471⟩,⟨⟨(R Z943 u23 23),Z5338,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1857 68),Z7041,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2736 53),Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25718 ok25718)
