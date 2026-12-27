import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s28417 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 3288670245) (lf 837765198806204462) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 127552879132686) (lf 16980517101) (lf 16980517101))) (node (node (lf 7379454317793767374980) (lf 131951999639664) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 1117010365936238678) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610181) (lf 1080977167783460942) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121131061) (lf 6125039690877872898070) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 112159112134710) (lf 12013707411) (lf 12013707411)) (node (lf 4094124085) (lf 8486511175887282241582) (lf 4094124085) (lf 4094124085)) (node (lf 53332555767885) (lf 9298276029010826690656) (lf 53332555767885) (lf 53332555767885)) (node (lf 1720444884832075838) (lf 7674737335355692335136) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4093861901) (lf 117656670355540) (lf 4093861901) (lf 4093861901)) (node (lf 127008023060679) (lf 1117019159478976564) (lf 127008023060679) (lf 127008023060679)) (node (lf 129757942939812) (lf 7231862344203410636812) (lf 129757942939812) (lf 129757942939812)) (node (lf 3440955) (lf 8117450199120411656248) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 385067) (lf 131951999451188) (lf 385067) (lf 385067)) (node (lf 13893165199) (lf 8855446063959214129210) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 6936696429023057936404) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 918829990421299246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 1144050655398183032) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 9371981930616901648462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 104463671476246) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 131950455947318) (lf 1237015) (lf 1237015)) (node (lf 1432179320012849198) (lf 117653515976756) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1843407) (lf 972858890016981012) (lf 1843407) (lf 1843407)) (node (lf 3162383) (lf 8117396144929766834212) (lf 3162383) (lf 3162383))) (node (node (lf 88521357615255) (lf 138547525812308) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047159881) (lf 112155823800374) (lf 7047159881) (lf 7047159881)) (node (lf 1108016365787996326) (lf 7010609501709550452748) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260743) (lf 108864268189756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122887) (lf 3506559) (lf 122887) (lf 122887)) (node (lf 11068532859376584917004) (lf 927843788423544890) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 101553901350691461298454544) (lf 8486430127586663841868) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 7010555462912068419604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198828687) (lf 1144009971790233646) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772813353) (lf 837765193840148526) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 1144037459110920276) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 91269800181786) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972893717) (lf 1116994971095728186) (lf 5972893717) (lf 5972893717)) (node (lf 12819308705) (lf 112155823800372) (lf 12819308705) (lf 12819308705)) (node (lf 17114456223) (lf 6124958620587021942796) (lf 17114456223) (lf 17114456223)) (node (lf 3522845) (lf 7231970444888118886438) (lf 3522845) (lf 3522845))) (node (node (lf 10805829777) (lf 1035951066443415557) (lf 10805829777) (lf 10805829777)) (node (lf 1695947) (lf 139646433132598) (lf 1695947) (lf 1695947)) (node (lf 16175145161) (lf 8117234003248553295886) (lf 16175145161) (lf 16175145161)) (node (lf 3424597) (lf 7674737355146901635140) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598057) (lf 102265185673274) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 963883580558852174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855378520966094717072) (lf 9371909871923351961676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 7969849205141493235732) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 123154228576308) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 8265069182209072152622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 8855473100950141190230) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675347516) (lf 114359544709146) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3959644179) (lf 1144026464598868044) (lf 3959644179) (lf 3959644179)) (node (lf 14161584323) (lf 131948912214068) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 6124994649384040972300) (lf 15101272225) (lf 15101272225)) (node (lf 3309873) (lf 103365904662576) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 1144040757645852677) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1144046255204073526) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133264657432618) (lf 8117315068041846112270) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473761)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 963865988372807726) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551566) (lf 1035930175722389562) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484301) (lf 7010438369321756573716) (lf 16980484301) (lf 16980484301))) (node (node (lf 5033271307) (lf 136350046150776) (lf 5033271307) (lf 5033271307)) (node (lf 3959857203) (lf 1080987066475348064) (lf 3959857203) (lf 3959857203)) (node (lf 102762089264516544363790356) (lf 8265105228598277226574) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980582645) (lf 87970996813846) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 113254932594695) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 9371954891426951331886) (lf 8389107771) (lf 8389107771)) (node (lf 6510321741) (lf 9298240003512342544486) (lf 6510321741) (lf 6510321741)) (node (lf 140204243271870) (lf 8117504229121800667168) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4093911061) (lf 123151745449991) (lf 4093911061) (lf 4093911061)) (node (lf 8486466154191170060422) (lf 1144046255204073524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 7010510422517748121612) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162431) (lf 120958627840056) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 102265185058870) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 8855473085556978401338) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 8117288049742616723476) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 95666437783598) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593222676) (lf 927837185984856110) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384967) (lf 9298276019115222040654) (lf 14564384967) (lf 14564384967)) (node (lf 16712130775) (lf 114359276273686) (lf 16712130775) (lf 16712130775))) (node (node (lf 711652314142883974) (lf 138547525812278) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325179) (lf 138546787041332) (lf 17114325179) (lf 17114325179)) (node (lf 17114603735) (lf 936845486160740400) (lf 17114603735) (lf 17114603735)) (node (lf 3195157) (lf 7674701308757696561188) (lf 3195157) (lf 3195157))) (node (node (lf 10805829775) (lf 139647037456468) (lf 10805829775) (lf 10805829775)) (node (lf 15638012103) (lf 1135019264605519926) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 7969849200743446724620) (lf 1908841) (lf 1908841)) (node (lf 3440973) (lf 118759872987196) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1171591) (lf 113258757996549) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 1116994972773449786) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353743) (lf 9371873843126332932172) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 8117360107336654782484) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574581174406) (lf 102263507337268) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 66524279119913) (lf 8855274920576303972398) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 1144040757645852756) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 96767358402586) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893333) (lf 1135009369739460666) (lf 10268893333) (lf 10268893333)) (node (lf 12685025441) (lf 1117004865827602484) (lf 12685025441) (lf 12685025441)) (node (lf 53332555800609) (lf 8117206980551277395980) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178789) (lf 104464745218086) (lf 3178789) (lf 3178789))) (node (node (lf 1008894837821472912) (lf 1117015860944044039) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 1117010363385823286) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 82472901722126) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359063) (lf 8117504250012521594950) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384583) (lf 113260301500421) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715618958) (lf 1117005967889727566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 9298167931624653324364) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 107762072190996) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 131950321729588) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559979) (lf 963865983540953134) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008925627905540248) (lf 9298239994716249522262) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088509751603462204) (lf 90170691190816) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 102815008776331) (lf 1008919575154917454) (lf 102815008776331) (lf 102815008776331)) (node (lf 1613893) (lf 1008923970718318644) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 6789095450437302304780) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473717) (lf 108863462883376) (lf 3473717) (lf 3473717))) (node (node (lf 88859811120682653817520134) (lf 1144046255204073477) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960662733) (lf 918836584202731578) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958091) (lf 96766553096206) (lf 1958091) (lf 1958091)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1116988375703683118) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300559) (lf 1144016568389894202) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 6789095454835348815892) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 139648580960261) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 1080990365010231398) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400518164) (lf 9298122896727891165262) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817079) (lf 96767089967126) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 117656670355510) (lf 1220629) (lf 1220629)) (node (lf 1024061) (lf 9298239972726016966702) (lf 1024061) (lf 1024061)) (node (lf 8389369941) (lf 9372063014101892137072) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 127554087092256) (lf 3514795) (lf 3514795))) (node (node (lf 6241624097) (lf 131948912214021) (lf 6241624097) (lf 6241624097)) (node (lf 5436416071) (lf 927843783054671926) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 7674638245168773726220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 8117423179721670639676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3473789) (lf 106501) (lf 106501)) (node (lf 837765199679471754) (lf 117658348077110) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 9150666026733141884986) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718383) (lf 90169885884436) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448974183116652550) (lf 1035923578652311557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638441930791) (lf 1144009971319865390) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134423) (lf 1080981565829988436) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 6789122479731647971354) (lf 2039929) (lf 2039929))) (node (node (lf 963857191810515078) (lf 927843786745823290) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911243935) (lf 102260219002932) (lf 105015911243935) (lf 105015911243935)) (node (lf 1761487) (lf 990895280369664060) (lf 1761487) (lf 1761487)) (node (lf 3211543) (lf 7305703377987562766374) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 1117010363385823237) (lf 12819095707) (lf 12819095707)) (node (lf 14564335817) (lf 1008919572671742006) (lf 14564335817) (lf 14564335817)) (node (lf 13282196222757367775272) (lf 8117540246923703418892) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408207) (lf 8117459209618201296958) (lf 3408207) (lf 3408207)))) (node (node (node (lf 139271) (lf 95668115906606) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169894) (lf 112160789921868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 1080976068271833164) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 7231952420594004721684) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731791) (lf 113258623778868) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289750265880) (lf 918829987132964910) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287332377) (lf 1135043453861691476) (lf 53332287332377) (lf 53332287332377)) (node (lf 9187586568371679461560) (lf 7969840201240773361690) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805780629) (lf 112155823800325) (lf 10805780629) (lf 10805780629)) (node (lf 104466222612640) (lf 1008919572671742004) (lf 104466222612640) (lf 104466222612640)) (node (lf 12986944727638820388896) (lf 6124985642184786214924) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375405) (lf 118758396592166) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 1135030260460388448) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114947140) (lf 1080987063388209206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893027) (lf 8117261024846317568014) (lf 893027) (lf 893027)) (node (lf 3490135) (lf 8117540284307098763344) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384581) (lf 10604306516) (lf 1384581) (lf 1384581)) (node (lf 62125695688721) (lf 123155906297940) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728707) (lf 9298194953222417596492) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 114359142055956) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 138547391594548) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 1116988373153251374) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454455960) (lf 9372081014206750490710) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104597409980) (lf 7674638256163890004000) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 837756402512576650) (lf 1080977169192976462) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13758931139) (lf 1135024762163740724) (lf 13758931139) (lf 13758931139)) (node (lf 811043) (lf 8117261023746805940236) (lf 811043) (lf 811043)) (node (lf 3424567) (lf 120958090969136) (lf 3424567) (lf 3424567))) (node (node (lf 1035920284480454790) (lf 1144050653250650117) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 8855355991966666555450) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 103363622961166) (lf 1941613) (lf 1941613)) (lf 3228009)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 102265185058868) (lf 12416589993) (lf 12416589993)) (node (lf 16040730831) (lf 9150548933142830039098) (lf 16040730831) (lf 16040730831)) (node (lf 7449927727) (lf 7969687075554907602964) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 95666437521454) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 1117024659587399792) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 9298167932724164952142) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 7010609507207108591638) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572884127876) (lf 123154362794038) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576148527) (lf 102258474139700) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 720657310883774484) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 7674638258362913259556) (lf 3227913) (lf 3227913))) (node (node (lf 6241624077) (lf 136348368306260) (lf 6241624077) (lf 6241624077)) (node (lf 5973286981) (lf 1080966172666970166) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 6936804511016068513804) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 7969876248729490063420) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 4094042125) (lf 136350046027830) (lf 4094042125) (lf 4094042125)) (node (lf 62128917192777) (lf 9372080998813587701818) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 7010510426915794632724) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96216999387275) (lf 1116988374025961518) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638307581975) (lf 1116988373153005614) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 1035951066443415636) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466033208) (lf 8117288053041151606810) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410071) (lf 1008908580038639674) (lf 3825410071) (lf 3825410071)) (node (lf 12819341497) (lf 1080966172666970164) (lf 12819341497) (lf 12819341497)) (node (lf 1695903) (lf 13959454800) (lf 1695903) (lf 1695903)) (node (lf 3162395) (lf 7674674288259443916838) (lf 3162395) (lf 3162395))) (node (node (lf 6509830169) (lf 1135024762902249558) (lf 6509830169) (lf 6509830169)) (node (lf 13893214411) (lf 117653516222518) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 6124985643284297842702) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244369) (lf 8117540274411494113342) (lf 3244369) (lf 3244369)))) (node (node (node (lf 139269) (lf 10604306484) (lf 139269) (lf 139269)) (node (lf 97318524510351) (lf 1117004868378099788) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353737) (lf 8265105227498765598796) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 7674692292762348781588) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 117653515960325) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 9298077843139431333934) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 8855446079352376918102) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 8117423161029972967450) (lf 1040507) (lf 1040507))) (node (node (lf 14563942553) (lf 1035940073407561804) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 1135020364117164084) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 7674512144379207122956) (lf 15101305049) (lf 15101305049)) (node (lf 3506477) (lf 8117396151526836600880) (lf 3506477) (lf 3506477))) (node (node (lf 3557072931) (lf 1117019159478976517) (lf 3557072931) (lf 3557072931)) (node (lf 100344827939107644646129676) (lf 1080990361923141686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909387) (lf 7674566188674247294990) (lf 909387) (lf 909387)) (node (lf 3277145) (lf 127558113624156) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646737) (lf 126454441230341) (lf 1646737) (lf 1646737)) (node (lf 11879702697) (lf 139648580960340) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 9372026965513663807564) (lf 46734814781461) (lf 46734814781461)) (node (lf 135256306499762) (lf 127553281785876) (lf 135256306499762) (lf 135256306499762))) (node (node (lf 1543675923) (lf 139646432870407) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 8855401021365870575662) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1728667) (lf 9371981940512506298464) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 8117414157129253093408) (lf 2089087) (lf 2089087))) (node (node (lf 6241394715) (lf 1135020364721520718) (lf 6241394715) (lf 6241394715)) (node (lf 56630687948871) (lf 1117015860944044084) (lf 56630687948871) (lf 56630687948871)) (node (lf 15637979301) (lf 7674566187574735667212) (lf 15637979301) (lf 15637979301)) (node (lf 3277113) (lf 7674701319752812838968) (lf 3277113) (lf 3277113))) (node (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 8265069188806141919290) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 108861181181966) (lf 8389501005) (lf 8389501005)) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 918829992099020846) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 9371873833230728282170) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177933) (lf 5903633724897170210836) (lf 16175177933) (lf 16175177933))) (node (node (lf 1006739467) (lf 136350046027781) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026295952) (lf 1135024764445753430) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 1117005965339295822) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 6789122477532624715798) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 112159246352438) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 8855446057362144362542) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 9372063005305799114848) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093884496544902529086) (lf 7969885240535582031904) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6241345549) (lf 117653516222471) (lf 6241345549) (lf 6241345549)) (node (lf 127008023109831) (lf 1135033558256894004) (lf 127008023109831) (lf 127008023109831)) (node (lf 134155989450916) (lf 7674584201973245181964) (lf 134155989450916) (lf 134155989450916)) (node (lf 3473723) (lf 114361557975096) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 483371) (lf 136350046027828) (lf 483371) (lf 483371)) (node (lf 16040714383) (lf 9150593969139103825978) (lf 16040714383) (lf 16040714383)) (node (lf 17114734831) (lf 7010483405318030360596) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 927837185984806917) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1144052854421438588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713690646) (lf 9150666037728258162766) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986667575) (lf 7969885235038023893014) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632912558071889926) (lf 136348368306230) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1432213954964668462) (lf 123151745204276) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 2089185) (lf 9932922900) (lf 2089185) (lf 2089185)) (node (lf 3244303) (lf 101166076067876) (lf 3244303) (lf 3244303))) (node (node (lf 88521357615247) (lf 139646433132549) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512069) (lf 963882476215304246) (lf 13490512069) (lf 13490512069)) (node (lf 1071984270166769830) (lf 7969840193544191967244) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3342663) (lf 8117504244514963456060) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 11068532865974057385996) (lf 1008908581716361274) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 123709085573325) (lf 8855365009061525962828) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074417) (lf 7305703368091958116372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6420178585566483398790) (lf 3624304645) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772813337) (lf 7896044228741662457902) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882133) (lf 1080990361923141716) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238745) (lf 7010555466210603302938) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825475609) (lf 1116994971229945914) (lf 3825475609) (lf 3825475609)) (node (lf 12819243169) (lf 963882476215304244) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465017401502) (lf 7010402336126691033100) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3178785) (lf 103365233573926) (lf 3178785) (lf 3178785))) (node (node (lf 15100813471) (lf 1035951068658057312) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 1008923970718318646) (lf 1663171) (lf 1663171)) (node (lf 16175145129) (lf 81373390077966) (lf 16175145129) (lf 16175145129)) (node (lf 3473749) (lf 7969885260326791331908) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014184452) (lf 102265185689658) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 1008919576832639054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906966672) (lf 8486511192379956658252) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 8117423157731438084116) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 123154362794036) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 8486430111093989425198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930377) (lf 9298194958719975735382) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050675216444) (lf 118757591285786) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3959644171) (lf 113255335444485) (lf 3959644171) (lf 3959644171)) (node (lf 13624729795) (lf 136347495596084) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 7010438364923710062604) (lf 15101206689) (lf 15101206689)) (node (lf 3375413) (lf 8117423173124600873008) (lf 3375413) (lf 3375413))) (node (node (lf 56628540203047) (lf 1144040758115811430) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 1144050653250650166) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 91268994875406) (lf 1958125) (lf 1958125)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 1008901984646594606) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758518798) (lf 1080966172667183162) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 138549069316101) (lf 1812062219) (lf 1812062219)) (node (lf 3557187619) (lf 1117015863494377568) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632852) (lf 8486466157483194499150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040053) (lf 6936723451720333836310) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 113258757996598) (lf 12013756563) (lf 12013756563)) (node (lf 499765) (lf 8855473078959908634670) (lf 499765) (lf 499765)) (node (lf 8389402717) (lf 9372026979807314968678) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 114359947362336) (lf 3162371) (lf 3162371))) (node (node (lf 6241394709) (lf 123154362794068) (lf 6241394709) (lf 6241394709)) (node (lf 8486466157489772093574) (lf 1144050653250650164) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 7674593209172499939340) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244351) (lf 7231979464182001549372) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 112160789856310) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 9150620990736868098106) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 87970862596116) (lf 16040911055) (lf 16040911055))) (node (node (lf 112159649513604) (lf 95666572001326) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638441930803) (lf 1008901980485484590) (lf 34638441930803) (lf 34638441930803)) (node (lf 16577667287) (lf 9372062995410194464846) (lf 16577667287) (lf 16577667287)) (node (lf 17114783975) (lf 8117540252421261557782) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 139646903238710) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 139646432886836) (lf 12819226783) (lf 12819226783)) (node (lf 15101255839) (lf 936845487771353136) (lf 15101255839) (lf 15101255839)) (node (lf 3277077) (lf 104464611000356) (lf 3277077) (lf 3277077))) (node (node (lf 12819112095) (lf 1008923970718318599) (lf 12819112095) (lf 12819112095)) (node (lf 14027399365) (lf 1144026463994478646) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 104463000387596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457357) (lf 120958896275516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 9060384773) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1135009371282964538) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 963882476215369804) (lf 123709085573265) (lf 123709085573265)) (node (lf 132506789224625) (lf 96766955749396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7600842271574514024582) (lf 102263641554996) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 66524279119897) (lf 9150422825756193669166) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348761) (lf 1117024657037197396) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933528) (lf 8117396139432208695322) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805780631) (lf 1144016568389681157) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 1135019264605519924) (lf 12416589985) (lf 12416589985)) (node (lf 53332555735073) (lf 78074720927756) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 7969885243834116915238) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1135024762163740726) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 6125012664882062114830) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408215) (lf 114362497499206) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646727) (lf 113260301967438) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 1135020366399242318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 108861583835156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 136348368306228) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559963) (lf 1008901980485746734) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 9372026971011221946454) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104664395965) (lf 6494001599448057430048) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550660251) (lf 1008919575289135182) (lf 12550660251) (lf 12550660251)) (node (lf 97926090784102505085681668) (lf 1035945568885194804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 6936669403027247153164) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3506485) (lf 114361021104176) (lf 3506485) (lf 3506485))) (node (node (lf 127005338427555) (lf 1144046255673950320) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301325) (lf 7896125300132025040954) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 101164599672846) (lf 1958059) (lf 1958059)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 1135002774213197870) (lf 11879653541) (lf 11879653541)) (node (lf 14027448519) (lf 8265105217603160948794) (lf 14027448519) (lf 14027448519)) (node (lf 7584210991) (lf 6936669407425293664276) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 139648581017726) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 1117019162029260902) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9371909873022863589454) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 6936804516513626652694) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704425491) (lf 117653515976711) (lf 5704425491) (lf 5704425491)) (node (lf 16980091067) (lf 9372026949020989390894) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 91270471270436) (lf 3383707) (lf 3383707))) (node (node (lf 4093812749) (lf 131950321729620) (lf 4093812749) (lf 4093812749)) (node (lf 5973286983) (lf 102260219002934) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 7969786150348663422988) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 8560145037491505184828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (node (lf 2885984269) (lf 123155906297910) (lf 2885984269) (lf 2885984269)) (node (lf 53331750395977) (lf 9298239979323086733370) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040714415) (lf 6494001592850987663380) (lf 16040714415) (lf 16040714415))) (node (node (lf 9961593089371192508422) (lf 1035923578652311559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930775) (lf 837765192095285294) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1117010363385823316) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 6936696432321592819738) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 102260219002885) (lf 1253401) (lf 1253401)) (node (lf 140200551866543) (lf 963872580610506804) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089175) (lf 12617277500) (lf 2089175) (lf 2089175)) (node (lf 3227927) (lf 8117360117232259432486) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 1117010364258517078) (lf 12819095703) (lf 12819095703)) (node (lf 15638077641) (lf 1080977167783411766) (lf 15638077641) (lf 15638077641)) (node (lf 13282196226605859799080) (lf 118756651761676) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3440975) (lf 108864402407486) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204807) (lf 95668115922990) (lf 204807) (lf 204807)) (node (lf 91277957880799342247591950) (lf 963882481047224396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132506252353741) (lf 1117004865827668044) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 7969822183543728963604) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473615) (lf 113254932578311) (lf 3288473615) (lf 3288473615)) (node (lf 16711622825) (lf 7896125293534955274286) (lf 16711622825) (lf 16711622825)) (node (lf 66526426865737) (lf 1144050653250650196) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531562716496056) (lf 8117414153830718210074) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416393365) (lf 112159112200268) (lf 12416393365) (lf 12416393365)) (node (lf 104466222547104) (lf 1035941170838618164) (lf 104466222547104) (lf 104466222547104)) (node (lf 1585320401323098144) (lf 6493920523659648335884) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3391789) (lf 120957419880486) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 1144037459580928096) (lf 11476983971) (lf 11476983971)) (node (lf 100344237589254090412032012) (lf 1117015860944044086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893003) (lf 84671925010446) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 118761215164496) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646725) (lf 117658348077061) (lf 1646725) (lf 1646725)) (node (lf 7583703081) (lf 131951999451220) (lf 7583703081) (lf 7583703081)) (node (lf 1728659) (lf 9371981929517390020684) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 8117540251321749930004) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 138547525812276) (lf 14027071633) (lf 14027071633)) (node (lf 855787295844221098) (lf 1135002771931168814) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810643) (lf 8855473106447699329120) (lf 1810643) (lf 1810643)) (node (lf 139104597278908) (lf 96767761055776) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 2214813717) (lf 1117005965339246597) (lf 2214813717) (lf 2214813717)) (node (lf 13758963909) (lf 1144031961552699444) (lf 13758963909) (lf 13758963909)) (node (lf 15906709701) (lf 84671790792716) (lf 15906709701) (lf 15906709701)) (node (lf 3473719) (lf 127555160834096) (lf 3473719) (lf 3473719))) (node (node (lf 1035923583082487942) (lf 1144050653720461432) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629901) (lf 9371864826031473524794) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389533805) (lf 8117423154432903200782) (lf 8389533805) (lf 8389533805)) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 113260301500468) (lf 15637815465) (lf 15637815465)) (node (lf 14027448463) (lf 9298122885732774887482) (lf 14027448463) (lf 14027448463)) (node (lf 8523735119) (lf 8117261028144852451348) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 95666437537838) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 1135039058096914544) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 9371954909019137376334) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 8117414151631694954518) (lf 8523800663) (lf 8523800663))) (node (node (lf 83572884127876) (lf 126450682740741) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705591) (lf 112155286749236) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103322218701) (lf 747678910258659348) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260681) (lf 8117360116132747804708) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998020239933460) (lf 136347495596039) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 7047028805) (lf 1116994970222805046) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 7674674273965792755724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293509) (lf 8117450201319434911804) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 7315267597) (lf 138549069316150) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192721) (lf 927853679062138956) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 91269397528596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938927759) (lf 1116988374160179246) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 1135002771930923054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1080987063388209236) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643491687329514818043960) (lf 87971265249306) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972893719) (lf 1008908580172857402) (lf 5972893719) (lf 5972893719)) (node (lf 12819341489) (lf 1135009369000722484) (lf 12819341489) (lf 12819341489)) (node (lf 2089119) (lf 14496325720) (lf 2089119) (lf 2089119)) (node (lf 3391773) (lf 7969822193439333613606) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 1144031961552699397) (lf 6509830161) (lf 6509830161)) (node (lf 13758980291) (lf 123151745450038) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 6493920524759159963662) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260753) (lf 118760007204926) (lf 3260753) (lf 3260753)))) (node (node (node (lf 204805) (lf 10604290102) (lf 204805) (lf 204805)) (node (lf 97318524477583) (lf 1135019266887614540) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 8855401037858544992332) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 7969840197942238478356) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 117656670355508) (lf 5435957261) (lf 5435957261)) (node (lf 34638710399003) (lf 9371864819434403758126) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297449857048) (lf 9150593984532266614870) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007675) (lf 104463939911706) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 1080976069681348684) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 1144027563506122804) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 7969660049559096819724) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 101166881374256) (lf 3457327) (lf 3457327))) (node (node (lf 3557105701) (lf 1117019160351539302) (lf 3557105701) (lf 3557105701)) (node (lf 100344827939109294114897932) (lf 1135033558256894006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909355) (lf 87970459942926) (lf 909355) (lf 909355)) (lf 3318163))) (node (node (node (lf 1384601) (lf 126454441500774) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 1008923974879150166) (lf 11879702673) (lf 11879702673)) (node (lf 51133264076869) (lf 9372062994310682837068) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 6125012669280108625942) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 102263507337270) (lf 1812127763) (lf 1812127763)) (node (lf 855786745484361882) (lf 9150548926545760272430) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 9150666047623862812768) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141422) (lf 103364830920736) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812111373) (lf 1135020364855738446) (lf 1812111373) (lf 1812111373)) (node (lf 98530627489893313900199942) (lf 1135030259721961524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443285669) (lf 8117288045344570212364) (lf 16443285669) (lf 16443285669)) (node (lf 3309881) (lf 7969849224932702535736) (lf 3309881) (lf 3309881))) (node (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 8486430117691059191866) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1024109) (lf 114358739402766) (lf 1024109) (lf 1024109)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 927837191353778222) (lf 3825606697) (lf 3825606697)) (node (lf 43435743043599) (lf 963872580610719802) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072813) (lf 6124994653782087483412) (lf 2072813) (lf 2072813))) (node (node (lf 1812045835) (lf 136350046134392) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 1144031963700510806) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1135020364117213262) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 7010483406417541988374) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 113254932594693) (lf 10403111059) (lf 10403111059)) (node (lf 499771) (lf 9150593962542034059310) (lf 499771) (lf 499771)) (node (lf 6510321749) (lf 9372081019704308629600) (lf 6510321749) (lf 6510321749)) (node (lf 17114783935) (lf 108862389141536) (lf 17114783935) (lf 17114783935))) (node (node (lf 6241624091) (lf 123151745449989) (lf 6241624091) (lf 6241624091)) (node (lf 7896134315035445444742) (lf 1144040757645852724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134156257886372) (lf 90169349013516) (lf 134156257886372) (lf 134156257886372)) (node (lf 3506491) (lf 8117540271112959230008) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 138549069316148) (lf 3959808043) (lf 3959808043)) (node (lf 8781587041621250719886) (lf 9298167921729048674362) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 7674566191972782178324) (lf 16175194319) (lf 16175194319))) (node (node (lf 630797) (lf 927837189676056622) (lf 630797) (lf 630797)) (node (lf 93091568007182266614972436) (lf 837765192095268910) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 9298239990318203011150) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114800375) (lf 108861718052886) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777027746147745798) (lf 138546787041285) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819325103) (lf 126450682740788) (lf 12819325103) (lf 12819325103)) (node (lf 1843359) (lf 10738229280) (lf 1843359) (lf 1843359)) (node (lf 3260687) (lf 7010609514903689986084) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 139646903238740) (lf 10805829787) (lf 10805829787)) (node (lf 14027399367) (lf 1008918473160097846) (lf 14027399367) (lf 14027399367)) (node (lf 1108013067185733798) (lf 8117414146134136815628) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3375437) (lf 114361826410556) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 9060122629) (lf 319495) (lf 319495)) (node (lf 11068532865973654683660) (lf 1035930179480633402) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 132505178595533) (lf 9150512914241415659596) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 7674638249566820237332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600770206283894702214) (lf 8925921332) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524279136309) (lf 8264979110216524578862) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603545) (lf 1117019159478976596) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641238713) (lf 7969786158045244817434) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972959257) (lf 1135009369000722437) (lf 5972959257) (lf 5972959257)) (node (lf 12685090993) (lf 1035940071326974004) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 7674485122781442850828) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7674701309857208188966) (lf 3244321) (lf 3244321))) (node (node (lf 15100813465) (lf 1080987064797626464) (lf 15100813465) (lf 15100813465)) (node (lf 1663115) (lf 1035945568885194806) (lf 1663115) (lf 1663115)) (node (lf 16712016073) (lf 6936651389728249266190) (lf 16712016073) (lf 16712016073)) (node (lf 3490133) (lf 108864805060676) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187975) (lf 112160789856261) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 1035941174596911182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906933904) (lf 8855446073854818779212) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 104463537258516) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 126452763508788) (lf 10805715087) (lf 10805715087)) (node (lf 94905178115550791936065562) (lf 9150512897748741242926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930329) (lf 9371981935014948159574) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020088513050138345532) (lf 120956614574106) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1270046982567772170) (lf 113258623828046) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 14161600707) (lf 138546787287092) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 82472767504396) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391797) (lf 104465416306736) (lf 3391797) (lf 3391797))) (node (node (lf 88858040197222780681601030) (lf 1135039055815114757) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 1144052852273938486) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 7674638246268285353998) (lf 1941707) (lf 1941707)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 1035923582410866734) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300615) (lf 1116994970223018042) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 82473304375316) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 138549069389948) (lf 5033287691) (lf 5033287691)) (node (lf 3959873587) (lf 1135030262003892320) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 8855401038958056620110) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072821) (lf 7674593214670058078230) (lf 2072821) (lf 2072821))) (node (node (lf 14161240211) (lf 5637586949) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 9298194936729743179822) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556749) (lf 9372081023002843512934) (lf 68725718556749) (lf 68725718556749)) (node (lf 3416479) (lf 118757993938976) (lf 3416479) (lf 3416479))) (node (node (lf 4093911053) (lf 126450682986501) (lf 4093911053) (lf 4093911053)) (node (lf 8486466157489704943750) (lf 1144052852273938484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 91268860657676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 7305766440476973973564) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 113260301500470) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434569) (lf 9298194943326812946490) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 6493992585651732906004) (lf 16040911023) (lf 16040911023))) (node (node (lf 112159850864772) (lf 1008901980485435397) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339772796967) (lf 1080959575597154350) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384919) (lf 9372081009808703979598) (lf 14564384919) (lf 14564384919)) (node (lf 17114783959) (lf 118757322850326) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 139647037456438) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325167) (lf 918836583665713204) (lf 17114325167) (lf 17114325167)) (node (lf 15101190303) (lf 882806688678707256) (lf 15101190303) (lf 15101190303)) (node (lf 3326229) (lf 114360215797796) (lf 3326229) (lf 3326229))) (node (node (lf 10671579287) (lf 1008923973335646294) (lf 10671579287) (lf 10671579287)) (node (lf 14564270277) (lf 113255335444534) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 108861046964236) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490125) (lf 127555966140476) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 136348368306183) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 1144016570537721914) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 1008918473160163404) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587536) (lf 6936804515414115024916) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187857) (lf 112155286732805) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 9297996778346138517550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332425) (lf 1135039055815114836) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521933496) (lf 101165404979226) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416393367) (lf 1144016568860000314) (lf 12416393367) (lf 12416393367)) (node (lf 855787295642878112) (lf 1144026463994478644) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332287299617) (lf 5682263784414951669772) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 108862791794726) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 1135030259721961477) (lf 11208532131) (lf 11208532131)) (node (lf 51132458639373) (lf 1144031961552699446) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579047833768) (lf 7010456380421731205134) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424599) (lf 118760544075846) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187973) (lf 10603888645) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 1144027565653999694) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 8855473095452583051340) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 7969930269934786052116) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 136347495333895) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 1035923578652622894) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 9298276023513268551766) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104127525053) (lf 7010510433512864399392) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627475) (lf 1035941170838618117) (lf 12550627475) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 1080981565829988404) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 7674539165976971395084) (lf 843875) (lf 843875)) (node (lf 3522869) (lf 8117540266714912718896) (lf 3522869) (lf 3522869))) (node (node (lf 783718705347707014) (lf 1135043453861691397) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323533) (lf 8265060181606887161914) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 7010609502809062080526) (lf 1663147) (lf 1663147)) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1144009973467955246) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967751) (lf 8486466146488078221370) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 7010456383720266088468) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 139648581034110) (lf 13624254603) (lf 13624254603)) (node (lf 102266595197074) (lf 1135033560538775654) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106587207) (lf 8855446074954330406990) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 7674674279463350894614) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704687637) (lf 123151745204229) (lf 5704687637) (lf 5704687637)) (node (lf 16912982202) (lf 9372062977818008420398) (lf 16912982202) (lf 16912982202)) (node (lf 15101305037) (lf 9372081032898448162936) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 6789194542823244169252) (lf 3178761) (lf 3178761))) (node (node (lf 6241296397) (lf 131950455947348) (lf 6241296397) (lf 6241296397)) (node (lf 7047028807) (lf 963872580610506806) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 8117360102938608271372) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 104466221613116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (node (lf 4094042149) (lf 126454441230390) (lf 4094042149) (lf 4094042149)) (node (lf 62128917192781) (lf 9372026955618059157562) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762097385646) (lf 6789149498030877360148) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 81605370723237347941498886) (lf 1080959575597105157) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 918829986595913774) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 1135024762163740756) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164312) (lf 7010483408616565243930) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910037) (lf 102263507550266) (lf 1677910037) (lf 1677910037)) (node (lf 140200551768223) (lf 1008908577555300404) (lf 140200551768223) (lf 140200551768223)) (node (lf 1761439) (lf 972881979761164350) (lf 1761439) (lf 1761439)) (node (lf 3277079) (lf 96768163708966) (lf 3277079) (lf 3277079))) (node (node (lf 7010483411371519295630) (lf 1117010363385823239) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638143177) (lf 1117005965339246646) (lf 15638143177) (lf 15638143177)) (node (lf 16175145191) (lf 120955675049996) (lf 16175145191) (lf 16175145191)) (node (lf 3457359) (lf 8117504245614475083838) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335879) (lf 10603626501) (lf 335879) (lf 335879)) (node (lf 91277957943849737030778894) (lf 1008918477321011276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085556881) (lf 1135019264605585484) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367650955440) (lf 8117396136133673811988) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957263) (lf 5637570565) (lf 5435957263) (lf 5435957263)) (node (lf 16711622809) (lf 8265060175009817395246) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 1144052852273938516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121530463204868280) (lf 103364428267546) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563877013) (lf 963882476215304197) (lf 14563877013) (lf 14563877013)) (node (lf 104465954111648) (lf 1080977167783411764) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401323032608) (lf 6789068428839538032652) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440941) (lf 6936804530807277813808) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 1144037459715145824) (lf 12013854883) (lf 12013854883)) (node (lf 100344827885064449117683724) (lf 1135030259721961526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 892971) (lf 6125039686479826386958) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 120960238452816) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1253521) (lf 117658348478550) (lf 1253521) (lf 1253521)) (node (lf 7583703057) (lf 136350046027860) (lf 7583703057) (lf 7583703057)) (node (lf 51133264076883) (lf 9150666036628746534988) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023603) (lf 118757188632596) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 139646432870405) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221082) (lf 1144009971320127534) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810635) (lf 9150621011627589025888) (lf 1810635) (lf 1810635)) (node (lf 139104060407996) (lf 101165807632416) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 2214813709) (lf 1117005966212005966) (lf 2214813709) (lf 2214813709)) (node (lf 918844288368394372) (lf 1035951066443415604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906709669) (lf 6789122472035066576908) (lf 15906709669) (lf 15906709669)) (node (lf 3178809) (lf 7010609525898806263864) (lf 3178809) (lf 3178809))) (node (node (lf 1035923583015338118) (lf 1144050653854679160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 927843783457488954) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 104463134605326) (lf 7584194637) (lf 7584194637)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 10603888692) (lf 15637881001) (lf 15637881001)) (node (lf 13893198023) (lf 9371909862027747311674) (lf 13893198023) (lf 13893198023)) (node (lf 8523735087) (lf 84672327663636) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 837765192095219717) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 1144046257351671920) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 8855473096552094679118) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 103364159832086) (lf 8523800631) (lf 8523800631))) (node (node (lf 10000416900) (lf 126452763508790) (lf 10000416900) (lf 10000416900)) (node (lf 69823216705583) (lf 113254932594740) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 792714904921833492) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 96768029491236) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998019837231116) (lf 138546787287045) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 5973352521) (lf 1144016568389681206) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 8117396131735627300876) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 107764756545596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 4093943821) (lf 139648580960310) (lf 4093943821) (lf 4093943821)) (node (lf 101553310987325458780586000) (lf 7896134317226884448332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 6789194534027151147028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198713999) (lf 1135002771930857477) (lf 113811198713999) (lf 113811198713999)) (node (lf 93696104730988573316399126) (lf 7527109347266800336942) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1117015860944044116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 6936714446720102334490) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214797333) (lf 1035930177802911802) (lf 2214797333) (lf 2214797333)) (node (lf 12819341473) (lf 1144016568389681204) (lf 12819341473) (lf 12819341473)) (node (lf 14430101663) (lf 14764761180) (lf 14430101663) (lf 14430101663)) (node (lf 3473693) (lf 101166210285606) (lf 3473693) (lf 3473693))) (node (node (lf 1297089471455625232) (lf 1144031961552699399) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1679563) (lf 131948912214070) (lf 1679563) (lf 1679563)) (node (lf 136904835915977) (lf 7010429358823966933006) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 120959030493246) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335877) (lf 10603642887) (lf 335877) (lf 335877)) (node (lf 131403519221903) (lf 1144026466142371916) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906966728) (lf 9150548943038434689100) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958515) (lf 8117414150532183326740) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 117653515960327) (lf 3288604689) (lf 3288604689)) (node (lf 33539064487963) (lf 927837186387722286) (lf 33539064487963) (lf 33539064487963)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 108861986488346) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 1135019265209892940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5033730115) (lf 117653516222516) (lf 5033730115) (lf 5033730115)) (node (lf 15101304993) (lf 8117234002149041668108) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 7010609521500759752752) (lf 3178801) (lf 3178801))) (node (node (lf 10773132748219717271556) (lf 1135033558256893957) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 121510062301387) (lf 1117024657037197366) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 7674584203072756809742) (lf 811051) (lf 811051)) (lf 3375457))) (node (node (node (lf 1646745) (lf 131951999451141) (lf 1646745) (lf 1646745)) (node (lf 16174686383) (lf 1035945572643422294) (lf 16174686383) (lf 16174686383)) (node (lf 64327672078421) (lf 963883575726997582) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389599349) (lf 7010456384819777716246) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 102263641554998) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 9298122879135705120814) (lf 1548349) (lf 1548349)) (node (lf 120960373571738) (lf 9298240000213807661152) (lf 120960373571738) (lf 120960373571738)) (node (lf 14093884496544902529086) (lf 8117423164328507850784) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4093861909) (lf 1144027563976278094) (lf 4093861909) (lf 4093861909)) (node (lf 98531217785703672605851654) (lf 1144037459110920244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134156258181316) (lf 87970325725196) (lf 134156258181316) (lf 134156258181316)) (node (lf 3359035) (lf 104465953177656) (lf 3359035) (lf 3359035))) (node (node (lf 3825541159) (lf 95668115243054) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 8855364999165921312826) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893005) (lf 118756785979406) (lf 893005) (lf 893005)) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 95668115505198) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551622) (lf 1008908577555513402) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941709) (lf 6789077440436839301140) (lf 1941709) (lf 1941709))) (node (node (lf 2885787659) (lf 136350046027783) (lf 2885787659) (lf 2885787659)) (node (lf 3691421747) (lf 1035951070201561184) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 1144027563506171982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 7969714098252183502870) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 113258623778870) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 9298167915131978907694) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057741) (lf 9150666050922397696102) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114718399) (lf 7969930276531855818784) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214764557) (lf 123154228576340) (lf 2214764557) (lf 2214764557)) (node (lf 8486430125394151096454) (lf 1135039055815114804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 6936723446222775697420) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 118759604551736) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 139648580960308) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 9371954898024021098554) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7969714097152671875092) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174300680324) (lf 95663149137925) (lf 79174300680324) (lf 79174300680324)) (node (lf 93091568025196665124454420) (lf 918829986595897390) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384979) (lf 9372026966613175435342) (lf 14564384979) (lf 14564384979)) (node (lf 16712130791) (lf 8117504223624242528278) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 138547391594550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325087) (lf 131948911968308) (lf 12819325087) (lf 12819325087)) (node (lf 15101255887) (lf 855775195309785126) (lf 15101255887) (lf 15101255887)) (node (lf 3293455) (lf 103365099356196) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 139646433132551) (lf 10805829783) (lf 10805829783)) (node (lf 14564270279) (lf 1080976068271767606) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720617126) (lf 103363488743436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391821) (lf 8117540273311982485564) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 9060139013) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1080966175754420282) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 9298086866831360507980) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 7969786154746709934100) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600842263877932630150) (lf 102258474123269) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 8486340039101441851438) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348809) (lf 1135033558256894036) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641107641) (lf 8117360110635189665818) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155865) (lf 1135009369605242938) (lf 5973155865) (lf 5973155865)) (node (lf 12685090977) (lf 1080976068271767604) (lf 12685090977) (lf 12685090977)) (node (lf 53332555800657) (lf 7969633027961332547596) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277089) (lf 8117423167627042734118) (lf 3277089) (lf 3277089))) (node (node (lf 15100813457) (lf 1117015861816655968) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 1080981565829988406) (lf 1679437) (lf 1679437)) (node (lf 16712016041) (lf 7305586271203111387150) (lf 16712016041) (lf 16712016041)) (node (lf 3539285) (lf 120959433146436) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1253511) (lf 112160790339660) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 1080977170870698062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609772716176) (lf 9150593979034708475980) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 8117450179329202356244) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 131948911951877) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124557991190806554) (lf 9298086850338686091310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570696) (lf 9150666042126304673878) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 114852565098911132447113276) (lf 127553684439066) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 102815008776339) (lf 963883579015348302) (lf 102815008776339) (lf 102815008776339)) (node (lf 945866985711370435) (lf 139646433132596) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709890896033) (lf 5903651734897633214476) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 7674728336952530599984) (lf 3424565) (lf 3424565))) (node (node (lf 88859811084653856798556166) (lf 1135039056419192944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 7600977394952135344186) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 8117360104038119899150) (lf 1941675) (lf 1941675)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 1080959578684653614) (lf 12416524455) (lf 12416524455)) (node (lf 14027448523) (lf 1135009369000935482) (lf 14027448523) (lf 14027448523)) (node (lf 8523751535) (lf 5903651739295679725588) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 138549069406332) (lf 9597722763) (lf 9597722763)) (node (lf 3691405347) (lf 1144037461258649696) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726246480931749908) (lf 9150548944137946316878) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 91269531746326) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 8926167094) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 9150666020136072118318) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9298276037806919712880) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 120957017227296) (lf 3482023) (lf 3482023))) (node (node (lf 6241394701) (lf 126452763508820) (lf 6241394701) (lf 6241394701)) (node (lf 4899528773) (lf 918836583665713206) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 7010555458514021908492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309887) (lf 7674701321951836094524) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 10603888694) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 9371981919621785370682) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 6936714443421567451156) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 1008901983103090734) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 1135002771930906670) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 1008923970718318676) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 120956346138646) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191877664902) (lf 918836583665713157) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 17114325151) (lf 927843783054671924) (lf 17114325151) (lf 17114325151)) (node (lf 17114603679) (lf 990895278759051324) (lf 17114603679) (lf 17114603679)) (node (lf 3162391) (lf 120957285662756) (lf 3162391) (lf 3162391))) (node (node (lf 10671579279) (lf 1035945568885194757) (lf 10671579279) (lf 10671579279)) (node (lf 15638012101) (lf 963883575726948406) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960348811304) (lf 114358605185036) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359055) (lf 7969885257028256448574) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1630343) (lf 138547525812229) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 927853684028194892) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 1035940071327039564) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587504) (lf 7010591491709087449108) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1140973581) (lf 113254932578309) (lf 1140973581) (lf 1140973581)) (node (lf 94300641405253634983526424) (lf 7600977388355065577518) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769429) (lf 1144046255204073556) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 7674692296060883664922) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563877015) (lf 927853678659469317) (lf 14563877015) (lf 14563877015)) (node (lf 104466222612656) (lf 963883575726948404) (lf 104466222612656) (lf 104466222612656)) (node (lf 1585320401323098192) (lf 5903624713299868942348) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260711) (lf 114360350015526) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 1135030260326170720) (lf 11476967587) (lf 11476967587)) (node (lf 59928551661581) (lf 1035951066443415606) (lf 59928551661581) (lf 59928551661581)) (node (lf 909421) (lf 7969687072256372719630) (lf 909421) (lf 909421)) (node (lf 3473751) (lf 120959567364166) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253509) (lf 10604290132) (lf 1253509) (lf 1253509)) (node (lf 7583703087) (lf 117658348077140) (lf 7583703087) (lf 7583703087)) (node (lf 1761491) (lf 9150621000632472748108) (lf 1761491) (lf 1761491)) (node (lf 2007251) (lf 8117504222524730900500) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 138546787024901) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 1080959575597416494) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 9372062999808240975958) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104597410012) (lf 91270202834976) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12550627467) (lf 1080977167783411717) (lf 12550627467) (lf 12550627467)) (node (lf 11953868501719538221060) (lf 1117010363385823284) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811075) (lf 7969687071156861091852) (lf 811075) (lf 811075)) (node (lf 3408183) (lf 118759067680816) (lf 3408183) (lf 3408183))) (node (node (lf 8486285992611741450374) (lf 1135043454465704056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 8486421110491804434490) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723052202) (lf 8117414147233648443406) (lf 130857723052202) (lf 130857723052202)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 10603642932) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 8855401027962940342330) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 7674539170375017906196) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 95661001654277) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579221) (lf 1144040759793533030) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 9150593980134220103758) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 101165136543766) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 123151745204231) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 675621314609987604) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 6936768495413189017636) (lf 3211529) (lf 3211529))) (node (node (lf 6241624085) (lf 136347495596037) (lf 6241624085) (lf 6241624085)) (node (lf 5436416069) (lf 1008908577555300406) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 96766418878476) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 7674728343549600366652) (lf 3195205) (lf 3195205)))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (node (lf 3288637453) (lf 131951999451190) (lf 3288637453) (lf 3288637453)) (node (lf 53331750395921) (lf 9372062984415078187066) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 6936723450620822208532) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105863934074886) (lf 1080959577006932014) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 30239992635415) (lf 1008901980485500974) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 1144031961552699476) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 7674566195271317061658) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797335) (lf 963872583764852794) (lf 2214797335) (lf 2214797335)) (node (lf 1144019321196232862) (lf 1035930175722176564) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2089167) (lf 12751495230) (lf 2089167) (lf 2089167)) (node (lf 3293463) (lf 6936804525309719674918) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 1135024762163740677) (lf 1318945) (lf 1318945)) (node (lf 5302231115) (lf 1135020364117164086) (lf 5302231115) (lf 5302231115)) (node (lf 16712016103) (lf 127552744914956) (lf 16712016103) (lf 16712016103)) (node (lf 3490127) (lf 114361960628286) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598023) (lf 10604290100) (lf 598023) (lf 598023)) (node (lf 97318524510375) (lf 1080976071359070284) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579089) (lf 1144026463994544204) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085497268139327664) (lf 101165002326036) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214731789) (lf 8926167092) (lf 2214731789) (lf 2214731789)) (node (lf 136351858360472) (lf 8486421103894734667822) (lf 136351858360472) (lf 136351858360472)) (node (lf 103972048106303450790821912) (lf 8486511197877514797142) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1024123) (lf 7969849208440028119066) (lf 1024123) (lf 1024123))) (node (node (lf 12416458905) (lf 1035940071326973957) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 1117005965339246644) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401054597152) (lf 6936642381429482881036) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457325) (lf 7969822198936891752496) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 1080990361923141637) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 1144037459110920246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909411) (lf 6493974567954688507918) (lf 909411) (lf 909411)) (node (lf 3227993) (lf 120960775323736) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384593) (lf 123155906617440) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 138549069316180) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369429) (lf 9298239989218691383372) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 120956211920916) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 139646903238708) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 8265105211006091182126) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810587) (lf 9298194964217533874272) (lf 1810587) (lf 1810587)) (node (lf 1139544861982818492) (lf 7674692299359418548256) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 4093911067) (lf 1135020364117164037) (lf 4093911067) (lf 4093911067)) (node (lf 1630279) (lf 1080987063388209204) (lf 1630279) (lf 1630279)) (node (lf 16443580581) (lf 6936696424625011425292) (lf 16443580581) (lf 16443580581)) (node (lf 3227961) (lf 103366441533496) (lf 3227961) (lf 3227961))) (node (node (lf 1384489) (lf 1144052852273938437) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 7896134307331279798330) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 925805) (lf 107761669537806) (lf 925805) (lf 925805)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 123155906297908) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 8486511182484352008250) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 6789122476433113088020) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 918829986595848197) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 1135043456143425656) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 9298194954321929224270) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 7674701301061115166742) (lf 7986798679) (lf 7986798679))) (node (node (lf 10201768068) (lf 131950321729590) (lf 10201768068) (lf 10201768068)) (node (lf 69823216672815) (lf 5637586996) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843415) (lf 855765299705135124) (lf 1843415) (lf 1843415)) (node (lf 3326217) (lf 7969822192339821985828) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020239884300) (lf 138547391594580) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 7047094345) (lf 927853678659469366) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996358) (lf 101164465455116) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3162439) (lf 8117459208518689669180) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 11068532865974057386020) (lf 918836589168787514) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 101553901283135817486237712) (lf 8265069198701746569292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 6936768486617095995412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96217938911371) (lf 1135002772535476270) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 7600896323561772761134) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1135030259721961556) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 7010510430214329516058) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410069) (lf 1080966174076698682) (lf 3825410069) (lf 3825410069)) (node (lf 12819308721) (lf 927853678659469364) (lf 12819308721) (lf 12819308721)) (node (lf 17114521759) (lf 5903597691702104670220) (lf 17114521759) (lf 17114521759)) (node (lf 3490077) (lf 7010609516003201613862) (lf 3490077) (lf 3490077))) (node (node (lf 10805829785) (lf 1144031962157006934) (lf 10805829785) (lf 10805829785)) (node (lf 13758980235) (lf 138546787287094) (lf 13758980235) (lf 13758980235)) (node (lf 16712081641) (lf 7969660050658608447502) (lf 16712081641) (lf 16712081641)) (node (lf 3391829) (lf 127556100358206) (lf 3391829) (lf 3391829)))) (node (node (node (lf 598021) (lf 10604306486) (lf 598021) (lf 598021)) (node (lf 96218744414351) (lf 113260301549646) (lf 96218744414351) (lf 96218744414351)) (node (lf 8265082710607389065360) (lf 9298122895628379537484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 103364025614356) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 123151745187845) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 7896134300734210031662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043081) (lf 9371954913417183887446) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347548) (lf 8117504225823265783834) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1144026464464650316) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 123151745450036) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 81373255860236) (lf 15101272273) (lf 15101272273)) (node (lf 3260721) (lf 7231970450385677025328) (lf 3260721) (lf 3260721))) (node (node (lf 92370051022980) (lf 1135033558861054054) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912724082829) (lf 1135039055815114806) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 90169483231246) (lf 614443) (lf 614443)) (lf 3408225))) (node (node (node (lf 1646761) (lf 131951999623280) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 1080981568917209174) (lf 16174686377) (lf 16174686377)) (node (lf 51133264076821) (lf 1008919572671791182) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 84672461881366) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 112155286749189) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 9371909855430677545006) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 9372026976508780085344) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141374) (lf 104464342564896) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 6241345557) (lf 1144027564110495822) (lf 6241345557) (lf 6241345557)) (node (lf 98531217821732469624815622) (lf 1080990361923141684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134156258181284) (lf 6936714439023520940044) (lf 134156258181284) (lf 134156258181284)) (node (lf 3391803) (lf 7969876246530466807864) (lf 3391803) (lf 3391803))) (node (node (lf 7046766631) (lf 95668115259438) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 9150512904345811009594) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974509) (lf 120955809267726) (lf 1974509) (lf 1974509)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193a371c6d70dc53fb61128feca1fb16e435390e2a1f709b412850f99c5643de6be817b1d7543d631284490ca543ce2dc86210c9d410637086fda0821bf23dac8090f693ace8788d7702f63aca878c173030e35aa849d0930ef943be36d822506320b7a876c84320fd43ae2f58652a1d31d6c3c150e78c461c22872c623065e1c22871c6210b41140628090088fd3189c13e864e8f671fa440f87b2a1c31a2c2df857c8167010405950df8c2a162a220c441037a1eec3ff87468e33205c38c8062a1bb11043dcc7b900c5433e0de90cf09b11f4e3e9872f904a1cba86dc4e501012036416880d0cd51ca64138728a1b30e6426d472784ee02c43b087db0e4d435e07c8124a1ab053c09450d388b60202868c6990d422f923b8c81f0ee1203e40f880f0cd51d9641687648faf205c3eb4721904a1c82867c7d7102e1d12866c31917c91f3e34f849d0f9e162a55dc31b063a2aea865c0f3010143263de848a8f731c6440b87b8a18f03a404050c582b60202861c28104fe0202860c62704cd42fe2378365070942f6149829120e541f6318907ca1771aac3148708a13f1b6c18d87e28ff7427c38447cd903e1f322f0c611085617843fd8406a1731f943db50b782b6086485ac0f5010142ce3c98786a0971dcc3f5c8090fd520de36d831b20951bf641b877d0db21bf433182dea16331b441450af8c7e09b4131500b8626402a856c7a7215720b43ef47af90721eba81fc56d207d42a634c86150df5429e1bc858aa14b180437850a38a1217f405290189c2b05e40c58e14a143109c2d4864ca0eb3f7c17c8fe1052241d2805c6f30dea19c48054739904a1ce238dc71b00c53f7e2f6822d045e3f7a3bbc8170eed1fee3fd882d0f611dee3ed877a8e271c4c3a8509f8cea0bca84ec60f0df5426e0ab82d6a133189c32947fd8ffa178284bc68316c51c36386882aa12b10ac32050938e2620a4370509184520c9417b508f845217ba380c6d90e014236117816f05f1422e03c807d0391422630d87008fc71a7437f47118e221f8a843c1050261418e3079062a0cf130424f44eb8bf6419a273c4e700fa13aa842c61d0db21a7418f86fca1071b6436f9081a0a241fe36c86990c2a1bf22c7c56d0b1d1ba634186e8a0fb0ccc384507b8422082c2bf47f98e261fe42f050798dce178441488390ff141de3d687e50eb141d614983c5078600b2839c3bf077600b2838d04f107941be34d86fa8f5720243d5506d82d60bda835c51b0c121bd2834c5f708560edc05283d6a0cf1b9441490658e2620dc37d50638d3a1bea830c63f20bf20ac416880290033f9c400505d8c1e416e36c86fca0b3181c2f750578d1a18142bf5055818208a41988266a0a709bc3205051a08220da827c81f0fd14136110826f04a140fe1bc858e8f9f1fac40487ce8e071c0c81f8250a0970a3416f5049844a0a34173504788d6127237dc6d90df54116346857ea08720dc41c87a4a08320e4414475b90121d6a81fc75b101220fa81ec1ed0c5a07c281dc2d100c61de438dc7ff0e353c1e1af83869e07040c0808678823f00ec08f44a7894e12ac33c4f019e023c0c1c88f069e030e4c1ce8f00a05f16641d4902ea073166c2f75037839a077a1b1c04f06c60ee41c2441d883a0d8c1c24fdd883a3f72817c04d205d40d627d85ee823303fc0a98118a0670ef42f7503180f201dc032902f83e200ac1c4502d874a104c232502b9e2218ec785502981fe0462813c2eb02e1029e01c80a6a04701348115025841640927aec34106960d1c7ae5025809a07340f8502383e2005c0405021809a08340f9479f904a1e7a80fc6a52039113e2278080a03b18c41968708a037181434686f0a02b0b4c16a8080a01f0ecc04045d18ba21b9c41487130efa202c16f85dd0cd517462e885d50cd60b7c407881f0f01400e07e811c9fef1d543d48fe59fde177c1ec4d0780ea13a23bfc46b09821272387ca911a161b64387831717b21a7437f883b0e1a1dfc1938c29051a0cac5858225060a0b7a64ec3c3070d31b641c877c8e1f2a4468585391a0e1c3c683816b1852057c36c84f7200620dc41d87130e1a20a43bf8ff71a12182463690150ded31b617e8b7f04460a24172470f993a186c2a28c6d08ba142421483b7035a13dc80185351d4e20dc41f8ce10e261c3c3ee87b50a9e126420344639ff6153a22ec45d00f2118a683d00f1a0e1c4c41b90029a0f1b647f28c2910523fdc68487bd0ec640541828b7f19860a2468350198852405e1db83d69a0f1a1c08a82a3054e0afc0eb86050b0a0da4247849108d612fc2678ce11a0e1aa436750158db220a47fb868d1a113fde28583091fed3f9636c9003106e1c4c41490151a12142c7f2501586260bdc17a90138bce19c4378501188521552807c50519853fbe2fe8fee85c71b6418e861d044a1c047f982e2a01b0454245500b8bce0bca804c4c10a9d401e39988170e4540161de84fca0071b6429a853919c2327434d861b0df5400630483bd0dee3ffe33784fc9ffb0eb43654ffb9fce1f727fcc37100593fde371868319853fd634285fb061a1b827f9c83b1fe320b43bf4fef814a09127f6c28905bd3fae214854e9fd30a341724fe7907220da7f2c5fb06221b927f1c71110813f8627e867705f13f7e27e847108e600b27eec36307193f6e1db8379080d) (ReplayFast.packedGroup 6 0x33828e2c1490251412e35081e3220a412c15d51c38ada1a844074fe98c3e3fa28e0c22f05ed46fe18791bd8d0a1b8a8ddc7c10d7146e60989087020e0bd28dbc67d0d06332a8dac71f1051419e2359066a36719f489a51b1850e2ce28d7c14f025d46b68d68b87060230ca8d6c30f06122ce28d5c76d0cd546a610781f2a34f01dc03d81c8a34b16a42bf51a38bc6179c3fd51a18cda19c438485eb05e5467e31882290ff546761858311170d466e0ab81c900ee0b5a8ccc07508cd465e0a58128a2bb11ac8ae51958c6617ba8c9cffb0aa5464630a918f862213aa3dcc82b0aa50a5e3ce87c1101e122c14b86b8887f0e7c10487b9087d463641d918b8e1a1b7a8c4c093014d45c63539170a30f16dc36543618cf20d841ba5145864a45128c2c7df0fba460e3868fe723031b7c2e786faa2ff16a41bb859ea2fb13cc33c51718b6e41ee2cf85a50bc618b483d917103d945ee82886e0a2f318b42cf517783a2077a8bac115061e123c37391738f8a20ca8b8c1cd0afd45be2738fd2a2db0d7c1c245078a0e44d4214916ba1be20ca89cc51b227145a631486ab074e0ed42cf40b9845602e41335167865a42ea8b2cf0b1e0a100c6ed5163842207b28b0c30f0dcd457e1b5879100c54576261849ca2b7181434686eea2b33c3478284991d113ff62e28ffca2af181c1b9857ca27b181489e4097812e030a8aac689214e0ed436751538e1a206a86bc3b721ad4546082914f829a04a28a6c1c72029452e10e85cca293099c134822703e1451e0a9811aa28b08a41795143852a008c0b851419e06046a3b0c71d0ec209da89fcea109323eea89ec68d0af944ee34686050a2e1bba89cc6090ddd44de04b80c490131a7c41f8809107909e613d8279010120263f587cd101212742d484bf0da544d628391338bf21b7a898c6090a321bba897c6ad203944b62148824a2570c4c80d512981d20322893c6090de1443607981c8a1e312a427750df8e22153a86ec5032011435e36b8225061241e281dc2052075429e34486cca09b17ec84150498cfe133c35a503789921ad2173c22505cd409e10981de9fdb039c0644fe984421ff27f1c35f07113f6e0a1903a993b130c35a4839808e4372393c0d30e4d17861db85e08e071b6438144eb8dae13aa2e8c6d70ba1026e024809a8f9f15b43e7482d807a40da413c69f214d209630b8fda87bb0f747f1481f8ada327240ec18b2219205e0c490f0902b1b6c7f648138086435a404c56d21bd201e309904c8fff0c6482447e38db21f8a3f9c091204d162e2b6858a83bb00d40ee436d806e0db21b5c03706d50dbe01b836e824f010c093412580860492091c0430245045e01981168163010405840b5808202d205bc041016d079e02281e683d301140f441e5808a07923f8c6db1fd10df6023837c86ff011c1bf437b808e0dea37fc6d90dfd16362b6858c8ea720b43a9473b905a1cea3d3c82d0f4d1efe41687be8e3f20e438f47c990721f223ccc7ff0f311d3e3ff874e8fcb1ffc3f9475f8ffe1d7a392c7ff0e491eee3ff87ba8f431ffc3d04793902e1fc23a6c8170e991cce40b87328edb1e4c3b647418f261d023e8c7e50fa11f163f287c48f5b1f943d6473f8fca1cfa3fec8090ff91fde40488068f83207c40e4767903e1d9a3cec81f0f811e463c8879c8feb1e443fb47a38f221e8a3edc7db0fe91e3e3ed878e8ec31f6c3b04797904e1e5a008c82500211e2641287888e9720943a5466b902a19aa408c8130cd5202e408866a8e3f202c33540638e3e018a38ec71d00c51c5e38b80628e2b1c5403147878f0e1e4c421905aa1131b6484442df8db60b7a173c6db05cd0b8636d82e085cb1b6c17246df8dae1b7a373c6d70dcd1b9636b86e4881b013c206511d8092447286ac04b21a9442e301910aa17f013c85f503d809a40f2892c0ed014d3c1e0278f06a0ab18cc82a50878096421a891c61b20dd3f760278fdc883b013c20e411980760462817c211205d40a601d9028a1c3024405341ed809a07b20f7c04d03dd07c602681f083eb01340fa4389809e0e221c6c04f07190e1e0278386870b013c1c2438b809e0e2a0f9c04d03e5400628c9000815700e4055411d80760472063c049018d032e02480caa00700ec801412b809604aa096c04b025904c60258130825f012c09740c980920322061c0490185031602480c4815300e405440ad807202b208dc03b023504a6025812883bf00f40ef4375807e0dd27fac6d71fe910460248410847317fc8704235847208d46c2470b878217ba008c70b002143761c890dc8137030c04c809b0bdd44861c483650cf1447e77d8fa50a9a3ea27f1c40f0ab6117a64ec6150b191ede7f187b6882303a4208911c881b103464e511d8136031288dc049009a099288cc68b0b7e1b2a204c3b70852102288bc6990d36338a88acdf504963d227fec68b1ffa15f2889cec902ea365a888ce5702e63b3236ac61d0c2a2c32369c6d30cda1b52887c3a7075a0d9a86dc4e321b544360b981871ae1442e31284450ca54426312844d0ca543b6111831b106e1e1c3c990eca1271b5c849510789fe13f2882c56d0c321a8488250ab8a22243a415d0ab105544160f1858ca0831b5c820477d827e40ea389c7130ef91b8636b86e0a2071a94873475790121d5a880cf271cbe0a747bb50ff8c4a)) (q (ReplayFast.packedGroup 6 0x23e071808f018549060aa84f0a19f006c03280a8a063023c0634e018ffa1e0c1724df782a2047a4e4c1250fa613524dac0ff023926ae067871a93371c84058498998da1d8a393c04504961c9a4c1c137024923b60a9811e909b0eac07783e708cd1e660f882628def03bc928459d8e324afa2cdc0ef08bd15ee29d8a8a89770ecc32584b381ea1192257c68d0ded0e06307869120b5014602180511b9105262f185e704cd015e14e80558236370a028c0471bf212dc02840538f321f62028c051008e37e40298dfd00aa01f41d1812f025a37dc08280fd1ba6370c34584831336260c2648989038605cc6ed405580a637f40238df9008a378c8178e0100aa04b40988149029a370c6f586d30d66266c4da8483098237dc4e4852d22d9015602880fd1b861a2c02880451bc6495c6f586b3133623b4241829d1bee15ec6ef4053808e37e4028814f074e1a2c2764051808a378c0238df900a2053c25783a7025a00a492f859d071101460238df9096e01146f18053041e08443698deb1bfa3804359899b00a2376c0a5812f136a070c26089aa80a7011c6fc80451bc601446ed814b00aa37ac029812d004e497c2ce81f080a701146f180471bf2014c0ea81f12482495a02ac0511bb6052c0228de3008e37e402a80570976497c0e0812880af04b4818859d24bd01560288ddb029601146f180471bf201540f8802703aa014c09640559bfa01146f180471bf2012c2cc859d2482380492f86b3025a21341c0808080a712cc25d867880a306dc0228de3008e37e402a84b3097619e492f81d500a207c40fa807b041a083c094832b06a901460238df9092637f42cd80451bc616649208e0100a21acc92b8dea80a301440298057219d01566fe80451bc6011c6fc92bd0b0e166492080551c014afe3a281bc80ab166c0228de300a2014c02b805524ae37ac35981bd0e8a1e4c2d852bd808a378c0238df91fc640948178582935737f40228de3008e37e44d58989098627249208fe31bee120c6e192bb81fa052409652418b321674365459b808a378c0238df90a8a15346fd83a50826490425b841d071600a401585990b3604b403d807503da40b422f86030c9e095c95752b9852208b417951638b4e458c2cf52b78b0a085c2be52b5825214d40964ebd9d7a35fc0bd8e2ea56705bc8e052b182aa40a2945c6a52515025e0728096a55f192432285eea55b19541a586d2a557405404085cb0da54aa634e905aa54f18842dc864ca54b188c94552a38bf64a868bd86fa8caf430c32ac6570bc61952413c56d104d4a7e34490a4a53b13241628f86a53719dc27984f91fbe0bea94cc2870d461c7a94bc68922614a5641887f70c794a4e1db8406a523024417b528f82d60bd2946c62f25170ca438452898eca206a943d05b0bb60b7a942c7670f82203c15184770d714a0e357859ea50316d4310864ca4ff1fe43a8527d850e1c7a93dc379224620fc3da8406a4f30afc25f86cea4ef0de43e7527584460b7a846c5a904da18fa1fec3bd211a0ff41fa80ef014d49ce7f3905aa4e3181c1fa83fd0afa03bc2e385c5010149be28583090dc949b63fb863ea4d71a1418186e0a4d3200437d526788de19e2932c5030d061b7a679c70f19e5435686a810702121b0c35e8678a4c73c0c92c5261825a497e08481070cf1497604780e3014d07ae0f5862d04c50ffe07c811687ef0ffc2f283f687c70fcc1f185eea4b70a4411682f8a4b3054408d5257829a083c16b52558a320c523a4c48306b60daa0f3c1e70e91494e07a846689df01d4277525187d6119a927c0ef08c90036091800d03c949361d4838aa49705642775249820a4352830c5f320c1491e1018035008604e438d480b8fd6202a0f3c74b03cd491608586788aef15dc7815243841607b2920c413096e0e1291fc091015102d604180b4a47b023c07180c4a477197c3339239a0b648de7f982dea0c3418436f47a38d06140c371400f8e36018c39a87a3024e003c1bd52358e3e2062919c28d0ba148c633182de9de3034c0688ef0a45f022c0594dd781be03546eb522d81aa48ae38e87db0b6548a62fd86830dc1489e9138b8b0d0e334a913c67f0d022d9a912d1530dc545d634291749fc70e8c7f152238afa455c7f152219ff6155290fc311243b17ec372521b82aa047a3d3c7b10f4e428a90cc15909d201e40e45217a0a21b92145c28b03b20a9a90ac4c1022a484e235848aa42303ac056520f829604ba906c0e50191482e2c281d71fdd482607180aca40f187482d52058ece0a8a901c5e705f1480614391ff822a0a8a8fec42918b5209621490a3104a1ebc3d2507d866608a483e867505f547ee33e86e2a3f30c448eb51f785ea0bdc33a85eb0e1147d611482faa3e71c6c8f9519f8666467a8f9c7d909ad47c68f78cb1099e339a8f7c4c90982332a8f6c5f90dc947ae082812aa3d32ff42148bf0a3cf075c1b48584a3cb1a448ea51e3814a478608a819ca3bf01d408d47038c3a1c0a1c1c62b0d5e0e0c2cf51dd850e203a8edc3031029476630e8700a3af1a0c37151a38d1616128d0c329062646848d186f0a3ab1b7c82886fea3a71efc41d51d18d5e19e28b8c68b22e11f2e3df87caa39f17ec36f51cd84f2099a8b0c68522c1472e14386852385461e3459186a393130c24f51b1851a46c28e3c6a10d46) (ReplayFast.packedGroup 6 0x3b1c0bd8d9487c30f841f885eea6ef045472e5375a5a602a29b9c0ed01594dc62f185e907e94dbe309863ea6db16dc9b5c6a70b414da695b935906e94d9e014811ca6cb4b4c89243a38d1616dc8b8857f0b060e8c1af860706e93b2e34a84c30d71367672a8ecb02f636729b1c20f03dd4d8607790e0a26f098c1308633226d3e067c28e5509063e027abc4c31ead4d7e33b82ed09f94d7610585970afd4d6e2e6857ea6b34adc03f83af03be15fa9abc5f704851f46351856d06f24b5c40882b90fa2129295bc585256e077a9aac22906620bea846c09101551dce0f182bb04a21d6c3b944558c5a098c84685a0889f115422746f18c02439c33686f09c031b6c70053538d4a1c229a1c8290bb64d0a9a8c5e30cda1c2293fc26f044249fc12152918156024c948517ba2f6416a869c45921a5476e93590b123b549d614482ff24e94d3e16286970d6d4b5e2b692d6a31b17cc8c653458be64d12007c393001d00160238004a243013c89045e18bea17823c3c69d0f0d4d3603a902880a70e4c029532f828e4cba85fc691217d471607e91c4a4f7186c93d52238c0e488a91dc5d724754d261469348a68f18a49a352a98c1e4aa2998c14d2661432e02590caa603035498052d181aa4b4296cc50b1a3d0f7e1ef92d8a5970694965425b81ce096a3a4c3930e914d2e1d684eca6570ea499544158752105297ac21125e94b060d792c0904f185c41352818bfe4a0205ac0cf01693bc628891f89baf0354778499b81c2375a40fc699103d204e09a88128fff1b6c3ff475d81a609dc4cd875ca57b0544814503181ce4af2028c04100a1038e0719030a2db0e8c8b6440d874a1032783c3a31e0d1e1e18d8787106d4d26111831b05bd4d1e3559162a31b46349545345a2f64aa29a1cc6d05bd4d062e09156a67f4bbc2cf533d8d1a44c299dc5190de94ce62e785d5247143161da84f084330864862405382760d6c24c836f00a6135a99bc80d0ede0aea99ac0ef01594cce1d2841307154cc616b86a902594cbe35982d0801f011c24c800f000a000c39a8126a65b1a2c2bf532b8b320e1a994c0e908364c9e0d79136a64b18cc2125323a5ee046a990c0ed21c1403e07783eb247d027e10d900e813b027c04e85eea63f03cc23344158b2210541c35243839a490a98ec41b263703a422f53198c4a0ee498bc6030bdd432e0a590caa62b1ab4873531384b2026e073809aa0bf417c32052f98d1244e2938c66f0ce61b3a277d22f01f64be2134c07909dd098613485eb04c112be30284ae93170dcc4c5927114e14c464218700a61b13f423785428ff718c4196822904ce0d243fd527193160dcc8f5c5111519262e282898a997342747fd855698ff039489b4109821247ac27e498b8a16262a4e7c27d2181262e1b98a7688fb03ac870437386e6070c0df84ff08fa347c1de930b139e49c428881c3131614ec660498b83860ef40d5930b1316261c94d8c07061211c4239802d197232f433e8c7f10761c34983c5fb0dc131fe29a8c7f195d32e60e183bd0a6a32bc98586730cde11a40d5930d197231fe891853918fd32e60e19263130e262c36b81c1107a1b3c1a3901525722eec2de8c07051a470c65c52db8be649aa938c4ff0386347c1de930b035614d4009801b0a7614e494d8511195e301c63f8cc10d360c2430d85fb2542498e3428b5ea17f19f495049cf9a3e0ef44e74d1f8a26144462649cf8a6a19bc27483ad00e601ac27384ff0a22144c9388c4c88fb070c0df84ff139e32fc4e8850f18d20ef40d585352616337433784690ce6498c0d2853b0a724a6c6828c99184a186c983869b17aa1b64146831b20b620f485f8d1f1cc211f440750bf82fe11fc76b437389fe1424285850518aa0ef49858535196a06ac4d0899f038606fc0e081a90a7614e494d8cd5190a303c34d861b260e0dcc04090bf262216a410d8211177e2d9418d830120b620fc41d87eb1fe2209c40a8cc725b62bca988c69b0ce611a40db930d19a21324891883d10821f34388849d0aae0de42178cc7199a4c3e310859e86e74c3c666860308a20dcc1fa530f8c361a6c0db909d085e20fc42087eb0e22155c2648cd1261a16a42de8827198d4c36339866f0d954c1e3039306a617069427e53099fce448a983c4e907620eb41fa53058e361f6426c52d58bfe15fa922c38525aa0e22086c10d24894c0e1d38080a603022c96852ff834e072297ec421035248f297dc15909e14be68038122a5ef008405352f58b3207c2979c15b0d920ed427652f181d6029a977c35f07460dd2976c3ad09d14bae10e8080a5d304e4104812305a24b9e3bd8736a5cb020c06780b2a5c716fc970c5ff0c9d224e44a889301014b7e009801b010149260d69248a5bb01d403c84f0a5b718b413452d98ac6103c2cd52d7901a1f9c2c752d58c561682969c093012a17ba416c24f0161082e105882ca5a3100c05952cf807203ac040425984b209742f751eb835a47aa966c0ef07be025405452cb8aba0722964c71d0ef60b32084c4b1021204aa963c38b071a01e401280c6a58b055408d4d0780f2341a961c21d042a15fa960c421226d00163d0871b000a0dea2cec0dd0b394af604c8259018d403e07a900e84b7096c0f78023018d495e1d583e506e9353604580b0902f205c6a681771aad494609a80f90245))) (q (q (ReplayFast.packedGroup 6 0x139c609846b098634d47bd880d266e206c0f086bb0b52193c2d083450cda429299fc6010d1a4cfaa09d41328aa5194a2d94698a7628caa2dd46528b651a429d8a8ca8d314eca3447f18e9e1fc29cdc82f0f8220c43f58cd719b24e6c158935aa8d329ec2359469105e47263e687c11d960acc8e454698cfe5012a33c6170fa15196a2d867f28ca2f545e18bd7146650144148fe7224614e45d854658d62516c27386db0cfe1a5c146831b1a0a337c23584c328c734eca30c80f105e49aaa2fc5ff0b6a1fa2a2dc53328b54e56418882f0fd61f049ca545ba8b6517629a8a32a8b70c6c8c55455a8aa14ec5215455984a309ca258c131de2290ca27c8291fce448c29c8bf8a89b44cc8289122a89714d45215395a72a0ac49cd54138d62512ca27853309ce504c299944ca89f512ca2a944f289b4754a2654598a225142a2ad44b0cfe51545ea8bd70a220c243719081105217547f3838117a15156a259455051a1a5c33f8309280a20a47f38c6d250e462a840cbd517ae2f3c8409404a81f0c24a079404a8ab14d4546540d861217428eac28d2891175633f85d517ae501434888291fce416c30d85311761175633f86970baa462e29a8a8e8bab0a348ea93ef0baa173c36f8829061250322ead05b28aa20ec2ea918aa3ab1884819821f0a2251542e791d4a8ab0c243c3544b8cfe30942889455183e51646138533289551668268c24a8ab2e5c85d8c2728aa515e4148fe70fc551567788c24a88709841089148a4fb1b5c93e42af898611ac34b9123107a1f343e09443055e127aa29c30d22f550762ff941c88eb11d4407544f8d62513aa28c60f2319513e2739412a88719fca215413a8262f0aa26c6b119ba139ca09544b8d62139ca098c12a893088c183926b21620b7aa23c9b5023a0a4c17a42af855e3b2aa22c6db04463dfe1db8f7ea88711ac2618d35101d510610881f2a87f078c9cd543d8f824ebc1558ecaa4fb3fd493e8828a8774e1401654398d224272a1bc7c5091550d659a91a116f948d633f846b246950ce14482a6a8630afc1aa53b58e3e1ef440c93b4a85f20f437d542d8986396a84cc27d21311d06052867f09161f0c3e387c50eae1d044108fef1d86067c0eb826d036e15fc1aa85a9057e1aeaa15cdf706a9432634a87ba891b130c235867f0f3a1f04864848ca8530a243489238a84f05cc73a5239863a18741129238a1934e9c64e409d813a05c23ddc67f08d6130c38f90c8887b1eec21e54258bda099aa11c6010de950863ce874ea83f186c82d541d8b6a193a3fcc61f076e1fe29c7c48b271e0a8aa0dc27d04c150662fd861d217d50162889404a82f17ec85f5415905e1e74245541389863eea1b3c37106cd504618a834ca81f20a4a06cfe718da4a1a9c3c56d270d502e30a858ea6ef3164644906919b145fe288867f151217cc36f882f22fe2da41879376a81319fc5ba8cd7022a4a12a03c289275d501618486e2a2ff1a54261846b0f9a1f0424e917f193949ae1839228a36b0a248da926aa6b719fc765939519ad4d660ef935926b5096e106825aa807039406254019cee4ffe08a8a1ea7fb143489953fb9f523eb43598f76a7f302946cb53f78156423404a84fca7eb14cc5eb53f3a66a4dcc32953f18c021bba9f7cd1f0a1e31a299fc6210b6a4cfc2be53ed817a09827e3ce771fae120c7e353eb901e0a348ee53e98d62124c26184e71f0d4f9e0b59354a7cb182c2f753e383c6163a9efc6d927bd4f1e36d8ff1278d11c623884fca7c320a47f383808e9f05e43a74ae18c3a2b829eec78127b94f7e91d866b101e42cc9eec83d250d48ee2ee923aa7b702fc05053d98c1e42fa570c61b15c14f5e313908ea7ab3ea47ce84831cbd4f4e318908ea7a30a2459153cf8d1a16129e6cf8911da39da9e5cf0f1cee061c6da51dd966a47745cb53c985de17ba9e3c66710194e362da865088e311c4239938d0bdd4dee301844526f54f1622283b907f146960eb868d2349359e0c98d66a4fb1a5c93e53c38c52167a91ac695246a32729e0c7f70fc14efe01f803d0b094ef61bc92d6a50b11ac94253bb8a2a4ee61de83faa76f078487153b5993a4ece9d38486906b1db441a53b1a5de15f22e8c28d0d0617429d7c6830dae4eb6235937e8ccf177433382de8ba311ac2e853ab8d164ada9d4c11511ed4e9e2d483690af90cc6114833105ed4e96353859ea74719c433a86d0a74316a49cfc6072659435e2fc861f21ad174635185d08e9f05cc24545a7809a013c2d341e583ca1d3c39a52338d2e48ca9cec697050e3e02403c1e3100d4e6e30685ab0d2616329ccc6070af94e5e0198037091d4e562d586930d6d4e4e3038580a6ff15b49bf53919e0604729c7c7c50ed54e36115822700594e2e3f58826a7131f1440853878c2e1fe29c2c02b06e24ada64ec67f19393b2e33f8eca8e1718cc385538398da1ef21e5c3cb1cdd327634a8c9c8f1f1e3c39b538186d2123a9bfc69f101d4df631486ab0b414a16261848a9f0319fc9424e51875a0dd223dce5108f63e028e4c69523914dee1dc83faa067180c81951dd8d2e4772761c0a50bfa090a1ecc3b707b1363e7208ec302f6363a9bcce5d1b4a061c77c4f7f8bfa1ff2729c193032a3be2728cf8108fe12147bf447b9ca211ec72950958c224252763ca951476078c50943f19c92) (ReplayFast.packedGroup 6 0x2ec34b83170cfe467c146940ea33f2b14288874122ff20ec38691ce895f02ec1958a8d01760c5c2575107858a1ffe08a830105451eee112828d0d2e19fc235880f0f021ffc16f818502fa1eea871d23b184904c635785b521c5041e0838130a1630b7c85886e69ff31884a0e4d278ada33e2411c50d28a11b8e3079344895f4754521448d9fea2cd205dc0bb091a1b8c5ea83131ff212bc28c8b23023a04545d29291061602946ab44af891a02ec3718bd5062612ba371c0bb0cfe2c8c288830f022a1b8c417879d0f9e51745e147cf8cfe4a1205dc48d0176468469387cf16f60b1433f828705fa0454151876d10463b2c2998cdc9a4f1f3c17e80bb0a76349c4178ef09a4f19fc3b38a1f058a48025bac5f30dbd1f3e24680bb23ee12340b5919f24fa349c3e7848d02d602ec33f8511239e20c4417875b0f8245fc8dc82c515562ddc5ba9107100d45fe246816b288e18a435584f722fd49f629980baa3170b1450f47cf891a05ac95c80bb262a42ec27b918b03ea1f3c2888d26a33f12348cf80baa3733b2c9ad8cd8a31706b48dc5107905e4e6ca1e8a869a4f123405d91a115191f3e7de8eaf05723d4a1fed18b19bd0dc603a82828177123489580ba855f0b14143830f23fd02ee9ce80bb055e4fbc28e8fbd1a7a0c7c5838aab209a20bc8df42af81764e74246867f077a181c1b8816b0a6a0abc33784690cee19cc9df82fb253617ac02689d10b4e238c45783fd24fa0c7c693437186e20bf405d87cf27390dc605d939d077a12348838371091a3fe408e867f276a4edc9ae4371891a3fe41de8371220f05ac29a82f50cee0abe88382ae9ff30a4c0b682f486e34ed424692b32572181c7fc81f51e920ff41b88671277e50ea1b8c48d25664ae434b867f06e24cfa1fec9c303c622ba1b8c60709fe0dc401f83fc8177123411480bb27de14749ca82f705f619c4148935f0bca0f0c9b4539582d626d4a0040bb891a02ec114939d0d620ef430385ef27ca18b49ee82fd272a05ac9f3867105260a449af92b727a20fbc9ed5395951a1a5c33f939527e317ec8bd53958cfe2a2450f8a870a224e548df53dd877a08a430385ef0c5a4ae49599091228a05b433893d18c0e4efc9ac938500d200b205dc2290bfe09f4313931d0fd24f5c385941d04ce194c2e084110176117a902d20522c14ede08a8e64a76b0c7c50553b18c1e186c64a535d96f651645bb51c982ae0722157c6d90d62139c34b867f0a721a4c41d870d239e2c1c66e8c99063e0aba7fcc5ff0c4216d47fc866d26ba4efc9c285a3009e00b27fcc5a70b42490c0f6858100e23fe23e7c6970cfe1f3c5058741107a20ec38691cf23911f3e34b867f0f9e1d0441e851123932dec162828723914e7633f8d0516fa14441628287237e04541879205a40a20ba99fca0b0e8220ec38691cf15190dc627f87cf07fa1d041b8883b005a1c3477889d0a63b180c1de93d6a09b1b5c162830f27392b8635793b68f9f14445834741863e481a35dc31f20991a4e57086fa891b1d042468bd70a662f0c23587cf17a242ec5e785ab0d2615b435d86db0cfe4f4440687e7104e14dc5d84f7b898619fc9da4741a8261aec3a0901b0a66456c27f82fd21760a3434b86db0cfe4c74162811505461dac3e294090ada1eec99f4741a82618143468697091a1aec7bd8cdf08d6130c80d915b22620bf427f8b7d18d6088c08a87409ef71234a0987cf19fe1a3435d828d0cfe406c8ad913105fa13fc5be8c6b058a045415187690f563dea83dc57d25de41ea99fc53b14f54cde2b691aa9ef741a42988c9a891b1f3ca098f7b17a2183c59181151466181434686910a6a50bc2468bc2a3a311bc8e84f7b8d763dec91dc30121db0b1418d828d0d221b6c9ee923b27393dee35d831b0f9e2ddc1c08b0190763fc440ac30526911f3e7bd87cf28261aec36d933d102a2e945918bcf27ea143c144856d0d262f0c08a87ba902b19fca0986bb1ef64cf43e786db0d2e0a3499b82c52036456c87682fd09fe20545848b01262a15b408a87bb15ed20561468319102a47243c0533796fa4c7629d8a1e9ef7504c3e786bb1ef62c8c17f868d226243b4a148ab69ef71aec18d828d28261f3c33f901b05fa3dec8eec2c523921e0493a51c98ece47fa876c60104fa189c3f486532886170498e4f7ba0360bf48768b749a6b088c3c3493b83c61e043b882ba8f9f504c3108601267a1f3a49cc5a90fd11f4641e905a8f9f1a342da933f26ba4ec42d146f1804e05c235dc6bb2176307c3788c210a66304c261846b0c1a16ac3e783790a6e2fe2378d4130d761be45cb867f21ce1bc498a866d05fa304ca1a93f108d6130c162828709fe04549c746bb972e504c33f8c270d7624eca258c1308d624e460f8615172e0c7c5628a430db209f469a910b166a2fe414387d09a6b180413e86270c9e194c05d94430766030422f493b972e309c35d831f158a512c609945f127330842359439239220f235dcc270d76308436c8381107a512c33f86b109ce304c23584c31a6a477235dcc272826180449c893b0d76307c3b78ac504fa189c3f486530766510c0748a430182117c1de8519035e11c205dc077017645223b7cb97166a0a1c16286970cfe078c15d876f20361d9417e91fe8d772e5ca098601166a0a1c16286d90d2e19fc35886212896)) (q (ReplayFast.packedGroup 6 0x20a43ce87c1101e470c636828f272e122c24386b90d6a17742b7839b058e16bc3f788f90612044c17281630021146e6928b0122662b8469293570d62146c69d8d3d0a2e139a28dc52d0a3619fc5808697051a1b6c38f92350ec616a488387131699349629693570cfe2c0414686db098634946789405061220bc91991c306323394a2f8afe9a4b133c05d8b0126ae130c5b982c5022a145c9e6451ba6ae19fc34b86b1051a1b6c692851b271a139ca31451b8a36349499dcb0115c34a245c6451b9a4a4d5c358851b09ce14647eb451b8a5a19fc5808697051a1b6c570906b0a360bf469e880f0e3e1e043b190ef220e2ac27bdd1331a4b133c261939d017514b69ab8b010a5a0a942678d2508d63dea692c67f0d2e0a3436d933b101e34944179404a67714b415284cf0d624d5c2738d3a9a4b14b415284cf0cfe2c0434b828d0db6203440d86b9058a2e3429682a50d2e1b6c146868d0c0a3492899d35716023dee9448b729a4b133c33f880d26751fc634686051ef514b69ab8b010a5a11ac9cd452d8cfe2c0434b828d0db64e349ca9133105e20a43ce880f18da177429684c31a7a34ec2b28d2506121fc2296c67f16024e349ca913310621eac9ab8ceb18c22a14296906919254e569ab8b01272a130c9d393b39a7a156469d53a78db60a3434b8b0126ae4e5433f880d10363b2c162913b17194e5689d8cf0a71b19fc34b828d0db614549ca938d28094e769ab8b012737149454253958a2a34f49ca867f16021a5c14686db101a206c76582c5171a14548ad53958a2a4d5c33f8b010d2e0a3436d8d3d16e61c7c3b191068943011c02184a0a71b20bc9c1cd3d101d4d5e2999356a6ef18149df50ada15a153a9aec5b50b011c4e300822320360bf43f490451562075c87787131fdd4d6e03a845ea6af2c0428f82a5099e4a2429a8a26a69f14d454e52898cfe1a5c162910725121ae29a2c611085e18f2850c4cf105e20cc3e08711209242842a7533f86d216a489e52258d2e0b1418192250d7143be14690eea2671b7c89985f318f14cee38f881b0f7a4ecc82452bf844a0b7a84ac5f521294ace2648cb4a52710bc3205291886a17d43204b019602427a942c61b1efd4a0e2149292a4fb18849c6523b884e153a4e4c13b13910f5631e93a707a94806340934ea3bb479c7f7501789fe15aa570c45315c1079e05285fd202d07762d588268397072c0f381dca3ab4b4c05351b9a0fe33ca8d2c42f0a9d467e30087e8a1c7088c87151078cfe0a3488349158c3a24521fec28d06364ce437083fd095d45ee7ab8356a1db0c0451250e38c1e1e1a840c301155d3d5e03b807505ad0dc603d837095c3180c84c4917830235f248ac61b15cd202e22986548b4718842d147bb8ada202c88245718c1e186c533428f8ae20a3c38f45d584e6167205dc67f01760c5c1528917122a1eec17e85d506262e5c591822324ea045414487830f021e143ab879d0ece1cfc15182a705960b240eb868d0c0a456c2c284ff06d212442699131174a0294761859d033d175615280bb15c20a945ea80bb0f760ce419d833d05fa0c5c33f86b117ae1a447ab8b970baa139c5e1846b09864fa49ef8f0d1ede0a240a180dd040a0b343bb92be9eaf0bf418b8325156e18749f847bba0361eea57bc30b044209bc76147bb854a02ec3dd8ae1865e28ca3ddc2a517aa2f5c34880bb062e1eec1928ab70c3a416c40ac83b0e1a3bc23ddc2a517aa1ac45cb85d509ce2f0c26183091f5117561528b9717aa2f5c34880bb062e19fc2ea8bd10c1e17cc184917a8bab0a945cb82a517aa02ec18b867f0baa4202333c6092675175e1128305014a09bc16f871326ad12be99c917a87fb20a42ed8c6d106d0a961fe912b07fa1a3405d8317054a0cb4197901b22b644c417e833b067213fc2998a0b095e175c146822505be1e0c3c087ab0f3a14dc9bb93ff0f9d175e35884e7166a308460982c504de3d5a257c3fd054a02ec197832d20360bf4299915b09fe0cec18b86230bae290ca0e856d0cce4e0ca0442a5854a309c14682a507fa02ec18b867f20360bf48ee8b7c87fb0a9405d83fd06520c9c54742af8cfe0aba1fec0bb07fa0cbc19683170d6214cc27384af14861b6c40a84c31a761eea40ac0bb065e29ea257c4af160d0ff615280bb062e309c68283090a2217441fe476f844a42c23a0c53314f5175e05d83171416290c36d87bb14f512be2888ac5281a2bda120c22104de0902152c4af22560a9414684af0d2e02ec2eb832b24762aac3a092388baf12bc152901b05fa43b450f43818c5a4a0a152c4af0c0a02ec18b85d718420e0441e87c10ece12bc33f8b35058a0a1c9a78115234a0a923a0c2fd2035175e34b80bb0bae0cac40a876f0e812056562923b15551dbe36c86970cfe1ac441e876f09ce46e423584c31a764faa3b7c0bb095e175c87185a910763fc441e87710656205434b80bb062e2b1459a876f058a0a1c60f8ae10575175e25786010df202ec19b87e90b521b6434b831721c6416c2eb919f237248d41468a42a3732da491d8c12a33f02ec18b869720b6186c521853124762d42871c67f107a20ec3e08ff1269e205459a459f8c421abc2da859e895f02ec2578327151a1a5c871874110761c3433f8511239d438e25780bb064a0c9c50544af895e467c8718b7aa33f) (ReplayFast.packedGroup 6 0x14642bd8d03057a308c337900516f2057c144830105c242cc42187e28f0f2de415e8c23060a088c64b8d010f0e33ec3008c670af6340c93a878321661d5c4218fef20fe075c67a90458b6a41123c3c57b1a06183c15e8c2304460c143c3523784da098264bc57b192d458e32e86e0a07f1a7c81f50e988d61a6c9ef452d8d4214b284ad2751fe73fcc49d509384de42521edd09305c90f4e1ed85d307a52f4e10490608f0f1e1c5e95041a7e220a264bcd03057a308c9d382bd18462f4c14694491979196682086590cba48da32cd05b0cb24102582d131077a14647ff4acb8be61b824e5c69d250d094618c90ef03c643a412842bd93964d0c5bc9339057a42445828bd319ea078c92d81f5192e0c2c79f421d843a0b5a4e5d339057a42444e589c72686496c17a82f70ce219d414985e70bd608bc95b916306be00b2116c291045a0bea15ecb79062634047fa88291fce0af41948325276a340a15ecb79062634047fa88291fce20bc3b888310fd61a1436b9339192e2b2c33a868f05f608a458292071a061ab43558bd319b633d414381e30c32163c8e1849b05792b2e5bc83131a023fd44148fe710625034582875b192e2b2c68192a5217633ec5e9880719e950365bc83131a023fd44148fe72672325c83e87e31a0546860f18d888fc71f8c5e9503f8c2e40fa64bcb791516325c29d8d02992f2f4c8d08d010d0a0c342fd869d063e2c14a068c9720aa09f467d860f254150365e9869d1a021a1418685fb0c364a828d0d1a11a065034582831f17a5503618993392121502e3438115054d502628985f922c14d0e1938a8aa67305ac54544afa67212bc9a186e0a80b4f6c68184c119dd1d4e3a98242a803044c51d50378d2a40da049c3bd0c06194c1fc809322494ffe301845327870ef49e153fd8c9a193c07a845ea7eb17b41fa515d8d2a457263fc1a318fd4fce5808baea7e33f9c84253ef980e2c045dd53eb82d640129f4d3e90aaa037406b8242a7d3038406d8242a7cb02946da53dd98022c045db53db899e02ea220c14501be11029e8c61b0c3a2afa9e6cb0114754f165808bbe8e03414438052138982484a9e1c51507e94ed65828acba10a2f4a55ccab906362b2a918c69d14711f7e38086ff0bb648c23dfc7bf0fbd4e9e18d8bd2a73b1304676539b8a4a2a629cac539153149963078700a1bb10bc932882b21b9435e28990d6a71b1a741fe53858c4e40ca9abc5f30a221b7a99dc5f324c94cbe1fc851c8dfb1874112831d06121bf49354045808e01143f8528f864e4a3a8a9d1530e254bae30193d6a41718c438450b78a2a4012806c83b0e1a49aa765c62704fa1942617c26f1425307e3458c1e98573f9c49d4c298b7e195260fc6230d4a3022522c43508c520364068a44982b1aa43684c098bfe16fc97191191ffa193485b86cc97f70ecc975480d901a149460f4bef8f862cde3d5875707b60f5c1b485df241520369978535182a203429d8c2f224621043888c090a0310a42804ac78d364272406cbef0a8a14d460a8c0908d62b1c617832f0a0a2034260900d0f8a208459b480da52e203259bcb37181204544068535182a30ac2738ecb193a39d415f85a9023a37dc1aa9057004e409a563d33b1fce20345f786090a6a305434d91230df642745fd861d1852111484c8ac6a67730242828535182a3024260846b0f7a403659b8c2d8d0e4032406cc2d0a4a307c99d882910194cee29d8c2f0a6a30547f39123265f14e45fd5289885e17cc2a7882b0dbd47e634886fa901b302428191f88e9b0a1c343880c8e67075c82b420d841a074c12b81ec801b1ccc3a6800ca4fb020c0585235825e04a4354925ea4671a24377522585260bea8cac72b022d44f611493da9fef02942fe8ff6a26750dc3b551078156423411782f8a14300848ef45078992141a826c60326aa42f49eb45a184524652147c603051d07e682b820b0b41072e0fc81ca86db0e6c1b64e53830e394a7bdc60727093496104932e95c317fc93e493b8d36507a3f8c69928151c4e34193fc8ccb180c9e242978d020a5a2eecafd161a0de4573452d851a24ec877451b863242c2243c6ab27850a3e22986528227044c14785231ef6130c08984870a224cea243c11308ef13fc8ad42a58a4602ea147c5050549044e23b86dd02264d5c33f86970d620a3c311851b054a139c2678fd70a3a180c8509404851f11dc147846b02264d5c33f851b054a133c29d8537280a20cc388854f14fe10bc5304477851e11ac9ab851b054a133c24386b126ae146c27382a5099e3f5c147846b0226146423b86230c024a245a193f3014a36ca23bc6b126ae146c27382a5099e3f5c14781130a3211ac9448b4308ee2db2243d28916e111de21a8fd30a6e1172147d3570d2e1ac4146828f0a360a9427384cf1a7619fc36d9460851f0a3c9ab86b10a360a9427384cf1a750a3e08993570cfe1a5c358828d0db6203438f881b0f7a146c15284e7099e4124243828f0fe211da147c3690b5244f4147451b8a46044a23bc67f0d2e1ae4162853b14490a3e34b828d0db62dc416286b9103634ec4064113a6ae19fc58081130cca11ac1479405105e41345b942c7a146324a147cb0126ae044c235913319e2133c23b80bb16e6145c16293cc822714b431b867f16021a5c14686db1a4a146c9129405105e)))) (q (q (q (ReplayFast.packedGroup 6 0x23c42d583fc91f71a74939481f807a00fc30385848dc7045447446b78c1e18fa332c601246516ae01d8039022a02946af44838626424223ac03f0472279a1fec2ad054a01bc036803d007e01c4039890f26ee08e434583a3133e264c2c18585204617cc30785a90bc6179c46b8ff5061a1a1441886e30fee0c5c8574383807200fc3328ca3120d0ab6038806f05ae2c3c4148c6d105e1f0441887f7055a39542fd82a507fa19f434886dd07060b64580890f118a247493a831710b611d42d485b50d6a247c9ed860f0c7e070c136941088eb0e0c587882907fa0a945808fe7007a00fc2c085ff0b550e0e58788291fce0a941fe803d007e11d42c185810ce2179c2ff86070d6e0e0c46493e710ad0e0e58788330e7e20bc3e082a51caa0ff433e8691061a0e0c35c82c511f6240419282fb0a1a057c8f143839caa0c34038806f05ae2c3c41887ab105e0ab415283fd0cfa1a4436c803f09860a8c48e8911123e24041c1850d20d2241a151c767058a0a1c7c082a3090634b235bd439132511d6587882f0f8239541fe867d054a1a442d486b710523f9c1568475058a24742da85aba872247a23acb0f07fa0a944148fe7055a23942da943911d10ab672a85fb054a0ff433e86910db215b44ba883f107a20ec3f587c10e1a3fd436f85ab103e1adc35a88c511ae0ab423a4b0f9caa0ff44c3c67d0bf60c443704975a1520a922d5c56d007a00fc2d485ab0b0217fc48f899311d20c3458749418c1e22162f992a087fb39542fd892306220a9434e8e5513321a0c1fe92a1110a2504307861b05ba261c4ba4e55a6ee39521e5c03b007200fc6ae83cb1ccd36c628e8db09cab267c9d4807100de0b5c478803b022a395a4d9cfeb131f3fec651498784fa41524b2c5ff0b0924f62f986e4854b0a9480f893c929b17cc86e493d934a0a9447b8115007600e400b803f1abe02949d5860712bd0a9672a82a51299129e037803b007e01cc7e384a709d90cd66ab8e2102ea384a152ce5500de006403982a51332148c278898710de14fc19a898121761504264898f07123d2c4b242a5927a0a9429182e0854b0a9449ec06f003201cc2a284f1136614dc7518493070a24f408989071f5e459c48e4faf899e3d2a49ec0730032124c1c284cf12620cb485d893d1e970de47e64ea39d4644bc49b4ea3822614cc48849b3924601bc0368015003201c4039832d203a42ec356902313b60e2409689b3098214dc4ba83791e963a8c15c8faea86b0de48234947924e044c4a352cba6ee251a72ace5520fa01c431883330452005c965826b84d642ec0f853a9924e23c416289eea59701b400981af0a6e031272ac92b13e6269447b82c5050e01c403782d7064a19fc11493a91caa13fca1a803b00723554037806d05ee3934965943a9cab00ec01c93a91aaa50dc72a81991c9950d617e8313286a27e2a1dc18d1c3d50de01d831313f24ea42888e54a86b17ec902494d925626944f98113129942c62fd90b0a85f00f401f8607277e160434585cca2a7454c64e53778d1a4ddaa14c04d009217b42f4826aa6ab059c1499354935700c402089aaa83f01dc03d9322a83b0ed436684e6a82705440e4540f86b60dea0f2c1e502454c9e1c8871aa00f401c92840e781ce4c9aa06c0fb13914f7e1828b188ebb020c3ae53b588d6123a9d3c55d25fd4e960ac81c8a73703ac0e45395849a1d729a1c3eb2669135626a93db09b142c611190b0a67305e40b99204a3f347e461c82ff17194c0e9818cc10a223412981c50b0a0a335296fc1e317814a1e96f80a6a3f30c341838b3c83df08440f751b7a5ba43a61d884649e5b3cb417050c79716045466950658bce17ac3274f2d81763302774cee91d76060c6be4ee982f2063c6b94d859b0a38ac0c78d5e9b0b062c6c24d9b897a0ddc3f84d8b8762431a3f8d0a920e21fc215ec0bb057936160ca8d7c9a233c3c7eb854d1fa9343e7b58f2d046e36ba681c03b007200f47188d85030e3ba2680c0bb130d33ee18588f099eb3bec0c78da68a97152c2a48fd299cf4f6c35c4cdba25a1ecc41345cb8b92172c0404ccb80ce01ac2744cbd9b5e3b840bd8e709947186c8fc4c9790c6325c033806b0a6a13a2314c6290d56169a64bc52510c531d631283c10ca2109429c809a98cf16e49d24c31861e2b2a41ac30f237e20d41534c239b16366c10781ec97bb14d454d4b0f850e0b147c04a998f46302a545c04f26051e1e51c831f14210b7616e8c3115162a6429d85351a22339c29c869b19461e1c30d82fd062613ac6874787984631d416e8c31153205ac29d8d11151640048488bdd1a1e2c3c8db878695172a2c2828cca98472a2c54c853b0a7214d46888ca319ce186c851869b20ca1e9216ec2dd0a6a2a6216ecb791a221b6c545854519ce1a6c66584e723de11ac6118d0f236e140c69d8c671fae20f441d84f7101e1c3477182dd0f45308e6658ce71516325c28c8c7518ce210438885011845325e5458ccb0a0a339c8f7854509ce3f5a633cb791a22339c8918c23a72a328a5bcc53b15312a2e9cd82e084a3186412847e3860e1966111831d0c3a19623c3d17f210915ee18d85d085c30af42bd8d02857b0af461193a7197a0b843438b7885c32de464b8d010f0e0b8489382fd0af6340c15e8c23051243a466d853515150b863c38c971a02) (ReplayFast.packedGroup 6 0x35146ee82371bc9110e1978f2885470fe4037801526ee0a8c017806d00e623044fc89eb12fa184c34285f30886274c232842f090a257c23d9134890b4ddc15189f90be600bc4608613007200fc1fb84ff16ea11ee41884798fee414a221c2a3002a27ac1fc897d088620c43fb847b26ee0a8c4fc85f3005e23043098039007e18f423c842708560fdc4af447b854600bc46085a9090a424c4af4479a6ee0a8c4fc85f3005e2304309863d085614544af4443854600544f5937713f201bc1fec68518610fe615180150a6e27ac03783fd07f2274c9bb82a313f217cc01788c10c263fd441887f70c8218fc21a85a9090a257a1fec2a3005e09bc46043f9854614dc01c803f07fa257c22183b90c0e0fe21fec015005e01b401c807105064fe21c1c5f304670c648ed406f802a23a415188f700da0064039806f11c208cc46d8857065e150485d846511a20e14472835d885e0de47e54233854623dc29f885680df0a8c47b852f10ad0056119835d002a0bf49bb82a300de27e44f9892b244e26942fd8287058a0454288920480df0d741c1807100de0b5c9bb8329254a4c5433686750a46232423c83fd103e147223cc07300de13b44cc890f253a26021fec07300de13b403882d726ee00ec01f847b2752140c2534383802a4ddc18a435d913217fc9df401584664ddc017801700e2005447589ef061a0e0c0f68923050e4ddc4f786d7005e22e401d803d007e17fc1fe85811332276c2d486a103c61eec7a084791c6d0056037807106ba0b5c462937711e20a8c47b831100e200bc00b81ed00de00547bb8f4305620ad47ca8e9d065e04a21aec07100de235c16b807309e214a429784ed0dc60d74162886e86bb00ec487891106ba50b2437c03b1c9a045443746e3a6ee0c3c67d44f180e201bc16b86e300e201bc16b807309e23ddc162890f27b63ea246bd377054627e4186802f118201bc00b807103da24ac16b82c51e6e078c1fe89e2913319b415188f721ca215a371c8990dc508f67b08d97047a3c72464cd01138d22fe1128250915324fc5bc891f0226264a450c1150a0a133c739481583c640fa2d5c6010c46193a151d37705450ab6180877285470a8c40a82ad005e01b401e807105063c72151c2a3055a279c13785aa902b0a8c15689e70b5609bc40a489b82f63b2240ac2a3007600e444d8e4b1b2e08f47b088f1053a3d6c40a899e913701b4156802f00e20a0a23ac29f053a3662156c2a3007600e423a82ad11e2226c11b899f022a357a44dc2ad054623c401d803d1c6204544cf42ad88ea16ac151803b0072226c45082371b4e357c18982ad053a4b2c6cf831d067236aa156c5ab0c3a0ab446448a188ea226c2d5803d1e4e0c4c45088c91a060c7419e8f2a914300f47938313007a00ec71885ab1a060cf4795831d022a24d244dc039007a08d244cc03b007a0a6414d8e308dc700ec01e8f23053e395a23ac5ab044218dc151937708ea0ff437189de902b00ec08a83451c951dce14492388dc70a8c4f7869111e2187449393a9063e0a1c3b945ab805e0a8c9bb88be890b00f401f9392854716ac01782a311320c3440a42a3854617cc3078485121e235c34e831f0dc5121615186370b5609bc44d806d005e01c4141860f007600f401f8683062238fc7af86070b0212142d49060913716ac17e88158c0e00bc44d88a911ae1a1440a489b854600bc00b803f0d062b2c4178767102a226c44c82af275622e240ac2a3159620a47f3860f007a00fc842826f2156418436ec5a90b0116ae2d58815063e243c480871310621d5c462830d0db9205640a82a31142241c480892327c21c4a483c8150706516415148a1902a0e0c151860f12a6243c289918c902b228428988a1102a1a1415185f3007a420ca2883a31239228615189531202208e34194588b570a8c01788a111521c4c4148fe70b55205615188c511ae1a0c411479b822a1f3a2d5d06311350e6e3108c6685470a8c2d5839a8dc71a14a2945ab805e235c7fa88291fce4214454439b8546243a1c1c67d0d0a23aa151c2a3073608cc1c143fd8bfe16aa1c1c02f1136248c30e869107fa416c462830d1fea20c43ab838312021b76017889b044201c400b81ed007600e41ae80a51d8609246a8438387fa0e0c49143fd924600e401f883b10821c3438887131202180c9ff83bd057a4f6c855923b07f10e6e48f82a3805e0a8c45b839b05ba421441e8767055e23a21cdc02f054622dc842883b0e1a1c4c1cd42a38d3a1b641fe8233005e22e4341806f007e01c416b88991fea0c34162882f054646ea2d5c03d007e4d721fec81521090a9684e8045a0a22dd2017c5ab07fa14442d583fd0d060a940178b7510523f9c36e80450a6a216a36ec5ab07fa1a0c152802f16ea20a41e5cfe720c50d7608a88c4805f00bc1fe835d0dc50ab669a88c4808b2b1c488402f805e0114156835d0737256c1b6c68b103d01161ae802f008a149443f435d855a08ce01f8238805f00bc48340458b561b741fe806d00e60f1c286851d08ce0f2a017c2a50b56183c2fd83fd0d060ab435886d9007600e4017803f1abe39a4691823d046e08cc72f8acb1c9620c41a283490fd61fdc3fe8e571c561adc1ae83c90406050c06b839b06da1e6c3cb87db0e2e01142d84907807600f471845aba6ee0ab4345881f12ba)) (q (ReplayFast.packedGroup 6 0x912120c2411382149443c4241848214144c6424184b226bc120898c84b314d443c4241848225b447889e1006e00cc260806f26121ef2120c24113ba09644ab88f113c200dc0198531135e1a6c4c684c100de1ef47f3909d096e275a12cc8f113c2120c4ec873d12da0f0434883c70a8a09044ee8037006226342d087c30f8a1eac41083d32092109c21a85a90d1a18142be89d725de18942128c7504b2194239ec031006e10a4651904307a5120e488873d09060bf4120901b13b9244612089dd006200dc3d583d3084e10d421489d712da1804458c6250b7e1932241c031006a00dc019819f033a057c7fb879d09063fbc3ac87ad07a61534037898c890709044ee82230442203424188b091e314ec43c45a1806e00cc9ed806e87b310d41e942418bf60c44018803511e21b844188757048a08844588223101a20a47f387ab048225b42d083d912ae181c1de93d727a6246c4eb906313c1243e3ce8767272e19a415343d9806200dc1ec490785aa1b4a120c98d0482255c2fc8311006200d401b86830a221b9c480c8310f561d5c7f242418bf6263434185a10482275c3129033043e0c4401880350dce23de418875704891686288898c84830c4412089570be600c401b85130dca20c43d583d3086a14844e04241848220342f98031006a0c1c11182450eae20c4914898c8483090441888f106222b2a120c757077217cc30385a1116200c401a824091e31a0c4c640138026362a2e5c0130b9523ae0098a8a91d3004c60f48e58026302232bc0130cad2386009904c88e3004c238444f8026113a46dc01321a5235e00990ca813f004c04f48d180264aaa464c013253509e60098278918b004c8a648c18026436a45cc0131fbd22de00990c29153004c83a48a5802641ca016c01300590206009808090ff078c43f48999b4e08dc793488d95720c7c18e8b9a90ff40fc838893a90df07cc8d482110da51c063808aca8a03186c34d86fb1ff61402430c013076242d242dc1390245024e2f5809288830e7422047a18c261e822dec0470b790066144801890af02ec9f745bb8a0a16ea1b6c42b06d921460a592fe903f052c9d3416982d244f2296c3190a591dbe343876e8fff0e3ca0747bb81a235320d1c0cf24f9025e0d180968f67054c0aa86d28f4317dc93f478f8db24a123b7c2890ffd1b8e34391fe801f04ec007465b8a2245d22cec2050b3916f606f9326896f18942228603077a1464298937b07ea49749698425096e3f8a2ddc687242914be29788950b7a013c02483c1084a189430593250b76019400d887710ea214c4408ac7107e1fdc32d8867014e0fea32dc4350bea414a2dec5310a5d16ee2f185e5084914be29788948b3f19b433784bc8a5f21ac43b852f00ce013c00e8859023621c428185430b7610bc440859f10f642a441d870d237d16ee42c81151cdd14be8ad888e8a53013c025846f0d5212f2278c14502861ae225bd12515c112c625691ae894f039497f436386c64f6c17084c115010d8e5388a6f099229d2106c14d025204bc25c925e81373fb4211809a805f180c1cd90fd21e64a9c017820d06c64aba248c0132029122620880c9018a119422f80990c4e4c5a1bdc01317f5002e39287a10166002c1bd43818026083c0a6804d091207b40f8903d0d4e497c09684b7096219e41c082950b7a08a48e64489829a083c01381d5266204b42588678890b04fc14e82cc86df0d6c1c7836e88f7069c09444438062033c38a43f982461e3c19043cf8b161ecc20343cda44249921e4c67d0d0a425a1c1cfb11be6100c7da436d876e184420342a3849a092c7a342a19bce37841248df2847f17dc110826f047d086600990bd211d031e72f81871b4d01ce09d812480e310d42158bf880df124432d848880db08a4131403f8026020410c821b0d9900f6316936d04160e8a01dc5ff0b7e4cb201cc2b324a100be301862108a216ec3264017a6e60d4a00ac34906963dd2009c2a30026005401e803f0b064d442c040158546004c85d8015002e00fc03880730b9a4d4c2f193aa80270a8c9bb8329002600bc4f78947133d00be1518329065e218401c85f3005e01b4119806e805f0a8c19780c680270a8c197802f10a2004c29982a280331a1401d401380e60fe4151806d065e0ca401c802f002e00641c293470025031e01788508027004c063836d12b1031e9bb888d03c61a84309806f050e0fe436b8685070624c449a893708d64ef2036c2a3065e216a01dc3030edd00e6009801512b60a8c038807306da50bc85d83291151004e1fc8013002a25c401c843512d2148c151403987f200bc00988a5002a25c4309937712f217e403786850dae01b403983c708c200e401f807104420c3413782831b223d9c69483cd079241e2009c06d00e600541fc83c708c200bc01c803d00e2004c45b842b0506343a009c06d002a00bc03882830c3e01cc1fc83c708c201bc01d803d007e0f3c00980c70442110c6958f671c8a3c64694829f1efe20c415043cf8546005421584290a462712150c03d00da01cc00a83f9078e118478c806f0076391415082a326ee0f3c1e686e70a762232221c2a3002a00f4126826f046e110c43f40c7805e00ec01c8017007a35646c18d91053a092c611401380da00540178071050601cc1fc83c708c2004c0638039007a) (ReplayFast.packedGroup 6 0x42ec1978a0290130de43bf8ad088f317dc93a84790f051f4e3c287d3101244ac5f88bf3085e28fc1978fb690131e143f8c61b24ca416c34e8ba68fa744ac5f34295805200ac14a47ad80fe01ec27447858b7e1804344857d0d1244c433285170c024a7c82b8785068a409c369802b1ca11e1632a864f075618941ba845f005601dc0ef4759971e0a1c5964751973a0a1c59e473f954a078c58c41bf837e07042e5472386124e322b4c1c7038a1c8c2e584e30ad2195a391c1c7038a23442e58459255919462aa882b0dc9059e149816705e9186630c93e28be319fc67345e1858a1a5c35c45cf8de61bd433892028b67437c4104597814a04542878d5c89e301f48cc40198632006226cc045158d12967f38ac6893f0394960448f82760e4c24c84d4887f04ec26c84178fa601ca0f2c56d06f21782058c0df0d721ad4278843e80bb1844217805c801b1a2c33c4009806604f406e8714800f07ec00687230162001c00481e487b30c7490343d384520c94133436d8d4e16dc163c68b0d990aa61d28417263509161898b3884831ef43b18687022a1dbc93c848a833f0c4c835419d8c02194a05fc5972049017e05287ab0eae47741e9405d8a9e4f0431e40598c0a1a345b989bf2466088c17f8cb70a32318402c87850eb21dac93a8ec31fde1dbc18b8a8504da075c15f932d0b0a0d541d785c700b707040df808080b31814919851918c2145c66f87ad058e14e4542400584de4dba001c0ab214202b2000c24104b20f6417e85b3000223bc0018925000a279401a805913ee407c94588bd0c5e08fc0f189770eaa413c81f8533136d01664778287006a00cc02c836d1079016656389b70a6a222a002c84f006200d447485bf0bfe27dc3f48925117a088412293f10ea1000e42782fd0be2173c2fb89e50b7e23a43f489f721a224944ce88bd0d0e129418f87d0800317ec16c800500be1a14001800100b6017401880350066458441788330ece1cfc15382a900b2067202fc84511ce23a42df85ff11ea1fa4461889720821b9202cc28705a21dd439c8164800b194400286e510661cfc4188757006200d401988cd048a08fc3428835033a087c02c889e800b017c37288330e7e20c43ab882f000a16a434586070afe3dec3ce8031006e00cc0ce815f017e067c341848f094a19a43f8419f806a08fc45340bf84161a2c01b8033064a08a411682fb03be409c33a829300d20b4c13086d1005a12fc05f806f10d9017e01880350066237c34291bf106220bc41987570ece1cfc122823f054e067410f88ad00b30a140af832505f5001630686e5106220bc41488330fd61fdc3b387cd1fce1cfc9a2863d006200cc0cf854d2152001442a88cf0a8223d2002c00300b2016c02f805d006a00cc3428835055219a4331828705a2162c3ba8779000a1cbc091849e8b6716cc12047f18dae15b401988df10aa14d446c88d50d3e1a0c235938924250db63b3836d054d16862dd86870b4116ce1ec82fd006200d401b80330b6627344a282230fe227942fb82450eaa1e744458535133a26dc260806e8fe31fc44fb86151a6a24923f8c6a521ca222a2edc5f3242e2b1a2d9c5b30bb6088c110889d203e252c3d9c69909d516ce2fd8031006a16ca328c031006a00dc2fc89010dc916ce47b86e489071a1424143d985fa0c4c94b85b322b60bf43768031006a00dc4c289511266088c7f787590f5a0f641e990a31322109c45889628b6700d401b85b3125e231c34384a51fed16ce01a8037006616cc3438289094a0a9c3b587c500de4ed401884bf107a1d5401a80371fee088c4aa88ff10ca0914354909f0a7e17dc88c89e88b6700c401a80370066233446f8ff704461e747f7806f0eb21cfc3d6819f0a9a0f4a2d0c46b27110f66018803707b1136e6b28db3093236b225bc09102e1129601a8033121d113e41390712245096689d82590ca10db6343899c84b30964292852311210ade78192c484b3090425b82b70a421a64424861504b2253c1b6896f213a20ec38689630d064d5a1b6c68b0b7e202c9a088b709ca241a12cc031006a17e41b6896f0b7e17fc48287e911460c7c110905b107e1d5c12c436da13a20ec386871312c50ade12084b70b420de489182b7121a1a2c30a8699107e1fac2c585a9108e20ec386883d0f9a1e74341846b272e411c389880909fe12fc47f9157089d0ade12084b70b420de430a8699224620fc3f5858b0b5220f43e687b50fe221cc3458031006621e425284db06da0adc4a8884b0c0e455c911857d1b5a39ac1f387b31f9618ec7b48279114d0ade3e6846b056e4eba26dc54500b2016c02f805d0b6622d43c987e50e8a1f6426d82b910fa06f40e1832b1dfd129625b824106f2185434c9123107e1fac2c585a90802000402c805f00ba00c431b82390bfe1fa42d98fe30fde36b439080e3016237e215bc2b70949136e02d805f094a128c23584da90f30c7c43f45a18b4221ce26e852909ba1aa488c868b0d9e1b2c2d488730b8a185446290a910f21a0c34288d490f317cc41f883b0fee1c3431e86df084e405a439c52b10f912de25b851f136112de89d89ed006e00cc4cb86830a4225cc29189f1224620f43ce84b68e7b0c7c82d46518a4a222a2d0c52510e512de28893b4889f0b5416988c5089e15aa241c03500660c0ca1942598622))) (q (q (ReplayFast.packedGroup 6 0x11ac34d8d230cd5090611184ff0d122cac590851722622c8c3a88b1a83f3406c8ad86ed10ca07e41208295051a030436d915b20360d1419c82d3057e219417e868908f21dbc3b5876d0f8a145c02c868708d61a8c2dd8d270cd511e61118b73170a14b45588b850db612945ad8479144d12960f29131169911e6319887284830a5480d82fd21c5030625280c116ce14ec50e40c18d1244c48ad8517052a088c252901b0dda13fc17e82890182090493a85d70f061eac8348479203e14dc56e4479998210d402f40c1a0360ce414a84a50d1244c43a9915b0a2e088c36d86ed09fe0d1c1a2886505fa0c643ac8a79196e2bd462b8cc108f210d4664805f0f060b940af80c103ca321a3acd01f0a76281a3a9cbc10a7628ba252c2952036456c37684ff10ca0bf434484a506362ee4111851722622eec5d08751958e1cfe21a805f107d129643283cb118a0a5480d82fd112e49d4859884320b90f2e80d886522b61bb40fcc68903f10a5680d915b0dda0d1419c886506260bf43c2868907960a542528c1083f316dc0fc91710afa18ac8b644a5981617dc60284ff0d12145c8988c0717d22b1c21a80a5166e20fa060c0c107010a565c98c051816407c352935321762b048d4862f101a078c1378bf51ffa0de414a8f308797456c27f901b11da0d1c1a28339057e219418982fd0f0a0f2c80f86a526a642ec8d4860b0c5e20342528687101a045439f8b99182e46c456491c717fa078c23587528e7f0454406873f172a2b0c0f1826f1c651cfe08a880d0e7e09bc3a8475386f2346c96b4751901a3904719824f03c636ec5c892c706f2390a39fc46b15662afc14386e310da1da42d4938a894b2ccc59c8aa5165e1cfc2fb822104de40fc7758e330fce061c3a943cba036456c27f886506261e143ac83cb167a2ccc59c84a50fba145c59a843520110f2e3ac83c7057e219480d831305fa1e1434387510db20f2c5cc8c17236211e434e846b0dc64cdc4064751a2b60afc432901b06260bf460e87510dc61dac3e285bb0a2e309a1e5c2bf10ca406c18982fd11222e5414386e307961d8a448c1150eb20f1c8ad901b11da0afc18982fd11aa029428b889111151d6680d831310ca234415f82fd0eb230743a88bf30dc64be43b58c2711bf1f142dd475990ca406c18986890eb244c45f54759a03623b415f831305fa1a2446a91310eb1235634d846b0db2045434386e30ec6348c38f48d18d1223368988b2c87133bf473181731db107560ea81f0848309045a04295a2420a541c448c7804e046a462c69d0d321a6c5e248c38a9a3b82445c289111522f62a68e70916b0ad427748b19c5638740ba8d5e915b3b84453c1731ce1228e77a8f870a9a3e0a427cb5f1976213c575489f877222763158424912f438c58f4891886a357c99a8e7091170a1c5cb487f86ee45c243ec04d04220202439c0c1229121b608a86870d12429c36582bf097e4e3a1c0c261070206d2432c6a920360c4c34486051ffa44c493381d1852a4da41ba81d090ab183c69a8b1a8b3b050c2ce484f8512175a425c46b27124ed2225c2ff21c5111e2258447010121260c68d72908b3c446db81751dcd20d603c807f050520ae41591e9184120ae0388bed085e2f9a404cec91dc218ec7734807900e20241bc8bc30636337a404cbb10636326a403cbcf063633e23f8d12b18691f4e50b831f13f91cce01b80350062360229fc53f184e2f5c18c8b088a7f14fc562831f172d14fe18e831b156d094618d8a148483090441d8ff124ea0944143912b171d094623c825122562032128d12b048220fc29f860d0e6620f43b887670fd61d6c5c786a1100e094455e87d30b1a0aec2d482bf214d1f4e80d82fd0d122fa49c8811528161b8c73281d7057e0ad419590570d9e43547064733848220f43ce86a922562fb45f585bb17d114fe3c2912b17e111e635386890c0a16dc83d42bb8d3a0aea128d12b17e6407c55e424184a214fc12082510e660a2423c4733a25614dc5f944798482094423c853718e511e623c824104a214dc93a87810f3a1f4c63086a90e662eaa3e9c5bb18ad1cce93a87810ee21d9c3ce82ff0d12181480d915b1ffa13fc39986cf097e315c08a940b23ce01ba399c9610d420afc19c8345092214b415d8adb03c24fb20e8c1d10b0911e6120912b04a21e146328bed18d60bfc80f8ad50a7e09bc63188bf17490906128847904821ccc29fc62b03f1090693a8c6d0f0a1a2429f8ac720ba198434787d30a0a09023e9c531189514fe93a87810ece1e7462882ff05121a2428281150ede502c2dd82bf03ae316c35486050a7d11e6128878522562fc4563853117d509461288c3f08f224ec62c853514a91cce83f8c6288f331ac29d8a5484a31e1422e87d305fe088c93a87830eae11e462187331892407c567826f047e075c82b85b7188209445cf47338f0a310c3078d35173d11e63c2845d0fa61fc43c2847918f214ec52b4479a4ea1e043b3879d05fe0a2434487330d5211e4302915b09fe315c08a876f28160afc0eb853f8d9e161425f836900dd11e62178611203e14fc23c8a028e6749d43c087cd0f061d5c17f880917563184351883518e620ac56d823f0b6e1cca41ac3790efe315a415c62d03f31a9c2db81f8901310bc30892750f021f3480f847915a62ad4351880915ae) (ReplayFast.packedGroup 6 0x1d6610182051e351d5679e81fb1eb51d4e47583b522f11d462ad83e909e100e609a82b300720b3697382cc8e7f4704016471f94560c7c5014689866a063440b466b85ba10d42178c448c0b1abc25e42bb858a078c15d45df82fa06046a743359d660cd2003c24b000d175e08a8a068bab37a42018f688a5b352c2018dac8943370c2018e6a847b080c1028f1c846b08f411a88988897395c6e18e1d1c1a38ec09c88b487ab226c6cb43d1900a4d121bdc61724ed04b609681b486473c3c0cc8d7c85cb3c3c0bf8e2a85bf0c1c11185fb22c60b7a14ac68b11c90a2e2fa87f70f560f4499f863c844f055c079837a843f31b47f3828d0636272a0f2c5fb0fc5004e02480128397073c0ef416381f60e74a0693db087d05860ac84e881831b5c8da40718b7645cc8df405f931e4692008ca37058a0b72000c68920360c4c00080110d4a4554302915b226207448be405985120454899940a8023406c18982fd0d1203040e581e50d0e04540088059252e017c5f985f7014a143c302915b0a2e309c909843517dd017e89d80c103960794343811500b2118c36c846b0022000480d831306da203402f888b26fd017e008901b0626000494b80c103960794343811500b2118c1b6880d0ada18145f6850f0d361b643aa87a915ee41a45628bf90e16222c113884b06d24eaa02cc6892262406c189801110ca07940e5811501821e145f580a50c0a456c02c821f04422b0c5f585170e1611740388e71000636ba02cc01110ca406c1898c1d0002072c5f5836d101a1a648ad86050a1e030417e86890a2e017c6094011a276219414a8059052a07940e5800120360bf4344801106da33e434f83d48023088c0e5846b052a079414486db022a1a1c000886520360bf434485050982484c3e187bd0f8e1eac63687c90eda49d4172876f28160a2c0b18161006a076c191871f094215b42b780110eea112c3538a970a7244c465084a5a14631ca225c6890d621b3c8aa939109d204cc0a782d10566345a191c317000221943c286890d621a3c35186cf22aa341c274807b0266056416883550eea0a0c3c4824706450a560f281cb022a1a1c06082950896118e2828ac723a6484a225c00106da1a2480d82fd0182072c0f282950896183c69a8bce88971a6c1eac46b05121b6c08a86870ada1c7c3b1940b0c0a456c0eb84ff0b0a0da442542958002219480d82fd0d120db4111829519ae15b48988c5914f62f0c9a487830a721e3c644429580020db4060886520360bf434490e30446456c27f8605118a44c45d1805f886a017c41f909c848b09b41aa41e5a0360c4c0f282450a4a28620f2c24503ca149450b41e58182406c17e831310ca000487181e4848b030480d82fd0626219400081cb03ca0914287829507aa2c8c9a48783143e1eac834853916a10f5621a83cb21c62c821e5c4c108c62b1a14acb33166a13045228ac6848b1a244668689226221520f2cb3d0d122dcc36d8223144e0db45c284a50a722d6a0e5c0c103962d9c80d831316620bf444b41cb8182219480d831305fa1a240e58c051822456c27f86050c1e17dc898851717d2301c0528435158e20fc3d587f700be177c1ea41cb8182000443286890db6088c0e58cb706da33248988c5714f2079429c8c8683970304432901b05fa1a2489881cb2276112c5dd41cb8446438c5dc8ba10c0a2b1c284873e81831e140608bbd01821e1459387850d0e072c14486db018200044328be1178e1a6c235915b06da2f6428b856d17a2090646f88108397030480d83130f0a2e62060c00110ca406c18982fd0f0a1a248d880c10fe2302c1228c170db21a7408a868708d60db4406856d0e3e1d8c3de940b03ae18148ad858509fe4e02060d01b0f0a000417e80c117120c6c9a490b3108641fc1b68b7e8183406c3c2800110ca0bf40608ceb0baa0c6c859884306da41fc67040c18f0a406c17e8001062646c406081cb04820db468542418d4611ac34386db0ada1c7c3de85bb153a149467f41cb8d461e1480d82fd00020c4c8d880c108d61a1c18d93c710760db483f913b19e5030666793492166210c060836d1985030618d907e8003219480d82fd0f0a1a2415f833922b60a5400080c104820a341e5852d17120c6c34e822326921e0c3c090b30eae1dc4421913105762d1c7f783d920fe072a1e5c2950f0a406c17e8865057e456c0008339018209046679349063642cc4218517079646e2296c76f0ec61dac63687c50baa145c29645d5a69233aa296cc6d0b764d2467f4241977a2f1c593876f0ed61f142dd851717a1030680f90bb018207e629d8a368183471c0608cc316162dfc3b7898921dd030614686db0ada14b45778af9155a1dbc23586872355000606082950db6456c27f901b11da0d1c1a28339057e219417e86890d62088c0fc901f26a642ec3178001048217545908b25163a07948988b1a8bab11e413783191ec911e629d89fc848342ec36d84ff0d0e1dbc14481150ec61dac63687c5048243bc23c846b0d4616ec9da848b0e3e0e64262856d1a3a346445985d488f314ec5044241848214ec51842418b76145ca3441f9852a030480d915b0dda13fc47682bf10ca0bf40fc82410ede1da43b5876d0f561f1423c8bcd0b76145c5eb447985121b6c3448479146214e48988baf20d22e8a23cc1150d0e)) (q (ReplayFast.packedGroup 6 0x1f8a3e4c151273504f609e87c887771804822436787760d9a4cec21503bd266e3429338879f185c1e749998d0a48124cbc53109be18dc9278989102f486c49b4679902e3eda176c679021a0bb24c9cf5721c1264630485ee931f1b943419414931b1a2c2e386cc93130ec44c2c0f308c9260625681b490af0b8442b8f2c92fb4ac449b49799eca3a441598f5a92ef1cd4392826f034525d67798ddb01a6001a4b9c24b1b11144e2898a5b0a1e29da238d42508e125c61cf85b0911b22344b88c3706322f8a4b8c88d1629200682e88010d6d25be2f185e704c525b62f993d892d3462417d4963a64220121f6c3ed23a90946500825113fd226618a822d11311df6019877c92c349a4320495f944e289450c81e513f9257618490ec92b737046a4817b1ba1252e7748f0f1b6a05d4772493182ea202246fc8df129638aa46fc18b11bd1e663cc8930818f031c77d494f929e24024accd070505255e000831491cb06340c48d5e919b0c541ab45138a2614445284137827a04dc70648ad91ca05d40b98d549137226c70b88cd1d6d226e44d88cd02ea356244dc89b1c49038e07192b111591e667548f4f056a3e0a14cc2990f31072e0e585ee92ab06c41a94953923624044a8c18b1239038e29180e309cd253e49181871239038e29180e29297064472f48df832e3bea071c8df115a038c68390e081c722b427b80e3076a058449bcd852795001e7798ddb121a3a240038eee81c714ec49b832901c61a9445684b70d16043249bcd071996038c49b86a5115a1c2427b894b26e20eb424884f9a6420d52071c8ad09ee038c30393b881c722b427b893701c610e419d880488732404491818f1235038e35287ad203e14dc21c88ad249207cc29d8001126e13e436380e289f313e40868679228613ec27b935f10090bb604882ed02e1252e683923e928f3c2c4a2cdaf030e39c249bc8ad034a4862071c68901c5243677a8e89056a3bba172c93705ca39dc0bc8e1c915b148c45688df8c6e341c29b90e8915b139c80f87ad0a7646bc0008d071996486445692f302b6124408f916903e60a8c19f83450a6e237c486893f1cca383415c8e3a927f05cc0c48ed4921b3bec75d817d1c5522b6273901f1a0e1eb431b82830a7648641aa8707121a341c45680a70c0e4b4a492ca25060e2862486c53b2432486c45842a392022024151817312190a6e11e875485330a6c71e82991c5923fe17288ff124924de172817303163b92172c2e51d7522c6458893721ed24ee0bd817d1b4d24de4588173030e35ca40bc63b1f7d038640b80e092633dac7a78f831d5224c46fd49359e2638ec7a48f3d1d1e24ce14e80389263034c09c8006925f0ae415a8f7c92573a8474782b11d2d24461968282915b148c4568911124f406c28e4911a43614dc29d86371a0e24444938689053d249e2b0853b2431235646a83231df524967d581771dc9234646a88d11df100fe076803e923f08548bb48ad915a247a491cd971b6e18ec6d7491d923a392a135c63104d5247e29184e6923b39e431d8e70915b486c456491b9faa3dc431d8fd8915b148c29b88ac92230ec423348ad915a241e000851c915b14ec48886890c6e117414fc29f115a241a14fcf09053e3892488c6a502c20ed419e83470d9a1c24337890f8bd213f22efcd850bbd2436725863b1cf1241e76f8e6f02e63c22456c18b02f2385a453c8ad1e1520764828ef28bbf177c78742a39012229c48042a185460a8440e8f62920b392c0b98ec8920340ac77948ff831606440bc8e1291ef46241f148f1827213b2071c0e311bf28cc51d8a2d1462253451748d591aa237c6d281751da523560bb819111a92246448818f0316354a477d35f0629239e13789fe919b05cc0c38d6c912336540c38e488e7f4ae40b3873e90e708bc016481d849e3cca14fc17f1d6d0a6e3cc829f05363c52344c873112210ac53144ed856a001a023c043008d121e035806709d910e68b488cd090d10b6216843914c5177e40e8e1b02ea357219ac689066a177c6b38e0e91cb35a40c38e1091bf063c0bc8d6a91ab06346b848d19af6060475c42a385460a82466d37d070a00ac0f648b59cb205cc7674805919a201445a8d4f033238a2466c8cd031a06240c88d5c919b4de40c5818f1aad22d60cb8e531af520166bb8e531c4104fe402813e91670e9c1c5489b82f635e23cccf171eaa0a7471f4099804602643cc4899852600b244bce931eea0ae479b466b8cd60b823f8c5f3252a1a145654047808e1fc209fc13f1c0604e470f489190e62952445c3a721e115061dc842481c7038c7bc8e9f056a3d12071c0e31d2a0ac474640e385660ae479c408f811e150407148438bce4fd240bc0dd102d03860708816900b04f442140e181c22012221c1df0056073492240b588861c8405a486d81b6033c6fd413f827e04f409a8e8290cb0ad4167485590aa21b44324873886a10bc527486d81b6035469f48659af2033c6ec485581ae037c0688d4488971284225484b9cfe3aa46e493011d49210e0a181371c0d205e6eb899b1bc92046462905a828304f40a0480581a637623f8c0411b8d1f8e07c81268283050409a8e868f9304dc0a28e0a8f5309241268db88f0b1a2c2be47758fd209f40a4476b806e457a3b4c15925d91d8e01192f08eb31d647ac82011e41) (ReplayFast.packedGroup 6 0x1bc63df854e8dcf501465b86bb8992130466945498a923eaa2a5c54b1a211a262e586ca88a3115c22880808cd301f49ad454b8a963c342a38f0a8a933ea42a48efa8c732a845268a3d022629e2306ca0713fe044c50045c78bca17a43294597a79a292a2c9cb17219a30e2212c625088a10948854585a326328a2a0cc790852329a296c6250339146e28d852d049209346a0452d92e6350a28dc4ed02f6092e1258249049a372a125cdcd04963afa276c7a91c72092c6de448d8c0e4ada087c10f045a21cc17d448981d2122216fc6ff10763fc4386848d05be49d45bd448d891a3092254c3b50762195212ecc33170e1dcc58841e583ca097427084df0a6a12a443b88b6895314d40f2803f151110969898424894342cc98841e5800212840f2825d09c2137c23788b700ca14cc25485350a6214bc22f8645200a0bbc81944a989be138412e84a103ca22dc29984ff0a3a0ef429a92eb009a43f444a8871111e214c43d885f0d061aea250c00104ba14d401f84e109be0bf490d851b0a623fb454d8a730a0612fc54d8a731442299c1b38115095212820f2c53300020792256c6250a810796256825d09c2137c29a84ed116e09f464b888f03ca214a276c535095a097427084df050209fc44944ad8002097429a84e109be00fc28d84ad09d9146e4408278895b0bf401f85351536140c34184ad0f4620a47f38c6d148e1f7c523831d141d13b66678ccd1816265413c81e515dd12b661a8b1317c211a611285fb051a146a216c50b237d0976299825c87ef09343ae4367a2d61e8a12ec6a906ce137c1fb868b0bfe0974961898c87ef0d9c35484df07ee195422b803b0d161b34248801f13390fde2df836687ab008c3784367800200fc17e84bf06ce14741ea842d12ae486c1fb8c5119764b6405284ed242236d21fbc5fb0002147435482fd0d061444373882f0f3a0fdc5bb8c65022a165c24580ab08d2003404a88ee87ef144417e84ad036e0fda1eac001007e0bf49818d13199e31e434185f90dce20c43d58c7919fe14c48518ca686cf000401f82fd097e0d9c4ab842d0a5a06dc4c583f716ee32ec34291bf022a20bc3ce876700de122c1b4866907aa502a1fbc3f716c21ee48df452d89da2f445bb8cbb0a2246fc08a8287105e1e743b3806f28160da41eac1d707a913b6256853514e512b63d18535105e20a451b87671fce42145108a0f09560c94a1844ab850e1b8a216c03f00022f721fbc7b90f450f5630391a286cf00fc9a7436185a60d5212ec03b0d1608e48bb836080bb30cc18d8bde807f14c401f915b007e486c02e834906ce146429a93730d12251a092c2b31cad00fe298805d007e4dcc1a4851d102d00fe02e803f024a137c29a8fed04ba1e12092c05d007e012429a8fed04ba09e42708784807f14cc1b3803f09be0eb402e833b06920bf4092932109ee0fda092c981243613b4453403f8a6601741a4803f264213dc4be403f80ba12b41a4833b095614d4254834506ce09b417e849312a6486c27f88a7085a04940769125003613b4270803f07aa0c52092c13f008e215429690f914d629b44348a5f115a0494341860f17a61c52296d165128a12840c3852c89db26942178a6b14da25b453444398be6417c49e43d58ce225a21b3c63700ba0ec429884b285db183c3068a9684570a7478e4137a22a09241268de280bb0bb427b805c81433d6c7488e4b00723d9202ec2ed087204dc0ac90c50d521b0c90d85a909fe12fc29a910d274a254403280e500020cf428e846f077a14c4299926709520d9c65e814f071e18e444c80a1045e08ac29f826f00ba28121c7ce651b5605ec76d414f87aa392a09bc13709ee0bb209bc1370b0a4b740568585026e0bb496e863708720ed4862807b0b9a0fcc37b9241029e4974070815b026612a48ea88a70b2613b21bfc2e10176313209bc439076a161492088b0824b04dc390872f1096049440980fb1c390d6e1ad838f06fd16162c2890705d913b600389050897112c0b98e7f1d9a374c2768ec08b0b1aa421c86c312ee171c30382ed07de16148bb926692ef0bb490d853d89ee22c221cc637087214f44bb44398a6a0bb421c8951243613dc151498982f6202221cc53505da248c29e92dd274a13dc21c4785a5ba447406480c50456416229ec63709c21e144cb89890a7a44324cbc785132e248c29a89508017204c0058734932f0bb490d891d02f613dc404494f8a6a0722498ce6b030e36b23c2c93105da241c1f483e50f0924c6176921b129e241c1f783f30f0910e6498890085db0bb421c8997076a4bea4cbc99705da26c496e90e0936310e417690c502aa0b924d7c6890f31265e21c82ed218a055449b495181d64e923f9c7f306a910e6176853525ba4e944cb843905da240448d89af02aa25424d7c90112364b7499189508873265c17692dd0a6a4e9421c499785da18dc4bbc531236d254e237900485db0bb44a986c309c214d491a42ed85da254c36483550002138429a84931316072407580e5243626bc6da8f7112ee37fa4a9c99712360bb4000898b06aa23b44a949af9cee204c75742ed867a265c354853508de486c4a986c305ca0bb449b49a585c202ec53847018c1e1c02220c54d088100162fb8004894f052c253499f8be64d12242c203090900561a1801487ff04d41ff47e3826a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23fc27f84a90247037c330869b0bee32bc66e8123131d12a6183844b90761c3441e879d127a337465f8b7b08d630b2220c38300261102003c44b000d11c68898ef28883341c000851d05ca055408d80210152252a1d8c3090be61ba21c1c01309ee4ac468390e1126d0d066d389571f550b1e70f8d7502f63ac20e0c8df118a3eaa0a4c0ed250d0056404890102ea248a009c4e7002a1b240ac81c1068e0d04000834b05a623ac29d82c709521954832839b0922004c8608149003e27444ea891911c622bc222830f063e02b44ce84411eb90b1e0ac81c1002a0b4c1a5800106820d1c36386c90d8205846658373035206941c182f705ea1cfc2f682c687070ec41838f95070614fc48d875304c207548be40158356005201bcdab1eca036401b43f181a623c205cd03d01710e9e2f285e90c990cc633a86cc858f19dc8874123824632ba0dfccff19b233f464a8c21197640348914149809a0984468410f8cde19cc36640158292005201bcf651d4237d47be88f11e91005629c84e7021e06940d380010a7605843d68769074e0ed40df80150d9a19c494783070a7e3e5200ac001069e07040d481a70cea4a3c29f82c70c6e0c1c7c980151bda3e3c7c58f8d1d32082409c80d5006e100c41c42c785060d3a0dfc3b5074e00041988307058e1a9c7ca8f771d3a3e841598807172d043e087814987620582087c3490352043c0a487ad038206fc13091d50c5a1d8c0f8438399fe336467e8cbb17a215ec61041bf821e0e0c273834903520524000851d077a1da4997410f89ce069446181c10a720e0c27984f5243613fc29d8349034e06fc2388635121e0d2417e810f0a7e0fc433c8f648c6b1a9c31a892591ee02b20dfc6550b7223440df447188e22494487810f8d9a05846658671221e043a492c8c30629243e1da816088e319d435388d108e1210e48e8989124511c60b0910f021e14fc1c743f199b233f46108bd10ba232ea1c1c383069206a4130804d0292069423888430bd20fc2421c261009a052448784708707486c42183490a72230c0d281a902c20dcc1d383b50952246c64a8383160523464e189ad123227544b58879115d230e00084e68a37146c6c7484381d6204c98583f18ce60fc2409c5e50bd20ef49ba43f1a61619bca0e816087070e0c4ad824d07e11f5e63e84cf191d13be06784ee83673c340d98ee28f7704f40a08e268f4307f41028f348f0324f48eb8a728ebb232427e47438e86133c9ce4743a56633422e1cc83099231f2210c4210b851ce603e807508c911d66ab84751afd183660684c91809170e62584cf18b917062e084cf09822dba2e0cb5d09922d8a2a4c60d1421123e4618eba890335f42a68dae88833c9411b8da08117170c2e08080810b02140458d4a887b022c9ca416582ca2492210c4c90982314a186cb6509822dc217fc4f50a7240c42f741b382ea36ca0d7c2b310b5059617f830d1495048e08a8b68811b02348958549016e023206fd3b10df502de0008856811b15244a3808d115202dc92e88d0816f0c1c77c8fa7028a3b4c6f780d1037a1d0c390922f0f7610041238543016e06cc29f8f90816f3b4c77c8def01a205140de87430e4248bc20087bb0e8a1f5c39c872f011634c46978e9b01f6123c091898302ca3e7c14690ef0d46125c8b6878110ae3e6c40786b109024362046c08d035e421c2a4808d035e251c2a184210802497499480b71f4e3be474d8fa31b4a3e7c1ce80df091e1f64052843c816f06bc1888a8c811b251c2a4808d0eba06c40d683071f4e3be474d8def1f22051406881bd0e861d1439087d7091e3e7c29f8247016e204c200908d26424d848b6884326e2099a046d0870a8610044a38549151e2a3453d86d906223e9c77c8d2f1d3637bc0a280d1093206f47cf874308261c847d192e5016e02cc220808d0f4125461888950928f251c2a483ed200a11cc454885712e623fa4bbcc9918d2424c5834973a4e20b5408d4947928e0c8c67a4957831e3bea1a6c37106992556341869b254525461858b7a928f4c842a4895523d629c21f6cd1f18d2143c65f4307860e0c341f6430796f60c1c59a43ed85fe30921edc68505120f6a07ac0f507d9003e159800e913304ec44c494581de0fb244cc1471d050fb61f693348f0b3f5c75784991f9d1bce24c800a85cf0c7417345498a9225143c2854b113213f433786f2928b152c2a48785113213f4337867311fe450403e807509e2119429c841907da2344477c50b0a0a29da2a4c54b26c21524191c323031a06446da48c591be3c3c0c48e768113022454e4899877a0f0422e48958a16141457947fd918a1bea044ca370636291a043c089010e1ff243bc26f15e921ce66a84c119e1201640284cf09822bea402caf109922ba23c2c54b100a1d743c284450a851e164028785115121a61148325139d2016402854a8a032d2c5b88b650a022d62402c869100a21cc802480590d211142a181b106a2115c08c90e1100921a643b866910d2047c47f487790d20f0427e887388e6047447f486990d219a48149335100921a6226923f0c4a14e4402811901fe0d5c324809c909732145798cb5177e21e466348178df642a430d861d15c5204e6d281a31bdd1f7e33e91e48f7f420456647b98bc22f923d4c69b0d3a2f0a3c2c9b5211a20123aec16b1151) (ReplayFast.packedGroup 6 0x1fdc3f587570bf60c9c1168ce50c2e26ec4de86b1121e33ac98e8aff04424fa45e684ab03c61a8488282c30582163c1ca922a921f1a14944899f095e12fc2d48aff0c0e4cb49f3899d27451efe49185390ade1efc6868cad0d3e0de43e58cd48f7f15bc193842d106220bc3f5879d0b761efc6438cc9207e0f8496f8af48f7f0c9c487842d105e1e742dd88310fee1fac3da830f0a160ec66648ccf06f2185c81f85f3085e07843df8439081609b41d849238a7215bc4918cf111be2554649496b9062256e3d590a292ab161c21688310f562554675802f12af428c6304955885a20c43fb86850a1626ec4de86b10c2217cc21787f12512190432883a1040e06ec0dc871d0fb616c2491c92313f61a9c29c8873128f188414a4873995a15bc689842f0a8a4c0c66a88730de31bc42dd4923861e14e42b7842d106220bc3d587f70f3a16ec491856f02d6142c19389a9119217ec8518c5727d60ef40178ccf0f7e10bc11493550c5a19442f783e307d304740db83e911351efe57a861f199e1efc94949238ade243e2168901905e1e742dd8c868f631ec489647cb8b761f2c3bf48958d02178243bcb3302262c82152c6910cfa0a922d9c6010992467c84c85a9084e16cc81b47bf90ee333a3a7ccd3218e141473946e18a0a14245a0465d9a7614fa236c61d09d50b9e18582e3895e2bca12ec2e304ba1efc18783091549097644a869b05ce09745578af3022a1a1c23142e78bb62ab40388aee85c71a6c30e86fb107a20ec420879d1fe21c3438886e112020b8c8d6846d16ca2cec186855302ee0624173865d242511b699d846c8dc314142858b65055a303a171c69b0c3a1bec4208711107a1e7448086e116ca2cec186846b05c648e42a9865d0e9d1b8634d861d0df620ec38685db0dc22a62480c69b0c3a1bec41d870d107a1e7415685bb237e303a478d21100060b92096d08d242204b241cc311107123ae1858305167522b618888ac91c71a2c2e29156845708ac7ad424199aa3434235869f18722e3466a86db05121a1c12048df99e20c3c5b9478f8f1e1bea1b2c36507190fe615983f891a302ac012802326d11f4634d87d08f1f1a6c3c7465b88d6196a462c8c317151ec63d8870d2811230e33e91ce901f2b7c4079419191d1f4630e831f050e470c3e843fb88a6180c1fd48af850e17e44cc48ad86162e32096c0ab015a49740108075025920e61858b70901f0c4464842438bee09bc1108242900f143c834428b88560a2a3d4cb0116391e3e348869d17911dd657b907720d11da677d8da702ea3b523b1cdb51f56064c73b473f9b563ef40ca8e648b272aec2c946e98cfa1ad20a6c14d24c11b8637e82ad16c11b365808b288d270de48ae4679985620a231acca320a247ea29fc2890a7d18ae34586ca8bcb11ac143868728cd174628890688b734e345d7456f8a4a004a29fc115219111b61848b3088870c3c1848b2e842b085422143ed8ade11b440740138a76004a15ec16b05790a9e315936a816f19d43674013816e44ac0098cdf16fa34141888cc11de20454417876719823cb43428bd7050e4ebc1538cf90707075c1d142df8452189c13e911b11c10af6193831305ea19c485242858b7e00ec4ce86d2802702dc8958013016e254429c828519ba2da464485fb0d0a186c3d492a0850b14e44a88285263a1a6c349883b0e1a0af42fd83830dc10af664c8b07197e0af40178cf710f22f52142c69b064e14e40b5822d12a20fb4142822926aa189c06f85ff0bdd0a16349883f10761c3490e8c9918d22f5458382210f1e0c7c69b4013816e44ac00940df878a0f0ca14802c8027004c66c8cdd16d20c3c3d482de80271a6c4a8801319fa0e0c2fd92a10a724ec2009c013016e254434d82df16f632fc23582bd0d0e1a6c36c853901be20fc41e87570fee1d9c29f93e7050a1b8c9bf82bf19ee16dc9d1453f960e25dc257c23f000a075c9d042df8c1e0e0c44240b7816e0b7a1e7c379079d0aa613e839b0b7200bc3ba82a90ca90f8613e903f104e07842d4896f0fd10b7e16f8c27182630946038511060e513c8eb42df85be34145ea83071a6a186c29c8c9885bf0f8466f830905be2f5c7968cc12606174429f84a98c4e09f497143e1861212a41f08383105e4e349358bba89530b7c254862710ae43f4353804d052912a618487a90a7e12a4144828d164512a691c84af0d0a2aaa220d253263e0d5216fc2df10ad0ec6057826085bf0b7c66f8c2719fe110467c8bd7051a0ec2220c6a70026461a16fc2df1842304c6128ac710761c341fe8b3485bf0b7c67e8bd106124e343428b7685bf1ea430786fb10761c342208bd506360b7a220c3fd24d62d7a1d8cd0519824c0c9d7882f0761030634280c087c30e0c9c68bc316462f3ca038bba87071a0c93142c7915a0b1a091c0ad014e25141f183e10c0602541fa401389ce14ec000801319be12fc6608d050d064c0c8e7846b105e1e74245811516f9004e1c1812300261eb4193822d03be00ea009c00100260e0c22081230a3a0e0c009921b062a0cd41f782388897397c77d81731da9110690d81bf862a23fa091c441252e06fc22083bd19960e0c25f8539064e1d744a884ff2762048c66c8cbb12aa33f2091c44b024506fe00983830a72000425481be84cf008c81e826689530c1c25f921b062a)) (q (ReplayFast.packedGroup 6 0x153c16482cb03760e7c5c884831212018c3fa85ae80bb2ffc9c68bb480b31a14216882f0f82016418b850b05b2017426490370d7217842a782c906420e7c3c587930b5d0176572816b26aa08b406f85ff27ad016616e84c90bc22eca01ec56f003210b4417879d0b761f043428cd3099217845e0401982d2006401e8059183601740389117055a12a457e40719372091202ec30119d2438c5e5405b863a128495f4059807a00640b485390ade10b44148fe700b2186c37d868f00b60a543fe405b8a7215bc00c8169007a016c02c842d10523f9c30d86fb0d3a1ac45e3842d105e1d9c24188291fce186c37d869d10661c4441887f7061e142c2f9842f133e46943288439074206ec1038bb912263f6c3b7405b8a7215bc21688291fce016430d86fb0d3a2e5202cc30f0d0a16e45fb403d8a7215bc0b4801900b61a6c038861b03aa0ab401e805d04ba180c02c87cb0952177202cccc715e60de402c832b04fa189c3f490990fda510c21390b904e109762b7869b055a016c12e84a915b109762548b0d225a1ed441f859320fd01762b7854507360ddc3e58af306560aa201ec03d03aa017484a403d8ade2b1c41e879d0b7600f4563883f0fee1fac3da842f0c36331c12e837924f640fc195840b0ba6078405792370c8100f601e856e84e302bc2054241958e256c41f403d807a09720eac56f0d3607546198271101a0de4120427187360ddc120c7cb181d07562b78ac7107a1e742dd8c0e80e314e42b781690032016c34d8c01055a2b9c1b084a91949016e187842d105e1e742dd88291fce448c3428bf5271a2eb200cc5390ade0064678850b192605a460e91f900e233942b6861703aa33ac1208c1d051233c434289bf23f232dc08a83150bf642c44cc8317057e0d3c1a8827f11c6016a120cc612812511441841d58c2e0a2421787f10b521a2c65b83fd105e1d9c41887ab2816075c2bf85d10c0e3182038c9bf0d4e01c44a38cea80e314e464983fd10621fdc3ab87ab196e174463084af007a2bfa02cc32b07c100660b4856f003201640388d0d0ada0902038c9fb0489016629c8873003305a48fc856f03aa09c428580710582016416f86030b7e17ec3f48bc100322bd202cc6850a161304235805903ae00ea16fccc90f62315a160c6a7052b18842d3829480e3142c0388c1084e307542b7816923f21ac4160850b0dae0b7c14482e325b6253441882710f6a1fac3fb832b07610b8e2a28cf3199e15b434f85a0858307542b7816905821a1428585bb0f3a20bc8e742c185be47e4358803d04e30a24342850b199e268c4d38af50c2217cc21792890032089421c8651098e132c1ed827105810b7e61a894d18210b0681d899a83ab05a429c8c0305121b5c2b781d5194e0b04650856d0d3e168464342c192fe0916353894683ab05a429c8c030ade240496d41698a720b040ea82df1922186c2b786d9064e05ac116816905c6445c671838118be4c7465a8afd022a2f2c0fa831f03c6088471c87031bee23b41224381876e428c2fe87a50f5e4e1c94184090442118a171c39b005e0ddc62f87a7250505a6193816b045a26e44648c910c3615bc674842f0bee0b8c88b86fb107e1eac3fb90a3268a190462f85a904de1a2c9cc8f7b077a401457e83ef26aa05a401642e399d220e465a8bcb050e418c41e87670706502a16fc5390582075429c856f0a1646fc4148fe705be186c3fe85390ade142c8df88291fce0b7c30d86fb0d3a20c43da82e307360ddc017928317450b9e137843885c715bc28591bf10523f9c30d86fb0d3a198c33090a9105e1d9c3ce88310fee1ac418786850a162ee408a848b28161b8c26684d104060b443bc87e50b62267c5e342df8a1646fc4148fe72152259c64586a705be251c64642dfa0c62eba0eac2e303aa15bc34d832702d6163c30d82e707020b7c42585bb0f961ef41bc85dd1fce1cf45ed43818ade1a6c22a838088c702bc43485dc88ab16ec3e587c306f21eac31e4381998e209462a42e78c3605ac2318455077a333466389a1158e10bc1bc844f0eba17dc41f88410b5213fc3ab87b50fee1c448d2855508160b9c320868b097e06dc05793e704da0e049d144558c36448c41f87ab0f6a1fac3fb8455085e17dc320826d0c7a0de4896903f08162ea40f081e3015e098456c463da14631c2231c69b0d0e04543e5846306f234222c7c16b05c6075436c897b193e163c31e88e1190a2b9c23586870fa22eda31ec327188e04b4052832702d608b436893e70c4e19d431e46d1976e327c57381f5063e468231ec97b05290b8e3df861b03aa15bc1939123107e20f442087ab0eae1ed43fb879d0e2216ec171839b06ee00bc9418c5485c7186c171856e88ab428c63b43e98c3610bc2fb91a50c7a155425f85a9036e1b448a3889a85c705ac3538ccd134210bc2fb934511920c2c85185a918aa0ef480282e309fe08a49aa862d22f2155422a83e307d240e23dfc1d512f61a9c4a3858f8ade32941b0cac7107a1e742dd8c8483ab15bc34d83270a8a142c34284d9085a20bc414879d1fce16ec85491230df6182c2c7881719e608a49f3827d10d2098c0d4836103a9163e193856f0a8a3204017812d18760b0e28e93e4858314e42b789230f7e33c446f8c9302d61a1428591cf10621eac8518c61196e20cc388882f0ece) (ReplayFast.packedGroup 6 0x4cf4264854508ba3f4c217854080bf1a542b784c9003200042a284e700e200f4651883d0f3a1f042dd8895036a14640588ca3107a1f0444a88410e22017c213854f0aae05e40c7818b1ab64d8470c405f8a3202c45de842f00be32e40c58e6c836b13240dd8ba080e3006415e80190ade151429c807102d6063631086010b6a4a0434693fd075615f2038c019000215bc2a284e7007a01c4090818d0b761f0c3d581b5214631ba0dac5bb0f7a3f9c3e187ab194612920c6ccc51992313c26481ba80e3006430080010ade00f434f83790f9605ac23b80710d76183421082ad19b624e440240718d3e0de43e5800100e2303460881bb17d101c634f83790f961804000807119a6314c1568cdb12722bc2038c69f06f21f2c2b686810b660a24180818d13662bd42fe8070831b315c1568ad082d70064000856f0a8a139c0904167885e0f2a096cfc909323a9a037c4c90bc100f629d803d0a7201bc5ad87a9165d01be2b7801900021514273806f024314641de80b1226219bc802930b0a964d8449b40b1936a0474239900480df14e42b78019000202c42a284e700de31246228c3b17ce1b64282865c80df14e400c856f000202c42a284e70a1201bc09086870b761ef43e38fe70eda04b434a81670db216cc69d86fb0a7e4f420b3cc030db60a24180853f281615b40eb83bb194104b62dd87c70eda1ef47f3811519562ffc36c869b07b20a243b78ae50b420afc195827d28563482090c001190e2fd4641869b055a1a042d98adc816313042e1406f8a121514273845d00de329c8f782dd19022ff436c865c80df1514273843500de0f2c2e18fd280df1aec7e9403d864e0064189928f202641b2017c50509821bc200cc53b0a7215bc00c803d169e2dc45b9850b0c3602c40908b33061218d45b7806f16da00bc3d98b6a80df2dc4599830916e6142c037893c824302c400c8539007a2d3c5b9856f02422db430d8b710a1620e431a84eb16de1a640178b6a82430b6400c8539007a2d3c5b9861b0ade2dc428588d911ba17cc217883916ba10e432884eb0d060d9c266827304de09d40dc869d0e021c6c3c68320816314e42b78019007a2d3c5a18b710a1620e40f5406f9052087c590403d803200f429c856f16b201bc0588b3b0d9a2e32058cb8d11e60c9c34d9123107a21043e68711077a05ac3ae830d16ca13fc8d2854f0aa61dfc8338b87084e06dc1bc81210c062e0c0da862105fe2b82037c539003200f45c685010add00f600c85390ade00f403780b10c361a6c285918e816314e42b78019007a01bc0588b8b0a16231433e850b09924a245c486030d2a23d447c8831105e20cc3f587c10e2240dc35c854f0aa607541cf8209086206e4558871d25921f6c40a85ae816315bc037818d1712142c01788ad170a487434f8379105e1f343bf8b6680df0f1c2858b5b119e234c34d806f16aa04b45ab867d099246142a785530162206c8c18818825b142c017919116a501be285805c807b14e42b7850b003201bc0968167224620fc41d88410f561c34388803d11862d220b3cb4d171619f4283412d8a161b5c5ad88cf11a62cfc5ab869b0bf246cc33e84c90fbe20bc41491850a9e154c3e687c11fce10dc21981b9206e1ae4854820925921c5415582b30f3e0fb41be84a280df15bc0378225224620fc41d88410f561c34388803d025a17fc11c85bf22da2c6c3f4839b154e21e45a2412d8ade01bc1129123107e1eac41d870d10821c4401e87f70a16151422e812d168e2cb418485da807b142c2fc803c825b142c193816b025a17ec36f86e50cf60bf48ce928f02ce19d41f44225969a01bc2b7850b115a07ae4b5921c831b25345b3406f8ade2d6c59f85f900de2cbc221926f1052087c58e406f8ade2cfc2858545064e04b4161405d8622176a01ed01923da063480840198a72006401e805d00dd07562a786b5084e16a4765406f8ade32446788ced194620f43e08ced0d021d0c2f08bca80bb14e400c803d00ba01bc2b7842d10523f9c0f58169a7e62fda037c56f183a0a240b481d50c0633bc216882f0f821d9c3ce830f0d0a142c2a286e7196e0454a05848b00de075c33083690dba1ba20eacc930a8a33ac21784e70dce32dc7e981150e72047c73a41698ade10b464988310f56255a02ec56f085a20a47f3805d02d207540f5c61b0f1d0756854832712ce323c645869128721bec646861d0c062b7c9eb822926aa09f40f588a482d315bc02e842d10523f9c41887ab02d2328c8518c5c82d315bc02e842d10523f9c85488310f56142c6478c3d02d2322c34885f90df6203c2ec80a504fa0f5c2138ae082d3323ca1c8c8c80bb1a142168cef105e1f042a286e70bc22f3201ec5390ade017401e816927ba448c41e879d0b764f1460741698a7215bc02e803d003205a4891883d0f3a16ec6688681224620f43e084c90bc21e742dd8bbe837714244d941698ade32a42648361194a05a434d931d122a321437d91d30b7505a6193856f0a8a311c284812d014a139c6d84071876e10a436d861f044a1fe470087a50fba40640ba855080bb006401e8d150ade13243408cd50b761f1441087b880b310a485690a2807b006429c856f0a161a14187803d0d3613648c2842d105e20a43b387c11fce448c85486fb0dfe187402c805d099240dc35c85e10aa6))) (q (q (ReplayFast.packedGroup 6 0x36fa257c02303bd129618a84a304a20b220b3c98b02cd128e086847d094213dc1288196894313dc1f4d15b06290af64c582bc821b043425084f704a224da086c4a109ee00641f48531096e009c00e84a321c24d8492e908d00ee09a40ef808d062a1824346905726b204342ca889e894712dc00e84f70a621894870936104d2067418a808c89430944458825106ae0c5425182e487d3094425084f7126e12849b084a5094213dc00c854306ae006442b83e90a95129600c84a106aa0d5c9b083150c020aaa250c25111620d5c00c854308de233425084a38dda146437588d08557426419b4141914e0aac0a044a192a64fda186c2b113fd09464da8250860326bc54442519bee0c0201bc337026e094401b430186020d5c250811d0052009c081830d078213f437586ed26d10c3618084a1023e0064801921b023a009c010802900fa0dd403d81df094613c4099807502020d5c2a180c510ae152c37591d103e20c32251c601279d1286180828b0a3a252a245cdd302ea352a180c9b5060240146fb85191199120e011802723be02a2240c4930a8511de01f80e288eb03c4a09447386860cec19a445588aa136c5404145828a0e5c240848f1bb624342778e8888c705dc3b44455814a2962221c0190022056a219ce471d8a05ec6c940a1826e0282214c35311fe1c1c7ab892482474624091440b81d647221fbc019062a09040c2910107e64b4c319895e861b0c344d2415382a6507c16b43ed8832251218ec5490c720c7c18e8a2887d300fc1f0ca37153a2c04523401180222882005cf011c56376c744916500163c121cfc315073d0f6e7d28f610c763eb21ecc1df279d0f5e15c8f3c82ef05dc48b8eba82ef05dc42443d19dea3b340ba8d9e8797195432983a90c420e1a1becf891cae06546cf4199a57a065e3b183d10332065c6af418587960df40c281971c390f466d381951cbd0f2e76a8e5f02fe3eaa1ddd1111de90ec680780c685530aa444b8e99056a3cfa1cdc93f02fa3aea063c39b018d0e7e120844a873723946be81931c550e5e2408175091d0e0e0bb8e1c87033b0471d817b1b190df673b8ee502fa3eaa1b3c54d284e3b8a1b0c1f303ea01ec463418b9c963bcc0c58f70864f376c3938eee861b228c4ba87990a9a37f47b78ead07e23d42180c66f0ce64e4217fcf711bfe36d41fb8fbc85c704dc7b28f35049e37a216fc4f7126d0b2e4978f488593090402d42c38c863e549fd888c85834264160422b8bce43aa050c0a10456392a160c6530caa1884a2040198a6a006215eceaf1ea63e247b883f11bfd0ab673f81751ac90aae1c983991f89001e070813f103a001c453429581da0a52154c89705660ac4745429582d24dd20f7c59903dd0a2e08f811d00ea4bda10bc2b30d664ba20eac1d5042d0a267038e350572393a13ad25d04c108760a9821c84e307ec1028f3a82830e5c1c88fc2827b04f40a04267849a1d820b3cda502ce3b4a12ecd9d04ba060c0bf8d5484bb35a40ca8e10848b02ec65d41cb9d6a05fc711414182821eec09d8e02831b06340e54035806600d47174241862223aa0a2c145113108961c983991f81085e1cc8f96841f138426f80808083010c0208dc483d73b446d1817b1cb507561ce83971f31072e45a8ef6837711d411b8ebc8373083c81e41638a9a058a0dac26101d64bc48c48266831b06340bb81891c2d063675b817d1c4905ae17080bb15d505a607688f682cf05ec72e415b9cae3b340bd8d9e80b7016c76a4121842e017e30381ca80b724ec72f405982b613a201ec69f286900be82785d307a100662b7853b007a00bc00c800100b2016c15e8c1880b70064000802f00b233bc00c8001005e2dbc1808539191e186c69a8bc880b300640008545007a139c15e8121005e14e402c816919250166017801900be000402c8b730b8226cc5a14059805e006401e80010c02017c02c8ca3107e21043d5871100b6109c2a790a30841016e84c816700b610a41808bea80b3017c2a28c610dce016202dc61b02ce10a45f58ad30512016a0b3cca3107e186c2a284e71fa634e421084cf288a183201ec56f007a00bc00c800116de32cc08a85050a72323c16e842f0a8a139c0b38519016239da0b3c54508ba3f4c7ea8e7109ee37dc08e811f1dc23c2c010807502ea02a4240403d805e006401e8b5d225621da01ec53b0d621514273802f003214e401e8c7d191a1f5c0b38fd3086a30f428c80b11141059e2a2873908ba047c28c88a0807b1ac42a284e7005e00640b3803d085e146405888a11961059e01780190a724cf4358854509ce117402f8fd30dce47c4210861b19460edc145883e80bf14242828c4a807b10bc8fe402f8032059c02f802f0ade00f429c816b000215145a4818d104a2e020b3c03d0ade017c00c800105ba00bc5b1853b0a0a059c5c5405f803200042b7854509ce1324017803d0a7605ac370805f08522d345a08ca30b0a11ac33f883d1fae13dca108ee280bf00642b784c9005e14e402f85450cd2047c370800109ce4cd4038cfd71cea36cc27b817b1dc5017e000854522dd00be29d8019000215bc2a284e700e200f402f82dd005e1aec66985050b761f0c3d581b50a3202c43a741b580020b748348c7a805f10bc0008241005e4cf4629405f803200042b7854509ce01c401e853900be) (ReplayFast.packedGroup 6 0x11c410280b50a8606fc05886af06c2043475d8085064d0436156848b07e23b040ba8d8c816b442c28e40b1a436400c25e811d023e00a47fc807d070d024600788b080f7252c007c4f7001d017e079902c8073469c84d834e801f003c0cc800f06460d02007c4f7021a0d2401382eb007231fc211809705de098c1058401003203949d284a7093e4ca41a392bd06261cfc1be8299047a262c6da8eaf1faa3f3c06d800e807300e40868347069200648d3908b257a009c175831300be42ec2e6807b0122262c48d82dd06fa0a643598fd8812300648458537130901ee00c908b0a66492a02fc039021a0d1c1a48019234e422c95e802705d60c4c39f837d05560a6402f898b028e014473b8db51ee237fc7ea803310da0814126839d0e3602d413387d9080210bc24084d480bf4c7c16088d7130a0ee402f823d13163abc73b89331e5d00e627b810d068e0d2400c91a721164af401382eb062601ec952862321761ab490781d124964ca44c587fb03e60a840b588051f0a3aac7dc8e731eda09c42eb803880f704341a4807b265231fc21181d080f7009c4348637021a0d1c1a4801905d60c4c17e898b0122182c03d820b0542092a048c4fb004e17fc9e4407b8eb20bfa020c2e115122a344b68a8e806f123c77140359e9224bc750400ba2b2002a013c0350082009c1458019006e11d42314027806a00dc1a4828b00820c5408f811d00fa01ec014802703be02441ba894b0dda4f3a048c519016101064da8035806e006404891a706860d2c1a480f110a24e940e4813302ce0b2492e829526e6029c8c482830cce008c4c581df04d6006492e86670482010401a83f71f5609147d48f951be23a7479391011eee3e941f781d501aa0acc10192c8852b024401b80f102ce006416493a506920d2c1a1827d26e646243338241052a188c8194295a6e6180c1ef82c305290b260b38091006e0d2480d82c882cf00dc9908166860f3eac7d485471f49059e27b803701220d240cb40918122059c0f5c44b07360e0c71541678122025627b81c0812300dc18a8091264244949b9809503d5024616f88b0806f006401b8091081623b404880370032059c7ab80ad231210f447f900109fe09041f1860b085218e42cb85fb09d642fc918430180fa01fc16b429f9ffe1bba125ca13142a505c5084245a6864b3498641cf9dfe39940b98eda8377092c2768249049a05cc6ea41678122264c01b412f91da22c2048c0370032466c01b88ed116200dc08c84f701220d1c0cb4091806e046416f4037825e059c00c87c9037600dc299908b2496024429b92f1242200940118095070a073c1a7831503d714647ff9130839f00648458985234e0cf41968667268e17341e6416782ce13fc01b8537003204bc84581bb130a14cc92591a70122073c85d85cd1bee210c1228070839f04bc048833d203609046fb805a82cf059c1f4834e82cf04bc048833d22b609046fb8166837704bc01b8623037603ac09141bb806e006409780910a6e073c0dd834f07b2443492a8668837700dc048812f0a66073c3118537067a06ec115819d206614720ddc01909ea422c92591a7221a054433486670482017c0f581bb1349073e29b8019039e0d3c87383d90ce644348028668839f006419e8705284609040b38151060e44342e3412f86aa0d5c0979255006e0d5c383812f039e0c5405586ed25a509a61f5845c848b0b748f88244839f04bc048803706ae0d5438288b1062a1bac9c841bf81964284064412f812200640e780370a6e14cc1aa83170e0e0cb4382894b247a25140df83bd102601dc03a8269025e152c172848303da0c020dfc94509fa0c1c273866f037e0a7c2a591310cd620ac05d884f06fd073e01b8357039e16ac18a41cf806e0d5c1ec83550e0a188c048853707660f5427a81cf07d6166a1eac94507a90f66311819d0629073e32388b126ce073c03d811e839f495c1ab85ef07b2073c9e7831487b30d5c92b83d906290f562ef8307077a171c334811e860f13f433793908123024425092bd09ee094623e819683a317fc329409186ae00641ea84fb006e043404883550e0e0cb418a80ab04622642086c9b505bd00de0e8901b03a2128c01b8019021a422c8d381b704a20d3c0c2831709ea13cc18382c901d621449d2925d079a173425b859123120f8c90843cd88662474404817d07b50c1e0c284ff084e1bdc02d91f9060e0f348d641d1894600dc086825108f60c540e88b052421074600c82ab2116469c8ad84ff0a321bb43758cbd02b601c425285cd0886215c0e8843523a2108225bc605113a150a252c84305ba1acc6db8ee702f639e223dc01921164c7c21ecb05062910ce16e91ad27f50b0620c898485574b749d242999fae36cc0ca8e74806f006408684a3006e0a6416092110c060aac1a743df90264c34056918926310b0614c85c705820c5428c921085834c348859210853303ac84583df26864c3422280ac806f129401b901a8377170418581bb053100de00c84a50c02128c0868251086614b42e390990a864c3490686eb006e052c25c925f08f500de84c8019058200dc0a74433803212940868251221a05648ad84ff0a3219a429884cc840310cc25b84cb087a08141008f1e899b0d8c038443da72a10f40418d6e89973b5c6d4817b1cc112de6e78d4702f6)) (q (ReplayFast.packedGroup 6 0x11c09e80e1000e002c19c81bd0e8a038440e8141026e1c641398a0e82d702ac01193aa82cf285452e8a9d14da1dd4513415b94a2295c52d88231455054e41f883b0f561c348f68a9b20d229aa0a3c287028d052e2b182c0827f01f409f4131827204c20a3c31f057505164b188fe827f01fc3a9413183fa2192097c4dd03c9043600c81c881f714d400940f18a8a037e295856e819701ac0328466816b0074033811a8143188c0e840919db63bfc0ba8daa80f73edc2a68fba80e314d42b7405b92560acc1eb4041873a0892013c10d12e9003e013800f00b601c402085cf00f619c489380a080f7441c17c85eb045e46240b492f122f501c60208313004d0106007828b0082016c013925b00e2003c03d83ef03d603ac8c4809105f102c63d087548143484404dc0ad26e645ea042c30b144901ee28e80708083016c0138041065208b40078071003242ec06183ef07e6032c03d908b234e077c2e6858080f7009c00780410652016c06180cb00e20fcc1f790bb045a01ec1aa899d0602452c2c0407b804e003c020832900b6030c065807107de41f411680ed204e0a0c4b4821b0ce2160a020c027001e01c417e805b0032497403d822d00821f248d3840b01d60d2442881df124a182c81e81b505360284125404180b6009c03d822d00e2003c02083ef010a03b44b480918ce21232042c07b001e0d540a9807b06aa016c013822d001e01c417e801924ba073c40e8f57124a182c0dc82750376092a03dc027001e010417e8325067a0ba419c833b00f60a2c038800f07c6182c27f805b0032207404d826f049501ee0388041001e0bf427f805b003201ec14583bb025202d2020c00f26e60bf402d8027003249749088003015a02ac99a807700ea008c01092b501863d5c09f832503da02144538975000e01044458366810b003c0558023015a01dc0f68f570006484402d802724ba4cd403a8021256a08bc01285ff010a0f2c00340718162016c013809101be02c402d800f004e006403883b901e203b48c48fe081e3006402d80b1001e06143e488ed06ad037e007805b0162009c86788a88163009c058832900b6003c83e80c30196037c892834906e2008408d82e481bf009c00780b10652016c83e822d217607d400c925d01be102c07588510579037e1aa8f57014e00848a382e48197188c301894526ca194a061d211015a4dcc7ab835481630064013800f00b623c403883ed0a5e0ee43ae833d05160b9203dc6030c4a4d94885407192a6150a02dc00f08fa003c02d899309f1016e013800f05d64c848bd90e0801f00e40078027003201c403d91a7016242448cd805a816301ec6fb80190072009c189807b068e0d2417e800f00e208b48d3838f02b6053c00880b1045241f417d81290cee0a4c8cb80c309fe032c1598d651cfe05ec70640cb947a28ec30784ea8187037c27e40b183da239c158838081370b7454d8a9d141e1a44236407b801e009c038803900f6424419a82f50ce219d41499141228e0d3204cc09905660ac46b08e7b02ea3a0204cc12f056a362477681751d7d01ee00c8039004e003c03888b101320d141e8807b01360dc408f409b9162400c4a5921b03660f4416c824704520bec3388675228201f405884b30832026a058c147072e3a2401b8eff01f60fe204dc06700fa11043a882188133003c03888b111da0d52038c00f004e006404c91a7067a0d0c92d80708133009c01c800f08c600641948129064a0c5c17e831306720cec1e884711dd2004404c8131185e0b142f987df144d024619491f680b70d3c0788282807300e431b800f004e006495283290cea1ab48fb907d045a0bec2f3822f00b6024484591a706920d1c92581df01620d8c1004091804e00e4007907d06524a9433a82fb0bce1aac8fb86ad0c46024404d8345043a193a04dd003001e009c11681f500320f4490d81b300f6026c49582b30595026e51c84c9146101ee519918b05c1016e065809b2212030a01cc05b004e003c03d925b003205148d381df02960bd417b80390ce219d433b8293045e0a0442893a5039212f4033802d06be25920a5c00f004e0d0c00c925b234e01c60ef823480b705146fb801900f6003c01381452116492c848818509fe059c17a8671214a052c02d8071071e20e445684c90f0d059e013912b0032150c0a283432216003c03d851d0309052e4a8805a828b003c03d8462825f3a146b181751cf904a609486970d3a2a82094ca390d2228f205ac13101320b145138a1b0c6a289204cc9ff147a11b451d40858c4a17bc207865280f7003c0138019010a08b403d908b234e0d241a381df025202c41c7815b029e08f4097804901ca4e940a2920d280612242a186270452098c04c8655119202d20a2c62508360742097c22d10d207b449a8137061902c60a8811b221a0a4c058412991ae052c1159225025102d697a860480f7003c097807a816308ac17d407b85fa009c189808500f613fc007822d00320d5413f827d1162400c90d81b303da02c42a181bf09e602d42a183d10d1e12d409886b3108a192c0b38145072e45920b3ca8d151e18d4531413194222a842368a9e816b486c80184bd023a047c014807d02620e1a058c00f116214c490d81b300320d8a042c027062618dc0078019064a0ce419e833b00f613cc048900307a2) (ReplayFast.packedGroup 6 0x31fc04b825f0aea1c2a0c1c08325a2068c7b4824703dd0336392801901123bcc08c908b234e03f474880ff1ede04ec021910d03924b3c7b580cd01ca365c1ce8de90e36020c96881a301623da412381cd03dd03fe0448ef3003204640ac80ff1ee20724075921b09ee053a07fc0891de6056400c8119039203ac6cb8183032a063c764408981120684764408981123dbc0af921b120902260db80ff011213dc238408981fe006408c81a11d9224148e28e91001e4d0c7b58163092612647b484bf011206fc4928075023d06fe2c8841f2499068627b80fe83231ac4007418fa562392a0c5c41b091103f608c885101fa05fc075814e82fb05f476440fd81fa49620bfc1050342465a08cc18b02fe000c08c418b82fe156408c417f8aba05fc6fb8e4a80ff01fc0fb838506b21daa0bfc18b1d9205fc7b8418ba57a392c2ae8f71032a11f46cb41199de603fe7b881b7031606440bc818f1ec23b246cb811901fe00643f941bb8bfe4dd20dcc4af014d06d607c9247053a46520d9c8bd1ce906660e381c5010105de325856a82931a940b390e681db16fc07685691016114c1d3851507f6019c034806b029103b64058453074e14541fd856b09ca138c0768069029103b640584530a2a15ac1d383fb0c0603b44608213265905ae319862d1e0d05a615c90071059059e09585230a66031c19f815b0f5a341c474891082b71a940a9c68b0d9d05066f182b51b9104ce50588bf150d04ae291800e817702ec17040df82d24dca05dc0bb016d031e197832910c60cec19780c70612037a070c8bb022622aa06fd01b111d031e197832d04da037c063885281bf0cbc42f40c78c5222fc43d40c586a20d5c18b90fa8187126c24a8eac817f3f3424b8ea4801b00343458583123e4e8a05cc3132845024e22293190c060ef49538425012614c47f140b7803229c2056c869213210449eb40ab8032294a04dd0a919e5011634180448123156400140858c260b9a001c517000501f61d881ea8083292c54f940114ed009e34f83ce8007156c0014025867e0d1417940038a2a000a011ca2d050e286a010c1e904a5005e5208a6914be044c51640158bce17ac32640038a46000a003c3110109000e0038015000603c400b802300f9000e010801501e2147c0014021802a13dc0208006802b13dc003801500460e7a00ac0f1000e13dc0108521002a02dc0f540158a42147c07884ff022200540958a9c804303c41b480210a3e024401383af004a0dd2048ca731536288453f85fb0cb501f619b8315018d009601280ab1161008e08e811f0052008a020c02118520a149b984730459008e03e8374802b010400a402181120ebc9b38374800f148c2a280df0a3e02fc00380038a42000a005c1411541000e27b84ff0006002c00bc5ff2131002e19b802100160bf400b81768017002c2cb863514be281437e8a40804329e45368aa314ba293450a868321ae15b49408a9680170384550400389ee13fc00180c3062e0c9404d82fd001629e451381150045000e0018177023e01d408e8021018a21a40018111015a04cc01180910e3e1f4c0ad8635281202e4530413395421e1c09940ad823e01d408e8021018a21a408883170016008e5518a5d144e059c4578a3c80174a04011800b015a20ea0a0ca7909862a12099caa1153e288c5408a690cf246fa063c017018d026e04d80c6817f08e40034023902241fc30e8a0c800f008c05f80070266149409ec523153904ce08884ff0a4a147c290812b85ba2a6c5398a5714fe02e43894007817e008c0038014817320a47f3882f0f3a1f3c8918a5e808f2a048918a68802b149427b85230a3e148400a8a5d15422a14536804714f1005630784ff023e04744768075004202a400a81b302ee0f44422826d0d662a7c05c8438817f008c003808991da1b4a023c4c308563f4a011c023008e148c16e84ff0a42006454e8a9b1442299c1878634808f001c27b80268047001c29285230045009e15193731161008e27b86d305a6008c0f58339068a073c1518088804713dc0f588b106724dcc9048023045a073c151881d03da06ec5074007800e009c28f852309ee149427f85a9023e047403a8021015205040bb813d0256054c84e40418b52400c08f811d00fa01d40148021070a02a40a084f709fe05dc0a9813d28721152013c525000e13dc013811f023a01d401080a9062a118a013c5210a3e151427b86b12006047c08e88ed00fa01d40148021070a031405481010266118c013833b23ea0dc2013c3d110aa011c23880410aee02fc01340418e660f440d98471047a0104982859d22b1001e292800682cf289c55082c5147902e652c842b14d102b6386921c8047482405580ad04c2008c05c415b94760c7c5094153907a20ec3ce870d0f0228945418a9f0f3629da0a0caa114ba2a8c542915314f104f616e8a7f153629cc8a98a5682571a4434d8a8081c3292454f8a750dfa2842003c0070a46148427b81eb05fa02dc1f086390252183c2cb83c9110902de17e84f709fe02dc19280c3818622c205bc12902ce22c4061831702b6054c37f4007800e14f203bc671016d001e292816b09ee07ac290851f0bc6179c90486b10a8a4dcc49280ab00f201dc03a8023004216dc1c5812b04b213dc0f88265000d002e5358a83142628ec43c8a94800f)))) (q (q (q (ReplayFast.packedGroup 6 0x114024c52110d5011601f8875003e2204027804d008a2224a1c883f107a1fac3e081dd10f621c40248c9d216e16a433985a4808b00fc43a801f110221c402492f9111e2b1c0708044809321c405a803f10ea007c440801d00ca006c05488670a1e10ac061855d113500fe28f801900aa007c440800f016a012400e85330a5214bc01f853109ee21ac217818c8093019c032894e803b007c024801d00ca01ac298846480930074024801f00ca013c025806b0abe149c2cf913908c1007608680190092026400e801b018e402c0b840c7818e032a086c0cb0a2e0122065c019003e019403588751102019c03480cb1126004c563883d0f3a21642dd88708197007c032806b0a4614dc23240498196148c06581130a3e04644298099009a012409b810c82330264026804904c209b406585230a3e0436033806900ca01ac089889310ea1a6c086888f0be6109c09c411381e2032a086c0cb003e03c444040cb803e019403584650196007c29c88808197007c032806b08ca14e400f806500d6119406585370132109c033804d009201a4447889310c603842f9860f0612196421c923710a5032e00f806500d6119429b806500d6007c232842701960bf400f806700ca0124034806b0032220402a888f1126183c28580850872214c13680968197032c05a807c8197019c032810c813302640d880ca80fb01f40e040cb803e044c032806b08ca026400e801b02e20bc406584190c0e40d2089c0990362026400f8065003a006c03581710226067c29084608227019c034806500d6007404c801b02e20ca4449885f003e220418b888f104621c204cc09900ce019406381ab0391031e2b1809980ca006c05380988187013c025812d1fa1014602780490a223f540288fce803f030c033806500d201ac00c88930032007c42f80c701c3144443840c7803e0124188921f10523f9c10f908510c621a442940c38256188c88180c725c502e629b886a81430c2423440138026015204cc0b5116100e631185ee803f019400d801f0132000405c80a70a2e00e200fc01f0002026200fc01f111e14ec06189fa81330064447401f8226006442f80650036029c08c830500d2019c16b801d003205c408d804d0092012c00f82a901320d24050851b01c1028618c8852813301340258099058d007e032801b014e007c118801d003205c4033811b0c0201ac23983370c4602842f783dd22b5046600c88628227019c032801d003601a4098827d0c4e0cac05381710226252447e819d0002250c08d82d711960b14458825d0ace0722089c119028227ec496800113ea044c4d4414182620cac0a08001111d0506007804904fa013431382650bda179c00e801b02620cac0b880c30a2e0a7a09cc60f12c104ce7478f4d09323d4204dc6f9158e026a061c9291602252205fc0c3017d04c602680492835014620180508233188c314804900d209f419691488223184494940ff8d42186207ecc2f15350216188808481ef1a1c9d640cd89323f2a05dc8b3249a1b2a05bc019144502762ae8090812f18cc1e9407b80f63bfa041d3c90139015605d8a3300aa000454685f3012e407c0418a0b148608cc50f40b18a66038a04bc00114662a3c34e8a8d00aa183c37d883b0e1a0ff450f408380aa17cc50f80830fce1c348b08511016d020e19490bb150e4a2c3178a63203e282c40a874080ab2a240418a8f0c46024c505805514864a2c0074093a03e003a02ac083151e28cc02a8247012616a404b826d02ce42ec099409781062a3c544862325c1024e5448083151e28cc02a90ef0f061fac8828a872176059c7fc408381762a240008a8d095228cc505869d063e187482d883b0e1a020a044c0930a85020e77880b680af16a425f8c1480ab0c2c50f405180a2019c035806900ca4a1a028c0511bb6352c033801d0236061c6e140519a9601446f5801d00aa451c6e1405580a237ac1a381931be1014602a80b51b86012c6e48051009a05043f181391bc607f41664055803e01a402b808280a3019c00e805500a2007c034829d0107077c6ef4051809637240278df9093237f4249804d1bc6020c028877902621ac42434051809e37e46fd8391009a012c0a088471b9212646fe8de303fa04e402885bd0e36376c2b08919086210ec21b890b124212b44814083809637240278df9093237f4249806700d6157c274405780ce007402b4075909a18942cd402981123bcc07e8e9101fe3dbc09d8019023201d472581510f92504c8868d9701ca3dac6f4839d01063d841a3833d1eb63d944bc92bd02363b2401480f709de216c10b84010baa1cd47b9932b016226aa041c0891de6046400c80751c96504c3e48d9703024d34764407580ea3d8404181931b2d020e0448ef300ea3d8407590e102f901d60448ef301fa3a4407c8033003204648d380ff1ede0d1c19e8f5b1eca25e410b81af10be3dcc39b87350ef6121478e80cd00ea06e40448ef3068e0cf407e89791d2203e47ad8f65035e1cdc3bd84851e3a04446cb80971ed6020c6f49329029d020e0448ef301fa3a4407c8f5b1eca06bc39a87250106033c0b481a31e6a091c921409781123bcc1a380fd067a25e47ad8e9101f23d940d787370ef6121478e87350e4a03fc7b782171ee600cc09d8043073a036c38d80b1039a060c6f4817b1d92) (ReplayFast.packedGroup 6 0x486c03380330289019e0338033126e0cec0198281002a13e49b981230c86043c802406780fe09fc00a815500ce013c08783a7256213f203fc033002a1b4c325854b050209fc00180b50025000e025800302ee1b4a00ac281003e17240468015074e0b5419f834500fe4ae417982f70ce219d433b810b013e443c08d407f868a01fa046c2d5068a02d413f80010066014403480990a3a023205ac27f050202d4354911880ff0004031405f8c060fd2019c0190692017c003803280b70c2c9ef404f809e01a4369403580b600d202fc00100be003a03ec1251c1901ce14480731c720ad4704407385660ac47024063848200c2030c4e30b8a1b4a02fc05f0a2e07141a4805f023e41ac908819680bf070c00383490061014e0aa934a80871aa409786ce806300c401980d11df500ce01880331be2035406780d31f4a369c7b0856300863eac02989450bc6052c37a83732115014e32280f48087037c3228112806749740188da701b63e940d4841b0ac6422c2444031806201fc7bb403181ae025402f93d501de3ea426080311f4a0e740298e9d1cbe03e409a803300860afc031807280bf02547d480ef00623e941ce854500a63a7406b8e5f01f204d4021805f092612642648fa100c2045c007807f1eee1b4c03e80eb0ef901fe07780950062447c2a280d71cbe006405c830680fb035c15f81fd026e4402030c0951f52014c74e805f09323e8424980311f4a0e7406b8e5f026a00cc021872b0e3601847bb81b503fa08141048f271e863d847d681cd0b3207bc0df85751fba095c2f7406180a63a7402180d71cbe00cc09a80951f5200c47d2839d0e561c6c02f84991f42124c077911f069600a410381fb029d017e0298e9d01ae397c09a80f9012a3ea4077854500623e941ce800f0d62105c26b403181ae01f407785450062049c0968fa1074a02547d480531d3a035c72f80f9026a010c079805f08be0f1c0308493098e45b41c29333083a3e741ac862100fe1dac1b5803f0f22055c3968f77022e082488081211f5901860778545025a3e8402f80f3024e02547d480531d3a035c72f81350086018406c813b034a47247bb820504123d843258fac825b00c40778545012a3ea40298e9d01ae397c09a804307261264093813b026203cc0968f9d02820f1c3a487970faa003c35884d6828303cc22f80192115049e04a8fa901ae397c9ea847f1f560f944934031806237c404a8fa900a63a7406b8e5f0802049c20986f31f4104ee019819123e5049e0778095024e3ea2096c3ab0275049e2638060806303bc04a81271f4200c418384f71daa49740968da6827707dc0318157007d00c604a8fa900a63a742a280d7083604c40d4923d0316369c1d583b327aa00c2098c0d700f9049e09380ee825b035c0bd8e5e824f0254093911f01ae397c97e849f0275049e99480d881df035c0938493025a004c04e80ee825b035c0e080910025049e04a8fa900a63a7406b8e5f01f201844e48061012a3ea40298e9d01ae397c07c847f1f5610fc04e93da8173102c27b813a80c302547d480531d3a035c72f80f9026a01841ce839907420e4c7d28f9d1f5a3e8403e80b91eee04b409387370e621dec394857922020ffc26982ce825b014c74e82b502623d0a04ac095025a035c04e81c0825b02542b280d701df09440c240eb856a050204ac09501ae397c0778ed5030a24ec0758019025903be04a815901ae06949cd80ee812b054476a80d70129054677d80d702e6397a06cced501ae397c06c8184829f3eb40a0d02f1e8501ce38a872f00e5035e6fb80d6826f082c7a140d7936a486c77d8ed508c605e47d593431df605e47d5800300a63a747d48fa5223e04dc0b140d181ae03446d3413b92763b5206cd3431275014e06c817f00a503be27b819681b3014c0d391c51cbe3b540c2893b01d6207a031cf77040603bc7934053a00602540f54031827612647ce8fad072a00c402180d91ec20dbc02987950f221e7c1ad87ff0b0e16242d684011e86018c12d80cf1be103661ca803101b2081c38b879706dd0346068925d1be103be7bb82090af23eb203ac3e7075603bc03a81bb109904de249801282630d7c20a857325ea16640e9840d0bdd04b62b293a4823705bc016411988de12f429a820c8227037c20c8268821b006450040e1871238540e540cb812215aa063c06b0caa15ac140827f0095019e140806681873c0c8a3401b8036066205cc01b044d02d600d820e8117006c04540a980361d7204fc01b0d11023600d808c8133006c22840818036111a035c01b0ad101a600d886080cf006c2e540658036195a02ec01b11d1014600d88da809f006c04f404d803609e2025c01b1181012600d88b8808b006c45b402d803600b201fc01b0101007e00d8490803b3ab4744854d1d51006e00c804900ce019402281c9003a006c00f852f09ee146405a80a91161007e022803f003e004a024c03f008a004c4478049003f18a443d80b9007e21d400f8881003a013c1ae4049807e0114009850b10ea007c440806700ca01a4035805d11250116022855901e2012c4478049003a0144438404b808a15648ad404581e2019c032806900d6148c4498045111e007c440803f10ea2b1c41d870d07fa2162022c04509ee456a022c06700ca01a4035804501e2148c449404581e2)) (q (ReplayFast.packedGroup 6 0x12e00980d7003e0ed42d4804d020a012c00780f104da000c06f860f019e2b1a025c05902c20d5200fc01301e6007c90d93b6803f013c07c800f01e20c7c06b8287020208a4009804d235e041425f806300a2007c03382fb256201f408a80f2803f003c07882d30d82012c00f805501320182031c00f01e2041434e86d9002e448c079883d08d617943e6849d10fe0382028c27b017a025a026c00f01e203e400986a909c204bc26f80d701e6023436380c3276e0c7c080804d008a0d4a027c00f01e203ac07c869d01ae013c080811b0ee5013e07580f90236003c07890e30952037a009c04f0d52054c028800f01e203e418d80eb01620c7c080804f0d520c5c00980e100c607842378d9a80c708a40329145004a0bec1a382612652018a032c2d50d5219c433b82910d9612f41d4804d12de01b40b593aa80c3038434c856d0db20182027c0d7020a003c078804f00aa004c07086990ada1b6407c828700c31684079404f80a20c5c00780f100ca1b4c03b806106aa032c10d804f01f20c6c18f80eb020208a417d9087136a0572030c0f9038a071c01986d300ee014418b800f01e20c6c18f80eb020208a417d913700c221f2032c0510026038416982d501ae011407c8105001e03c436c80cb0102005c2f280f280a3004c070800f01e21b6407c80d7050e0144068810480a30144354862a80a3171407c80d700a20194082800f01e21b64143801301c20346068907e80cb1aa40a94051801e03c400980e10c2a1a6415f82d5003e035c14380510b521afc362904b0202019407b883f0fd6162c1bb811881ef003c078801320fe0382032c04d0b52003c078801301c218540828811107e20ec3f58ff1104e005c05e806480a3035c143800f01e2004c07086990db21a2c36586a9020a014406f905d01a320f407b80f280cb025c93a80ea80a3007c16a801301c2003c078805100ca015422b844d0092005c83f87b7225902c607c800f01e20c5c18f812504520402031c4f700c5004e3539186801f04dc85d80f900261fac06880df001e040430980e101aa1a84a1f858d01ea16a4058808a826f0344007816701fa00a2009c0130a460152009c0130f06046c007810101d643bc07c401381a2037c09b842f0026005a09bc7e10206153c07984c10a660412081c5450001003e318800f203e0102007c333001d0346094805d0081008e1bc80d0802f04dc02a810314be04ec00b8a6d267620a47f390631459005e081813700aa04ec52f933b105e005c19490bb14ca008c9d7853314c104ee52f814114ce005c0948a6d145a04ec4148fe7210a12a4502414194be04dc53493db028a286c44a8a2c827704dc02a81030a06050409d4145826e015408185030282206c386813a8283040c3418a5e802f290409b80550206297c3418503145a005c0a08a6d203e2814234830314350506516810314be1a0c3918a40827f0cb4318800e8277473c0814137820628b409b88291fce04ec533852320c629b209dc13710523f9c4178a5f0d0628b436b813b1482005c14680b50a3e01ac530809108d61a8c9c1413b825229b48428a050bfe02b209bcef114bd04d60c48f0c806f13dc01b413186363fcc41b401380264a32096c019150104a600992a4817302e416e400f8a46003c3844127809a0d52092d151244a453a009c1250d5a148c00941258a8a003e352800e8247000c97141218d8a030a041c6d7239500060008082802b000400a40078002001a07ec00101f9047e000895c80830004020411d800220e208dc00102c9045e0008c2e82270004289410f80021b52085c001161904160008a828207000453541018002284a07cc001147503d60008a9e81e7000453b40f180022a8a077c001176d03ae0008a4a81c3000454a40df80022a6a06dc00115cd0366000831481af000451240a980021472024c00114b500b6024822d01520bec1e183c5052600b206ac0011d8d034e28586e481a324c478240ab8a3e02aa067c83f0bee49b2063c0c70172033c51e8a790cfa17cc36f882f0ece0abc51340cf8a2229e2063c0c7017204a4307867d0be6144450e830f2541031e15280b9801e02dc0008a9f0a462a841fe88291fce1484053c51f008d027601a8a36810723bc02a40018002456c28b800e80d30c2c8f0405f8f7a1e747f3882f2301014605c86d2808b01141a38007006101161a3901a8073014490d8039013a00cc49b4039800600e4078800e80730a048c49373014e0efc3018039008a0cec990809d0066014402f80e104fa000c054831c80bf0554991404580a2027413f8033028a05540228069075a0ed41d3808300be4dca041c051006602740a292b111a9014604e827f000600cc00780f10ad6192422993350c8a01440638033028a177c1a2815d020a13ec04140c78066000c007809d0ad6114c99a89b5023a23540808103067613f42f682fb07d10276001809d001d02e603580cb08b6116400f40b589fe149433280ed0a25027e035851f05aa0b4c04f805125e6032a04fc2d500a2031a045c6a50c5502260e281c70066022c32a40638a9615ac02a4015862a018a001c149003209fc05a800300660a0400a808880cf19c4198400380ce00cc140827f002a000c483408980060222003c019000d026603c813e811b0d3c019835080ff1b643e8406780fe) (ReplayFast.packedGroup 6 0x482c85d886f001a0de401281e31ea212647478017257606b40d38e3b1d8205cc7774025803a00341bc86a5004a003c384862f0a462c7401480310006009a014c7090c5e0c3c077402784de00a2006c0230d4a482c85d886f001e1c24317800d1f663d34124824f005237e4073808f006e3b746d681751e09003601186a5217614cc384862f06ca3f8c926800c804b008c00e8027001e14cc35287090c5e482c88190bb10de00942608fbb1ea2078c1278bb31bfa0de49638fcc804b008c352920b217621bc00e800f0e1218bc881802500560de4640402580461a9490590bb10de009c00785330e1218bc2f5910326664b1c92680bb05c61b4c3388033177a009403d8319181500ae7a681e303f1008e299801d001e1a9490590bb0a46011c01586c705a607cc01782e3011e1c243178047217622cc384862f056e14ec0118016805f148c299804700561a9490582d32206148c4ac402b811a000c1aa401d8a66007485d910301c614ec548401d8056003c29986a50e1218bc90590bb005e0074014886f05c600dc1aa86c5006a0534124804e806f06a490640358d8a05344378132803b1a9401385330e1218bc29184bb0066000c018808d0d8a04840a69159003a06cc09a854d019900be36986a50d9642ec013800f0e1218bc905910305aa0b4c437802f00520b8c01a803f01ca03a403d82491ea23d3c2a68eee806b01e400c80c8805f19c431785eb2176148c00180250062203441a80330966016c18c807a8057009c00785330d4a1c2431785eb241642ec2919333258e0e3492680bb00561b4c338936305c600cc001802500f6152c018880d05b600da013c523004d003e291800f004f14ec02a400f8a6600d407186a5241642ec007802f004e16a4045402f821625345764027885e009c0178826801f1a94905800f021a00d4384862f21762b8c0268aa8809f44fc7d9404d8d3e15b406d85f3018211ac56e400f8a76003c29d80350d4a1c24317920b0a1601342178a04809b00d42f986a50a7614cc07187090c5e17a42f5920b220642ec291804d09ee0bdc17d82fd0ce2041c37280bb017e20bc23c8a0d010627fa026cfd50e724ccc0848784806b1a9490591030a76283a001c0390032000c17e8055032202e4009804d009e17cc028803510061c34069403580060bb400985f300aa0d1419d826d0c7e4a442d48a5d0da604bc9cf91af204a00d451e4051832202e400982fd00060154026804f0be60d141368051106220a43fb8fe70d6e026c85485a914fa04bc3694051802617cc02a82fd01a5013e3878a9d215220ec38687a314e501360c880b9068a0db2001c191012614ec19d90bb04da0bf402680030252284451c8a93117e2922026c53b017214ec19d90bb068a056c23b84b120420272025c60f0035011e00c8561243100f600780f0803f03b405a86b10a8a18dc02e803900d600a40488f0f01ba027c7c482050286487c0de883110521d143a387ab1fce1ddc3af82d104ee421452e801f1851002e28f8047001600f429080170096148400b851f0016011c01e871310523f9c026852319462a12026c713105e143433e86d70d2a130c235944d27660a5c2918a26809729bc33e83c7022651342918a78808f002c01e85210a3e011c082800f01e2005c891883f0f6a0edc00780f10c364a047fc85b5084e101c1bb930f0b4619b496a827d2485011e082800f01e2005c891883d0f9a011a005c03d0016003c078804908a6147c2908105002e448c41e87cd2502011e079869301c1002e01e80470096148400b851f0a462a140058a7908d600e4147880b0c4216a41bd8a968097011c2918a5c808f14840238017130e20a47f391230155011e00b861b0d221bec41d870d0cfa4c1c30184532786147c28a82fd0112032c02981c0807b18dc443888300962964301852308a6147c9dd93c30a422a84096923d22da005c023883f107a1fac3e69281152629d4227903f007a0de40ff83a1098a37e49168fca8097148c55080f5016e502401c88291fce17fc87a80a6803f109c22481e7002d006e00f801b0202003c07880f9063e004c07a869120b620f43b880d7028e3fe4070401f8072006e080800f01e203e418f801301ea1a4406f80fd20ba17dc014883f107a00cc3fb87c10c82109c06b82c5112a12fc065805511460cfc03d4013801e03c4009801b062e007c02a804b009a037c30785f7012a046c19280f9020203f434e92a9044200a4400883f067e00cc2d4875b0fee031408881e101aa0a9c00b404d80360c5c00780f101f21a7425481010c3a088482d883f009a1c0c0f090fd01a9013600387eb0eb6006c25481010442003c078861d01f2000c025801f062e1b6469985bf1ff230a42ff82390076038406a90ff00ea082c07f8255002e361c202823b1fd1012e06b801f0036004c097805500960c9406c404b801e03c4082869b062e040430e905b107a1e742dd80f2803f003c078801309ba041400f80eb023e088c07c81310a42005a00fc01b064a040400984dd09c6007c06b80f9020a03cc235800f01e21a1c03f80e122e20e8c353821506d9007e00d8325020203e400984dd020a03cc235800f01e21b2406b868700fe0db4070401b802603e402691af01ae007c35e86c30d920ed415b804b09ca03cc08a807304220db400d81272881))) (q (q (ReplayFast.packedGroup 5 0x9bc00282210876021c0ed81d912e21fbc390874b01660082011c0010be610b441887f711ce044200dc001000e015421688291fce42a400988310f56006c00b908919461e1c00fc039146a00a485180231455006e00d8001000e015421688291fce009c007861d23b21bec348803b0f0d006e000800700aa10b44148fe7002641bc30e89fe802700040038055085a20a47f3882f0f820c3c342869d210a004c4a086fb0c16186c00b83c1003a00ec298802f0f0e01bc504401380aa000400394570859003e2988a08800f001c02a8191016e285c34e800f007e183c000850b09d5003e4fe8001142e421441d870d0f462872001c0010d0a1a0c50e40018002004c0204001807a03e434e801b0092000400980f5000620f43e080f301ae0b1490085f10b52003a001c03d210a04041148034800300f430780f90d3a1b6437d883b003e00ac06b80010a3e041407989b508d60454691874c800303e441d873b107a1d9c00180d7050e0bf40af80f3000226d408a940b00d2066c051823709ee224200fc01f2122012c01e401f81e620f43b380f905fa035c25582c5002603d200dc03d01f21a7400d860f0df6007c41f85210f56005c40380f2803f0f1c00d8055086a007c2fa803d01f21a7409c8117064a02a4016402b800e00c200fc16d078e4234052801301ae03e407a82c51b3e451c02282de803700e401e801d0056010c087801a801b007c006400b80160032007c00f0019010e056800c807f12a400640398072003201dc123001900de434800c806b4e14006403380760032017d3d7001900ae7fc800c805343cc00640278c4a0032011c603001900762ff800c80230074095400f8072202a006c00d003229ca006c019001e008c281868322fe003454e800f004628dc34e85030d06017c37d8571144214c42dd8a7e801b28dc00780230a061a0c09f8a0f00220b7400683290142291a008ca370046151400786b127b62884008889510360c3c3b284aa804b11ac94c4023804600940388027146e003c52383090052147c53f4029801e15ec09e402780e200940138a370a462a7451082870052283c18f861d146e003c77888fb105100a608a800f061e0c942fd8ef1133220bc15f808d0d160db40218a91275e29fa013c071001e0b74510830f237a20bc3b382af146d009607d805480471444007401d86520032007c01901bd00368818533001a003c071801c801f440c0078533001a007600c8a7e801f0064352920b2176003c437800d0a661c24317852300aa005c53e8a09146210bc0f182e322523d3a007c00d0a66148c001811d00610036011801d001e14cc35287090c5e) (ReplayFast.packedGroup 3 0x289c7fa882f0ece1e74188805500020a1c0028a790b760abc3718a8515420afc019868b000d002653c830f2815001e000933b10621fdc28186830a62005c9448057133d001600a80130002001c02a842d10661c444148fe710621fdc3da87ab061e00141148009006e00d4057800f002e0074385400fa152186c651801f08122962004c24702060b6400086850be6176c4a087011462198c190878b0f121ddc298885d002e46944cf842f02220e846928555040e00244cc40058002001c02a842d10523f9c854801310621fdc3ad8757061e040c34286d7003617cc30785db12820a9432f8023002e003c0428243047e)) (q (ReplayFast.packedGroup 2 0x3436b8009000600ac17e8acb1052001c53c8a85144e28f408a8511004a34f46918df70121001e001802b05fa00240008005001a2b2c4148fe7000e0004002800d0d3a2502004c51f0009001e5638a30800b00140088014800b001451e8a2700023fd44178767000e075c1438008800f001451e8001000a) (ReplayFast.packedGroup 0 0xc80050a4600040028003018e002a001c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28417 : (runProg 6 (evenMask 217) (s28417,get4 s28417 0) p28417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h64 h78 h86 h90 h91 h96 h106 h109 h111 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28417 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R Z4923 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨(R u117 Z2781 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4108 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),(R Z5026 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2150,(R Z5713 u106 106),Z2150,Z2150⟩,⟨(R u57 Z2950 57),Z7189,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4322 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u14 Z1506 14),Z5293,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2359,Z5850,Z2359,Z2359⟩,⟨(R (R Z3235 u47 47) u64 64),Z7468,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4554 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1799,(R Z5409 u90 90),Z1799,Z1799⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6798,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3593,Z7708,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R Z4948 u15 15) u90 90),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u111 Z2021 111),Z5568,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2833 117),Z7072,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,Z4206,Z225,Z225⟩,⟨Z1308,(R Z5055 u15 15),Z1308,Z1308⟩,⟨Z2213,Z5746,Z2213,Z2213⟩,⟨(R u57 Z3014 57),(R (R Z7264 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z493,(R Z4356 u91 91),Z493,Z493⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5318 u90 90) u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6149,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3382,Z7518,Z3382,Z3382⟩⟩,⟨⟨Z732,(R Z4584 u106 106),Z732,Z732⟩,⟨(R u4 Z1838 4),(R (R Z5444 u91 91) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2661 u113 113),Z6839,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3647,(R (R Z7753 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 Z1099 22),(R Z4968 u15 15),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2055,Z5658,Z2055,Z2055⟩,⟨(R Z2883 u64 64),Z7109,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z327,Z4250,Z327,Z327⟩,⟨Z1396,(R Z5225 u106 106),Z1396,Z1396⟩,⟨Z2243,(R Z5773 u106 106),Z2243,Z2243⟩,⟨Z3088,(R (R Z7331 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z561 4),Z4410,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1638 96),(R (R Z5353 u90 90) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2447 111),Z6718,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3458,Z7589,Z3458,Z3458⟩⟩,⟨⟨(R u96 Z792 96),Z4653,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5472 u91 91) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u114 Z2704 114),Z6897,(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3710,Z7797,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4066 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,(R Z5003 u15 15),Z1176,Z1176⟩,⟨Z2079,Z5679,Z2079,Z2079⟩,⟨(R u57 Z2921 57),Z7140,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4286 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1470,Z5261,Z1470,Z1470⟩,⟨Z2278,Z5807,Z2278,Z2278⟩,⟨(R Z3180 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z605 14),Z4512,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1694 65),(R (R Z5378 u90 90) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2487 111),Z6751,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3550,(R (R Z7651 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z917,Z4705,Z917,Z917⟩,⟨Z1957,(R Z5505 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2736 53),Z6967,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z4928 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2001 u47 47),(R Z5546 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2787 117),Z7044,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4112 u15 15),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1242 57),(R Z5038 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2158,Z5718,Z2158,Z2158⟩,⟨(R u121 Z2973 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4327 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u14 Z1510 14),Z5297,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2363 14),Z5864,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7475,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4563 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1815,(R Z5414 u90 90),Z1815,Z1815⟩,⟨Z2623,Z6809,Z2623,Z2623⟩,⟨Z3606,(R (R Z7729 u64 64) u128 128),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R Z4952 u15 15) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,Z5577,Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z7078,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4214 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1314,(R Z5197 u90 90),Z1314,Z1314⟩,⟨(R u111 Z2220 111),Z5750,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3028 121),(R (R Z7282 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4364 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1583 96),(R (R Z5325 u90 90) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2433 111),Z6469,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3413,Z7533,Z3413,Z3413⟩⟩,⟨⟨(R u111 Z740 111),(R Z4588 u106 106),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u68 Z1854 68),(R Z5452 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z6851,Z2666,Z2666⟩,⟨Z3674,(R (R Z7762 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3930,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R Z4976 u15 15),Z1134,Z1134⟩,⟨Z2064,Z5662,Z2064,Z2064⟩,⟨Z2901,Z7114,Z2901,Z2901⟩⟩,⟨⟨Z332,(R Z4258 u90 90),Z332,Z332⟩,⟨Z1409,Z5231,Z1409,Z1409⟩,⟨Z2248,(R Z5782 u106 106),Z2248,Z2248⟩,⟨Z3098,(R (R Z7342 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z574 68),Z4416,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1646 96),(R Z5360 u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2467,Z6727,Z2467,Z2467⟩,⟨Z3488,(R (R Z7604 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z806 u78 78),Z4663,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1931,(R Z5478 u91 91),Z1931,Z1931⟩,⟨Z2709,(R (R Z6916 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3716,Z7819,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4077 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1180,(R Z5009 u15 15),Z1180,Z1180⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4298 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1475,(R Z5268 u106 106),Z1475,Z1475⟩,⟨(R Z2290 u106 106),Z5812,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3184 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z639,Z4526,Z639,Z639⟩,⟨Z1712,(R Z5383 u90 90),Z1712,Z1712⟩,⟨Z2498,Z6768,Z2498,Z2498⟩,⟨Z3568,(R (R Z7672 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z941,Z4717,Z941,Z941⟩,⟨Z1964,(R Z5522 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2744 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z4934 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2007,(R Z5550 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2809 53),Z7057,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4117 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R Z5047 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2162,Z5723,Z2162,Z2162⟩,⟨(R u57 Z3000 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z440,(R Z4334 u91 91),Z440,Z440⟩,⟨(R u22 (R u14 Z1520 14) 22),Z5308,(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,⟨(R u14 Z2367 14),Z5870,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3337,(R (R Z7488 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z668 14),(R Z4573 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u4 Z1825 4),(R Z5420 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z6823,Z2645,Z2645⟩,⟨Z3613,Z7737,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3877,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u86 86),(R (R Z4957 u15 15) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,Z5581,Z2039,Z2039⟩,⟨(R u117 Z2847 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4233,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1346,(R Z5207 u90 90),Z1346,Z1346⟩,⟨(R u111 Z2228 111),(R Z5757 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3052,Z7296,Z3052,Z3052⟩⟩,⟨⟨(R Z545 u91 91),Z4378,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1593,(R (R Z5330 u90 90) u106 106),Z1593,Z1593⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6555,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3424,Z7571,Z3424,Z3424⟩⟩,⟨⟨(R u111 Z747 111),Z4609,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u68 Z1862 68),(R Z5457 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2690 u50 50),Z6874,(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3682,Z7778,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4054 u15 15),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1151,(R (R Z4992 u15 15) u106 106),Z1151,Z1151⟩,⟨Z2068,(R Z5668 u106 106),Z2068,Z2068⟩,⟨Z2908,Z7120,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z339 4),(R Z4270 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1419 u32 32),(R Z5248 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2255,(R Z5786 u106 106),Z2255,Z2255⟩,⟨Z3102,Z7357,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z583 68),(R Z4473 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5366 u90 90),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2476 u47 47),Z6735,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3527,(R (R Z7626 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1945,(R Z5490 u91 91),Z1945,Z1945⟩,⟨(R u53 Z2722 53),Z6928,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3722,Z7833,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4084 u15 15) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1192,(R (R Z5014 u15 15) u106 106),Z1192,Z1192⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5700,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2934 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4306 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1487,(R Z5274 u106 106),Z1487,Z1487⟩,⟨(R Z2294 u106 106),Z5816,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7428,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4538,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u114 Z1744 114),(R Z5388 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6775,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3575,(R (R Z7684 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R Z967 u91 91),Z4725,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,Z5528,Z1969,Z1969⟩,⟨Z2753,(R (R Z7000 u64 64) u128 128),Z2753,Z2753⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z4938 u15 15) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u111 Z2011 111),Z5556,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2819 53),Z7063,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4190 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1299,(R Z5051 u15 15),Z1299,Z1299⟩,⟨Z2198,Z5736,Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z7248,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4344 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1564,(R (R Z5313 u90 90) u91 91),Z1564,Z1564⟩,⟨(R u109 Z2382 109),Z6109,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z672 14),(R Z4578 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u4 Z1833 4),(R Z5427 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z6829,Z2649,Z2649⟩,⟨Z3637,Z7743,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1090 22),(R (R Z4963 u15 15) u91 91),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2047,Z5586,Z2047,Z2047⟩,⟨Z2875,Z7098,Z2875,Z2875⟩⟩,⟨⟨Z310,Z4242,Z310,Z310⟩,⟨Z1358,(R Z5219 u91 91),Z1358,Z1358⟩,⟨(R u111 Z2234 111),(R Z5769 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3075 u64 64),Z7303,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4394,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1633 96),(R Z5336 u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),(R (R Z6669 u64 64) u128 128),(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨Z3441,Z7582,Z3441,Z3441⟩⟩,⟨⟨(R u14 Z771 14),Z4616,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u117 Z1900 117),(R (R Z5464 u91 91) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2697,Z6888,Z2697,Z2697⟩,⟨Z3691,Z7787,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4060 u15 15) u90 90),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1158,(R Z4999 u15 15),Z1158,Z1158⟩,⟨Z2073,Z5673,Z2073,Z2073⟩,⟨(R u57 Z2914 57),Z7131,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4277 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1447,Z5256,Z1447,Z1447⟩,⟨Z2267,Z5798,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7366,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4494,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨(R u111 Z2481 111),Z6742,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3533,Z7639,Z3533,Z3533⟩⟩,⟨⟨(R u22 Z869 22),Z4697,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1949,(R Z5499 u91 91),Z1949,Z1949⟩,⟨(R u53 Z2728 53),Z6940,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3729,(R (R Z7851 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4101 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1213 96),(R (R Z5020 u15 15) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2145,Z5704,Z2145,Z2145⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z7172 u64 64) u128 128),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),Z5281,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5846,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3211,Z7449,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z656 14),Z4546,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1782,(R Z5400 u90 90),Z1782,Z1782⟩,⟨(R u114 Z2602 114),Z6787,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3585,Z7699,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z4925 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z5541,Z1984,Z1984⟩,⟨(R u117 Z2782 117),Z7038,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4109 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1231 u86 86),(R Z5027 u15 15),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2151,(R Z5714 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z7191,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4324 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1507,Z5294,Z1507,Z1507⟩,⟨Z2360,Z5851,Z2360,Z2360⟩,⟨(R Z3237 u47 47),Z7469,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4555 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1808,(R Z5410 u90 90),Z1808,Z1808⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6800,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3594,(R (R Z7722 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R Z4949 u15 15) u90 90),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u111 Z2023 111),Z5569,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2834 117),Z7073,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,Z4209,Z228,Z228⟩,⟨Z1311,(R Z5056 u15 15),Z1311,Z1311⟩,⟨(R Z2214 u47 47),Z5747,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3015 57),Z7273,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4358 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5320 u90 90) u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z6165 u64 64) u128 128),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3385,(R (R Z7521 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z733,(R Z4585 u106 106),Z733,Z733⟩,⟨(R u68 Z1848 68),(R Z5445 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2662 u113 113),Z6843,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3651,Z7755,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 Z1100 22),(R Z4972 u15 15),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2058,Z5659,Z2058,Z2058⟩,⟨Z2892,Z7111,Z2892,Z2892⟩⟩,⟨⟨Z328,(R (R Z4253 u90 90) u91 91),Z328,Z328⟩,⟨Z1397,Z5226,Z1397,Z1397⟩,⟨Z2245,(R Z5779 u106 106),Z2245,Z2245⟩,⟨Z3092,Z7334,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z563 4),Z4412,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1640 96),(R Z5354 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 Z2452 111),Z6722,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3469,(R (R Z7596 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u96 Z794 96),Z4656,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5474 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u114 Z2705 114),(R (R Z6900 u64 64) u128 128),(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3712,Z7798,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4068 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,(R Z5005 u15 15),Z1177,Z1177⟩,⟨Z2080,Z5688,Z2080,Z2080⟩,⟨(R u57 Z2922 57),Z7141,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4288 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1471,Z5263,Z1471,Z1471⟩,⟨Z2285,Z5809,Z2285,Z2285⟩,⟨(R Z3181 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4513 u106 106),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u65 Z1698 65),(R (R Z5379 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2489 111),Z6755,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3563,Z7656,Z3563,Z3563⟩⟩,⟨⟨Z935,Z4706,Z935,Z935⟩,⟨Z1959,(R Z5507 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2737 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z4930 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2002 u47 47),(R Z5547 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2806,Z7048,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4113 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1244 57),(R Z5039 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2159,Z5720,Z2159,Z2159⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7217,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4328 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u22 (R u14 Z1517 14) 22),Z5303,(R u22 (R u14 Z1517 14) 22),(R u22 (R u14 Z1517 14) 22)⟩,⟨(R u14 Z2364 14),Z5865,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3317,(R (R Z7478 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z665 14),(R Z4564 u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1816,(R Z5416 u90 90),Z1816,Z1816⟩,⟨Z2634,Z6812,Z2634,Z2634⟩,⟨Z3609,Z7733,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z4954 u15 15) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,Z5578,Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4216 u106 106),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1342,(R Z5201 u90 90),Z1342,Z1342⟩,⟨(R u111 Z2221 111),Z5751,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3036 121),Z7283,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z541,(R Z4366 u91 91),Z541,Z541⟩,⟨(R u96 Z1587 96),(R (R Z5326 u90 90) u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u111 Z2434 111),Z6471,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3417,(R (R Z7538 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u111 Z741 111),Z4595,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u68 Z1857 68),(R Z5453 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R (R Z6855 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3675,(R (R Z7765 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3934 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z4977 u15 15),Z1135,Z1135⟩,⟨Z2065,(R Z5663 u106 106),Z2065,Z2065⟩,⟨Z2904,(R (R Z7117 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z333,(R Z4260 u90 90),Z333,Z333⟩,⟨Z1410,Z5232,Z1410,Z1410⟩,⟨Z2249,(R Z5783 u106 106),Z2249,Z2249⟩,⟨(R Z3099 u128 128),Z7349,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4417,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),(R Z5361 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2469,(R (R Z6730 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3498,Z7613,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),Z4664,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z5479 u91 91),Z1937,Z1937⟩,⟨Z2710,Z6919,Z2710,Z2710⟩,⟨Z3718,(R (R Z7822 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4080 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,(R Z5010 u15 15),Z1181,Z1181⟩,⟨(R u57 Z2086 57),Z5692,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4302 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1476,(R Z5270 u106 106),Z1476,Z1476⟩,⟨(R Z2291 u106 106),Z5813,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3203,Z7411,Z3203,Z3203⟩⟩,⟨⟨(R u109 Z641 109),Z4528,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1734,(R Z5385 u90 90),Z1734,Z1734⟩,⟨(R Z2506 u128 128),Z6769,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3569,(R (R Z7677 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨Z956,Z4718,Z956,Z956⟩,⟨Z1965,Z5523,Z1965,Z1965⟩,⟨(R u117 Z2745 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z4935 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u111 Z2008 111),Z5552,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2810 53),Z7058,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4118 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R Z5048 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z7238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4335 u91 91),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u96 Z1530 96),Z5309,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2368 14),Z5871,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3341,(R (R Z7500 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z669 14),(R Z4574 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1827 4),(R (R Z5421 u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,Z6824,Z2646,Z2646⟩,⟨Z3620,Z7739,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3878,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1082 22),(R (R Z4959 u15 15) u91 91),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2041,Z5582,Z2041,Z2041⟩,⟨(R u117 Z2848 117),Z7095,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4235,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1347,(R Z5208 u91 91),Z1347,Z1347⟩,⟨Z2230,(R Z5758 u106 106),Z2230,Z2230⟩,⟨Z3072,Z7297,Z3072,Z3072⟩⟩,⟨⟨Z546,(R Z4381 u106 106),Z546,Z546⟩,⟨Z1594,(R Z5331 u90 90),Z1594,Z1594⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z6565 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3425,Z7574,Z3425,Z3425⟩⟩,⟨⟨(R u111 Z750 111),Z4610,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u68 Z1863 68),(R Z5460 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2692 u50 50),(R (R Z6877 u64 64) u128 128),(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3683,(R (R Z7781 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4056 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1152,(R Z4993 u15 15),Z1152,Z1152⟩,⟨Z2070,(R Z5669 u106 106),Z2070,Z2070⟩,⟨(R Z2909 u128 128),Z7123,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4271 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1438 96),Z5249,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2256,(R Z5787 u106 106),Z2256,Z2256⟩,⟨(R Z3103 u128 128),Z7358,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4474 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5368 u90 90),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6736,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3528,(R (R Z7629 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),Z4670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1946,(R Z5491 u91 91),Z1946,Z1946⟩,⟨(R u53 Z2724 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,(R (R Z7836 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4085 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u22 Z1195 22),(R (R Z5017 u15 15) u106 106),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5701,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2937 121),Z7163,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4308 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1495 u125 125),(R Z5275 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5843,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z653 14),Z4541,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u114 Z1750 114),(R Z5389 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2598 114),(R (R Z6778 u64 64) u128 128),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3577,(R (R Z7687 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R Z968 u91 91),Z4726,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1970,Z5531,Z1970,Z1970⟩,⟨(R u53 Z2755 53),Z7005,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R (R Z4941 u15 15) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u111 Z2012 111),Z5557,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2820 53),Z7064,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4194 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1300,(R Z5052 u15 15),Z1300,Z1300⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨(R u57 Z3011 57),Z7253,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4349 u91 91),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1566,(R (R Z5315 u90 90) u91 91),Z1566,Z1566⟩,⟨Z2388,Z6119,Z2388,Z2388⟩,⟨Z3355,Z7508,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z675 14),(R Z4579 u106 106),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u4 Z1834 4),(R Z5428 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6833,Z2658,Z2658⟩,⟨Z3639,Z7744,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3882,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1092 22),(R (R Z4964 u15 15) u91 91),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2050,(R Z5653 u106 106),Z2050,Z2050⟩,⟨Z2878,(R (R Z7106 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z315,Z4244,Z315,Z315⟩,⟨Z1363,(R Z5220 u91 91),Z1363,Z1363⟩,⟨Z2235,(R Z5770 u106 106),Z2235,Z2235⟩,⟨Z3076,(R (R Z7306 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z555 4),Z4396,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1634 96),(R Z5338 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2443 109) 111),(R (R Z6685 u64 64) u128 128),(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3452,Z7583,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z773 14),Z4617,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u117 Z1903 117),(R (R Z5466 u91 91) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,Z6889,Z2698,Z2698⟩,⟨Z3692,(R (R Z7790 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4062 u15 15) u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1161,(R Z5000 u15 15),Z1161,Z1161⟩,⟨Z2076,Z5676,Z2076,Z2076⟩,⟨(R u57 Z2917 57),Z7132,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4278 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1450,Z5257,Z1450,Z1450⟩,⟨Z2268,Z5799,Z2268,Z2268⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7369 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4498,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R Z5372 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2482 111),Z6743,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3540,(R (R Z7642 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u22 Z875 22),Z4698,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1950,(R Z5501 u91 91),Z1950,Z1950⟩,⟨(R u53 Z2729 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4104 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1216 96),(R Z5022 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2147,Z5706,Z2147,Z2147⟩,⟨Z2946,Z7175,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u125 125),Z5282,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5847,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7452 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4548,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1787,(R Z5401 u90 90),Z1787,Z1787⟩,⟨(R u114 Z2606 114),Z6789,(R u114 Z2606 114),(R u114 Z2606 114)⟩,⟨Z3586,Z7700,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,Z5537,Z1974,Z1974⟩,⟨(R u53 (R u22 Z2762 22) 53),(R (R Z7026 u64 64) u128 128),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R Z4926 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1990,(R Z5542 u106 106),Z1990,Z1990⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7040,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4110 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,(R Z5028 u15 15),Z1235,Z1235⟩,⟨Z2154,(R Z5715 u106 106),Z2154,Z2154⟩,⟨(R u57 Z2953 57),Z7193,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4325 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u22 (R u14 Z1508 14) 22),Z5295,(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,⟨(R u14 Z2361 14),Z5852,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u111 Z3256 111),(R (R Z7473 u64 64) u128 128),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4561 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1813,(R Z5411 u90 90),Z1813,Z1813⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R Z6805 u64 64) u128 128),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3595,Z7723,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R Z4950 u15 15) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2026,Z5570,Z2026,Z2026⟩,⟨(R u117 Z2835 117),Z7076,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u22 (R u14 Z248 14) 22),Z4210,(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,⟨Z1312,(R Z5194 u90 90),Z1312,Z1312⟩,⟨(R Z2215 u47 47),Z5748,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3026 121),(R (R Z7277 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4361 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1581 96),(R (R Z5322 u90 90) u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2431 109) 111),(R (R Z6345 u64 64) u128 128),(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨Z3386,Z7522,Z3386,Z3386⟩⟩,⟨⟨(R u111 Z735 111),(R Z4586 u106 106),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u68 Z1851 68),(R Z5447 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2663 u113 113),Z6844,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3671,(R (R Z7758 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3910 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 Z1101 22),(R Z4974 u15 15),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2059,Z5660,Z2059,Z2059⟩,⟨Z2895,Z7112,Z2895,Z2895⟩⟩,⟨⟨Z329,(R (R Z4254 u90 90) u91 91),Z329,Z329⟩,⟨Z1398,Z5228,Z1398,Z1398⟩,⟨Z2246,(R Z5780 u106 106),Z2246,Z2246⟩,⟨Z3093,Z7338,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z564 4),Z4413,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1643 96),(R Z5358 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩,⟨Z3471,Z7599,Z3471,Z3471⟩⟩,⟨⟨(R u96 Z803 96),Z4658,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5476 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u114 Z2706 114),Z6907,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3713,(R (R Z7802 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4073 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R Z5007 u15 15),Z1178,Z1178⟩,⟨Z2081,Z5689,Z2081,Z2081⟩,⟨(R u57 Z2926 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4294 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1472,Z5265,Z1472,Z1472⟩,⟨Z2287,Z5810,Z2287,Z2287⟩,⟨(R Z3182 u64 64),(R (R Z7394 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4514 u106 106),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u65 Z1700 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R (R Z6763 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3564,(R (R Z7659 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z938,Z4713,Z938,Z938⟩,⟨Z1961,(R Z5508 u91 91),Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z6976,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z4932 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2004,(R Z5548 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2807 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4114 u15 15),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u57 Z1248 57),(R Z5040 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,Z5721,Z2160,Z2160⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7221,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4329 u91 91) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u22 Z1518 22),Z5305,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2365,Z5868,Z2365,Z2365⟩,⟨Z3331,(R (R Z7482 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z666 14),(R Z4569 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1817,(R Z5417 u90 90),Z1817,Z1817⟩,⟨Z2635,(R (R Z6817 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3610,Z7734,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4955 u15 15) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2036,Z5579,Z2036,Z2036⟩,⟨(R u117 Z2845 117),Z7083,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4225,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1343,(R Z5204 u90 90),Z1343,Z1343⟩,⟨(R u111 Z2222 111),Z5752,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3037 121),(R (R Z7286 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4368 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1588 96),(R Z5328 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2436 111),Z6501,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3420,(R (R Z7556 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u111 Z744 111),Z4596,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u68 Z1859 68),(R (R Z5454 u91 91) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,(R (R Z6868 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3677,(R (R Z7768 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3963,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R Z4978 u15 15),Z1137,Z1137⟩,⟨Z2066,(R Z5665 u106 106),Z2066,Z2066⟩,⟨(R Z2906 u128 128),Z7118,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z334,(R Z4265 u90 90),Z334,Z334⟩,⟨(R Z1415 u32 32),Z5233,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2253,(R Z5784 u106 106),Z2253,Z2253⟩,⟨(R Z3100 u128 128),(R (R Z7352 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4418,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1653 96),(R Z5362 u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2472,Z6732,Z2472,Z2472⟩,⟨Z3501,(R (R Z7617 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),Z4665,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1942,(R Z5480 u91 91),Z1942,Z1942⟩,⟨Z2717,Z6923,Z2717,Z2717⟩,⟨Z3719,(R (R Z7826 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4081 u15 15) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z5011 u15 15),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z5698,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2930 121),Z7158,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4303 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1479,(R Z5272 u106 106),Z1479,Z1479⟩,⟨(R Z2292 u106 106),Z5814,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3204,Z7414,Z3204,Z3204⟩⟩,⟨⟨(R u109 Z644 109),Z4533,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1735 u50 50),(R Z5386 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6773,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3570,Z7678,Z3570,Z3570⟩⟩,⟨⟨(R Z964 u91 91),Z4721,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1966,Z5525,Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z6992,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4936 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2009,Z5554,Z2009,Z2009⟩,⟨(R u53 Z2817 53),Z7059,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4120 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5049 u15 15),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2191,Z5734,Z2191,Z2191⟩,⟨(R u57 Z3002 57),Z7242,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4341 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5311,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u109 Z2376 109),Z5872,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z670 14),(R Z4576 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u4 Z1828 4),(R Z5422 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,Z6825,Z2647,Z2647⟩,⟨Z3632,(R (R Z7740 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3879,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1087 22),(R (R Z4961 u15 15) u91 91),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2044,Z5583,Z2044,Z2044⟩,⟨Z2857,Z7096,Z2857,Z2857⟩⟩,⟨⟨Z304,Z4237,Z304,Z304⟩,⟨Z1349,(R Z5210 u91 91),Z1349,Z1349⟩,⟨(R u111 Z2232 111),(R Z5759 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3073 u64 64),Z7298,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4382 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1599,(R Z5333 u90 90),Z1599,Z1599⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6581,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3427,(R (R Z7577 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z752,Z4611,Z752,Z752⟩,⟨(R u68 Z1864 68),(R Z5461 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2693 114),(R (R Z6880 u64 64) u128 128),(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3684,Z7783,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4057 u15 15) u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1155,(R Z4995 u15 15),Z1155,Z1155⟩,⟨Z2071,(R Z5670 u106 106),Z2071,Z2071⟩,⟨(R Z2910 u128 128),Z7124,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4273 u90 90) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1439 96),Z5251,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2264,(R Z5788 u106 106),Z2264,Z2264⟩,⟨(R Z3104 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4477,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5369 u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6737,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3530,Z7633,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),Z4672,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1947,(R Z5492 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2725 53),Z6933,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,(R (R Z7839 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4088 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u22 Z1198 22),(R (R Z5018 u15 15) u106 106),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2137,Z5702,Z2137,Z2137⟩,⟨(R u121 Z2938 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4309 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u125 125),(R Z5276 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5844,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7443 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4542,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1760 u106 106),(R Z5398 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 Z2599 114),Z6782,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3581,Z7688,Z3581,Z3581⟩⟩,⟨⟨(R Z969 u91 91),Z4728,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,(R Z5532 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2756 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4942 u15 15) u90 90) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u111 Z2014 111),Z5558,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2821 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4197,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1302,(R Z5053 u15 15),Z1302,Z1302⟩,⟨(R Z2210 u47 47),Z5743,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3012 57),(R (R Z7256 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4350 u91 91),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1568,(R (R Z5316 u90 90) u91 91),Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),Z6121,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3357,(R (R Z7511 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z677 14),(R Z4581 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u4 Z1836 4),(R Z5430 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z6835,Z2659,Z2659⟩,⟨Z3641,(R (R Z7747 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1093 22),(R (R Z4965 u15 15) u91 91),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2052,Z5654,Z2052,Z2052⟩,⟨(R Z2880 u64 64),Z7107,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z317,Z4245,Z317,Z317⟩,⟨Z1367,Z5223,Z1367,Z1367⟩,⟨Z2239,(R Z5771 u106 106),Z2239,Z2239⟩,⟨Z3086,Z7310,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z557 4),Z4402,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1635 96),(R Z5339 u90 90),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 Z2445 111),(R (R Z6697 u64 64) u128 128),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3455,(R (R Z7587 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4619,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5469 u91 91) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2700,Z6892,Z2700,Z2700⟩,⟨Z3707,(R (R Z7793 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4063 u15 15) u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1165,(R Z5001 u15 15),Z1165,Z1165⟩,⟨Z2077,Z5677,Z2077,Z2077⟩,⟨(R u57 Z2918 57),Z7133,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4279 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1453,(R Z5258 u106 106),Z1453,Z1453⟩,⟨Z2274,Z5800,Z2274,Z2274⟩,⟨Z3158,(R (R Z7382 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z595,Z4506,Z595,Z595⟩,⟨(R u1 Z1666 1),(R (R Z5373 u90 90) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2484 111),Z6744,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3545,Z7643,Z3545,Z3545⟩⟩,⟨⟨(R Z888 u50 50),Z4701,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1952,(R Z5503 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2732 53),Z6953,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4105 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1217 96),(R Z5024 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2148,(R Z5708 u106 106),Z2148,Z2148⟩,⟨(R u57 Z2947 57),Z7179,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨(R (R u109 Z2346 109) u125 125),Z5848,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3233 u64 64),Z7457,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4550,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1788,(R Z5402 u90 90),Z1788,Z1788⟩,⟨(R u114 (R Z2607 u113 113) 114),(R (R Z6792 u64 64) u128 128),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3589,(R (R Z7704 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4921 u15 15) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,Z5538,Z1975,Z1975⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z7030 u64 64) u128 128),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z4927 u15 15) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1998 u47 47),(R Z5544 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7042,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4111 u15 15),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1239 57),(R Z5037 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2157,(R Z5716 u106 106),Z2157,Z2157⟩,⟨(R u57 Z2956 57),Z7197,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4326 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u22 Z1509 22),Z5296,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2362,Z5863,Z2362,Z2362⟩,⟨(R u111 Z3257 111),Z7474,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4562 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1814,(R Z5413 u90 90),Z1814,Z1814⟩,⟨Z2613,Z6808,Z2613,Z2613⟩,⟨Z3596,(R (R Z7726 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R Z4951 u15 15) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z5571,Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z7077,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4213 u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1313,(R Z5196 u90 90),Z1313,Z1313⟩,⟨(R u111 Z2216 111),Z5749,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3027 121),Z7279,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z517,(R Z4362 u91 91),Z517,Z517⟩,⟨(R u96 Z1582 96),(R (R Z5323 u90 90) u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u111 Z2432 111),Z6413,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3388,(R (R Z7530 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u111 Z738 111),(R Z4587 u106 106),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u68 Z1853 68),(R Z5450 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2665 u113 113),(R (R Z6847 u64 64) u128 128),(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3672,Z7759,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3914 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R Z4975 u15 15),Z1129,Z1129⟩,⟨Z2061,Z5661,Z2061,Z2061⟩,⟨Z2897,Z7113,Z2897,Z2897⟩⟩,⟨⟨Z330,(R Z4257 u90 90),Z330,Z330⟩,⟨Z1403,Z5230,Z1403,Z1403⟩,⟨Z2247,(R Z5781 u106 106),Z2247,Z2247⟩,⟨Z3094,Z7339,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z566 4),Z4414,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1644 96),(R Z5359 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2465,Z6726,Z2465,Z2465⟩,⟨Z3472,Z7601,Z3472,Z3472⟩⟩,⟨⟨(R u96 Z804 96),Z4662,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1924,(R Z5477 u91 91),Z1924,Z1924⟩,⟨(R u114 Z2707 114),Z6910,(R u114 Z2707 114),(R u114 Z2707 114)⟩,⟨Z3715,(R (R Z7814 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4076 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1179,(R Z5008 u15 15),Z1179,Z1179⟩,⟨Z2082,Z5690,Z2082,Z2082⟩,⟨(R u57 Z2927 57),Z7148,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4297 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1473,Z5266,Z1473,Z1473⟩,⟨(R Z2289 u106 106),Z5811,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3183,(R (R Z7397 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z637,Z4520,Z637,Z637⟩,⟨(R Z1706 u113 113),(R (R Z5381 u90 90) u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2495,Z6764,Z2495,Z2495⟩,⟨Z3566,Z7661,Z3566,Z3566⟩⟩,⟨⟨Z940,Z4714,Z940,Z940⟩,⟨Z1963,Z5521,Z1963,Z1963⟩,⟨(R u117 Z2741 117),Z6978,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z4933 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 Z2005 111),(R Z5549 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2808 53),Z7053,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4116 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1250 57),(R Z5041 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2161,Z5722,Z2161,Z2161⟩,⟨Z2999,(R (R Z7226 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z436,(R (R Z4330 u91 91) u106 106),Z436,Z436⟩,⟨(R u14 Z1519 14),Z5307,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2366 14),Z5869,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3335,(R (R Z7485 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u14 Z667 14),(R Z4570 u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u4 Z1822 4),(R Z5419 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6820,Z2639,Z2639⟩,⟨Z3611,Z7735,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u117 Z1069 117),(R (R (R Z4956 u15 15) u91 91) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,Z5580,Z2038,Z2038⟩,⟨(R u117 Z2846 117),Z7085,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z281,Z4228,Z281,Z281⟩,⟨Z1344,(R Z5206 u90 90),Z1344,Z1344⟩,⟨Z2224,(R Z5754 u106 106),Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R (R Z7289 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4373,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1589 96),(R Z5329 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2437 111),Z6553,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3422,(R (R Z7563 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u111 Z746 111),Z4601,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u68 Z1860 68),(R Z5455 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2689 u50 50),(R (R Z6873 u64 64) u128 128),(R Z2689 u50 50),(R Z2689 u50 50)⟩,⟨Z3680,Z7777,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3966,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R Z4991 u15 15),Z1146,Z1146⟩,⟨Z2067,(R Z5667 u106 106),Z2067,Z2067⟩,⟨(R Z2907 u128 128),Z7119,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4269 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1418,Z5247,Z1418,Z1418⟩,⟨Z2254,(R Z5785 u106 106),Z2254,Z2254⟩,⟨(R Z3101 u128 128),Z7356,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4469,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5364 u90 90),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6733,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3503,(R (R Z7622 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1943,(R Z5489 u91 91),Z1943,Z1943⟩,⟨(R u53 Z2721 53),Z6927,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3721,(R (R Z7829 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4082 u15 15) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u22 Z1186 22),(R (R Z5012 u15 15) u106 106),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5699,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2933 121),Z7159,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4305 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1481,(R Z5273 u106 106),Z1481,Z1481⟩,⟨Z2293,Z5815,Z2293,Z2293⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z645 109),Z4537,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1736 u50 50),(R Z5387 u90 90),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6774,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3574,(R (R Z7681 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z966,Z4722,Z966,Z966⟩,⟨Z1968,Z5527,Z1968,Z1968⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6997,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4937 u15 15) u90 90) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,Z5555,Z2010,Z2010⟩,⟨(R u53 Z2818 53),Z7062,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4189 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1291,(R Z5050 u15 15),Z1291,Z1291⟩,⟨Z2193,Z5735,Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z464,(R Z4343 u91 91),Z464,Z464⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u109 Z2377 109),Z6101,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3352,Z7502,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z671 14),(R Z4577 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u4 Z1831 4),(R Z5424 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R (R Z6828 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3633,Z7742,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3880,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1088 22),(R (R Z4962 u15 15) u91 91),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2045,Z5585,Z2045,Z2045⟩,⟨Z2859,Z7097,Z2859,Z2859⟩⟩,⟨⟨(R Z306 u15 15),Z4238,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1355,(R Z5215 u91 91),Z1355,Z1355⟩,⟨(R u111 Z2233 111),(R Z5760 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3074 u64 64),Z7301,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4386,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1605 u91 91),(R Z5335 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z6597 u64 64) u128 128),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3428,Z7578,Z3428,Z3428⟩⟩,⟨⟨Z758,Z4613,Z758,Z758⟩,⟨(R u53 Z1874 53),(R Z5462 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2694 114),(R (R Z6883 u64 64) u128 128),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3686,(R (R Z7786 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4058 u15 15) u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1156,(R Z4998 u15 15),Z1156,Z1156⟩,⟨Z2072,(R Z5671 u106 106),Z2072,Z2072⟩,⟨(R Z2911 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4274 u90 90) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5253,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2266,Z5797,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7365,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4493,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5370 u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6738,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3531,Z7638,Z3531,Z3531⟩⟩,⟨⟨Z864,Z4693,Z864,Z864⟩,⟨Z1948,(R Z5493 u91 91),Z1948,Z1948⟩,⟨(R u53 Z2726 53),Z6934,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3727,(R (R Z7845 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4096 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),(R (R Z5019 u15 15) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2140,Z5703,Z2140,Z2140⟩,⟨(R u121 Z2944 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4310 u90 90),Z387,Z387⟩,⟨(R Z1497 u125 125),Z5278,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5845,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3209 u125 125),Z7447,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u14 Z655 14),Z4545,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1765,(R Z5399 u90 90),Z1765,Z1765⟩,⟨(R u114 Z2601 114),Z6783,(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3583,(R (R Z7696 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z970,Z4729,Z970,Z970⟩,⟨Z1972,Z5533,Z1972,Z1972⟩,⟨(R u53 (R u22 Z2757 22) 53),(R (R Z7015 u64 64) u128 128),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4945 u15 15) u90 90),Z1023,Z1023⟩,⟨(R u111 Z2020 111),Z5567,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2822 53),Z7071,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4205,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,(R Z5054 u15 15),Z1305,Z1305⟩,⟨(R Z2212 u47 47),Z5745,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),Z7259,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4354 u91 91),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1571,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6133,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z678 14),(R Z4582 u106 106),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u4 Z1837 4),(R Z5443 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2660 u113 113),(R (R Z6838 u64 64) u128 128),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3642,Z7750,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1098 22),(R Z4967 u15 15),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2053,Z5656,Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z7108,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z321,Z4246,Z321,Z321⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨Z2242,(R Z5772 u106 106),Z2242,Z2242⟩,⟨Z3087,Z7323,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z560 4),Z4406,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1637 96),(R Z5352 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 Z2446 111),Z6716,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3456,Z7588,Z3456,Z3456⟩⟩,⟨⟨(R u96 Z790 96),Z4620,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u117 Z1907 117),(R (R Z5471 u91 91) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u114 Z2703 114),Z6896,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3708,(R (R Z7796 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4064 u15 15) u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1167,(R (R Z5002 u15 15) u106 106),Z1167,Z1167⟩,⟨Z2078,Z5678,Z2078,Z2078⟩,⟨(R u57 Z2920 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4285 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1469,Z5259,Z1469,Z1469⟩,⟨Z2276,Z5801,Z2276,Z2276⟩,⟨(R Z3179 u64 64),Z7384,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2485 111),(R (R Z6747 u64 64) u128 128),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3548,Z7644,Z3548,Z3548⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4702,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1954,(R Z5504 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2735 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4106 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R Z5025 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2149,(R Z5710 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2949 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4321 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u22 Z1505 22),Z5284,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2348,Z5849,Z2348,Z2348⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7460 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z659 14),Z4552,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1789,(R Z5408 u90 90),Z1789,Z1789⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6796,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3591,Z7707,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4922 u15 15) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,Z5539,Z1976,Z1976⟩,⟨(R u117 (R u114 Z2780 114) 117),(R (R Z7033 u64 64) u128 128),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28417 ok28417)
