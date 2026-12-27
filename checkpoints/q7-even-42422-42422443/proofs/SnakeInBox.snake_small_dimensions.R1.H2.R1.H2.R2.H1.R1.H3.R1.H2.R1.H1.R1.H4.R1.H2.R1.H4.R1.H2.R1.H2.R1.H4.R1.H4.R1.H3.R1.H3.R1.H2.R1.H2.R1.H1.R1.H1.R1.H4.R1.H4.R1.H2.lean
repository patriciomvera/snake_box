import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s41916 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1040507) (lf 7969822183543728963604) (lf 90117)) (node (lf 11476967587) (lf 10604306552) (lf 11476967587) (lf 11476967587)) (node (lf 4228358177) (lf 126454441377894) (lf 4228358177) (lf 4228358177)) (node (lf 14698602655) (lf 9372026979807314968678) (lf 14698602655) (lf 14698602655))) (node (node (lf 1646737) (lf 3195157) (lf 7674674284960909033504) (lf 1646737)) (node (lf 11879620749) (lf 102263507845178) (lf 11879620749) (lf 11879620749)) (node (lf 13490512069) (lf 1135006070466347060) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 828747000475746330) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3422773267) (lf 3293511) (lf 7674674293757002055728) (lf 3422773267)) (node (lf 93091568025198314593337380) (lf 1144031962022789206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448519) (lf 9371873833230728282170) (lf 14027448519) (lf 14027448519)) (node (lf 9224444023323630321834) (lf 1022438074040942648) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10671579275) (lf 3359091) (lf 1153030369009254462) (lf 10671579275)) (node (lf 101717107974313) (lf 927840489888661556) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441748119) (lf 8486466157483194499150) (lf 119311441748119) (lf 119311441748119)) (node (lf 958515) (lf 8117414146134136815628) (lf 958515) (lf 958515)))) (node (node (node (lf 1138823) (lf 9445872513900345131228) (lf 8117504222524730900500) (lf 1138823)) (node (lf 15369412773) (lf 981883683873701940) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 9297978767246163886132) (lf 13624713411) (lf 13624713411)) (node (lf 1712289) (lf 1022408384273760268) (lf 1712289) (lf 1712289))) (node (node (lf 11476787339) (lf 3277089) (lf 8560172043696106668064) (lf 11476787339)) (node (lf 7449485351) (lf 981896878013235276) (lf 7449485351) (lf 7449485351)) (node (lf 6107521035) (lf 918834387595395126) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227529) (lf 1022435873407041568) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 810731505810817156) (lf 3424597) (lf 1153029268558086192) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 1144034161046044762) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901283135817486237712) (lf 1026922977675739194) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2072813) (lf 140750105632828) (lf 2072813) (lf 2072813))) (node (node (lf 14832328853) (lf 3391869) (lf 8560280149878373056580) (lf 14832328853)) (node (lf 94905178124558541550600218) (lf 100066162311222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 9371981930616901648462) (lf 5973401625) (lf 5973401625)) (node (lf 2023635) (lf 7969669057857863204878) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1220741) (lf 17249067261) (lf 8560117995003019984918) (lf 1220741)) (node (lf 3288670247) (lf 1144013270325116980) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878448541828) (lf 8855355988668131672116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 1022407284896333838) (lf 811043) (lf 811043))) (node (node (lf 9961593089371192508422) (lf 3162419) (lf 1153022670682914852) (lf 9961593089371192508422)) (node (lf 925745) (lf 981897974504865797) (lf 925745) (lf 925745)) (node (lf 59928820162629) (lf 8412697182392592056374) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 1022424878693253158) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7896026205551489900678) (lf 3490139) (lf 7674701319752812838968) (lf 7896026205551489900678)) (node (lf 93696104730989123407757334) (lf 1080990361923141637) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712787) (lf 9298086866831360507980) (lf 712787) (lf 712787)) (node (lf 17114718439) (lf 1044959921408114758) (lf 17114718439) (lf 17114718439))) (node (node (lf 990895282853200020) (lf 126452897726469) (lf 1153049062720471132) (lf 990895282853200020)) (node (lf 1423205656064114740) (lf 1026932875830526028) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14832853203) (lf 1035945570093285462) (lf 14832853203) (lf 14832853203)) (node (lf 958565) (lf 1153018271159943182) (lf 958565) (lf 958565)))) (node (node (node (lf 598033) (lf 3211529) (lf 1153035864151556122) (lf 598033)) (node (lf 12416589993) (lf 1135007170581987382) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 8486484157588052852788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 1022413882368851988) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5436088337) (lf 3473723) (lf 8560081975002093977638) (lf 5436088337)) (node (lf 12148170915) (lf 981902375437156438) (lf 12148170915) (lf 12148170915)) (node (lf 8707800064226900869260) (lf 9372080996614564446262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007659) (lf 1130524464560963632) (lf 1007659) (lf 1007659))) (node (node (lf 14563877015) (lf 3178857) (lf 7969849227131725791292) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 1144046255808168048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241853461) (lf 8855464088253328293964) (lf 6241853461) (lf 6241853461)) (node (lf 132507191877809) (lf 140753059471464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 105014031999119) (lf 113260301967438) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 1035945572643422294) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 9371981937213971415130) (lf 16980353229) (lf 16980353229)) (node (lf 7986798647) (lf 7674566191972782178324) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 155655) (lf 2089211) (lf 7010609506107596963860) (lf 155655)) (node (lf 8338730055520019054755) (lf 138549069406332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 1135039058096914544) (lf 4094107697) (lf 4094107697)) (node (lf 14430101663) (lf 1135039055815180400) (lf 14430101663) (lf 14430101663))) (node (node (lf 7379454317793767374980) (lf 3326229) (lf 1153022670414479392) (lf 7379454317793767374980)) (node (lf 15906250893) (lf 1135009369000722439) (lf 15906250893) (lf 15906250893)) (node (lf 14027399365) (lf 8043618185729653817398) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 1022438072027676698) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 3440973) (lf 1153022671488221232) (lf 14161191059)) (node (lf 101716973740197) (lf 1026940570868416602) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967695) (lf 8855401027962940342330) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 140752723574840) (lf 7584194637) (lf 7584194637))) (node (node (lf 14698111123) (lf 3506547) (lf 8560280146579838173246) (lf 14698111123)) (node (lf 101717040857240) (lf 1035926880945750068) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804250415303) (lf 9371909873022863589454) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 1153029266142167052) (lf 974899) (lf 974899)))) (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 1153042460818767892) (lf 1204363)) (node (lf 6912548903) (lf 1035926879402246196) (lf 6912548903) (lf 6912548903)) (node (lf 14161633475) (lf 7896044232040197341236) (lf 14161633475) (lf 14161633475)) (node (lf 14832836769) (lf 846753702403866636) (lf 14832836769) (lf 14832836769))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 8117540257918819696672) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 1080976069681348684) (lf 4228177935) (lf 4228177935)) (node (lf 13758980235) (lf 8412643139197063512118) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 1022408385884373028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84023517546404981246148614) (lf 3359063) (lf 8560262124484747264048) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 1035953267681312868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448525) (lf 9298194943326812946490) (lf 14027448525) (lf 14027448525)) (node (lf 8523751535) (lf 1022424880303865918) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805747853) (lf 3506557) (lf 1153040265150922822) (lf 10805747853)) (node (lf 105015911276699) (lf 927843788423544890) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495359512) (lf 1135020364117508174) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1859795) (lf 6789122473134578204686) (lf 1859795) (lf 1859795)))) (node (node (node (lf 122887) (lf 3162371) (lf 7969885235038023893014) (lf 122887)) (node (lf 3825541157) (lf 918834388467810358) (lf 3825541157) (lf 3825541157)) (node (lf 56630151028807) (lf 7896134304032744914996) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 846754801915494414) (lf 1859747) (lf 1859747))) (node (node (lf 927820697673220230) (lf 3473717) (lf 8117423166527531106340) (lf 927820697673220230)) (node (lf 16174686353) (lf 1026933973798649934) (lf 16174686353) (lf 16174686353)) (node (lf 51132458639373) (lf 9298140897932261146678) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992018976014504) (lf 1022438072832983078) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214797335) (lf 3514795) (lf 1153025970560024632) (lf 2214797335)) (node (lf 105015777091751) (lf 126452897874022) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 8486466156383682871372) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 1022438075651555408) (lf 1974385) (lf 1974385))) (node (node (lf 88521357615255) (lf 138547525812229) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548475) (lf 1135019266887614540) (lf 1548475) (lf 1548475)) (node (lf 1810525) (lf 9372026971011221946454) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 1153024868229808142) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 79791760605869320014184452) (lf 3326217) (lf 7305649331493499338784) (lf 79791760605869320014184452)) (node (lf 483371) (lf 918836587491065914) (lf 483371) (lf 483371)) (node (lf 8486466157489704943750) (lf 9371927873127721943092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 1022435872601735188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456911) (lf 3375425) (lf 8560136018197622521894) (lf 11879456911)) (node (lf 12282388627) (lf 1026938369496236039) (lf 12282388627) (lf 12282388627)) (node (lf 1695823) (lf 8412634134196832010298) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 140749300523056) (lf 1941731) (lf 1941731))) (node (node (lf 12416458905) (lf 3342697) (lf 8117450201319434911804) (lf 12416458905)) (node (lf 3825655861) (lf 138547525812344) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711205956) (lf 8855473095452583051340) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 141303419314353) (lf 7674512144379207122956) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7010483411371519295630) (lf 119857371365381) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 1144031963700510806) (lf 8523341883) (lf 8523341883)) (node (lf 1794263) (lf 1135026961187274842) (lf 1794263) (lf 1794263)) (node (lf 17114783927) (lf 7231862348601457147924) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 548875) (lf 68726792364093) (lf 8117414150532183326740) (lf 548875)) (node (lf 10773348921001831055364) (lf 819754097153851444) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441185969646010416) (lf 1144052854421438588) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1810649) (lf 138001326563388) (lf 1810649) (lf 1810649))) (node (node (lf 2885787659) (lf 3277079) (lf 8560136014899087638560) (lf 2885787659)) (node (lf 1062946280492531852) (lf 1144016568389681159) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15638077641) (lf 9297996782744185028662) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 828750299010629664) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3440975) (lf 8560136023695180660784) (lf 12013756563)) (node (lf 103916265447573) (lf 1080983766262743130) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 8412697184591615311930) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 1022424880169648188) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073901723) (lf 3408249) (lf 8560181070686570725444) (lf 120409073901723)) (node (lf 1531963) (lf 1144013272002838580) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 981897976518230094) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 1153049057351761932) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597587) (lf 1720444884832141374) (lf 1153012774138593302) (lf 1597587)) (node (lf 127005875298467) (lf 98964972961844) (lf 127005875298467) (lf 127005875298467)) (node (lf 6778593349) (lf 8855274923874838855732) (lf 6778593349) (lf 6778593349)) (node (lf 17248755921) (lf 1022431474018287628) (lf 17248755921) (lf 17248755921))) (node (node (lf 1207006482449645572) (lf 3162407) (lf 1153042461624074272) (lf 1207006482449645572)) (node (lf 11142328842870677880846) (lf 112159246712908) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 14698504387) (lf 9371873831031705026614) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205487591464) (lf 1022431475628900388) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 100615985504407) (lf 3490135) (lf 7010609525898806263864) (lf 100615985504407)) (node (lf 31339772796951) (lf 125353252028516) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 9372026955618059157562) (lf 14027432137) (lf 14027432137)) (node (lf 7449927759) (lf 1022425980218163268) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832377997) (lf 3408255) (lf 8560262142076933308496) (lf 14832377997)) (node (lf 9224227824150619963546) (lf 1035930179480633402) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1171591) (lf 3260675) (lf 1153042460952985622) (lf 1171591)) (node (lf 7046897705) (lf 981884783251111990) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 9298086853637220974644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 1022431474152505358) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140973581) (lf 3424567) (lf 1153030367264423972) (lf 1140973581)) (node (lf 3959857203) (lf 1080977169327194190) (lf 3959857203) (lf 3959857203)) (node (lf 100344827939107644646129676) (lf 9298185933928534933558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893003) (lf 1022420481317765168) (lf 893003) (lf 893003))) (node (node (lf 3825410069) (lf 3457381) (lf 1153030368606601272) (lf 3825410069)) (node (lf 135802102669479) (lf 1135033558995271782) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 9371909871923351961676) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1022438076188426328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805829775) (lf 100066162434102) (lf 10805829775) (lf 10805829775)) (node (lf 16980091061) (lf 1026933975342153806) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 8486529214475047567450) (lf 8389369933) (lf 8389369933)) (node (lf 8523817079) (lf 1153035863346249742) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1384583) (lf 3260685) (lf 6789194540624220913696) (lf 1384583)) (node (lf 1532075) (lf 963872583764852794) (lf 1532075) (lf 1532075)) (node (lf 5973286983) (lf 9298185932829023305780) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 1022413882503069718) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879587985) (lf 3178821) (lf 1153030367398641702) (lf 11879587985)) (node (lf 31339638579221) (lf 1080981567373705302) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920481182758551622) (lf 9298077849736501100602) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056431) (lf 855785090914435128) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 3457387) (lf 1153035866433257532) (lf 1269787)) (node (lf 8120639543) (lf 139647037456504) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1080976068808933452) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014896) (lf 1153009474932572172) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1319065) (lf 125354929872996) (lf 1319065) (lf 1319065)) (node (lf 140200551866527) (lf 119857371611226) (lf 140200551866527) (lf 140200551866527)) (node (lf 1761487) (lf 9298194966416557129828) (lf 1761487) (lf 1761487)) (node (lf 66528440295513) (lf 6936768486617095995412) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 1138821) (lf 14020088513050138345532) (lf 1153025968144105492) (lf 1138821)) (node (lf 15369281699) (lf 927840488345157684) (lf 15369281699) (lf 15369281699)) (node (lf 1441184869865881632) (lf 8043600170231632674868) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1777873) (lf 1022398488668962828) (lf 1777873) (lf 1777873))) (node (node (lf 5033385995) (lf 3277083) (lf 7969849211738563002400) (lf 5033385995)) (node (lf 3288686631) (lf 963882479503720524) (lf 3288686631) (lf 3288686631)) (node (lf 5302231115) (lf 8043699250522946633782) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 1022421579755667488) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182836929063844724740) (lf 3244369) (lf 8117423173124600873008) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 119854821228551) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418185) (lf 9298140900131284402234) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484325) (lf 972880880249536572) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894363) (lf 3539321) (lf 8560226106682844512324) (lf 12684894363)) (node (lf 34638576115739) (lf 963870386419318838) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 9298185947122674466894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007251) (lf 5903633721598635327502) (lf 2007251) (lf 2007251)))) (node (node (node (lf 172037) (lf 17114783935) (lf 7010591492808599076886) (lf 172037)) (node (lf 1035927981128999046) (lf 1135006071070359604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125907840311491) (lf 7896125296833490157620) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153042465383121056) (lf 140746884407308) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 1187981) (lf 3326247) (lf 1153012775078117412) (lf 1187981)) (node (lf 1450033) (lf 1144026464464650316) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 8855401025763917086774) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404841) (lf 140752723410980) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118209782210711) (lf 3359067) (lf 8117414170323392626744) (lf 118209782210711)) (node (lf 30239992635415) (lf 1135032459349426276) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 7896134317226884448332) (lf 16174948553) (lf 16174948553)) (node (lf 909391) (lf 1044959921273897028) (lf 909391) (lf 909391))) (node (node (lf 14832607381) (lf 3539327) (lf 1153049061915164752) (lf 14832607381)) (node (lf 4094124085) (lf 1144016570537721914) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388745191374874) (lf 8486529212276024311894) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8121131061) (lf 7674593210272011567118) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 204807) (lf 3514795) (lf 1153022670011826202) (lf 204807)) (node (lf 15637749927) (lf 1035927978913873974) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 963869284357554228) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 140752723230734) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 3326265) (lf 1153049058962374692) (lf 2214731789)) (node (lf 3959840787) (lf 1135020364117164039) (lf 3959840787) (lf 3959840787)) (node (lf 114912724033677) (lf 9298239977124063477814) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 1022435874480783408) (lf 909387) (lf 909387))) (node (node (lf 5973155865) (lf 3424615) (lf 8560280143281303289912) (lf 5973155865)) (node (lf 135801968320663) (lf 1144040758250029158) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241853523) (lf 981896877006602316) (lf 6241853523) (lf 6241853523)) (node (lf 13577312604388730732592) (lf 1044959922884509788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671579287) (lf 112160790339660) (lf 10671579287) (lf 10671579287)) (node (lf 4228341815) (lf 1135020366399242318) (lf 4228341815) (lf 4228341815)) (node (lf 1810651) (lf 9371972930014716657754) (lf 1810651) (lf 1810651)) (node (lf 8523800679) (lf 6493929535256949604372) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1384581) (lf 3211535) (lf 8117360113933724549152) (lf 1384581)) (node (lf 11879669925) (lf 1026922978548154426) (lf 11879669925) (lf 11879669925)) (node (lf 7047028805) (lf 9298194940028278063156) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1022435872735952918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1543675923) (lf 3293509) (lf 1153040263003439142) (lf 1543675923)) (node (lf 33538930286613) (lf 1135024762163740677) (lf 33538930286613) (lf 33538930286613)) (node (lf 12322920480632667160590) (lf 8486430117691059191866) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859755) (lf 972878681226281016) (lf 1859755) (lf 1859755))) (node (node (lf 1270064574753816586) (lf 3408241) (lf 1153042463503122492) (lf 1270064574753816586)) (node (lf 8120639541) (lf 1144052852877934716) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419557713788950) (lf 1144026463994839116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445818463007429755056) (lf 1153018271025725452) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2885984291) (lf 131951999639664) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196298398) (lf 125354929750116) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1695903) (lf 1135032458745413732) (lf 1695903) (lf 1695903)) (node (lf 13872496543863466164280) (lf 6936804515414115024916) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 155653) (lf 1007707) (lf 8117396136133673811988) (lf 155653)) (node (lf 12013838499) (lf 138549069316101) (lf 12013838499) (lf 12013838499)) (node (lf 4228325425) (lf 1135033560538775654) (lf 4228325425) (lf 4228325425)) (node (lf 17114554575) (lf 1135033558257041510) (lf 17114554575) (lf 17114554575))) (node (node (lf 1384601) (lf 3227925) (lf 7969822190140798730272) (lf 1384601)) (node (lf 15906250917) (lf 102263642062906) (lf 15906250917) (lf 15906250917)) (node (lf 14027399367) (lf 1144013269855305780) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 846761398985261082) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 3342663) (lf 7969822198936891752496) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1144031961552699399) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405666967751) (lf 8043744288718243676218) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 990893081346408504) (lf 1941613) (lf 1941613))) (node (node (lf 12550660251) (lf 3391859) (lf 1153035866567475262) (lf 12550660251)) (node (lf 101717107974297) (lf 963869286907691060) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384967) (lf 8855401038958056620110) (lf 14564384967) (lf 14564384967)) (node (lf 1007735) (lf 1153024868095590412) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204359) (lf 9445872513900345131196) (lf 8560226080294565445652) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1026919680013271092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 9371765743541136310324) (lf 14161584323) (lf 14161584323)) (node (lf 2105505) (lf 1022413881831981068) (lf 2105505) (lf 2105505))) (node (node (lf 13624270987) (lf 3326241) (lf 7969885240535582031904) (lf 13624270987)) (node (lf 4228259855) (lf 1026932874152804428) (lf 4228259855) (lf 4228259855)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227497) (lf 1022438072430329888) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1237015) (lf 3473749) (lf 1153030368069730352) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1144034160575987719) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226540220432) (lf 9298185936127558189114) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1941709) (lf 140752723607612) (lf 1941709) (lf 1941709))) (node (node (lf 12684845197) (lf 3416479) (lf 1153042464039993412) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 1135007172259708982) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882121) (lf 1080977168320561230) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023603) (lf 1153003977508569102) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1351813) (lf 17249067249) (lf 1153022669743390742) (lf 1351813)) (node (lf 3825541159) (lf 1144013269854748679) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 918833288083767348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 1022408384407977998) (lf 1876195) (lf 1876195))) (node (node (lf 113810124955787) (lf 3277107) (lf 7674692301558441803812) (lf 113810124955787)) (node (lf 7583703057) (lf 981897977390645326) (lf 7583703057) (lf 7583703057)) (node (lf 44535388872717) (lf 8486484158687564480566) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1022425978204897318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7896026205551422750854) (lf 3539291) (lf 7969849224932702535736) (lf 7896026205551422750854)) (node (lf 93696104730988573316399126) (lf 1080990363466727526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 745555) (lf 9371873843126332932172) (lf 745555) (lf 745555)) (node (lf 16040911055) (lf 140750776721478) (lf 16040911055) (lf 16040911055))) (node (node (lf 990895282853200012) (lf 131950455947269) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12685107381) (lf 1035940075085283404) (lf 12685107381) (lf 12685107381)) (node (lf 14698569883) (lf 9298194958719975735382) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 7010591488410552565774) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335897) (lf 3227913) (lf 1153040262198132762) (lf 335897)) (node (lf 15637815465) (lf 1135007170716205110) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 8855419039062914973748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 846758100450377748) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436219409) (lf 3522875) (lf 1153018272770555942) (lf 5436219409)) (node (lf 12148170899) (lf 981902372551442439) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 7600977394952135344186) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 1044959919931719728) (lf 614443) (lf 614443))) (node (node (lf 10805780629) (lf 3211625) (lf 8117423179721670639676) (lf 10805780629)) (node (lf 9076653869361651826838) (lf 138546787581957) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973254165) (lf 1026932873280389196) (lf 5973254165) (lf 5973254165)) (node (lf 141303419347121) (lf 5903597691702104670220) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546511) (lf 117658348077061) (lf 10671546511) (lf 10671546511)) (node (lf 1040447) (lf 1080981568917209174) (lf 1040447) (lf 1040447)) (node (lf 1810637) (lf 1080983765390327898) (lf 1810637) (lf 1810637)) (node (lf 7986667575) (lf 7969714097152671875092) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 286727) (lf 2056411) (lf 7231970434992514236436) (lf 286727)) (node (lf 1351717) (lf 139648581017726) (lf 1351717) (lf 1351717)) (node (lf 4094107681) (lf 1144046257351671920) (lf 4094107681) (lf 4094107681)) (node (lf 17114521759) (lf 1144046255204139120) (lf 17114521759) (lf 17114521759))) (node (node (lf 1138699) (lf 3162391) (lf 7010609512704666730528) (lf 1138699)) (node (lf 12684927117) (lf 1135009369739460666) (lf 12684927117) (lf 12684927117)) (node (lf 14564270277) (lf 8412553067204515938358) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3457357) (lf 7010609521500759752752) (lf 10403111059)) (node (lf 101716973740181) (lf 1035947767908483077) (lf 101716973740181) (lf 101716973740181)) (node (lf 13893198023) (lf 963872582892437562) (lf 13893198023) (lf 13893198023)) (node (lf 8389501029) (lf 140749837393976) (lf 8389501029) (lf 8389501029))) (node (node (lf 12550627467) (lf 3539315) (lf 1153042463637340222) (lf 12550627467)) (node (lf 833265998702641304) (lf 1080962877219536948) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441649815) (lf 8412697195586731589710) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 1153030365653811212) (lf 811091) (lf 811091)))) (node (node (node (lf 1335435) (lf 2089087) (lf 7305631311597431685142) (lf 1335435)) (node (lf 6912663591) (lf 1080962875541815348) (lf 6912663591) (lf 6912663591)) (node (lf 8338874188302428700867) (lf 8043618184630142189620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248788689) (lf 1022420478901846028) (lf 17248788689) (lf 17248788689))) (node (node (lf 1155085) (lf 3260709) (lf 8560262115688654241824) (lf 1155085)) (node (lf 7449403407) (lf 112158239719429) (lf 7449403407) (lf 7449403407)) (node (lf 13893198019) (lf 8855364996966898057270) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642281) (lf 846766896543399972) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777044238889312262) (lf 3408215) (lf 1153040263674527792) (lf 10256777044238889312262)) (node (lf 9002857885867424645268) (lf 1080989263820882020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178595533) (lf 9371981919621785370682) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211023) (lf 936853182742134846) (lf 7584211023) (lf 7584211023))) (node (node (lf 12684894357) (lf 3539325) (lf 1153042464174211142) (lf 12684894357)) (node (lf 105015911211163) (lf 963872585442574394) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 1144027563506466894) (lf 14564384969) (lf 14564384969)) (node (lf 1859763) (lf 7010483402019495477262) (lf 1859763) (lf 1859763)))) (node (node (node (lf 188423) (lf 3187075) (lf 1153030366324899862) (lf 188423)) (node (lf 7046766629) (lf 918834388602028086) (lf 7046766629) (lf 7046766629)) (node (lf 56630151012419) (lf 8043708256622689763380) (lf 56630151012419) (lf 56630151012419)) (node (lf 1876069) (lf 1022424877082640398) (lf 1876069) (lf 1876069))) (node (node (lf 927828394321764486) (lf 3506485) (lf 1153025969217847332) (lf 927828394321764486)) (node (lf 131953274978448) (lf 1035941170838618117) (lf 131953274978448) (lf 131953274978448)) (node (lf 100344827939109294114947140) (lf 9371927874227233570870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 1044959919260631078) (lf 909421) (lf 909421))) (node (node (lf 3825410071) (lf 3375461) (lf 7969876246530466807864) (lf 3825410071)) (node (lf 105015777091735) (lf 1135033558256893957) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586627) (lf 8855401037858544992332) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913489) (lf 1044959922079203408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521357582479) (lf 139647037456389) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091067) (lf 1144026466142371916) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1135024762164019286) (lf 6241869901) (lf 6241869901)) (node (lf 16443547829) (lf 1153025967741452302) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1106053) (lf 3178765) (lf 8560027928508030550048) (lf 1106053)) (node (lf 3959775267) (lf 918836587625283642) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 8486529193584326639668) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 1022438071625023508) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940559) (lf 3408193) (lf 1153024869840420902) (lf 14026940559)) (node (lf 12550824099) (lf 1026938371845161046) (lf 12550824099) (lf 12550824099)) (node (lf 44535523139599) (lf 8486421110491804434490) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941707) (lf 140754334122032) (lf 1941707) (lf 1941707))) (node (node (lf 14563942553) (lf 3359083) (lf 1153029269363392572) (lf 14563942553)) (node (lf 31339772813353) (lf 139646433427461) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262711205908) (lf 1035940072535146572) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 132506789224625) (lf 8117234002149041668108) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1318945) (lf 119857371717722) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 1026940572411920474) (lf 8523341879) (lf 8523341879)) (node (lf 1794255) (lf 1144034160576233562) (lf 1794255) (lf 1794255)) (node (lf 16577781975) (lf 7674584206371291693076) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 286739) (lf 14020088513050675347548) (lf 8560136008302017871892) (lf 286739)) (node (lf 88255274414891845003001860) (lf 819754097288069172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441185969646010400) (lf 7527091336166825705524) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1810641) (lf 124807724097604) (lf 1810641) (lf 1810641))) (node (node (lf 1812062219) (lf 3326231) (lf 1153024869437767712) (lf 1812062219)) (node (lf 1062952877965000844) (lf 1144016568994218042) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 15638143177) (lf 9371783759039157452854) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1022418281220735008) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3457359) (lf 1153024870511509552) (lf 14161240211)) (node (lf 134702859493557) (lf 1080983766396960858) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843434573) (lf 8486484160886587736122) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980517101) (lf 891816086956720188) (lf 16980517101) (lf 16980517101))) (node (node (lf 8043618172539877081226) (lf 3424633) (lf 1153030369411907652) (lf 8043618172539877081226)) (node (lf 34638710399003) (lf 837769596852715574) (lf 34638710399003) (lf 34638710399003)) (node (lf 14430036119) (lf 9298140911126400680014) (lf 14430036119) (lf 14430036119)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597603) (lf 1720444884832075838) (lf 6789194535126662774806) (lf 1597603)) (node (lf 819747502366670982) (lf 98964099989511) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6778626117) (lf 837768494790950964) (lf 6778626117) (lf 6778626117)) (node (lf 14564335777) (lf 1022435872064864268) (lf 14564335777) (lf 14564335777))) (node (node (lf 1207006482650996740) (lf 3211559) (lf 1153049058693939232) (lf 1207006482650996740)) (node (lf 11142328850567661961230) (lf 1135019265209892940) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14698504331) (lf 8043744286519220420662) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205353373736) (lf 936838890701586468) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 118209782161559) (lf 3227993) (lf 7231970454783723536440) (lf 118209782161559)) (node (lf 34638441930791) (lf 125352379449351) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 1135009369001230394) (lf 132505178579145) (lf 132505178579145)) (node (lf 909415) (lf 1022431477776384068) (lf 909415) (lf 909415))) (node (node (lf 14832607393) (lf 3441023) (lf 1153040265822011472) (lf 14832607393)) (node (lf 9224218816401005428890) (lf 1080966175754420282) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398278171) (lf 981902374564741206) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389599349) (lf 8560027918612425900046) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1237127) (lf 3293443) (lf 1153049058022850582) (lf 1237127)) (node (lf 11342766245) (lf 981884783385329718) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 9371873829932193398836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328745918533) (lf 1022435872199081998) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 2214731791) (lf 3473719) (lf 8560226089090658467876) (lf 2214731791)) (node (lf 3959873587) (lf 113257751363589) (lf 3959873587) (lf 3959873587)) (node (lf 114912724082885) (lf 9371972910223507357750) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 1022421580829409328) (lf 892971) (lf 892971))) (node (node (lf 5972893717) (lf 3506533) (lf 1153035866164822072) (lf 5972893717)) (node (lf 135802102669463) (lf 1144040757645852677) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 8412697194487219961932) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 1044959922616074328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12819112095) (lf 102265185689658) (lf 12819112095) (lf 12819112095)) (node (lf 16980091061) (lf 1035941174596911182) (lf 16980091061) (lf 16980091061)) (node (lf 1567320846287716428) (lf 8855464095949909688410) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 8121147495) (lf 1153040261392826382) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1646727) (lf 3293453) (lf 6936768493214165762080) (lf 1646727)) (node (lf 1400971) (lf 963872583899070522) (lf 1400971) (lf 1400971)) (node (lf 7047028807) (lf 9371972909123995729972) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 846759199962005526) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 3195205) (lf 7969930279830390702118) (lf 14027071633)) (node (lf 33538661834773) (lf 117655797940229) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364581849158054887438) (lf 9371864826031473524794) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958091) (lf 1022424879901212728) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707987) (lf 3539307) (lf 8117540273311982485564) (lf 50031738707987)) (node (lf 66524279136297) (lf 1144052852273938437) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106587159) (lf 9298239989218691383372) (lf 48934106587159) (lf 48934106587159)) (node (lf 8892402629997261095088) (lf 6936714439023520940044) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1319057) (lf 126454441500774) (lf 1319057) (lf 1319057)) (node (lf 140200551833759) (lf 1135026963469008986) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089175) (lf 9371981942711529554020) (lf 2089175) (lf 2089175)) (node (lf 66528440295481) (lf 7674638249566820237332) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1204357) (lf 114852565098911132447113276) (lf 7674728321559367811092) (lf 1204357)) (node (lf 125906229436579) (lf 963869285229969460) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 8412535051706494795828) (lf 1597507) (lf 1597507)) (node (lf 2105561) (lf 1022399588180606988) (lf 2105561) (lf 2105561))) (node (node (lf 9597722763) (lf 3178785) (lf 8117423164328507850784) (lf 9597722763)) (node (lf 3288686607) (lf 981896874993221637) (lf 3288686607) (lf 3288686607)) (node (lf 6107537483) (lf 8412634131997808754742) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755017) (lf 1022424878290599968) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268876947) (lf 3260753) (lf 8560145030894435418160) (lf 10268876947)) (node (lf 134702859460773) (lf 119855828107354) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843418129) (lf 9371927876426256826426) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676941) (lf 1022435875286089788) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832378011) (lf 3187075) (lf 1153035866970128452) (lf 14832378011)) (node (lf 32439015923739) (lf 981884784928833590) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 9371972923417646891086) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 6124994650483552600078) (lf 2007219) (lf 2007219)))) (node (node (node (lf 303109) (lf 17114718399) (lf 7305739397988488773654) (lf 303109)) (node (lf 1035927981061849222) (lf 1135006070465789959) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 918844288368394372) (lf 8043699249423435006004) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 140752723214348) (lf 827491) (lf 827491))) (node (node (lf 13758505101) (lf 3359023) (lf 7674638258362913259556) (lf 13758505101)) (node (lf 401449) (lf 1144026463994478599) (lf 401449) (lf 401449)) (node (lf 51132727140427) (lf 963870383869182006) (lf 51132727140427) (lf 51132727140427)) (node (lf 132506789388489) (lf 1022413883576811558) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6715326495144419672198) (lf 3391835) (lf 8560136028093227171896) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1135032459483644004) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948497) (lf 8043708269816829296716) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 140752723673156) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832607373) (lf 98965106622469) (lf 8560280160873489334360) (lf 14832607373)) (node (lf 8389107771) (lf 927853684028194892) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191309338) (lf 1026938370838528086) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389566565) (lf 1153012773601722382) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204805) (lf 3547567) (lf 1153024869035114522) (lf 204805)) (node (lf 11879653541) (lf 1080963975053443126) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 9298122882434240004148) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678058756990325784612) (lf 140754333843470) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 3288473613) (lf 3359035) (lf 6789194543922755797030) (lf 3288473613)) (node (lf 92484965266054652776169490) (lf 1135020364855738446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121509793800333) (lf 9372026953419035902006) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 990888681689284656) (lf 909355) (lf 909355))) (node (node (lf 10268893333) (lf 3457383) (lf 1153042463234687032) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 1135039056419192944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973368901) (lf 9298140910026889052236) (lf 5973368901) (lf 5973368901)) (node (lf 141303419363561) (lf 140752253116508) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 105014032031887) (lf 113260301500421) (lf 105014032031887) (lf 105014032031887)) (node (lf 516155) (lf 1144027565653999694) (lf 516155) (lf 516155)) (node (lf 139103053766861) (lf 8855473103149164445786) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523800663) (lf 6493974571253223391252) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1646725) (lf 3244303) (lf 1153018272367902752) (lf 1646725)) (node (lf 12685025451) (lf 1026922978682372154) (lf 12685025451) (lf 12685025451)) (node (lf 5973352521) (lf 1080962874669400116) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 1022438071759241238) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812111379) (lf 3342661) (lf 1153042462026727462) (lf 1812111379)) (node (lf 31339638464533) (lf 1135024762768031830) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858300615) (lf 8855364999165921312826) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056395) (lf 1022435875017654328) (lf 2056395) (lf 2056395))) (node (node (lf 1270064576834265106) (lf 3441009) (lf 1153049060572987452) (lf 1270064576834265106)) (node (lf 8120639529) (lf 819754098831573044) (lf 8120639529) (lf 8120639529)) (node (lf 103367511405016791359471638) (lf 9372081008709192351820) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974965) (lf 7010591487311040937996) (lf 974965) (lf 974965))) (node (node (lf 3422855203) (lf 10604183557) (lf 3422855203) (lf 3422855203)) (node (lf 139650796044446) (lf 1135032461027147876) (lf 139650796044446) (lf 139650796044446)) (node (lf 2089119) (lf 1144039658134372452) (lf 2089119) (lf 2089119)) (node (lf 13872496543863466033208) (lf 7010591491709087449108) (lf 13872496543863466033208) (lf 13872496543863466033208)))))) (node (node (node (node (node (lf 548869) (lf 1007675) (lf 8560117993903508357140) (lf 548869)) (node (lf 11476983971) (lf 138549069389948) (lf 11476983971) (lf 11476983971)) (node (lf 4228325409) (lf 1144040759793533030) (lf 4228325409) (lf 4228325409)) (node (lf 14698537119) (lf 1144040757646000230) (lf 14698537119) (lf 14698537119))) (node (node (lf 1646745) (lf 3277077) (lf 8117396142730743578656) (lf 1646745)) (node (lf 12685025421) (lf 1135009369000722437) (lf 12685025421) (lf 12685025421)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 1022420479841370138) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 3375437) (lf 8117396151526836600880) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 1144031962157006934) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 114912858267791) (lf 8412679170193105797178) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194661) (lf 1044959920468590648) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698143899) (lf 3424627) (lf 8117540274411494113342) (lf 14698143899)) (node (lf 833265998702641304) (lf 981883685417205812) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16577667287) (lf 963883578008715342) (lf 16577667287) (lf 16577667287)) (node (lf 974947) (lf 1153025967607234572) (lf 974947) (lf 974947)))) (node (node (node (lf 1335431) (lf 9445872513900345000124) (lf 1153040261795479572) (lf 1335431)) (node (lf 1368103) (lf 1035926877187244037) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 7527109350565335220276) (lf 13624729795) (lf 13624729795)) (node (lf 14832836817) (lf 828739303894351884) (lf 14832836817) (lf 14832836817))) (node (node (lf 11476885643) (lf 3178789) (lf 1153030366995988512) (lf 11476885643)) (node (lf 2886000655) (lf 1035940071326973957) (lf 2886000655) (lf 2886000655)) (node (lf 13758980291) (lf 9371864823832450269238) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 1044959918857977888) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256632912558071889926) (lf 3490133) (lf 1153035865627951152) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 1144034161180262490) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716465226540187664) (lf 9371972912422530613306) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1957999) (lf 140750105829436) (lf 1957999) (lf 1957999))) (node (node (lf 14832328845) (lf 3441021) (lf 1153049061109858372) (lf 14832328845)) (node (lf 94905178124557991190806554) (lf 1144014371514466358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901705) (lf 9298239990318203011150) (lf 8120901705) (lf 8120901705)) (node (lf 2056419) (lf 1153006176531857422) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1613957) (lf 17249050865) (lf 1153024868766679062) (lf 1613957)) (node (lf 7046766631) (lf 1144013270459334708) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 9298077846437966217268) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 1022413881966198798) (lf 1892579) (lf 1892579))) (node (node (lf 711647915559436422) (lf 3375413) (lf 1153024869706203172) (lf 711647915559436422)) (node (lf 7583703057) (lf 981897974504865799) (lf 7583703057) (lf 7583703057)) (node (lf 59929625501773) (lf 8855419040162426601526) (lf 59929625501773) (lf 59929625501773)) (node (lf 1049465172316979368) (lf 936839988602601510) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1253401) (lf 3342685) (lf 8117423177522647384120) (lf 1253401)) (node (lf 105015777091763) (lf 126451891093509) (lf 105015777091763) (lf 105015777091763)) (node (lf 680003) (lf 8043744298613848326220) (lf 680003) (lf 680003)) (node (lf 17114718415) (lf 1022435876628267088) (lf 17114718415) (lf 17114718415))) (node (node (lf 990895282450497676) (lf 9060679685) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107381) (lf 1080976071359070284) (lf 12685107381) (lf 12685107381)) (node (lf 14698504347) (lf 1080981566367072342) (lf 14698504347) (lf 14698504347)) (node (lf 958517) (lf 7674674275065304383502) (lf 958517) (lf 958517)))) (node (node (node (lf 598041) (lf 3260681) (lf 1153042461221421082) (lf 598041)) (node (lf 15637881001) (lf 1144014369366392839) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 981883682867068980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 1022424877485293588) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731956877) (lf 3309885) (lf 7231952430489609371686) (lf 9731956877)) (node (lf 12550856883) (lf 981902375571374166) (lf 12550856883) (lf 12550856883)) (node (lf 8707854107422429315212) (lf 7896125300132025040954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 140749300326448) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393365) (lf 3260777) (lf 1153025970828460092) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 138547391594616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852466197) (lf 9298185946023162839116) (lf 7852466197) (lf 7852466197)) (node (lf 132507057660081) (lf 7674485122781442850828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819095703) (lf 117658348077063) (lf 12819095703) (lf 12819095703)) (node (lf 4228341815) (lf 117658348355670) (lf 4228341815) (lf 4228341815)) (node (lf 2072797) (lf 9298239996915272777818) (lf 2072797) (lf 2072797)) (node (lf 17114783975) (lf 8117288049742616723476) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 2056379) (lf 7674692292762348781588) (lf 155659)) (node (lf 55528894308389) (lf 139648580960263) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094042145) (lf 138549069316216) (lf 4094042145) (lf 4094042145)) (node (lf 17114456223) (lf 9372081028500401651824) (lf 17114456223) (lf 17114456223))) (node (node (lf 1006739467) (lf 3211543) (lf 7674692299359418548256) (lf 1006739467)) (node (lf 846773498378748044) (lf 1144016568389681157) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 15638012101) (lf 8855274924974350483510) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 1022408385615937568) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 3490125) (lf 7231970450385677025328) (lf 12013723795)) (node (lf 99517816152213) (lf 1035947769988956250) (lf 99517816152213) (lf 99517816152213)) (node (lf 13893165199) (lf 9298122885732774887482) (lf 13893165199) (lf 13893165199)) (node (lf 7315693645) (lf 855787289937690684) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698111115) (lf 3252619) (lf 1153049060707205182) (lf 14698111115)) (node (lf 101717040758936) (lf 98966650683444) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804250415255) (lf 8486484171881704013902) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 1153035863212032012) (lf 811059) (lf 811059)))) (node (node (node (lf 1597579) (lf 1720444884832141422) (lf 7674566193072293806102) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1080962875676033076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8412553066105004310580) (lf 1613893) (lf 1613893)) (node (lf 14832771233) (lf 1022424876948422668) (lf 14832771233) (lf 14832771233))) (node (node (lf 1206973497100812292) (lf 3309861) (lf 1153040262600785952) (lf 1206973497100812292)) (node (lf 11142112670088564097038) (lf 112159112495180) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 14698537163) (lf 927841586850152502) (lf 14698537163) (lf 14698537163)) (node (lf 108807456308923179341512744) (lf 1022424878559035428) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10256777044238822162438) (lf 3424599) (lf 1153042462697816112) (lf 10256777044238822162438)) (node (lf 1499191) (lf 1080989263955099748) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 1080966173204283450) (lf 16174948559) (lf 16174948559)) (node (lf 925807) (lf 1022431477373730878) (lf 925807) (lf 925807))) (node (node (lf 14832378005) (lf 3359103) (lf 1153049061244076102) (lf 14832378005)) (node (lf 9224227824150620029098) (lf 981886983952089146) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384921) (lf 9372081009808703979598) (lf 14564384921) (lf 14564384921)) (node (lf 1728691) (lf 7674566188674247294990) (lf 1728691) (lf 1728691)))) (node (node (node (lf 319495) (lf 3195139) (lf 7969930271034297679894) (lf 319495)) (node (lf 3825606697) (lf 927841587856785462) (lf 3825606697) (lf 3825606697)) (node (lf 56630687883331) (lf 8412643138097551884340) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930430971973) (lf 1022425976594284558) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 927828394254614662) (lf 3522869) (lf 7674728330355460833316) (lf 927828394254614662)) (node (lf 1466419) (lf 1035941173053407310) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 8855464076158700388406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 1022418282294476848) (lf 893027) (lf 893027))) (node (node (lf 5972893719) (lf 3391845) (lf 8117450199120411656248) (lf 5972893719)) (node (lf 135802505339063) (lf 1135033558861054054) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698602707) (lf 963882478497087564) (lf 14698602707) (lf 14698602707)) (node (lf 62129722499121) (lf 140751447810128) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014166282391) (lf 98966650789940) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091067) (lf 963883580558852174) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1144031961552978006) (lf 8389369947) (lf 8389369947)) (node (lf 138554908639412) (lf 1153029266276384782) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1187975) (lf 3195149) (lf 7969741125347505913888) (lf 1187975)) (node (lf 3959775243) (lf 927843786745823290) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 8855464075059188760628) (lf 4899528773) (lf 4899528773)) (node (lf 8707908163813707907236) (lf 140752723279892) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11879456909) (lf 3522881) (lf 1153025969352065062) (lf 11879456909)) (node (lf 12550824083) (lf 1035945571099918422) (lf 12550824083) (lf 12550824083)) (node (lf 44535523106831) (lf 8855355991966666555450) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 846777891659677752) (lf 1941675) (lf 1941675))) (node (node (lf 14564139161) (lf 3391851) (lf 1153030368875036732) (lf 14564139161)) (node (lf 66524279136309) (lf 139646903238776) (lf 66524279136309) (lf 66524279136309)) (node (lf 12544308436063285182484) (lf 9298194953222417596492) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 141303419117745) (lf 1153002877862707212) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 158331889188880) (lf 119857371365383) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911309471) (lf 1035947771666677850) (lf 105015911309471) (lf 105015911309471)) (node (lf 2089179) (lf 9372081016405773746266) (lf 2089179) (lf 2089179)) (node (lf 16577781943) (lf 8560027921910960783380) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548883) (lf 14020088513050675347516) (lf 1153024868632461332) (lf 548883)) (node (lf 99517145063587) (lf 837768495663366196) (lf 99517145063587) (lf 99517145063587)) (node (lf 1441185969645944864) (lf 7600878312461798129716) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 2105565) (lf 17181925475) (lf 2105565) (lf 2105565))) (node (node (lf 2885804043) (lf 3162395) (lf 7305766425083811184672) (lf 2885804043)) (node (lf 1062952877562298508) (lf 927853682484691020) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8560262142083443769540) (lf 7600977392753112088630) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243941) (lf 846764697520144416) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 7674701315354766327856) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 119854821228549) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434569) (lf 8855419042361449857082) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177933) (lf 936852083230507068) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805797013) (lf 3449251) (lf 7969930296323065118788) (lf 10805797013)) (node (lf 33539064487963) (lf 918834390145531958) (lf 33539064487963) (lf 33539064487963)) (node (lf 16577650839) (lf 9371927887421373104206) (lf 16577650839) (lf 16577650839)) (node (lf 2056437) (lf 8117234003248553295886) (lf 2056437) (lf 2056437)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902529086) (lf 7969786155846221561878) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 98965107179572) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 9297996781644673400884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248755873) (lf 1022438071088152588) (lf 17248755873) (lf 17248755873))) (node (node (lf 1155211) (lf 3260711) (lf 6789149506826970382372) (lf 1155211)) (node (lf 11142328850567661928462) (lf 1135019265344110668) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8043708269824413548682) (lf 8412679167994082541622) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404901) (lf 1022438072698765348) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 100615985488019) (lf 3277145) (lf 7674692312553558081592) (lf 100615985488019)) (node (lf 34638441930775) (lf 125353386246244) (lf 34638441930775) (lf 34638441930775)) (node (lf 16174948557) (lf 1144016568390189114) (lf 16174948557) (lf 16174948557)) (node (lf 8523735119) (lf 1022435875822960708) (lf 8523735119) (lf 8523735119))) (node (node (lf 12684796045) (lf 3473791) (lf 8560280156475442823248) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 102265185566778) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398212635) (lf 9298140915524447191126) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131109) (lf 1153011674090078222) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1368199) (lf 3326211) (lf 1153018271965249562) (lf 1368199)) (node (lf 11879653543) (lf 1026920779524898870) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 8043744285419708792884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930162274341) (lf 1022438071222370318) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3288473615) (lf 3522871) (lf 1153035864822644772) (lf 3288473615)) (node (lf 3691405331) (lf 113258624122958) (lf 3691405331) (lf 3691405331)) (node (lf 121510062301381) (lf 9298194941127789690934) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 1022424879364341808) (lf 909411) (lf 909411))) (node (node (lf 3825475609) (lf 3359079) (lf 8117540271112959230008) (lf 3825475609)) (node (lf 100617327796375) (lf 1144040758115811430) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 8486484170782192386124) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 140751984681048) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87421577519247) (lf 112160789856261) (lf 87421577519247) (lf 87421577519247)) (node (lf 2072765) (lf 1080977170870698062) (lf 2072765) (lf 2072765)) (node (lf 14832853197) (lf 1026940569861783642) (lf 14832853197) (lf 14832853197)) (node (lf 8121147479) (lf 1153042460416114702) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1187973) (lf 3326221) (lf 7674638256163890004000) (lf 1187973)) (node (lf 12550758563) (lf 981886982274367546) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 8855473082258443518004) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 1022424877619511318) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14027202705) (lf 3227973) (lf 1153035864956862502) (lf 14027202705)) (node (lf 29140480991253) (lf 117656670634070) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920481182758551566) (lf 8043708259921224646714) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958059) (lf 936849884207251512) (lf 1958059) (lf 1958059))) (node (node (lf 50031738707979) (lf 3285391) (lf 1153040264479834172) (lf 50031738707979)) (node (lf 3825639465) (lf 1144052852743716988) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 9372026965513663807564) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107209818288) (lf 7674584201973245181964) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1335331) (lf 131951999451141) (lf 1335331) (lf 1335331)) (node (lf 105015844192414) (lf 1144034162723766362) (lf 105015844192414) (lf 105015844192414)) (node (lf 1761439) (lf 9298240002412830916708) (lf 1761439) (lf 1761439)) (node (lf 66527500640313) (lf 8117360107336654782484) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1335429) (lf 14020088509751603462204) (lf 1153029266679037972) (lf 1335429)) (node (lf 12148088997) (lf 963869285364187188) (lf 12148088997) (lf 12148088997)) (node (lf 4765294659) (lf 8486322028001467220020) (lf 4765294659) (lf 4765294659)) (node (lf 1777825) (lf 1022401787203895308) (lf 1777825) (lf 1777825))) (node (node (lf 10403029131) (lf 3211553) (lf 1153025968949411872) (lf 10403029131)) (node (lf 4228259879) (lf 981896877879017548) (lf 4228259879) (lf 4228259879)) (node (lf 6107553867) (lf 8486421108292781178934) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 1022425977802244128) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12147925139) (lf 3342673) (lf 1153025970023153712) (lf 12147925139)) (node (lf 134702859460757) (lf 1135026961925505114) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716465226540220488) (lf 8486529196882861523002) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1941733) (lf 990895278759051324) (lf 1941733) (lf 1941733))) (node (node (lf 10403094669) (lf 3219847) (lf 8560262135479863541828) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 1026920781202620470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401673) (lf 1035941172046774350) (lf 5973401673) (lf 5973401673)) (node (lf 2056439) (lf 6789077437138304417806) (lf 2056439) (lf 2056439)))) (node (node (node (lf 565253) (lf 9445881521099734106302) (lf 7674674279463350894614) (lf 565253)) (node (lf 1384489) (lf 1135006071204577332) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 8412634130898297126964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 1022398488803180558) (lf 843875) (lf 843875))) (node (node (lf 1679501) (lf 3408175) (lf 1153018272636338212) (lf 1679501)) (node (lf 7583703081) (lf 1144026464598868044) (lf 7583703081) (lf 7583703081)) (node (lf 44535388921869) (lf 9298122883533751631926) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388457) (lf 1022418281623388198) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7895918115861830975622) (lf 3440987) (lf 1153024871048380472) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 1144039658604183652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855378520966094717072) (lf 8855365009061525962828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114734831) (lf 1022435875957178438) (lf 17114734831) (lf 17114734831))) (node (node (lf 846764701211852940) (lf 113258757996549) (lf 1153042465382170712) (lf 846764701211852940)) (node (lf 68723570860085) (lf 963882481047224396) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584816600607743361050) (lf 9298185951520720978006) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024117) (lf 7674638246268285353998) (lf 1024117) (lf 1024117)))) (node (node (node (lf 204817) (lf 3383707) (lf 1153025968546758682) (lf 204817)) (node (lf 12416524453) (lf 100064484589622) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 9371909858729212428340) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 1022399588717477908) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5435957261) (lf 3391803) (lf 7969786164642314584102) (lf 5435957261)) (node (lf 12282405043) (lf 1144027563506122759) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1135007169977974838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811083) (lf 1022438073504071728) (lf 811083) (lf 811083))) (node (node (lf 10805780631) (lf 3506535) (lf 7231979464182001549372) (lf 10805780631)) (node (lf 9076653869361651925158) (lf 1135039056553410672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973368853) (lf 9371927886321861476428) (lf 5973368853) (lf 5973368853)) (node (lf 132507192074449) (lf 140752723869788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579279) (lf 113260301951054) (lf 10671579279) (lf 10671579279)) (node (lf 8523341883) (lf 981902377114878038) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 1035947769116541018) (lf 14832853197) (lf 14832853197)) (node (lf 8523800631) (lf 6789122476433113088020) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1253521) (lf 3260687) (lf 7010591498306157215776) (lf 1253521)) (node (lf 11879669901) (lf 1080966174076698682) (lf 11879669901) (lf 11879669901)) (node (lf 7047094345) (lf 9298239976024551850036) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 1044959918186889238) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3422724115) (lf 3162439) (lf 1153049059096592422) (lf 3422724115)) (node (lf 33538661720085) (lf 1135024762163740679) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448523) (lf 927843785873408058) (lf 14027448523) (lf 14027448523)) (node (lf 2056363) (lf 972878682836893752) (lf 2056363) (lf 2056363))) (node (node (lf 1270064576834265098) (lf 3457393) (lf 8117450202418946539582) (lf 1270064576834265098)) (node (lf 8120639513) (lf 837768497341087796) (lf 8120639513) (lf 8120639513)) (node (lf 12618104419007622332438) (lf 8043744299713359953998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958563) (lf 1153022669072302092) (lf 958563) (lf 958563))) (node (node (lf 3422871587) (lf 10604290168) (lf 3422871587) (lf 3422871587)) (node (lf 139650796011678) (lf 1144039660281905252) (lf 139650796011678) (lf 139650796011678)) (node (lf 14698602703) (lf 9372081021903331885156) (lf 14698602703) (lf 14698602703)) (node (lf 13872496542763149099064) (lf 7231952420594004721684) (lf 13872496542763149099064) (lf 13872496542763149099064)))))) (node (node (node (node (node (lf 90119) (lf 2072827) (lf 1153022669609173012) (lf 90119)) (node (lf 12013854883) (lf 138549069316103) (lf 12013854883) (lf 12013854883)) (node (lf 4228259873) (lf 131951999516784) (lf 4228259873) (lf 4228259873)) (node (lf 17114521807) (lf 9372081023002843512934) (lf 17114521807) (lf 17114521807))) (node (node (lf 1646761) (lf 3293461) (lf 8560118000500578123808) (lf 1646761)) (node (lf 15906349233) (lf 1135009369605242938) (lf 15906349233) (lf 15906349233)) (node (lf 15638012103) (lf 7527109351664846848054) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 1022424877887946778) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 3391821) (lf 8560118009296671146032) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1026940570734198874) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448463) (lf 8486466146488078221370) (lf 14027448463) (lf 14027448463)) (node (lf 8389533805) (lf 140749837197368) (lf 8389533805) (lf 8389533805))) (node (node (lf 12550627475) (lf 3473779) (lf 1153040264614051902) (lf 12550627475)) (node (lf 101717040857256) (lf 1026919681690992692) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564384919) (lf 9298122896727891165262) (lf 14564384919) (lf 14564384919)) (node (lf 974931) (lf 8117450174931155845132) (lf 974931) (lf 974931)))) (node (node (node (lf 1597575) (lf 9445872513899808129212) (lf 8560280123490093989908) (lf 1597575)) (node (lf 3691323431) (lf 1035926879268028468) (lf 3691323431) (lf 3691323431)) (node (lf 14161600707) (lf 7600896326860307644468) (lf 14161600707) (lf 14161600707)) (node (lf 17248788697) (lf 1022418279878557708) (lf 17248788697) (lf 17248788697))) (node (node (lf 13624369291) (lf 3195173) (lf 1153035864554209312) (lf 13624369291)) (node (lf 4228210703) (lf 1035940073541779532) (lf 4228210703) (lf 4228210703)) (node (lf 14698520779) (lf 8043708257722201391158) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738601) (lf 140752723378208) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256777027746147745798) (lf 3539285) (lf 8117540266714912718896) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 1035953265466703877) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716465226405969936) (lf 1035930176930496570) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211047) (lf 140754334220348) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832607387) (lf 3473789) (lf 1153035867104346182) (lf 14832607387)) (node (lf 105016045559963) (lf 918836589168787514) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901657) (lf 9372026966613175435342) (lf 8120901657) (lf 8120901657)) (node (lf 2056371) (lf 6493974567954688507918) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1105927) (lf 141304291885296) (lf 1153025968278323222) (lf 1105927)) (node (lf 3288670245) (lf 837769595174993974) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 9371864822732938641460) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 1022418280012775438) (lf 1859779) (lf 1859779))) (node (node (lf 7600770206283894702214) (lf 3424565) (lf 7674701308757696561188) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 981897977524863054) (lf 16174686377) (lf 16174686377)) (node (lf 51132727140365) (lf 981884782378696758) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110232232) (lf 1022435873809694758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1677910037) (lf 3318163) (lf 8560145035292481929272) (lf 1677910037)) (node (lf 101717107957911) (lf 126452763656294) (lf 101717107957911) (lf 101717107957911)) (node (lf 679955) (lf 8412679180088710447180) (lf 679955) (lf 679955)) (node (lf 1144046262788341966) (lf 990906273875329104) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 990895282853150860) (lf 8926461959) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139100906021045) (lf 112160790216780) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224362949183415074970) (lf 9298239994716249522262) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980549861) (lf 1153022669206519822) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 598057) (lf 3293449) (lf 1153049058291286042) (lf 598057)) (node (lf 1400875) (lf 1144014369970962486) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 9298140896832749518900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705543946405) (lf 936830092997951508) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10805715087) (lf 3350935) (lf 8560118003799113007142) (lf 10805715087)) (node (lf 12282388643) (lf 1026938371710943318) (lf 12282388643) (lf 12282388643)) (node (lf 8707854109071898083468) (lf 8043699252721969889338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 140752723509296) (lf 1958125) (lf 1958125))) (node (node (lf 14563877013) (lf 3309929) (lf 7969876248729490063420) (lf 14563877013)) (node (lf 1515577) (lf 138546787581959) (lf 1515577) (lf 1515577)) (node (lf 6241689621) (lf 9371972922318135263308) (lf 6241689621) (lf 6241689621)) (node (lf 141303419314385) (lf 1152999579327774732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12819095695) (lf 117658348478550) (lf 12819095695) (lf 12819095695)) (node (lf 69823216705591) (lf 1135024764445753430) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 9372026973210245202010) (lf 16980353229) (lf 16980353229)) (node (lf 17114783959) (lf 8560009907512451268628) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 286731) (lf 2072701) (lf 7969840197942238478356) (lf 286731)) (node (lf 10773132748219717271556) (lf 139648581034110) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 3825606689) (lf 139648580960376) (lf 3825606689) (lf 3825606689)) (node (lf 1144034166482518174) (lf 1144052852273938552) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 1812045835) (lf 3227927) (lf 8117414157129253093408) (lf 1812045835)) (node (lf 1062952877965000868) (lf 1144016568860000314) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14564335817) (lf 837769594302578742) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 1022413883174158368) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3408207) (lf 8117414165925346115632) (lf 14161207443)) (node (lf 103916265447589) (lf 1035947770123173978) (lf 103916265447589) (lf 103916265447589)) (node (lf 8781587041621250719886) (lf 9371909862027747311674) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 882808887701962812) (lf 8389501005) (lf 8389501005))) (node (node (lf 14698373275) (lf 3375481) (lf 7674737355146901635140) (lf 14698373275)) (node (lf 101716906541208) (lf 1135006072748081204) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430134423) (lf 8855419053356566134862) (lf 14430134423) (lf 14430134423)) (node (lf 679987) (lf 1153042460281896972) (lf 679987) (lf 679987)))) (node (node (node (lf 1335443) (lf 14093884496544902529086) (lf 1153009475603660822) (lf 1335443)) (node (lf 127005875314855) (lf 98964099989509) (lf 127005875314855) (lf 127005875314855)) (node (lf 6778560579) (lf 8486340042399976734772) (lf 6778560579) (lf 6778560579)) (node (lf 17248788641) (lf 1022425976460066828) (lf 17248788641) (lf 17248788641))) (node (node (lf 9887797105876965343236) (lf 3326245) (lf 8560280130087163756576) (lf 9887797105876965343236)) (node (lf 11142328850567661961254) (lf 112158239719431) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 13893197963) (lf 9298086854736732602422) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 936838889090973732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 100615582834835) (lf 3473751) (lf 1153049059767681072) (lf 100615582834835)) (node (lf 34638441930803) (lf 125352379449349) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595473) (lf 9298239979323086733370) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735143) (lf 140750239850558) (lf 8523735143) (lf 8523735143))) (node (node (lf 12684894349) (lf 3383707) (lf 8117540284307098763344) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 1026922980225876026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311374549144) (lf 8412697199984778100822) (lf 119311374549144) (lf 119311374549144)) (node (lf 9224480056518695862450) (lf 1153009475066789902) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 581639) (lf 3227907) (lf 1153035863883120662) (lf 581639)) (node (lf 7046832169) (lf 963870384875814966) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 927840487338524724) (lf 56630687948871) (lf 56630687948871)) (node (lf 59930430971941) (lf 936826794463068174) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1187857) (lf 3408183) (lf 8560181053094384680996) (lf 1187857)) (node (lf 3691421747) (lf 1080977169192976462) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 1026920778652483638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007725) (lf 846773493613166640) (lf 1007725) (lf 1007725))) (node (node (lf 2214797333) (lf 3424613) (lf 1153029269094957112) (lf 2214797333)) (node (lf 101717107859607) (lf 1135033558256893959) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 9298122895628379537484) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 140752723771472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805829783) (lf 98966650806324) (lf 10805829783) (lf 10805829783)) (node (lf 1548469) (lf 981897979068366926) (lf 1548469) (lf 1548469)) (node (lf 68725718605901) (lf 9372081014206750490710) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023543) (lf 1153030365788028942) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1253511) (lf 3244301) (lf 1153012774809681952) (lf 1253511)) (node (lf 1400995) (lf 927843786880041018) (lf 1400995) (lf 1400995)) (node (lf 5436416071) (lf 1026919679140855860) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 1022405086409916438) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14026940557) (lf 3547567) (lf 1153029267886997542) (lf 14026940557)) (node (lf 1482805) (lf 1080981567239487574) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 918836586618650682) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 1022420481854636088) (lf 1958115) (lf 1958115))) (node (node (lf 7969822190145161576596) (lf 3441003) (lf 8560226102284798001212) (lf 7969822190145161576596)) (node (lf 3825655849) (lf 139646433427463) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262308438036) (lf 9371981929517390020684) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 9445818464107210014928) (lf 7674566187574735667212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1319071) (lf 119857371734106) (lf 1319071) (lf 1319071)) (node (lf 140200551866551) (lf 1080983767940464730) (lf 140200551866551) (lf 140200551866551)) (node (lf 1794207) (lf 1035953266674679908) (lf 1794207) (lf 1794207)) (node (lf 16577650871) (lf 7674593213570546450452) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675216444) (lf 8117423157731438084116) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 918833288956182580) (lf 12148056227) (lf 12148056227)) (node (lf 1441185969377509408) (lf 7896026217641687826484) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1810593) (lf 1022395190134030348) (lf 1810593) (lf 1810593))) (node (node (lf 2885902347) (lf 3244315) (lf 7674701306558673305632) (lf 2885902347)) (node (lf 1062952877964951692) (lf 963882476215304199) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1663051) (lf 7896125297933001785398) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1022420480244023328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 3211601) (lf 7969849220534656024624) (lf 1220629)) (node (lf 134702591025317) (lf 119855693889626) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843434513) (lf 981886981401952314) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974509) (lf 1022431477239513148) (lf 1974509) (lf 1974509))) (node (node (lf 10805797005) (lf 3473785) (lf 8117504248913009967172) (lf 10805797005)) (node (lf 33539064422427) (lf 927841589400289334) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116066455) (lf 1026933972792016974) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 1153002877996924942) (lf 2007267) (lf 2007267)))) (node (node (node (lf 106501) (lf 17249067199) (lf 1153018271696814102) (lf 106501)) (node (lf 8486322021408760414342) (lf 1135006070465789957) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571876035) (lf 9371783757939645825076) (lf 125907571876035) (lf 125907571876035)) (node (lf 17248690337) (lf 1044959917515800588) (lf 17248690337) (lf 17248690337))) (node (node (lf 13758472331) (lf 3309863) (lf 7674593222366639472676) (lf 13758472331)) (node (lf 11142328850567259275278) (lf 1144026463994478597) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1679437) (lf 8486466144289054965814) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1044959919126413348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782145171) (lf 3342681) (lf 7969840217733447778360) (lf 118209782145171)) (node (lf 31339772698647) (lf 1135032458745249797) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 9372080998813587701818) (lf 14027432081) (lf 14027432081)) (node (lf 1040495) (lf 1022438074846249028) (lf 1040495) (lf 1040495))) (node (node (lf 14832279693) (lf 3506559) (lf 1153042464845299792) (lf 14832279693)) (node (lf 1548349) (lf 1135009371282964538) (lf 1548349) (lf 1548349)) (node (lf 12765696388745191374922) (lf 9371927891819419615318) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 991349) (lf 7305658328797149446158) (lf 991349) (lf 991349)))) (node (node (node (lf 1630343) (lf 3416479) (lf 7010591495007622332442) (lf 1630343)) (node (lf 12416524455) (lf 1026920779659116598) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 8412679166894570913844) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 1044959917650018318) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957263) (lf 3277113) (lf 1153042461892509732) (lf 5435957263)) (node (lf 3959840803) (lf 113258758340686) (lf 3959840803) (lf 3959840803)) (node (lf 130306155323589) (lf 1080963974181027894) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007727) (lf 1022431476434206768) (lf 1007727) (lf 1007727))) (node (node (lf 5972959257) (lf 3408231) (lf 1153040264211398712) (lf 5972959257)) (node (lf 105015642742935) (lf 1144040757645852679) (lf 105015642742935) (lf 105015642742935)) (node (lf 981902380672499858) (lf 8855419052257054507084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488242360368) (lf 140752723837016) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 105014032031895) (lf 112160789856263) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 113260301844558) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 9298185953719744233562) (lf 16980353243) (lf 16980353243)) (node (lf 8121147447) (lf 1153049057485979662) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1253509) (lf 3162383) (lf 7969786161343779700768) (lf 1253509)) (node (lf 12550758539) (lf 981886982408585274) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1035926878395613236) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 1022431474689376278) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1204243) (lf 3260741) (lf 8560262118987189125158) (lf 1204243)) (node (lf 33538930286629) (lf 117656804851798) (lf 33538930286629) (lf 33538930286629)) (node (lf 12322920481182758518798) (lf 8412643141396086767674) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1859787) (lf 1022431476971077688) (lf 1859787) (lf 1859787))) (node (node (lf 1270046982567772170) (lf 3375473) (lf 8560280145480326545468) (lf 1270046982567772170)) (node (lf 3825639449) (lf 1144052852273938439) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419557713788998) (lf 1135019264605880396) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445818464106941382832) (lf 1153011673955860492) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2617548835) (lf 131951999451143) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044470) (lf 1035953269224816740) (lf 139650796044470) (lf 139650796044470)) (node (lf 2089167) (lf 9372026978707803340900) (lf 2089167) (lf 2089167)) (node (lf 13872496543863466164312) (lf 1153018271562596372) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1597573) (lf 141304224719037) (lf 1153030366190682132) (lf 1597573)) (node (lf 15369314469) (lf 981883683739484212) (lf 15369314469) (lf 15369314469)) (node (lf 13356277955) (lf 8855256909476329340980) (lf 13356277955) (lf 13356277955)) (node (lf 2105553) (lf 1022405085738827788) (lf 2105553) (lf 2105553))) (node (node (lf 10403045515) (lf 3244321) (lf 8117450185926272122912) (lf 10403045515)) (node (lf 3288653839) (lf 981896874993221639) (lf 3288653839) (lf 3288653839)) (node (lf 6107521091) (lf 8855355989767643299894) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642341) (lf 1022431475360464928) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12147957909) (lf 3375445) (lf 8117450194722365145136) (lf 12147957909)) (node (lf 134702322458773) (lf 1144034160575987717) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396576851988690042896) (lf 8855464078357723643962) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484301) (lf 1044938474623098940) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684845205) (lf 3375485) (lf 1153040265016705092) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 1080963976731164726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 9298194954321929224270) (lf 8120901719) (lf 8120901719)) (node (lf 2023651) (lf 7305586271203111387150) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1155205) (lf 141304359002353) (lf 7969822184643240591382) (lf 1155205)) (node (lf 2751782949) (lf 1144013269854748677) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 8486421107193269551156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 1022405085873045518) (lf 811075) (lf 811075))) (node (node (lf 5301739535) (lf 3457327) (lf 7674674287159932289060) (lf 5301739535)) (node (lf 401425) (lf 963883579015348302) (lf 401425) (lf 401425)) (node (lf 51132727140421) (lf 9371909859828724056118) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080992019110461640) (lf 846767996055027750) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7896026202252887867526) (lf 3473755) (lf 7305766438277950718008) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 1144039658738401380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 927853681478058060) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 1022438074980466758) (lf 16175194319) (lf 16175194319))) (node (node (lf 990879889287708812) (lf 125353386082309) (lf 1153049062452035672) (lf 990879889287708812)) (node (lf 8389107765) (lf 981896879556739148) (lf 8389107765) (lf 8389107765)) (node (lf 12765696388194831515674) (lf 9371972927815693402198) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8389566517) (lf 8117360104038119899150) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 335889) (lf 3178761) (lf 1153030366593335322) (lf 335889)) (node (lf 15637749925) (lf 100064618807350) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 8412697181293080428596) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132933) (lf 1022405086275698708) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3440955) (lf 8117360117232259432486) (lf 3288604689)) (node (lf 12550840499) (lf 1144027564110495822) (lf 12550840499) (lf 12550840499)) (node (lf 8117504253868195217548) (lf 1144014369366933558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811051) (lf 990888683299897392) (lf 811051) (lf 811051))) (node (node (lf 12416393367) (lf 3539303) (lf 7674701321951836094524) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 1144046255673950320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241853509) (lf 8486529206778466173004) (lf 6241853509) (lf 6241853509)) (node (lf 141303419363505) (lf 140754334482524) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12819095707) (lf 113260301500423) (lf 12819095707) (lf 12819095707)) (node (lf 516151) (lf 1026938373388664918) (lf 516151) (lf 516151)) (node (lf 16980353243) (lf 9298194960918998990938) (lf 16980353243) (lf 16980353243)) (node (lf 7986798679) (lf 7305631310497920057364) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384593) (lf 3178773) (lf 7305739403486046912544) (lf 1384593)) (node (lf 12685025445) (lf 102262634921989) (lf 12685025445) (lf 12685025445)) (node (lf 7047159881) (lf 9372026952319524274228) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1022405086678351898) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3260743) (lf 7010591507102250238000) (lf 1812127763)) (node (lf 93089501971846011145191444) (lf 1135024762902249558) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912858300559) (lf 9298086856935755857978) (lf 114912858300559) (lf 114912858300559)) (node (lf 1663147) (lf 990893079735795768) (lf 1663147) (lf 1663147))) (node (node (lf 10671579283) (lf 3482023) (lf 1153029269497610302) (lf 10671579283)) (node (lf 94300641405253634983526424) (lf 918833290633904180) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384979) (lf 8412679181188222074958) (lf 14564384979) (lf 14564384979)) (node (lf 958547) (lf 7010609501709550452748) (lf 958547) (lf 958547))) (node (node (lf 11208532131) (lf 10604183559) (lf 11208532131) (lf 11208532131)) (node (lf 4228358193) (lf 1080990365010231398) (lf 4228358193) (lf 4228358193)) (node (lf 17114554583) (lf 9298240003512342544486) (lf 17114554583) (lf 17114554583)) (node (lf 1024123) (lf 7674674278363839266836) (lf 1024123) (lf 1024123)))))))
set_option maxRecDepth 524288 in
private def p41916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c92996c73d1079439601f80430ee21bd414850b58086011485a90e70ca24392995c73b0d154ca68f588e892b325644ca8910a64f0b941ae532587920a524a8c97f12a1212e024884aa6471cbc33b5321923625d44504863931a218c03448a3923a07b447388a2a63f1494977d2ef00d14bce03492f3041d4c764a7899513494c6e0af80889117266c445531992b624fa98bc16925f50ce619c89839346260c3c8530783da4c1c4474881933a220298ac069015a4c4e97f8860a62303e4093486d82c204ea0bdc17b10d94c3e29d8088a61b0f64670530b867e26cc468c99511a14c263e18985932a26143c84933931a24ca43bc99b10ed4c1e4c6889ea60b0f741f08c90a48b1f7c2bb92450ced4c0e2e58d7aa603245c97fc99d10d94bf60b592fb81e2022297cc0f301114bde05c8292a5eb0efc1dd8c2ca5e7229c43052f180d2149c977c863131a2462976c2c9011122a64c688a8a5d72cf459f8088a5d3202440683faa5cf472420852e582da0222971c14b02b215e2970d1cb0f7a1b444094555848e083a2a9d2c30b8e1c042aa855304e64b7e1378034a5bb060c8e9c3c923a54b6e17682eb24ed4b6647188ef12854b5e40487e50e8220f2496c99512594b5607a8088a47b23bc47148d391a6256e4bf895a935b20141f3923c91b726b446d882f900220bc3c4839ca5a7246429252d190020f7441752cf935e26b441652cda3d6267a965c80507b248f2964cc830bf62e32923c63d248d4b1e3ec872f10594b1607480c6a5871bdc3d485c6a583113c33b52bf8d2a1d4a95ec261071d4aee295850ea573128c26e52b7891a022293cc80d23860ecc8e282eb05da49e244ac99b11294ad6450886590ca01a28e1c80d0dfe09d413b91c2a4d31cdc93452b38a9215e2958c6830d894abe38a876ea55b1ca4416497192e21b924d0c7ff0fb620c242bc85713414aae2898754a5530b9492752a78e2e14d427152599006126c3879258a54b203c423529783064a5a950c72325414a8e13883c9254302f41494939935e24e2419c80110654a7e39a8832a53b1cfc907529b8fba20c242ec7ff135a26c442e8857133e24ec2dd85b90da21dfc40952998216050a920c80d05ca490294bc80d05ca0fb41d748bba45e22ea94ac7ef02720d92949c737252320043ee83eb105d4a3e25784ab00694a364008813249a4a2e40087d90e5e20ba33dc63d0cf54a26251925ca50f1c3c40ec7bd10394a1612c82530cd525ae42e896b0dc94a0e372899f135e25aa908c717242208d24a0c6450c9208d242cc85912814a0638785cf24ff200493e881323c7267c42e8939135a478a93ec49d0e6a20043bd877f105a47a42db527b934624ea93cc4b3096200d293bc4a9094a00d293ac82d23d347a449d5273814e10a40898034a4e30f2c390828ea4df1a5433c526da49626ca935c6470c9200d2934c80107c620ca933c7db1059242e4bf890aa4cb178438f8826a4c71d4c930c9a1134625e2425c84b10ee030292fd1c712ed4976391920ea4b7150c2e585b6a4b326c442b893b135a21744cf85cf10261dfc2db52578e524956400882ea4a7190c3e387190cd54946321871d241d493e3f7813906bd493691789aca49726544ac524984d20aba1c4c3890dc9491e227867aa48b256c4bf892ea45303b41654835906a48a415752438dca24fc4bf8970a4830fb41d6523f817a0a5291ec2d3073948ee36986e30eaa0a6c27a523984d20b4c1d252378a8215da416c801105948d60b6838ea46709a416082aea46324e4917c9af133d48b6400883524520ad245fc97f117d48ae400826907d20adc41a9229917e25fc4da522782060482119c055046521964ba8864a44b0ba43d7810f06bd19fe02a867f04690cae021825303fe088a190c3210f360caa911c05504aa08ca0bec88102f7267444e410982fa00340bd41078212041c3d7522185be0eb290fc13b0fde04f290ec2dd06bd486e31186210ee916162bf85850f5d486602081650111485e341848724111a1632286850e01485602b842509461182909c05504de08d2908c25504a60a3a285c50b084a1182360c6c12422119c2328501083e1372908c48109061372360c50b0d81483e40682710e01482602a9208a41b015412b80888b8b1714380520b894e1c02904c23700661192903c057090e0222902d0b30e9e429a901c19503320ca2900c1a9035e0ca28ffc769071a021436348a7933a229a8fec25300aa07fc11b48fd933623f28fdc531011147e61388295034a0eca8fbc8070e321f1c41151f5892202228f9d1ef103647c64cf885d11b626041ce86df0f2147be36686d30f220e748f6c985132a237a8f5c9af11b547a642b89b0a3cf20041f4873704d220cc8ef83a08cd3190c33451e58fde1eba8f1c8010e6a127441687870b6d23b64dc841510b7216c476481990321b4c1ce51e1900220c4419877b0d9620528ecc39f0f0247628efc9b111bb268c46e51dd85a20e728edc43322d147661d086d31029475e24686c6a3ab200449c893b10ba215c4cf89b110261b2c41651d384e20ec28e8c2e507f925b637289b10713268c4b643878712020c1c351cf8f661c3c40a51cd8f720de43fd51cb9006150c2e685b6a39323a48e3c9af135947162e387ad0765470e2e385530aaa00d2360c42508d11afe35f80870d81) (q (ReplayFast.packedGroup 6 0x4e5624d85b6a727098c36153898a864e1624e85b6a70715a49b6c92112794d264cf93339272472a991c10b02754c5e2198656a6231c2c40d52e184d20e92960c2630d8d4a6e4968576a4b703a406551a9a1f219d48d45245883e119291fc2a512e148ee34b87f6a473212442a522f8b3e1fda4aac49b12a948b60279388a457013c9c25211806e4cca2a9c80b0aa547fe39c923a906b200441a51f9901a47e28f9c7ff23e520663ff8818a3df01449c14fdf85d23f7a8eec63d248947663ff92e0a38b015490849af8e6e48b2367c6cf23dd268e3ff91d8933b1f7c960499b8e6e48aa360c0570d81265613091fe932720348e2498d8c7a4db24c5c8092691262640291dc930f012c98849818c7a4c8a4bfc261262d25f6400922e8aab00ec2aa49758e4648fa4b9c3e524712596400929a92ab200c92d43a1900a0e8232bc63b0cad046601c81188cef18f433b421180760842109c03b0425083e01d820e886b00f421a40b1806e02c2056c037015902be01b80ae816700dc0594129809604a2093c04b024d04b6025812c8257012c095412580960492060c049018108b6026822c88a7013c2294455809e1152228c04f08a120c640088308cf318f433c49079346241a4a6c9a3129923064d788c0929326bc4aa4929935e24a2428c97510a123de4ba88f6916b25d445a48ab92ea22aa438c97510e1246e4ba896490fb25d443e48ff92ea246a47ac97511fd213e4c6884e91df263447a488f931a223a441c98d1105233647788cc92632524498492592922492486c949121925c64bf897092d325fc4be494f932a264a463c995118d24864ca8920928b26544a748e791ce251247dc8e711f5259e4738968926f239c49b491d91ce2472481c8e71205251e4a3896691cb251c47248b7928e22da456c947115921364ce884c91e7267447948679336219a424c99b109122c64cd88b08f23262c3c8496f93121e42461c9870f2123064c087908dcb25cc372486992de1b9216dc8c305b5219e46082da80d321a4034486190ce01a242fc86100d1215642f8068802f215400b485190a2005a429c853002d213e4278016909b213400b539188661c343e084d101560a549c7c20b0cb9238e47188ef13724952937c7270c7a49ba49dc9b1134624ec2df529f90024a7a1cec80507390e9640283a4873f20141cf43a3900a0e8a409c7ff1025206e3ff881aa39f1ffc8e745bb900616ea2dfc8030b7d16de40185b68b73200c2dc45bd900616f232cc63b0cb1196e31d865a8cbb18ec32e44fb80ae13ea9b3c64726cd21b6029886ca65b202499652c580a24b12995c64526554d8638a9360a5471c8c95153518e2a4d428e9c80d23a54b7640692dca43f014c90f467f84aa19fa9c6c25304654a163219284a44f0104913527184e249c294cc053253149964039264a7171cd49335221901a4882285c0570a15485e12c9216846b015411a423780aa08da11dc0550475119602b846488d3015c234446380ae118a230c05708c1119e02b8466907b202441e423980aa08e21dac80d0769171e40585c6904b201c41242098c920822215c6470855032602880c8819b014406646918c8a1a4209ec053027904fe029813e8287014c0a1414180a60502065c0510195031602880c4818f014406341218082048209dc053027519ae321866a8cdf190c337468f8c8a1a3a346c6450d191a2e322868a8d13191434442238086088a21ec045087910ee022843a88830114220443f808a10fa221c04508850eb640683ac875f20341d743b1901a0ec21d9c80d076519b6321866c8ce3190c3384829900e20a2413c807104d208e40388229043201c410536b8ffe4daa9b4c7ff26d142560219094a587202c961494180aa2502424c849002d4e260719384a70f13a4292538588de4c7a9c1c0c501424e060518700a6ff01a408c888110c14df62d7912f22561fd4884537b858238229bcc4650c8e109c3d753778f5e045405442778df209dc13a87af26eb153c2a8803481531be437b80a924d54dce1ae81e506c14dc6849913d081e444a9b7c429096a00a42ab536d8e5e19e227dc4fb084a118a9b5c803100a346294ac2e507da4a529b4c803100237b28d2cfcb053e43b2877d0ef234912be13883c9032e0a4a061c4af018602a29b3c485091610aa9b2c16d07093f7e9b1802f021608d41b24f939fc23e4c2768fdea12b01c401282229f5742547d584ed212d4d8e029805506c94d8639f852b0ee94d7e8e3894aa6bb18f439987e126b94d6e13483e926b54d761158678a6b71cdc46dc7ff11b54d662e88a68a6af1eec385863b0ffe252c462899f0cba0c1c2b3881aa6ab1eec38588158ffe20529a9d0c5202a0bec89e5351807e011429a84e6a39312748e550b5a392104a4afc89502ed23561ef82cf06d218ec39987e1045642d419e869311aa19e4477895ea69f09a496548178ffe205a8eec26923b94d3611282b9055d4d2e39f852d0ee94d261f7932ca45f15242dc48db902a48bc46d491392fe244a9a3c9ab10b61042877d0ef0cea464a9a2c2d106014d0e469933ca65f00fc021932ea683010402182df078a0ca299fc8c506014cf6167836906794cee37a8774a67322fc47051eda3da1e4299bc3f314094cd611f8ecaa6274c4c034533380d24c4c05953318e7e14b43b7532f84e2) (ReplayFast.packedGroup 6 0x517638e945caacf04f41f9813eaa6754cc21d556585f6083aab1c10f021a1ebaab0c0e72abf072c06244e782c2162c09e44df89ce1bac26f555d81c2228c28f427585d609d41d9555b8e3a19aaaacc15f04ae0d3c1c5465f806e037442a44d78cbe135c21e55578dda1bfc2715555862a0482aa9c7110d89554631386250ee9553e3e58670aa9b240c449554b87c60f6c1ef8c92aa9323ec43a54d1810e53428dfd1a9237d52ce04194b2a8671774a195547890e119aaa2c6e70de6138aaa1c093109554063839500aa8311cc431553f810e0b2aa9ec7070f7e0efc40a553b8e420d8e3e4882886b70d8c3d1835aaa73054c07c8575025154de0138088aa6b256c46155338a521182a98c1110f5d080e1018222aa5f198c111488780ca0184033820f115a221c439800d82320034056552daa32083aa95c353068e1ebaa94c3550f5d549e4568872aa4b199421f552389aa10ea050c0a101915486280859308c1547e00680aeaa3b084ca8dc22d11622292a8cc8ad110d545e19b81f70459544e046951290f34bfc43c54c18232530409355138182544c43c551581fe05e4093888f112d544e97f80aeaa23026c07280c6905f471c8f5882eaa1f1eac3cf8360aa1b2014a85897111c226d4417550b8f0a1e34a84d2552a0f477c1ce550584e250f41e482df05d60a4c14a950384b6088aa80d263102552fe94794bea9ff0b3c1b48300a56f011495b401590ca01a444889030252005422854fd88f6038498f54fb8cca110aa7cc4a329ef178ca0854f5929e1fe2a79c6cb24a953c68f68988a9df23044c754ed85a647caa75d31d0cad53a63c4839ca9cf03fc09254e581aa034c83a54e382ca0c441c74fe9812603027d3c0e101ae3e9a291c039007a00ec7f4451d8a3a018429154e18e6e09a446d4f3d865a0e32763cf3d1d8e19d47a954df86960502359c0d710c2251c35954dd82be0e32a6dc07d018953663db87c51905535e3ec928b24da2602a6ac5e309b9534e13482b2a9a302141c6524589024912a67c94f136553360fb820ea9971e6c1d954c982ba0502a63c0e7019553163a182310d21530e08c94c191022232a5fc7430e0152f64638302a977092c43254b98f66205aa50c2e507de5284a5143b1875e0ec43d186f5107952de386947ea96b0b441dc839ea96701f416554b189361342a57c7d1106152b60b883b2a95703742939301015d52a6085813ca94f09c41e483aca94b26dc4d4883310621b2c3bd8812a9471fa41f7883ca9431bd41da49a38776268aa4fc2e50f5d52763e8946c906b1cdc41a549b8416196222fc7430fd6117c344549989261b22a4bc2cf1309525637183a4a9270ef44c454918e6e20caa47c7bd102d52363e48822a9171f4c4c2548985ce08d2a43c6d3103552163e587aea9070364059546787de0b943f49467107952062a185b8a8ff10cc32e547d84420ca2a3dc3fd28b147e611091f8a8f30f149105459878a5162a3bc25b059551d624e873909f151ce1b887faa8e34a3c380546f8e1e51b29ddc7cb277551b6409924d106151ae13b83b2a8d31b742db54678dea0ed40d383aca8cb026c01a54638b3e15e2a30c70f2769517e0ad813aa8bb0884335545b8fc208ac9ae88d391a60cf2a2cc2df075d217642e8830a8af1efc40b5455929e1feaa29c8c1133d5146431887aa89f08ac876544d8dfe0a4aa25c2d3073d51260b08140a88f23343c8423984ae08e2a22c7930f3620f437a83aca88705a41c65441844225d2a1fc2df064950f61e493caa877057409d53eb8a824faaa1cc2210e3a19c2a1bc6d1102550d60c79278a867129ca085431831e509aa17c72107aa20a2a16c94f11bd50ae2a08568a85309c41d65427894e17742e3542585be1ebaa11c921129e26142b582f10ff5508623e825125df4bbc290541f90b226dc418541d8fa21ecc8ea541b9362506642b8812a82f1c2c3dd8812a82b09c491054078a86501aa09c42308755046391940f817a138aa06c7c51309501e3de85cd23ab47648ea85b71362501aa05c6cb105950268e385b7280f1b64416492988661c343e085410ad2248c48f89511252195c2bb94058d26111434453ff831e0eca942c6890d1e1b9c94293ff0465500e9268814a80324944d453ff83fe19aa9fec41f08c14f863d987d5278a167c8e58445127a4f8434453fb8f6a15242cf9382a7f31d043f2848527ef124c34453f58e821f94348868904b21b229f9c5e510414fc685390a509da3eba9f7c25904654fb693d85b6a7d7167c2bb53e98e321f1c41053e78f6a195a9f2c99d0fee4f8e4a4898ea7c3253c34987f6a05f42b48528575205d4f7e4c189b0a7bb0d9c19153db90b225ba9c1c43327054f6604f80c4a7af215c4c853d582164f4e0af813aa7a3144427853cf84ca1b0a9e6c7b50d2e1fe29e5c27107654f261e283b2a78f09841c253c58a92167c8e593c38aee24b449e53c1848a218a9dfc09f019941b6836867521554ef634b93178e1a4c5a9c1c5cb270625529ddc22106454ee64d893b7a4f625529dad23110354ece2f18638a7630944121898ca75f177426e51d9a4f6215c8ec53ad909a21e29d5c1292753222c42a52c5813e4b129d3c09f018d4e9632b8569124a254a9d1c70f10254e863d9939f8e1e173c9cc939da462204a9cdc0eb01954e662a493978b9e))) (q (ReplayFast.packedGroup 6 0x2c4a9394ccacbf03ec17d8118acbb198c195565b82c2161c09e565983ee01349795657809a11cc33a8861116e08b2b2ac083010e10fc0188120aca700cc017843f010a0482b28c08100fe10fcb27c033044552ee01d814d009611fca5d564d829203fc9838124ac97163c087813cac93042c43656478a1a1182b22c23f03ee084ab21c26504ba19aab20c07d010216ba002c8f510ca0014228563f8e2a1392b1ec4810a1a4ff2b1dc319071d47d607a91f4ac7300f423b8864aa471224a914eef8f921f1c1114e7d8aea39f2768c40708023b42766cecd1da2103c7774ecd881610347665637813e49aab16c6f92c5958d6b1a8bb907b22e92b1ac3dd07c22e4ab19cb7d07ba2e42b18c0d31ca158be8e38830ac5b0a54b048292ac571c843cb83d52c531794414562789860374059562585f2054408c5617828e03e409253638f3e1eac1b29363026a02a299ac645266a10cc6b88d6b8d2a35aa99ac69f0d2e10cc6b44c6f8c8619146358c6f0d3231b275bd6171e7211d47a54ea99d524cd475b562385fa5332b10c7690d7d587e072809b01895876021803f0529586e06c9619811e02b2b04c6430c92540a63bd60918ed3aa612582451d51585e23e84791e6558560fb92f2ac2703640708e30ac23218c42f886f001b2204006560f81d20b2ab06c3152c053b8e04d80c89d773aec77182411d953aee12782451d75582e0428087071d582634a8c7aac0f0344432560581b2023c056817b82f607b2b01c6430c92578ab00d1eb118957fe77b8ef30986389aafec50508c557ee3288e9aabf3052409355f78f3e1ea432286470b32140423155f589261b12af9c379187957c6321864904be088a9d2c70d08664e92af7cf3b0ac63d5aaf6c5072a2157ae1648774abd3190c323843eabcf251c43053438fc20f7c9ae822b268557964d888dd073d578e12e8222abc33a9c784840f1dcd577e12a8234aab313b491654dd87aa51763e38828a5f706340c48034a5631ca43e8925494671f2ca2e4111814e04440c941438096050c7d142078e3a19a20a1c04d1f76013c7e7820702860d3c7e38a330f96271c7e992b1090e12047eb92fb1f994ac63e5804d1f76013c7e78e5b1f9a4ac47eb92fba5f63ed42b1831f1f2d28ce0278fcf1466271c7e94a33a44e3e5c0278fcf0ac63f3424092271f2e081c0278fcf083e396c3308a331fad4ac612c92b0a5f71fd43288b329cb7107c21f4143809e3f3c2c9804f1f9e396c7e98143010a120409f8fcd0206158c7cb41439cb63f4c0278fcf009a3eec90b8fd725f604fc0a1815b1f2e158c7e685f927f94bee103803102063e5c51987cb087e158c7e64a33840e01347dd95591f8e1fd4519856305f63f347da8667087d396e0278fcf15d305843434207809e3f3c10389c782c2162c343c4850b5d081e5748faf02ba3f4c0268fbb009e3f3c0298e5b1cb2537410386830d0e3f5cab1813f0276115c0e68fcb2bbe510c7e384030fea3f044e392fa840f01347dd804f1f9e396c72c8207006200bc08682370b2e021c232420782ba01347dd804f1f9e396c72c813f0276165c0e682071f9608dcaefc25504ae3f042018fc6a9bb2ba47d7815d009a3eec0278fcf1cb639641ab835906aa0d3c9128597039e04f2922c73f05952ba60268fbb009e3f3c72d8e59248a165c57486872ac61ebc213855729ba0d5c1a78fcb080a3f1aa6ec04f1f9e39649228e5b009a3eec34395630b2e17bc0a145978b22165c3d75245809a3eec9228355040e577ca6e8fc6abbf103c9118fc0a48b095412b8fc1081e3f1a904c89d11020462574cfd3009a3eec0278fcf1cb639649228fcd241247f490b8fb50cde3f5c3288ae90b3e2cca904d20906ae0d641aa834f244a1ebc09e84272a5317e42345209810a020c2329209084e0d64a9455dd84ae08da913c15b244d576e12a82630d1d576634893ef0d11575e38d84390ce157563918294ab031ed4ac05279831e177493c55d38eca1d8438055d18a9216faa2ac3e112ca0dc4a2a89b2ab9f1f7492a52cfa59e263aae6c5bf10b226dc9c55461a732173ca304779a80620b23bbc7790dce1ddaae5c7150a6a1dba4cec63d133957260ae813cab8f204c9189384ab8b204cae1d3d70fed570616787e31181425e0178232a0eb41d484b840321014f96395863d0d324f92adfc15f028156f631e86990ff24f8c4ce55bb9292267aadcc9a712d21d42adbc8571029170e2e19278ab6b1a7c3fb549f901a527aad9c9b3129e1fdaad8c7f72b5f4f8c33b55ada4aa1b6c1ce55ab918e253c4c283030aba1feaad4c94f12f54d161bc9344ab4f0b941d655a58d3e1d4aad1c6df0736260aad0c6b50e761dbaacfc7f50ad156764b888c2ab37533c92a559992a224faacbc90d12a556562468442ab270b3c460559187ba5432ac7c44f271626d4ac6c91309e1562e22791dca6534ca4208558990121fa4ac3c2dd0f5d4ae629492b8a7bb26d44d98951129e19643fc820b27b955d6aba89b4ab0b088438e828eab071d4c32c894d929a25e2a7ad4f5136555fe34f86592afe1fe2ac0c69f0cad55fe4a68990aafb2544a4d557ba38e4952abcc2e3023a0c92abbc6950cad55d64b48752a88309c4a20557382464872ab8c7bf077a2052ab7d25f10594e3e216938eaadb060ca1e556b8cea4702ab4c54d284d) (q (ReplayFast.packedGroup 6 0x5e26aba87d108125e0abc3c7172f0b09c414757838d3e5e06a7a92b0aeff099436455758e521c14958869f2ae95df6a5186f52eb55dee34b935caef30eec40a899f23d60f743ee92cb0db6500abbbd4032e9b267c36d974caeeb09c4ad35773890e118295fc2c1257d53e629494f8aee31764a1a529d8e2e12b494e576f87f60ff4138818f05ca0ecaa81c7232baa540c149576da9660b2c09081f3038d5daea6792b0a807500c92a530f8a724c3abb4d571259a524abb3c851113205e2bafc36d0fae1fe2b3ec63d2cf952fe32294bea8d72034a35496d900225b2babc6fb2ebd506e383941aaea71c1cbab400388e2000aa9bc0452a6d549e11f9526acaf0914b2b430b82ca0c2aa2ac7d128a954ce2419532a9fb055ca7e53c58faa4f1213bc80d04ed4de602b9378ae530ee4ba955d7879e575ab83c47f2e5150ae3de942aadd71c1cb83569781fe5a5aad1c7d12dd5563e0a481ec8dc31cd4ac745c38dc2568a2e0c5c10b85542e36a950aa7071f049c157618e825d82ae7c7292b9d5d463899750a5f3014c97c56fd87aa5bf2b2fc1512cbd59d606b9674aecb036c05754858c865212b30c14d2cc1588e11f9622ac770594b1d576382925812a89c0d12a2555961249564a8830f14a2051d98b9a47629e6c7d327994b7e38d92deae830584ba0401584be0052b9bc5072e6d5cc62439730ae57097cb9544d78922135a281c4870a055c461e99710adf70f1cb7d552f84be54ba9b2c26526c95ace12c96b2a99b08fca6655818e0a5602a6ec71929b958b6374962caaab0594aaa499d8e622672ad0c7112b4154862419520a98b1fb4a6254e581ae53927d3c0e31f4d537e0af94dea7631f649d8498d8fb226324c3c147130d26063ec898092e720144b9498b8fd2262a0a1c0490285396e2408e5a9dc7039477154398f9650e29fec48127f913ee24184faa71b07fc9c657618fca57624b6c63d12da4a2abafc113014e064abaec3b905825d4a9a3c3bf05824d1ca9e575b87de569aa0dd41b2b9d5c6e171971aaeb349dc96d818707655d5ea0195ceaeab0dc43fc53458f724d1296fc5e729b9063605e8643094e154c27287010312063421c92deaea70f6c9949670aea30f5441f8826ae9f48f44d58816ae9b47ac1ce55d78f9608844ba95d704e609bc01a82e3023a0ca2a46c3d129195d2eb518688a5b34b641d15749a3d24952ba3c6cb0da65422ba2c7ed0d214b9613092e4ae87098c36457418b1a04fab9fc983119e0cf2b9ec34924455b6621d96d9087d5cee23d80e310a95ce624785aeae2f0ee4b8b56b5890614042334015891a5ad2002c7eb0d1d000e0278575002a0014001889102515cde0f1939aae6b021c0428233005e04fab99c04b029a218a9c0c1f70421028607480c901424e02aa4c06700be02ccaa48434ae631a0c231572f81d6141cb96c1dd274d53ee24694faae57199411155378a6a14eca9b843aae5309440ac8862ae4f1c5c3b9572581d24f62b91c001000605e29fad3f50d7d5c86013843aae3f1b9c37a828ea3eb03ac064467d84c647d2052c0a7014a1c02281c67d0a06118ab8ec4d92d455c6e1708034aa47107ca9157198e7e128c38a8700ae2f0b44b38960106055c56387849b0b9e132a97cc15d25f11f9e3f3932ca84b2034a125713877e0de49aa93d727995c462f38362ae1f50f4907970d8316061c93551ef81d247baa15c5d128555c2e24c84caae1349843aa570785821d4ab82c48308c51e0e39682b28dcb1e143c186e4ae070fb4a2c57018bf617ccb7fc5f71799517638c945cadfb529c390879b10515bee91087c92df31bb441456f7937220cab7ac7bf0ef15bce10c8208ade3254432e55778e0a55da9f2c7df0b3e4f92b77c71504c61dac95b84dcaddb1c1cab856eb8f661de2b74c73b0d115b9e8e3938aa3bb113c34b91dcadcb487cb2587aeadc7164c09e56e182be0d2c09d56df90ca24d649a85a8aa631184b3c84648227044ca9856dd898e5b6e04680d1015d5b6638d866aadaf00f423a8864adab13a47f456d3890a0222b68c0e12d8d59d60499674ad9f05ec05756cd83c657b2b65c90300d15b2624484d908755b1e43296c5914207b2b61c4b708755b0644d81ec852f0744063428d851a1bb414b56bf8b0e16bab5ec89d03d95aee2b885aead73186c3ba56b78fda1b12b5ac6650d895ace3418236a41348240f656b182da5a1ab57c48d087d5ab61038222ad57122c2d756a982da5a9e24985aead4b008c00d848925f1521616e9484ad47107c240843aad43037426180aead3f0374b4ec4c7015d5a6e04780aead3311bc228569782924c1c093569584ca0222b49c1c929515a4604680d101815a3eab1813cad1b05b41c6568b890a1182b44c25f240d283e5078a0b01115a1e132838eaa83013caa056858036008c0445683803200840444317862e0c243d7567383b259ca006d2ff00195a0626480aeacff108421e567d9306255c33d567b84ca1b12185c12106160c643d756798e861a2ab3bc24900760554070922aace7161cb395525891a5492b3ac4ed018157ae38b95eaace70584a54450989fe1424380567187720f6c4c4566f87e608cab36c7b3102959ae3ee83e106d24b9c92a553b87a254eab34c4230881599e2fb85eb26074c0c6f656658e224cc2b31c1d9295159862ba8126aa4f) (ReplayFast.packedGroup 6 0x30341e79827120e210c4208c08b04f178c05e92a1304e070a483c72d30520f3c4208bc90bda1c245f985cb0936602c5fd9439146608842168693051a1d4c0558979120e1342c14c8431082600ac13c6372aad60964a79754aff312bcbfc5823a87228cca4284233039518e3ea9462aff317b4bfc58218a6210fac0fd43914666076246843ab03714a4c0cc4a309c5569638295a4b02f0f6c5db57f99082210c1e797f9079e4a8437f8273302204740c957f982e25fe4a1c8a332b0a1234139843b302b00c40c958138226064ac08d4f70c6e5ff2a3ec7cb28f90ffe20683ff2135602e2198edeafef3b7c3a9855f12f6253c3fe520b8e2a482aa4bc7d7292d476e296873f0ee53be63f5932a895f12bc42188451c1e602c64283790f6e2de45ba83c92ee24da46f685432fee50f48e98275059a1e8c17283d719c21f5c77c875f0ed2488c3458e070c7a476a77cc4af10865fdc8e9943d05ca0ff44228e0f30160e1c16683c916f22dd4bb88ded190a0de43db92a31af6172c77c980f8bea373ac06c49909a1602e16f943d2fef12bc42188452fed60260ce8294a2b3172c190832504161f2c8ac57bb8b3e373a87fcdfd0e761a5c7034ff1842e0a52257d7bb095e210487f8ff107e2600ac03c19d062a0a32c02c10b2dc1452e77e85610ace452a7f8d8011fe1600e1608c089fe35fac87f82b910820e1cad78ff123a5600617294a6a1ff20dc87f57ff9aee0dc46514ffd9ffa157c80057fd8bc602f40e357f9981230345f98bc920f22feabf4cc0d06e22e8a87fc27110825fac1e494a72eb60bb487f83872b5e52cc09097e8afd70f0ca0a57e9afd23fea7f8c6232fd23fc40cf8ffaafd3185430d91450ac2450a87fc3872b5e43fabf3c49d0b7d4aae39592aaaf8b0dc411597c4af7f167c5f3576d80fe01f41c656518d321d4aad7d5af19020da466e55af86e25efaac1c6ff076537fe5c78379181937d67048df50d2e37faabfc69f1c0512be2578846a9b318f43f091db84565cfa8accdfd0f8210ccbfc90af8a8642ba257c4af0bca09c41e5872110521e6c1d98183181544de4a8890b272112be25791338bca54ea886c7052afd42be24d85bc895f17942574ff99ff244dc2b191329fe344c487f840d20f912be13883cb0e425174414879b076612bc15c94b3257a063c0c381830242437c5fe91db010e096c131910d08860a540cb8ff12fd635e4219914d0816427a7f8c69f1fe2456420590ae9fe31a7c7f8897b128a560421985672fb640128edd2292ed9443604382630886443434f97eb23b635e2886d13b22ee5f6c2e597d8a1bf25d47dfc25b05020b2cb2880f509bd3b7e382869f21be5602257c27107961c84414879b076605c4a2e961d24e20a4c105832b212a4a8c2579771030602e40ce93d91dbe0b047df50798b965f9a7dfc70529b23efc83c84331af21a7c3969582a1bf25343a950798e0a536432e894512f63fc483c911f0816110cb0591049fe31c14bf5869f2fc93efe8878ff12fd6159c34f910d2b2a444276fcd672fd23764160872d0e123b7c86f8fbf054a56babfdc8c112955fe6acc865cafef060c60857ed9bfa35ecb3497ecafeb1b9cbf9c6f309b910862108440afe309841c657ef9ff2159c2b09133226e122c21f57e78f821c1434f85430866126cbf38656afdb10cc2e5911eafd737ac2e58d78afd337642e58d66afcf56642de56f9adf20ecabf2c72d0ea556be2a185cb09363b6cad7421b843600d2bf1c4390aad5f86210843aafbf0ff41d757dd80d2247428f57db9af20de462357d998d20de46f557d78faa167c3fd57d58d26082c33557cdaf9a320c1b48cdeaf770f24bea88412f755f561e483d704e20eb43cd97d318221c84b1457d387ae4b72842d13908024212be8c16702413c0e02b845d00693be62a087d50b3e3be43fd86271e06263a9fbc5af0d0e4fdabe7c705257d56be92185bca2ab56bc3fc51038d2a381a83bc51109bd400e8818403080a41da781cf031dfe230277ed1552006158c8a64ef98a821f542cf87fb1dfa3be4a775103a206101c84157cd86f20dc461144298852155abe5c3cd2f931794a2e57bbaf760f5cbba97c787be2e8abe2c7d30e4e1a6433c93e30ff15f0e26f84e3008a49dabe0c8030a86260abdfc3791841475e33591d70ce15ef638e827f0cd619c424692c0af7717ec42353e58f6e4f92bdcc1832b9d3fd68938ff50ac6447aae7c2e507da0ed2abec3e12b9d4fb6933854927da26c2abac69f0f6a1c14aba92b1057226d4abe828eaf6f1c5c3ba534d8e761dcc9a6932aaf6b089415757b38e2e187c3b957b18d260d9c3fc57af858255d2bd6c103027956a63dd97ab2b525e8abd5c69f2dd55ea605e81ef03855e9e3ee91c723d6495436d92caaf4b1c2c3dd8658af471a7cbaa57a18fa21ecc47588e910ae471ca798814af3f09a432c86570ff21fdc1bd837d08ee083c45288a71162217c15f841501a6534c156873304595bae39696eaaf3b1c5c2f18535017a25d4271821724ed5e6e1188208af33129c05e872309c95d563eb9754af2b09c416f8975042e5e52bcbc04300f2010403b838d06415e5613892a312ea1c8c12d82cb008601b4bac970eaf2700cc2139760af23085c104578f87fa0fdcbc6c1832f170b7ca1e538f8a6a02f4aab84df271e25d28fdc53723f5)))) (q (q (ReplayFast.packedGroup 6 0x28cc6fe96690c7610cc3868ded21fe381c39986970cae45dc8b784bb129543fe3f686892d4617bc1fd915c9dc30f3c6bd910f2216172c1fd896f8bde37b2434c4af120e41e486f826907b60f3c423871707fe35ec22e88050f6e3b843af87690eda28cc6fe84330e1a21a4205896f1bda61043fa85ef07f6188c30d909892df0d9c386843305ba1edc2a185cb12de0e544b99159127a045c490856e92df172c2a184330c7620143db98110fea1fcc2b4892512dd21a66bd870d08661edc4348ded220a265c4a888bf0cae1a5c70387ed269a1ce46d6966721fd4416beb983290d335ec38684330c76172c24d90ff1c0e1ccc9e6894f10d143fe3f6932b0d1208c4b51917d2e7a4532770c4af120e41e486f83db108e1c5c1ff8d7b08ba0b745bc87b72c8637f4219870d1dc2102cc054ee19af61c5c16e8b792c8637f43868433079e1edc87f8d7b1bfa10cc38b8b7916ea172cbf691191dba4414770911f069a0e041c19595062e4c3cb8f877288bb241c257907921be33841ec82d3100a0fdc134845d16e759546f6445d908e2dcc5bb85430b96126c88c98350ed228cc6fe43ff895e241c83c90df07fe5eccc2e88451aea0ae439083d529ba20a46fb87930e1a10cc31d8b5f16c20ee41688379100a1edc1ed96712e2e238446f91eb022e2544490894f2b5623a432b865d2fae4f343c387f108261a4c1058dc91c0215a40f5828f2e3e1a242e581c104de117497d8de6b0c318f43988970b0bf381cc1c8990b0bb241c257907921be0ffcc2dd7b306f259c446f894f2fae61666e798578bea30421ffd53b07fd15362a687aea963172ca5843ff920e35ec4238b7907fe0b7415c87b70e2e0f3cb218dfd08661c34c2b90ff2cd335ec6fe84330b9645a46088421088259a4221936722e617d4bdd5857920e35ec15c83ff05ba2de442387172c8637f43868433095e41e486f87b7081a602ec0590ff9bda43fcc20c65712a2265c91798338bd2373ac05cd7b0e1a10cc3db85cb3016604432b8395129624e44b95643879e1f2ca1c8a33044251f49dd9643091a0a3405c9218b023126c2a18269100a1edc31d84330e1a195c4a588c112d61f5439c8c111b9e18246d6580b9af61a4c5198dfd08661a5c703873b0fda5c9c34486372d46427abd9cc85108a31fa1ffd53b095e241c1fb907921be20143db8d7b19c20f6c1b887d705a609a41e796551bda172c1ff9162acab17bc60850ff8d2628cc87f97b287ff33842a185cb093645141ff9833288637f41328a32a1bf34dc4228d30a0f3241c3a488470bca610448390df20f10ba61748034a45f1edc91750df8e92211c7dfc71f07aa537405e984d1f7e52cc86f91312aae604427284890a6e0484b2a9684a0f30b04c209079120e1d24423980b30ab0de4bae580b988e1cb4c0594dd18e5614e3f6868eb0a349ec46e984f8b7a1b8c1d057d78f6e5f5ac1cc7b73071613638f83d529ba02f4950828d0dfe09bc27298112caa088aa4dc72b29350e8e37183a2b09710ccac058498faa1fe29a2c3b92689611e21f84de897712ec4b558458e3e5c42c21c42d022e15babfbc409081e4242917c7d5245d41e64838749108e0f5483c549b8a261d4283cc9070e92211c39084af20f2346c2eb945d1a4a17ac680872b129a33cc253861f09ba10b41608ede929b1cac34f87050866144cac0894d0ea141e62578907308230dc1bc8749108e5fdc39087b70bca537469287050d3e41e467994f9017a0b04680872b1dbe1d4c216897b09ca2514a4d9130a0f31c142a187b7093610cc83c958102e2254c486892509a215bc055811703895fde3db85c90b9651746798d2529f21c1434f8d010e560b04bfb52d9a5b225cac20c9070e9244cc423583fb04e25ca483c5fb120d60f63ef8984b07708941b3835caf23178c05e8ffd2f214ca61ed826905824ca41ce58398c7a1f4cbe058378bc65ea2c1ac7d706e21edc31d870d0866260c460973f2b3a23ac4c88905044e1ce420b87fb29fa132ac19c63b0e1a5cfc150959cb0631a4c519576185c25d82c17c7410fca1a2ac16c59f0ad537fe1338970920f210c42084af120e37fac15c105024137fe5db8c091bfe5d745c75827900a24f44a18985247a1b7c1d255ab8f6e56aa857c48b087525ce2e590ae920f12bc4b98906b02f575cc1157e9879e1c8c2f180bd12ea58740e181c50442085c31b811d29ee137c2529277229701cc21f4ffd879e07c408f97fc9dfb452c7fe8efcaeaf12742de49739082303415c8843108220244b987e92eae5fa4c0b575792e61fa415c884310822024bab9817b0462fec6048bc90e5a602ababc7e9079e210ca5988370c46187c2f996632ffa53dc90e83190dee17b4bab57918e461bd4aa295d52c3a08748fd576184de5e42898c6eb0dfe0a524b9c8431082605cc1383f51812210ca5997f10f6e0f3c402884112e617b4bf497611de2415c8988ba317e62f241ca83970e5a1f5c2a1849b0e125672bf4c3cf0bc602f40e1863703e6555c165821d2ba925cea5997f10f6e20140b88ba32fd225cc16987d71de2237c4c285412fff17cc5f3576186e21cb4a5997f105725ffcc058cd1287228cc9dd981f2d4610dc96082e12ec160a6021803f05195fe60c98105038d241ebfc8906817702ec05b80c4b03b553cc0e866ab04f21045db49079082) (q (ReplayFast.packedGroup 6 0x3dfa847c6150c46423ac08c47d2d8d602e1ef8ca48b7717342dd580182e225cc5fa53c985be4f22bf6c47d10c55c2e219970aafc71a4c2168668af67082ca7f579582e25c42aa1c0d70a3e550c48a541582a215aa15ac04d00920ad286fc3bf188e292ebc797ea906f10cc86f41fd87fe07f495246a9876e0efc634978f282907f61ff81fd0d520f6cbca85fb106e185430d85f30bda292c8c2859f17c55d7624c8970aa5b4c5c21986a70ad215bc32e85a72a5a0462b34c3bb0f7a59a413686d32cd959a61dd87bd06e21f5c16992cb04da237cb36894f0d9e15643fd515d8e7225c2354c3ff03fa1aa41ed85fb0bda2fc43de85cd07761c1c40a89a51242150c47b899f1356216c8f58939134e25a445f89ff05821cb488f94d32dd64e2420a84110eaa034c12888b59fd205548ae48998fee156cac046a983fa0f6c0fe83ff07761ef43838815134a23444a7899f23d626ac42d82c5134e25a445f86a9077609a4160872d223e534cb7582af073a024c355869905ae0b640bc822d116a2262b28c05500ae1a42a8ac6ff05213b863939650858b0dc43eb82d307b23b84beb841308220cfc162969684db267c8f589a5129e23441b887d705a63b8496597d70ff60cfc13685a72a291aa63de83bb0e0e20544cf89390b9a4e243de83bb0b9a150c3838815134a248447b899f23d626ac42d89a712d222fc1dd82c10e5a447ca6996eb082a104402480d31fd21aa4355837d28a153b63eb94ec83fb07f4b34975d1a595e562fd8c06aebb5d7496e8c06aebb0fc4603566983fa59a42fd8bb2aeaf269440b573d86e25f5ab8fc5cd290159a60fe83ff106e17b4b3497eb065a0e1cbf583c925ba5cf44d2971eae7b0dc43ff8b8b077e3bb4a42571f8f7a2e2c1df8a4b102d5c462a19756acd30f2496e9775173d52163eb9484899f58142675485859e56aa525c5cd17dd07f61ff81fd1495512e0b38686a603063cbc55225a602147a525c5ed149541de1e497709497292c2fd8bf094971ef438385cd1026267c49c85fb0bee4e245eb41fd87fe1c1c3de81fd20ee0d9c1bc83711496512c91289a72cda204c1db84090b9217b453b97170e4602f434f872d2f563b7c4bd842d128a1394bd2820b226148962f68969101230ac64487e92f565bac68886930c861c6c3e594850cd220dc2f992252fc5512e525837106f20d9ca2546798e4e1a643e98678a897512c4d385ed2e21512e2f6896928965facc008c189497292c1bc83710bda1c1c40487bd19ce30ac64485d10fd2204cc1189a71a222544c255595878a5dc2525c5ed0e0e0dc41388a4b134e25a41bc836728965fac61d86150c4617dc2e88c4b2cd24aaaa25c3ef18325eac16f83c32776330283bc1fd07fe512caca90790e0e1ef430a85f31a065f5c4cb899112a225a442b953d20ed5c5e53a8c2b2bae344283bca7714ea30acaeb94f9017a344467a869f0cae1cac3a8842d20ed5c4613887072cda54f41db975b14a63064bc89794ab2b17ec41b85f30bda5fac5ee8b852fae4f5ca9e544b83fa0ffca2595950c2a186c30f85f70be617b46818ce719ea167c2e88513235d565638385fb0be617b4aca899110ae09c452556cf8e3a19b2525c7bd2cda204c1db85d12eb632645248a4b2ee1512e0fe944b0bf617b45d65595afae2f72a25c1fd07fe0f7c9a3832d106e186c2f985ed2fd631541c3859f228545f604780d92d9d07f6aca917d07fe07f4a2556698806103c84d41fd8f7a17343838813096e267c49c91cb0e5a150c2e686e303f9512e1ff87bd0e0e173440989a5129e5f5ca255667a9860492b2ac0fb0231482607d814f241105f60be81ec91ef00e401e856e85b7150c2e685b7092e53da0fec6dd093e12741bc87bd0e0e204c4d28921134e25a445f899f0ffe5eacb7582c10d521fd43f987550ad215ac460843501fa23cc47b82db122e07f428f80d70561565e34c87d30ff156561ff87bd0e0e173440989a5129e0dc4beb87bd0e0e1734409944b933e24e49c49700a2fb0ffc3de87070b9a204c4cf893922fa17dc2fd9389177545f61ff87bd0e0e17348bbc81322df267c483c93912a912be1bc934687ff241c1ff84af108a383a8aec47d28a141e625385e30c3e50427dfc219087d146631e983c895f241c1ff90791c1612bc70785e11f7d12be257890707fe34d483c8d790582320c1dc870916de2dac1ed8518a2b322dc42948cb924a232a28cc72d2eba59c41ba837711c247ac45f896911d2534c3aa841501ae1464b6350ff8a265c2a83cc90720f2179442350df8ade52c408b80ab037941e6a9d90788e9710cc3e0863b0936172c3848951121625c498b874b099541e6483884687ff0ffc87f871f095e241c83c90df2e225ecc1bc97290e3e5c442f082b9309943fe48384af20f2437c87f985aa29b02f4a08955709be0a442529524a1ff0ffc2f190fea23f0f6c13483a0a21f04c40b750ff87fe241c87f8846a2171fb49a650ff8a6a2de45ba83cf21fd42a62b190a8a20b0f3c05e9557254143fe05e95572fd25e740bf8c109dc30f64a2548698e765c9a1ffc61507fd1176acb94b087ff12bc483907921be0ffc22e953b2f6612ee1bc972888bb241c257907921be1174bd9837907fe5ca222ec3cf120e211c1ff8d7b08ba12bc83c90df100a1edc1ed826910d23b843af87690eda) (ReplayFast.packedGroup 6 0x7f44219869069a0eec40b89a51242150c26782dd0e2e0f3c84582ef065a23dc4cf89ab10b647ac4a789a7117e25447bf81ef22962ae455e8abb1ace0f6c134911f0e160e740b8878905ae5e7c34986971ade1cec3f6932b044a08bc7df862b261e047c0e04fbf8d2626ac42d89a51242269c45f8fbf0ee61fd415c856b082a0ab40699208a2970ffc7fcc7bd07763fe2845c2212a9e610ca3e4f7f87fe1ef41a683bb03fa210cc348817133e150c49c89a512420e445e583fb12e60f6c8b1862f0c56422c7bf915e899f0ffc3de81fd108661a41a683bb102e267c8f584cf229659c4641514b83fa210c26783ff069a61a43de83bb102e267c2a191eb1d2259c4611500992421ef43ff863b262e10cc4c287f10ad13efe4d5885b134a253c20898010ff13a461dd8e90899f07f41ff87bd069a0eec4219869102e267c8f584cf269e337a267c3cf05de0ffc0fe8843069a61a43de83bb102e267c7df81ef0a8647ac49c89a51242269c485839107ee0f6c8459163309e53b43138ca522c21c3cc1e85a7099e3dfe8b180e1241215bc80484c31efd3efe2a183bb0f7a2e946078e9187b253b21a6c1fd10860ffc1a68e911a3651045908b250a6a452cbec82710bc645dc05e94f7079225d426f960b094a3efcbac5441877e31a48a5d14b2f1545de13885e3017a53dc1e4897509be1294bac91390432594cbf74e91869a3a448bb52db8d6a28ca8bbc1fd10860ffc2e687bd22ee30dc1df8817133e24e4a7c92daa2ef07f442183ff0a6a45da96dd1c91a0145de2f18a93151e173405e95d72aae3494bf492db282d3a46748834c84ef1fbc13b459780ae4dd42cb81149d230ffc0fe88431d220b948bb94410f7a173440b92db287951061db83bf04e249045c852db933e24e40b8971ea2ef3a4417281fd287a452e0c383c50bc64d4429a8271017a53dca20979d09be12948a54e9183fa178c1ff85cd10863a441c397cd22ee0f2489c51778bc64d4429a83bf148a53dc96d86a9a87a1aa4a534e9183fa210c52546a983060ff21a6c1fd10860ffc3de9869069a1aa46bc8c472fb60efc40b89a5129e5f5c6a885f517951aa61a683ff03fa210cc3487bd0e1e204c4d286a9129e37acbec97d71d0336dc2fa8bf48d530ffc0fe884330d20ffc3de9176869b1aa41ff81fd108661a47408cf31aba203455e8ab905ba5facbc581711d2221644d494171ace61341a698169d231c5c2a18abd157216f4b8884971a861cfcb874e8187fe1ef40fe884330d21c3c40989a5129e269c48589510d523a046f58d1b078a2c8459282dd0e2e09c47488367309a3764a3f93910416125cbc3875f2e1d3a461388717078a20345908b2505ba5f5c6db87ef302e37649c893cd092e378439d970e9d030ffc0fe884330d21aa41ff87bd0e1e204c4cf8939134a24844d3890b12a20b740fe88431d0234d454987171d22349477fca330ed2590a748c5430f7a4c5c21986a52c2215a2740c9731c4b05c4bc546a983fa210c35497cd070e0ffcc3487bd0ffe61cc40b89a5133e253c49c8e811af235746528c470fae52143fd8bcb0dba3bfc77685a703de16ec0dd8e9122fa3892740c3ff0f7a07f442198690d5261cc40b89a5129e231c4d3890b2f9a0e1c3ff870f301637ac58f8b23199631a45fa87d72eaa521416794ff03de1fec36e8e910606092c740856301b21342c05c3ff256b1ef47fcd16f102d3a062d2986c8d533a041ff81fd108661a435492b51ff2602a95ac3d71a362fd486fc18328b13fe61ff87bd102e267c49c83d703fa210c4b9817128b2552a354ce8103fa210c354954a9d0307f442190df2f9a0ffcc3487bd0ffe61cc40b89a5133e26ac468894f1272216c209841101be3a046bc8d5d194a311c3eb97d7290a0b3c36e833f2d2e16ea740c1fd10865f341ff87bd102e26ac42d84110826267c49c89a5129e23447408d35151a346c64992b512e53a061ff870f03fa210cbe687bd102e26ac42d84110572269c48583871d023fe46654e8187fe1ef440b89ab10b6104c20880df134a253c46881fd10861ffcc3a8deb18d21f5cbeb9485059e0cfc77f8eed2d2e069c740587587fe1c3c3de88171356216c20882b9134e242c7fc81fca56b037c3eb97d70ff21fecb4b847f049e169c1a081ed009a4ad27fcc71704e20f241499139015606dc31394b1085a3fe2c39d8690f7a0efc6348c4722ef1c3c8bb50df87fe07f442198690f7a437c69a8d1b19e6324c38783710fae204c4d389a5121624844a797550ff611fcb08c5a72c2161c6209841101be61be12796c6ac231a4c3878543151a2a4417787bd1466349421986a729625c542b780dd2c21437e1ff81fd108661a43de86a9102e26944d5894f10b6437c6bc8ca5156e2aec1b887d72eaa104c20887fb08fe037c127986d8b4e5b1a86fd78d21bd600634982b90ee5437e1ff87bd03fa210cc3486a9102e267c49c83c505be6004bef46a987fe07f442186a921bd61ae91894168d530ffc0fe884330d21ef43878813133e24e4bc5817112e61aa2c34c5d10b9a3572c33c4e33043608427251f187761ffc1ec82d30fc61b3c8f88814b0cb47acc1956df88fe5b7ac31d83312e161762f197a9879e5ea2c2dc7430d1161361e793bab083055cb02583d8dc6126c9658ccab06b150428c58338dbe1e341ce4f7f836e))) (q (ReplayFast.packedGroup 6 0x616e3f6985a9eff15047bf58d7893237fac6ad601060d634e39d87ed316d634616887d12a130fa439b82692a11633e8f485b886c70f4c1b158cd930a24f42db536d8ad64db42db58cb8d3e18ec3e888010f6e26d44d98951129e22644c258c98d6a1dc2c63c739093225aa8aec49d22b94a6e94d89b2b18b1bd414958c38e6e568ac60c7110cd153cea798812b17f1a5c4c658bd8e2e0a4a33dc72f0cf550de93d8857286e16eabbbc2d12e8e5ddcab858bb87d220c2c5cd8b713494e769ce91c8b16f1f542cf8541125a253c2bb9405245d5e662ee979893130ef44c453c5889e4f12c5ac70512e162ce24e93e0b16307040e3809d0325031e07380c6b15f063ca1e57518bbe5d42c56c5d127450ba617382e8b15759a440b50b3881642b43fa90b289671bfc25884b32c3a00d2c54c5df2a75629e1fd918ab14b400c8a1421ba8fe086ac51c6ff0b8d62863e89896b13f56ac4d9589d80860104194589b8e6a1264a864edf8e5a3b7abd6c15b2f5962664158a4ab12f0f8c418496d8e5e25b2c4ad3b91061624e39b9274ae9726a49d154ad8e765d2aa35c7eb28d54e462a18803134a267c4c28939059a52b44b94dff9216254431d870d1bfe4e4293ad27512a96246958935f3095623e35a845eae971ad4ba58668b11b0984a21588ba05246f42b191a2b11349eca34583f8a860dc43e888010f6e5f04b9f8991044a60fcbaa479190021e42c43d7472ef161b62a0986cb10b59a41368816b0171edcc055883879a4a5ab17d62f131d61b6c369817900a2374c0b541fa83e25f21a6c34d146562064cf91c7256161fe2cf83fb230d61f63948707280561ee34f95810abe1fdaabdd57b133d61e68f49384aa170f743e8880106f20b441dc950b2b5656b646f95ac8f23542c3c88985247a56b64d995acae9f4a2cc1c89b0aa171b7ca854989ae9e2622c3bd17522d6158c80a570383065c0ac3ac17f022961ce05e81c2b0db2644beb5863831e5162c27c69905825402a9fc0812a7d49e61e29278b087167c8ab583f8d264caac1ec94f245d60b61e68826a387063c8e1581d8fd220f2c0cc7e907e64cb2ab9c5410faa55cac0bd8331305602e2a185cd1d2155ce4a7892d0b3e55ccbeb58018e2a14acc0c557386ce55cc2bc57ef8a56128c27057e382465f8abf4c3cf05be09c4b878975042e5d62bf2c48908855f8e1b3921caccf03e40a39666a8530f2ca1457dbafb60b6abadc2712eb55f6e4c795938fae564aa77c80505a61f5ca7782daafb30b7408f838306495e7e3a08688aedf1f54a77922eac230b04bf2559f8916110aa45c2c1291554b62a1983ea9171cb43aa547f808a010c338421b84366072a39c3f121bd503e1f892dca7071a4c22f42db8fae51ca117c543270507f60fe822f28c60b6a1ffc715094e503a16dc2db045e07f442183ff1af251fc69a83bb0f7a1c3c2e88813133e47ac4d387ff07b609a4c1985eb2b3e36aaa3fc1fd05b6210c1178b6d16e241da16dc22f03fa0b6ca31c5352865154e2a0982c85b708bca3f83ff05b607f4421855295731504a3145538bb217a42f583bb0ffe1c5ca45836706e254b44d389a5133e253c8f5961115722af4bed8d511a8632941ed826905ba613491787393066359c34b870b1ade25c439d84970aa558461dd85d90bd617a438b948b2a5a267c8f589a706f21ffc2e8870f0bde0e441fd83db3066458c1e78c5304d2567e39c975caa5b0dc41b391cf26aa5f6c6528d6729db0b74c26548b87761ffca4589a7134a267c4a791eb2fae35446c483db04d21c3c39c849930c5522e1dd87bd239e59b49aa8abd1aa2359c1ed85410faa5f5c3678999059a0b4442d8c4708220ae4b21547f82e20ffc16d83bb03fa210ca3f837129da522c8e754ed86ce0eecbed8ca5223e0f3c16e923d277626ac9aa8d66a8ff0b6c0b883ff07761ef4a3f88172917267c8f5911ea8ff08bc1ff82db077607f442185d1223e237c4a797d7288317a46a851618e2a457e2ea914d894e138a1a6c693245d0b6e30f822f286608bc0fe884307fe0d3416d914d239e26944a7916106f2457a8b0cc371482291483b515fafae17a46878b01160a41da8a6ccf315722af483b42db879e0b6a1a6c22f03fa210c1ff83b7077e0b6c61b8a41148a5dc216dc22f0bde08bc0fe88432ede5fac5dc422f83fa210c16d8deb045e14d41ff834d0bc6457cbec8c6905a21c541dd87ff07b609a4bb496712e521b2c36688e111be0ae4ad588bf229a1f3c3e9934d1bc1457e11781fd10860b6c29a83ff069a0eec8b0915f133d45de3fb855f0cad45865908b2526aa575c6ec515f877647ac88f8171099d0b6e1ff834d03fa08bc3de83bb0b9a205c4cf89390a6a0b6a8a5c4972395422e09b85510229133e2f180bd2aae5fa2117c3ff069a0eec0fe88430f7a61a440b899f23d608bc267967118d13fe698b84332b3d133e1ff81fd108608bc6ae8deb069a61a438787bd0776205c4cf91eb134a24844d3895107b609a41ce878f059a0b5c16c82ef0e2e0f3c845952d1bb108be11783ff069a07f442187bd077661a440b899f23d63fe4b388c46845f133c1ff87bd069a0eec0fe884330d2205c4cf8939134a24844d3890b05ba08bc6bc8c0f0e1e25cc0b881ef0a861c5c1e7908b106e37ea7dfc63d29153dfe2cf922f2fc615a2117c3ff0f7a) (q (ReplayFast.packedGroup 6 0x4b6e38c947ea5571ad4336501d8abe40727a6c84932252536375882890a74b349a74437928e214a1cbcc030d32302219fc147072d0b1631d863d1bae4b6c6ef426d886e0cfc16987d706e20f64c3682c50be664743db826d129a17b46da494d867e0f643db98aa886f0b1421b85ed07760ee4162834303fa17ccc8e83710f6e319c6da85410b3e53bc31d8f071eaa375cb548a32886f0eec162834303fa17ccc8e83710f6e0b4c2a185fb17ce5f5c2cf899129de60e47838f55180605b49fc85ae872f03e4a6042c587b21edc21b833f310a2534162834303fa0e5a4a6c2c5086e0cfc1ec87b7068662146f642c5868607f416283d906e20e4419687132f46175c41087c90bde0e1c1fc9148886f0d0c0fe83b90776648c6428437072e37b221bc2c507b20dc43db83430fae0b4c4028543086e37f431d97c12e7e53bc4c882250b3e5d549e68dcf0d263be470344378f6e28cc34986b530be5d52162c2c50bda10da467c269073910de21b833f07b20b14c8e87b7310a253221bc2c50bda0eec162991d086e233c4a6c5fb17e5233e1dd834303fa0b14c8e837105a60e4419688cf0bf6300c1fa92d6919f1edcc75443787760b14c8e85fb18110e9638492aa858b0b142ec82c50b6264744239669072f0f643db834307220cb42f785e907f2373c79785410b3e53ba162d91d07b21edc1a182d3074a17241cb8ded1bce0eec40b9487133e233c475899123d60b121cbd91d108e646c1ec83710f6e0d0c3eb82d3100a0cb4c058543067e38346d683b90e5612742f18c851af654b44a687090a260e5c6fe959d303e50e47838f4d086e5db429e43a5b23a211c1a183a52cd237b21d2d91d108e0f641b887b706861f5c169980b0a860cfc1db8c110bea373cbeb8991325e0e946bd8171306d5e8e1b88343302e07f4bd1832d323e0bbc1c383d522795e8e1db83b9323e175cbd158178686648c19fc54307b20dc43db87d705a62014c369817119e23ac19f84130822037cb4b9827073e237c4c286dd0b7d648e0fe83b70bca5e8ac8dc5eb324664741ec87b732360eecc42591b868617dc6f6566987b20dc43db82d3065a0eecb348e91290e456c8bc899132360e1ac91c5f730160d0cc8e85f91821647ec928c68b23b1794c8e586d8f6e61b2c8ec34303fa63b61ea97a38e42209aa4ac713108a2cde2f2882686871f5c1a198ec8ab34c7440943e78e2621144134343868644cc1a18721323a0f9c3d8962887cf0cb41c389b107ce20ac3eb82d3072215641b899388ab326cc4a788d107ce1f5c16983712eaa0cf434982250ab22cdca8597d718be5e8c9e6991f18c52cde1a1991d2f911b7e1dc83008ab326cc1f382d30fae0dc44a782db065a0e1c1a1882b100a0e442ef86df0bde0fe4778855913091b7e1c883f722890d0e1a183bb32450d0e4d9894f05a664cc1a1993b06e25f5c4d9894f13621f5c3db97c12eaa18ec3499916874b237493d9494868764cc16987d707ce26cc4688343136223744a789b512a215c41b8833f32760bbc3db97c12eaa0b6c36f86cd0c7e190434985a7074a05d40b98127111a213401e8b36b2770f9c16987d706e264cc4d8882b07220cb41c387b732735f041fb8ef0b26726cc4a7993332725cf46da5939b26626cc4a783710bde5f5c5f359339366253c46883e70fae0b4c2f48371067a08943db950b2eaa319c3498a331bae5e8c9e699331bc964de3498a331bad64d639f850eb2673be46ef54f39322263c42b91c729e551c639f9470868701340258342a92b52542df575d8e1e5d72c98c63b0e1a63eac97c5cb1eb65f02c96c6f309c963ee402873704d225c2412c7c910495d7ec7d88de926f1ee4baf48af926e22baadac7b52b6964ae4a795acafe71c5429a849309165fccae55929a7724952c3cd8793231649e60195a117f56496390948cb2471f5c3d99886b2431a644ce591f98aa3be46304b37807628dc32e8a33166d64761db87d705a65422c8dc7b705b615642ae991b062240a2c8dc7b706e20b6c2ac915ab2331cd492a588785a60f9cc435917946636f2141c27905061c02c8ac315038d644e3a987512e761fdac88c73b0d19115e35b87eb0e76115c344590f816e12a4271590d888a15eac85d84b0d3e48bc6a859098f963dfac83c15b027d3dfe3db8f7ea86f215ca1b8395102d176e38f85db104d086e38887cb043522664a787b70c762262c82d747280563f62a198fc913322644c259038e761fac35a868882df4934a0b411b823605bac3dc7b730f563d601198f4b2031c5c3b858ff873a4b3440d58c98e766322c7ec5cd2af563860908083044555eec7086cd0daa55ec40957538e525d4ac7dc8c7060161ce2ee9872b1f31cecc5b45538f6e154ac7bc707102563d60378120a8a7098490c44598c76514ca0b442b88b210aac79c05300a207a2c78c045007e1392a5ed4bd134963be2cf8928b1db0fac41858ebb0722644acb52858cd25a8c942569991fa5a62a02c4990ea2501427853c5893a4f12a34c9a5133e261449c9468b1d34e8c926938aa90f237442b948707395066a0c8990b1cf057c09f58c98e226322c72c7292835638e13498c691331edc34f8898a77b1edc9de58e18ffe260c4c289b1134a53cac6fc6990ced63763e892ac92fb25f4c6dd1e924cd5dbe3db85412edd636632286bf1ec1) (ReplayFast.packedGroup 6 0x17b42f98df30e8237e43e587930ba217346a98daf0b3e3ff41e793f703fa0eec8ba52318f621e4c6d798b7134a36fe1dd88169b37366cbc78dbe9b3736fc6fc87cb0f622ff41f68d250776366c0b8911f247a26acb4c88169b3737e41dd82690f962ff46df83d70ffe1ec4918870f0ba25e6cc7f899f0f1a24e4c638d9b0c0a25546ec52318f96359cc2e8bfc9bef25cc918979a9b7f1f2c5fe8df31bf21f2c6df873b286e34946fb83bb07b60f3c8b24df78f9664f46fb54379b7e1bd4a3c4dbfa1be1f2cc9f8d25286e04e46df54379bf21e4c90e927986260f6c0fe99429b7f1f2c6df859f1a4a64fc6f98793026207f49fb83db230d37ce6fc8df30fa21ec43e592792b7617bc1e789a3280e34424d1d8971362215cbcd88dd07c60eec4d1950902e250dcc1b8d52ab7749e46f9994b28330fec3e58df90fa20f8cc4b89b110ae0f3ca0c83bb175d50666fc87b1102e5c5c8b252799bf237cc3e898971362215cbcd89b3129e1ec41f187cb078a56eca038dd11aa62c2458394192f1609c46e981872f3937ceca587cb1bf249e469283bb07b609a40fe8df30e6618f43ff87b12d32205c4d3984f1bb265542f18d670e1e605acaac3cf22f1613e2f785d9314d5a662e68dd90bde2ff293cd94b0f962cfc59e8df92d3217442e68d6724f23762b4cd94b0f965a642cf8dbf0bea2ff2b4cc7b10f9637e4ca58df3309e37dccaa89a5129e0b6c669994b0f965a62caacb3f167a5e6c40b8d670e2e0edcca9d7912fd15a66b818bfcab771e6cc5754198e661f4c92a89b110ae26d44b487070d32565c40a84090ea519e639987d30c7a17342a187ff0e0e1a6433c95bb10265404a0c804d0452169c4d389a50532256c4b4915d12e224844a786770ea2127c47b9699322565469eb979ab29f150c4d2899f124224e42b5971f239603ec08c809912bf257c43f594d8bc602f4b34c7232cd1613e399984eb29717dc6fc87cb329617ec5fb594b8be617ec2f68bdf17a24f145f55945b0262052a22d4450626452218fc31f2ff9650e1dd9164a86f1734a1b594184da2ec2addc7d30e0e1a64ae246798e0e19e4add8812afc71ec43c9892d129e15e4bf187faaae71cd44164d1d893a34726fcc7cb0f9237e46fe85fb17f537e63e487cb328a650c3e487cb328a65046eb8df90fa255cc1eb8735325235942a1849d323226c4ca4d27b0b7e651e0b8985cb28b1f2c3e48bfab28717e46cc59418f961f24ca155738f961f246fc87372ae55c5e2e885cd0f965c5c2f79944ae2f17343e587372e2e2fac1f083dd19825c0c68857178f9617442e68d5316121f44177925517d626c446e88572fd65c5c1e79941306d65165f59079178165060b889a2aae71f243e587d10f621e4cca08dbd0b3e51544168cd12ae626caca1c5ef17f565063e487cb0bea2fea9dbc9b5136625444a793b6adcf5b9c4c754f58fa253d4c6e593f99a609b4692593dad2a1f24c3dc749108d604e4d389692dd55a5641581fcabcf1a6434a8df88d63579c35853b78fa261ea617c9552b3252da5d8cc2f17614bde24284649a570b041d24d298e2e4bda052c0a53025349e930948a9a270de42084d078a6a137a67cc4912d2933ae1bc87b90ff130be2fa8d071a52344c6758d270b3e1f54c228c2f239a263c8e385f51a0e17ec2fc8d2b271633e2689cd131a4d347639a93ec9a2717d468385411a52167c3db993d0bde344c2e585690866347438c87c71efe4edc4c8593d8bea341c3ea891f238e64fc68985ed327964fe483891eb27b625c6954d299a5264f42fd8d2ab27b17d468387db0bde501c689593b8fb6625ac9cc7d1105964ce16787c5130564be1608414b24720ccc8fd1d9136164763fd991b931e63ae8e39896b1b3215c40e58ad86d24d1abedd1e912c95f5612a8205046550663db87070b9a50649175615a45e533c9335245847e58528f7c0e923de4914065565783ee595aa4bd12b1fee158c89054858f72231c4a794ff2faa24da9c8c40722913c2e38a85350ee5291678583d514893c2e0fe8a45076e1edc196838706e209b478587ff1e0e4e441e48c371a1e52144d288170b9a17a468d53918ffe1edc2cf85412fb60f2461b4f0b948a09b41e48d36948b62ac0fe87b7065a0e1c1b8826d1e1644f47838a45059e0efc69b8b7516f209c483b8ded0a86525cbed9593127a23144aa8d7b0bc625d48ad820b0ac20c12522d8ab190a2914520826d186e1edc196838706e21f5c0fe97711e0e31a42e6915b04e2178c62393912f3562ae0fe98858bca63b2c36d4311a01470e251852b09b925364a685df2385617ec1c85beaa0b02f43919505030e0f2413892a112ea096cbce82030d5160e60b893c8b04f14ac39f92aeae972164ba5581f884a12d2b0dc54927094c4e989961aaa5b1c54a965817893625c2c05c54923e15fbe32198d8a417202c90557af87c65ebabd1c7db323152de3e094b68cf71f6433d579b8f7a62b298bc7152fdd264e3e0931685cf0b9cbcd494d8bbe0f340c783b30f3625344c953dd8f6a4f72a11c7b92845596601d9658af3f17342e88d56a8d3150c2e6946910361b343688985127a472ab77c7e52f3d59a629a84e309be551425296af2b9554b629a8774a9df1c543b796ef0ee953069eb922e98db1a6434b8c6ca90f2104a3fc5e527d14d3e490894f1efd))))) (q (q (q (ReplayFast.packedGroup 6 0x30343e48737257e200429b863b0f620aec66e87dd05a60c646bb870d0bde37a42a1849b2b390c663ee92bf0f922d945b486a10a6e18ec3d885ef1bd2150c4d683b70d610aee3e48b6516d21a8415d83b706321ac605e8535306e178caab817f2f390c663e48b090f9214dc6bb92bf16ce2d8c35087490f621ac2189c5430866172c2b742bb86320ae418982bb0e6e4afc3cd879303ca0d841129249117a23741ce878910690c663e48737257e1a8418c87030e2a54346bb849b161317bc6f44319a57e1f2439b882f12961a8429b83191aee1c34c4d89931b521a4c8ed43198d4214d42f1910485771e6c3c982bb06be0c4e18983190f924afc5b38b630d421d2429b87b10bde07bc6f486b12ffa35da2cec7db24a9155607c814729850aee3e4873710021a8429b863b0f621e4c09181391b961f6c2a09255136624b44c285790afa0b5c2d0859d088a0aec1a785f91b52113c5848e0285771f2439b9255136a254419692bf16ce2d8c35087490a6e0bbc3cd879306ba089441a899b057e0aec42f955910ca229c46b855506fe52dc8a085351aed1ac624d85cb0a861c3421988010c7630bc4aa822f127e24f44a8890b12e224844c984d109961cbc2b7824b08fa03740a986b0a6f716fc3ee974888bb10cc22e94b6a57f1f2495f8de916ca2da41348d3307864dec2e58daf1aed4dee3e493ff19ba1f741348d332f1605c4bf583d707861a8438b92bf1bd2150c37186db04ce200429b87970f2a16f4c3c937b127d4ffe3e482691a665fac1f68c0ca6f737fc6d497191aed4afe3e482691a660f143e482691a661e6c13393fea3db22ac46b49ad90020b4c8f689ac8ef31a5460046a1a86e4afc39486a10f921de46f497cf1ab25e6c4cf91c726f620cabe7c6a10ef21f246f49437257e1ca429b937b106626c442b93552f530edc58b8b1b077636bc68b537b87c650da3bcd437257e5ea43bc85ef0bd22f923bcd37b0e5214dc38287b10fb64e2c3bc89b110ae5e6cbe78aad156256541dd8ceeaf9f14dc9bd87b10e0a1ca43ed87792f9e113cc9f87930f960edc298593f96922d1caca985f87762ec2be7d37b271626c442b979b0a6e505c2f789b3125a26d44a887b10e0a1ca43ed87790a821f2c3c985770abe195c34a8c01076e14c45e357a98f9217bc606537b8e524dec4d888570bd614dc3e48da915ae2b549aa9595077633f29bdc82d0fb617ac6c2860117ad4afe3508de315cf17bc60346a1a86e14dc3e487970f262b9c3508e090e0a1ca495f8dcb0fb6499c93a89b51aee22fc4b497a91c061d0c9bd83e32c221a4c3459289044a492469957a9af9e14da95fc5f115cd1a8657385f1286e5e5429b85cd282e267c8e389a712d21c2c57382ef0f621e5c6e286a10e524afc6d18dc11a161d0c94457958fb6501a350cdc50d4235326d1c3e910652b9e3e494371b46150c1ee8ae7181a36a424e929f136249ec9c489550b7e17246bb81712f512b9e29b943707ba1ec43858ae69b4750dc40085370c761f242a18da31c1236a469987050e561274bca89b5136225c493d826730bd5e56a1b971787c64a7a6d1c70b0b9a49fca0b8da317ae33f44cf91c72afa5c0c65656998e5220caa1bd6992e2e50dc2fb8bd6ae2f5a64a1b97170bda2fc2b8bd4372e2e173429b870b1bf2505c134899f176a24e4bca978ab27b1e64a1857918a865e42ae3c5492b8d5e462e695c6917709a41dd82c126aa22ec159578f8d2a2672b8bd4370f923032693cd27274522bea9f80f50a791a864d28921134e25442e685430ffe10cc3a594b7132615bc2b481f90d461a840a9820f115e16a2b4cd437181d57662e88993263a206aaddc3cf29a7178c8bc54378bf6382c3e48e0f0a6e2dbc5b59451286e34d2a28c2c10e5a1ffc382863b07760f6c1349355134e267c4d588bf12d225c48f5885b2492534ca459611223e104420a824501ae13ac3508fe902aa5142a1bc5fb28331e6cbf583ed0d5137e63ff863b0b9a45744d39416906f150c41b4df388b6576229bc7cb0a6e37cca0c8dfa9be71f2c29b8bf90f9614dc6fc8d211be65c0c6674df98f9614dc5fc87cb0a6e0f746fc83bb0f621cdc134882f133e205c2e685ef1ba937ce3e585371be65e2c0c18bf8a83317ec5fc53f7a38e4a4a6f9c5371bf21f2c3d88d21077637cc6fd92318fba621a6f9c7cb0a6e37e469083bb10a61f2c29b8df90f62205c2e685ed1ba92c2639d869095cf0eeca7049a38776447c966966c8a6f14dc4cf91c731422b9a29bcdf92f3637cc3e58793134617bc1e78536960f0eec8f34537978214c6a1997991ffa14c429b80451cb610fc013979101121a4412c868893470f3c5838df915ce1f44a038ae70fa237e43e587b11a22268c573882b28312c1e6fc8ae72f361f443e5879b078a62bca038b071612354c6d7c72332a5366e0b88df69aff121c12f86c895cf1e4c6f98d9b0e8259446fc87cb0bda48c457385d10b9a354c6888b070e465fa2573d2311b3617b42f987931be61d04b288df90f961ec45738daf1a222c1cc5b89a52f36204c6a987032fd12b9e9188d9b0bee17cc3c98df30e8259446fc87cb0f62150c9f08d0515ce35fcae387030e1e5fa46a353e18f621e4c9f098b70da2269440952319b3617dc2f685fb0be637cc3a08df90f961e4c9fb923117a262cc5ef53f79b36) (q (ReplayFast.packedGroup 6 0x20c44d9894f2832530c6b68697245e3d32a61c7c91fbe1e4c29b82bb161a0f743e894192f5e35cc41889b331f2353ca36c5f5013150663e88831136a25444d9984b277a62546f2941931f220c44da8951132662543498db508be64c424c8d92a83335b4c4a8ddea7670f7441898fb13693f7e04c85ef1fbd4deeb8180989fbf4dec15d8ab301321f44a038fdf2e0632627efc2bb0fa21ec429b870b1fbd4dee29b82bb1c4a1c2c3e887b1280e339c7efc5d1283138963e893b283230644bc54ab3961a2acc04c82bb0fa21f243d883e128aa167c71298951e9b17d46a74e258bea36d2586c5ef01312ace15d80990a6e1ec42f787d1280e1c2c55985d107c251b2559c3432f1a339a18fc3e91fbd02ee2fa8dc681332c343e48ab329860264a8689b124f625549c48bd91792178c05d4099a986150c5598b0d063e0aec3e885370f921ec47128a89150a34bcc6e87050e521a7c9bd98cb29ea26d44d989b10b4e25444b4894f24f6560432c94810b6e10bc12481fb013204047a64e25aa1a530c55989b124f63894a40550db1420aea95cc59f0a824772559cb0d0a6e0aec9db87c918120aec3e898972a1a172458687c90f32133c55985cb17e52ace586950d0f32172426787c917e6150c58689b512a226c493d950d2b2a4ae41e285370f921ec43cd8497093a26b455a8ab31a821cfc38b970eab2b1b4495cce250b7d174e2df85d2817714d438a87cb3036128c95c80bb1cb664d2aacc17128f55436586831f0f922edaa61cb0d063e1f24a618bb6a76f4edcc6e54c3961a1f24a618bf2961b0c7c15d87d1105614dc3d8870b280e2c34a8685c90ba2625c4da89b1276e254442b9355076e5564a2a859f2b2a20ac3cd86a8a9871e64a6155958a6e1ec4a74943728c617a467255598a6e1ec45cf9559135a321aaacc79b2f2e1e64bef84cf030e326452982712f3954363d8853705761f44385941987c651b26cfd177282d2c3618f87991b3e2c34a8682bb0a6e1c2c3e887b10d2e4b1ca0c89b513660f5c4a8894f22ee51b2a86d4c317612c366cf82bb0fa2501c29b870b063e1ec4a86946d106217444da89b3136225444a7885722ee4d5434b83b717622c3c5868daf1aa954366cf82bb0fa2501c1eb8bed28334b1ca0c89b29b3f0f8c6cf82bb0fa2501c29b870b063e1ec4a3688310ba226d44d893b712a2215c9aa83b729d21ec429b82bb0fa21c2ca368831136a25444d9894f22ee1a4c9db85d11b3e501c3cd87970f2a1e4ca86979f153a2a8439d932b2f1609c438b970f0d1208c40c3818b28e2607aa86c7b10a6e0aec3e8870b28da20c44da89511362215c9aa83b7276e367ca0389ad16222c4c6d754e999ce26b468a4d9f8f32367ca61c5d9099d367e41583fb057614dc385831f0fa21ec4bd783e3312e51b44d985d11b3e50dca318ba6a86f17a4684538f8b92133e0c798a327910c7e15d87d10a6e0c7c9c782bb06861f245d1882b07220fec2675419929e492c15d85370f361e4cc5f983b2799133e15d87d10f920f7439b92551362237418f94190a6e1f2c6cf94370da61c3438283a102e22f246048535099e6532a1bc7c90a6e0aec3e883dd24aa26d431d8be731f650dc2f48bf2a86f12742f88bd8a8330f744d994ae9fbf09a441a431f857614dc3e487b107760c7c1ee97891811367ea1b82ba863f0f7415d83bb10561f246cf831f0bb20e441fd984f0bd2186cbdf9184863f0aec1db83dd063e52bc4da88bf12a21c5c1dd87d10a6e1f243c98fdf312a4ef44c994191bbe1a4c6c9873704d214b49a64fdf8f922f2218fc7170f9614d42f180bd329a555c14a8623063d367e1ee82bb295e26d44a8871707760edc1a18391105614dc3e587c90f621e4c2e48d9f0a6a02f4ca69433321e44141fd95572a8a137c14a84cf058e1da42168e5b0416064c344865b1fbe1a5c66a4d9f87ba0aeca5789b512a226cc1dd85370f921e4c5e485cb277a50645f985eb1b3d50de2cf85412fc5367e6c98d9f0e7662dc2f48d86a83326d49ffc49932614ece1dd938fa6aa267c8e398ba8b4763ac4cf457d8b46114c2be537b8fa26374a6795b493430f746c246a1a49a20ca15dc5370576268435089b110ae476e2e694169bff17348e5885929491a8693486a0934326843508dff1a2e0aec29b91db133e471c5f897032526331a8edd3552f365ea46ac49a19bfe26842f78bb493431a848ed82bb0ba214dc15d9417133e471cc3183d71341476ec9e8aad15625652350c6a11bfe34d48ed8c0ea57f1c5cbc5920f248305c424b85baa3b71a84a0c4dff8d4214dc15d870b0f620eec6ff91db1bd617342a1881b133e24e460785f9270a36aa8edc2bb077614dc38587b126b5361641988310db653a24d0c5eb0bd2268494f8d849bff0f6c15d853707764d544cf91eb0d421c2c3ff863b0f621e6413494e1223e05c4a138d79318e17ac6d54b0984d24572350c6a1057614dc3d885fb0bda17dc5844b67a39217349da4b098e161ffc5eb8bf12392173424e893f10b225444d4881b076e1c5c39c8dff178e26b62f1938e863314d49d942bb8f920aec70785fb18190aee3e482bb07d60fa46068cdd2e0634ca15dc7c9181a1f2415d8d330e6e0c646f489ad0bf236a24d6c543093a09c4bc583c3248205c49bd8cdc86331f2415d8d3316ca2da4aca42bb8f92) (ReplayFast.packedGroup 6 0x3740a9937e884314dc15d8697013210846f08e5b0bd6368272dc3410a6e0aec34b80991346108414b8d6e884310844d182ad06821a4c04c82bb0a6e396c22f93731b6d396e210834113460ab404c82971b29108639d85eb0682268c15685d10a6e1e4c04c82bb0bd2108414b8d8896e71bfc26e49a396e6268c29b83410e161ffc15d869f013218ec72d8de70b9a476c4d3899f127249043a18da72e222c240b8978b1a61490629b82bb06821a7c04c89a31bce476c4cf89390b9a07f43cb92411a620eecadd5241af16490492e524f84aa0b2a72dcb730d26026439d81fd2b952dce4d183410a6e0aec34b80991bc2150c2e6986b16e64e146d04b738a6e0aec34b80990d3e380434981fd304d268e15d85370d2e02644d185ef1809268e3cc942702e2026415d85370d3e1e4c3498b730d121cec1a0870b0f3250c44d18d3096e70aec29b869f01321e645b98e5a9d031f549f54e5ba84e06146054b738f96396c494c4a70e2a14d49d7457b9a6e09b467043418f261f2429b82bb01321a5c703869f1c1a1cec0fe86932b9635ec1a098590843167c3ea89288683172c5b942978ba214dc21984b70e1602643e5879903fa505c4d3890b2e160d0428885d9052d0d0629b82bb26e6026438587b12f223a0216dd7911b6d0a5e27491a31cb610842208443235600b4040936709da18e414b8fd4857f17342f78d1b2e06332a156cd3901322f2c04c8d3905760b6c679826d156e2aec3e48d7b0a6e1e4c9d489a7134a267c4d588bf125a253c8f5885b06820f5c1dd826928a20e746ba878f0f120b6439d924f1aa2167c91797d70d261a94353837d0d161a2411284450af604944488865057e105406982aca49f14dc04c8d390f9235ec38587b1271d0d0629b82bb013234e43e48d7b27520b6c679826d194a1e6c3c9834124f2493a9d4d1db0bde35721a0cd510a821f542cf89a7134a2544496894f321648bcbeb8d750d260d9c39d8689068248729c7d3a90c02357269cc537271e1c2c3a082bb0f6251642e68d39271e516429b870b057617343a087b12f224f845dd8607177934e6305860d2f224f8469c54598a6e4e3c38582db05761e4c2f6874119ce17cc1dd8d45317259b29c7c7c90bf62f2216dc0990f920b6c6bd947317910b6e04c879905b64dec9c79473276f17345df538f8f324e3a9bdc5c9099e61a216dc09905b62f2c9bd809905b60aec29b879707da3294ad494171aea267c39d89392f164afc0c78d5ca6f7437c16d809917950b6e29b937b05b6505c4cf8939276e5c7a16dc5f307de0fc49bd8741057614dc3cb82db282e325c4cf95a912724afc6a5537b857614dc9bd83ef2602502216dc2bb0b3e14dc3d89417134a253c16d8b94a81332641b89417134a253cbeb85f31a894deec31937aa76f05c4a2c53a98c125e446a1537b8a6e1c2c15d87b10f261d04a0b89a5316e17ec5de8bbf0c0e5e445dd4af98fa22be2559cab32515260634b8980a6e7167c57e51e79a323c2e1a18cc8969f0eec1ee940295fb10ccbcd940128552be6bb595b482df1cdc0b74a538d2e56c24d7d84b13374c74bcd434182466432197c7d10b4505be3e885cd02de495216ac3eb31c9064635382492f49026615d87d1312e02640c882bb0a6e0b544d888570bde505c9db9355076e26d44a8832f0fa2501c3d88341096e5c0c9aa83b70e163894a74434194a2294c3588cc4865f0aec16a85370f620d04c6e87290d3e632c9db941b065e53d21a0c099032217bca3682bb06860cb416a87d1280e20ac3e587b128aa167c5728ae11a0654146d842d581320aec29b87c90f62266c1f0837128aa52bc2cf89b3129e4f34a8680990bea0aec29b87b113360f84a5789b3129e5d5435386931372216c4688099032251542f7859f0b4e16943e883712f0618ec3e487931b8e2be457e8db50e764cac785983f044a0ae416a8341082e26bcafc80d32751266e4cd82bb01321f4429b87c9312e26cc4a78b4f19aa1a5c91785f519792d3e15d87d1312e26cc3e4899b0a6e5ebc66c80990f2619cc2fa940893370aec0c880990a6e1f243c9937b07ba52bc4da88bf169e51b439b97af04d2266c2cd859f1b8e1c5429a934d03de178c18c87692209266e3c9853705764dec1ee94af13661f4404c894f0e6e24844da88bf05de1ec43cd87f70ff61a94353836706fa266c112937293370f744cd924900920afc20491e72a120404049878f05ae530c01c803d0ad9530e432885f110a53544264b4fa98602643e48b4f2a1b17d46e154d5885e04642b64b4f8f92530c5a58b4f05764dec1ee94af1366253c49689b5117e1f4440085370c761ec43cd87930a8248bcbeb8ab9130a4b8c35286a706ce048c16c873706c20494134822511220abc15f8864a9870aec9bd83dd295e26cc4a789b512b6026429b879b0f2662fc9e6822506ce4dca9bdc2bb013214dc3e494d526f62ec434b92c71366253c91794c2a9ab0264b8182bb01320f8ca5789b30a6e1f243c997af1a5e63e4a61541999fe0d0c657540999aa63e465e4fdf885a5352586c93928112ace9af93bc83230264586819105763f7c55987d10a6e1f24a0c8ca319924fec93a8cbd0e6a17c46575419a6f62c367ef8099057614dc3e48b0d283233c468c93fb298717d46865419961a0aec7ef80990fa214dc3e4879307ba))) (q (ReplayFast.packedGroup 6 0xedc04c87c903f661a45928b21077636bc43341fb8a6e0a5c4b7819126aa505c04c879903f64dec49241fb8f3214dc0c882bb0bd60b6c14b896f23b64d540fd83b701321f2c3c985e9077661b4a188d0f0a624f945d841fb81321e646ba8de728620eec698419185b6040404c8c0b05760a5c4d2894f245e06443958101013207ec2f88bda83f702645f4419185ce14dc3858297134e25a43a98751057214440c885c92209064615d89a712d20a5c29b870b03f61d4c3a880e312a25e9412381910f0e0b9c3d88657086210b401d89a5129e267c49087ff0202026431d82ef063a283443088ad063625ac24e8bf50a6e1c2c14b87510a221c8c15f431b848e07e60fc820e83f70aec0c88787052e26944a7922f1242269c4b489510a6e1ec418d831d03f61c2c3a9875101c65e941238657086200ec4b797dc863b169ca0a87fc863702642e6831b1b1217ac6db431b813217a42f88d9483f7026458185f115b9064629b870b052e1ec44d389510cae10c4bd282bb134a253c4b487ff0202026417791770fee1fe42ad819108b207ec18d831d2a021fdc2d38a0d0ea2038c01d92f286370b6c18d431d85b61cb418dc1010132302a173c5370e160a5c3d889a712a2195c21897a5134a253c4b4895b12de0b6c04c82bb05de35d41568d6f0fa61c9c93787f70ea61d4411f85a701c6596216dc2970a6e0b9c4b7853705ce1c2c16d829701320aec3d882ad1ade1f4c18d894b131e267c6cf431b9292026416d82ad1ade0c6c14b9441133a17ac6a1431b85ce0b6c0808297013214dcc349417134e25444c98bca85b70c6c16d86ff0dea1c5404c85350baa138c0fe827d2a590c6e04c831b02022fd218dc341063a14ac16d86ff0e2a0a5c29b87b105ce1c2c18d91da86831f2416d810101320d0429b45bd8e165e421a0c26718221c2c6fc431d85b61bfc38a8297013214dc3e487b11b5a1c2c8ed85350637269c4a88fdf0cad0b6e08080990f2e1e54b8c8bdb0a6e0b9c38587c90132040416d831b26d218ec3cd8bf523b612744d3899f127216ec0b883b316122ee218dc7970f2a5c6490587250e760a5c04c82bb0a6e1f243d887990bd224a4216831b0e16195c4a28951134a265c9aa922f28620eec687431b9b5a381c95c8dce85cf02643e482e685b71f2404c82db05cf040460842db8bc61ec429b8099052e040438a870b076e4d544d389510cae10b429a82bf05ce1e5c3ca97190e924d4416d84dc85cf17345fa42db820214dc38582970f620edc9aa89a712a2195c21684df2a2226944a7831d096e0aec17387d705b50b9e385865708625e9401d87f70ff2169c2b1819120423e5402480d725e10b6e379849705760a5c29b83b726aa26944a7922f133e24e4385831d0636040404c87b10f361e4c3c387d3180a59441a082db17ea0b9c5d24341892e32c46c48d9505cf0b9c2de927702e2422a15fc4a7275d04063e48099057e04046bd8341301d040604c810103fa1a9e3e5994c857f02640fe85370e161a9c14b8099057622642f785cd057e0eec2fa89992cd922662f7829701320aec29b88990bea505c4ccd4c11b6d226608088990a6e1ec44cc82ef0bc607bc18c97f30b3617d42d78145329e476a4ccc101113214d429b870b05760bbc1dd966d0bc607bc85891b722f2267c070831d12725c7c904902891332264353809913325c0c6524999852e25bc29b4899852e026429b8899124a25be4cd8992924b0eec67948998a6e1c2c14b809905761ec4aec966d134a253c91785f51aa11a9e15d826d02020a5c04c85370f921a9c4cb8991133225444ad885710b6264c6d085ef0a6a219c44c8b7916ea07f4bbd83df06e2381c39d952d057210441db8dae913304043e4853701320a5c4c98da10e2a1ec43cd870b282e4d5432b85c9076e10b426e81832b05219e69b91db1a351a9e15d82970f625d52080c29701320aec29b87c90f62249408086a72eaa336a080c9251cb6026415d85370202264442b91db0bde56a466541018a6e0aec72d8925052e02643d88101134a476c2f797551995040629b82bb1cb62494385829701321ec44a2810123b6505c2f791770fae332a080c7b10a6e0a5c72d870b128a196415d9581007a25bc4d789250ffe02644d3899f1272268c44c87f922ee07ec0c8975512de14dc15d8e5b124a1c2c3ff8297013218ec17787b114ca17bc66581010be232c2080c7f70b4e25a4395849d2e22644c4b881010736219a4d1c99f12721e1c3eb8ca50be217bc6588ccb093a1734ca385bc92df0aec04c8925134614dc72d8cbf052e1ec42f78db723b660944d249258a6e396c4d18297013217d44928dc88d4f264442b86a6924b1c2c492896f134d24964928e5a91771cb4a2880491175396e3e480991346603a700c7052c2136869d48d7a934714dc3e482bb01320a5c917899110ae1a9c382899712df25a4b084925865a026429b941726aa0eec15f46a79c1a476c210c5ef1bcd0d0614b85371326254c492843301320aec3e487b10b3e1504a1593a50b9625ba14bc2bb0a6e1a7c04c84210682268c6ba86971c021a4c9b98dc908be0a5c6d344218a6e0d0421089a30f620aec04c86a7055a2d5e8b7979a8d4f1a9c34b86a505de35bc5ab8b530866150c2e5870b2f3637dc4d389a512a2242c49090092e2a52c418985690202) (q (ReplayFast.packedGroup 6 0x130c78b4e6dabde39b293fc7d32e2549e637c86e9052149be12c8234a4bb010c12d92eca48f1914323858b08c9491632286492bbd490624495e8a47f5c341d9523b8c8a1924aef950ea41757ec7455103a20637f28f2c6490c8e479232bc1e32cb515662ac86569e131ba43cb81af036220a275cceb91e120bec73651e5a5f64b0a766cecd1d2e3a4c2048e8ea3bb3c242058ea6a3ab0f14191517789c611028b9ce9b1c5a3a1c06c814f262545be0859636a2d312444b547718dda1bd43b851678e0e49fa33dd2c724da19ea845d18b080e42c2808c3e3268d403e03b929507da4aa412b9703071d4026a5e881a9fbf0eec40e4f9585d24792778c5492839396e38787b30d3256e49d14e0b889e46aa704c73f00ae014425192ba9c031f4c91d4dc98e6a64e2545ca8b14ee17bc4e94a8b9b92186c30885cd31da2a2a6fcc7410fca59426f1c06f00e616ba6e4cde31b9229ba6f1c9d30bf617d42f78a9314e6347453b4dc98bf2274a27ec73f0dd613f43b74dc580865a226d0c7dd07c24cf26cfcad1159e00d26c4d3ad0181127e24f85be9b03103420391649ae30cdc1164d558206517a6a2c0572da534b637f86ed31e131ee3908828980f4c642ad4b2182be598a573d1692022158c8b948db894614a428746db86d25cfa1cfcc07073e2c821d7c73711b50e7e1cf8e09075e34b45738de307ba1b6c63d8d398f7e17344c446db90560e7c4238e09075e34b41dd86db2b7635c457ec7bd0e1e4d6a36dcae70b9a378a1cfc3af1a5a17941cf83b915f90e7e1cf8171075e34b41ee86db07aa60da36dd491136249ec5738de312aa35c21cfc3af1a5a0f745738de3073e48f44dc9490873f0f741d094b5073e1b6c63d878f0f1254ec2e4925530a226c21d7c3af197f0fb496e452b870e45221d7cb210a5638241d785e50e4260b21d7cb210a56382465f83ae99af060c65c4cbf8c2a077c65cc721079609c4a658828875f2c8466b9293136214ac70483eb0e6e1f745738de3100617d46e28549075e31ec1c383691de264ca1d7d6fb078e0b7c2e483af02e225f2590c5fb1c1514ae0c18cd71056203c42383c92f1631ec1c383bf0a552c0e2e793a295fb54ec63d4ae186ba075c1b0498da51649b44c64add860e231cad64ac3890611922adc7df0ab51e462a087db0f212996118974494a70f4c41249a3a3be5e8a4cdc5432819266631d98b48f1b201440a89a7133e6194584478b8c761c2c94193548f0b1e2c3be87850f1a47ca4b5c6450c861b124a4d3f7133d24a6bcd931d296d24963dd977891b7236c49287812a0d249692a877b11b5238e3838814913321644db8943247a26823e5c6910d161094bb947c985a2524c1de87bf2ebd1dfe132838a8d4f26c43e297c08ad70264194832504ba510a2adc731248d15362a487db23a914de1df913c85570aac91f452b86d244f2217c80b0a990d063c7878707d2238c97042db8f1e1e1c3bf83bb05770f7414bd747320a5d3440a410183064f2207ec71d2c8502663d88537057602643ea85410b3e0b6c40181010e1617348ed8459134e26944cf8951124224b44a78939068215a42b587fb0fee472421780fd02a21a5c2bb92b308a60cc4aa6812482030aec14b85370f920404295869f181114ae08082bb0132167c3ea82970a6e1f243d887f7132e25a47008c08855b09b45d141018202210c08082db057602642cf85410a6e1f249fd85f70d4e35043e582ac863702f426f42db85b60a5c3e48bf30f2604042ad87412ca219cc18d82bb0132167c29b87b10e162bf429585f7158662dc4d28815076e22622adc31b02021f242ad89250bee364a492c2bb01321f543d8859f0a6e1a5c3fb899110ae0c6c080870b15fa20541db85f715862b1c69d8899877636bc67a455b8bee363218dc537057602642cf87b103f60a5c08087930bda2fb42ad89a50635156e3a098b686371ec42ad82bb0a6e02643858815076e0a5c080859f03f62bf418d85ed13de27ac1dd8daf1759219e807856722cd156e14b855a855b1f241568d6c8f971cc48ee452b820234e46aa4099820217cc080809910ce14ac2e885cd0bda35145708ae5078a36ba295c1010bda249404c8537282e26944a789a7113204043e588670e7a1ffc29582bb0f625d5434988430bee572c1e28d7d0e2e502439c98d6924b026429b9417133e24e408087cb10ce1cf43cb92be913304042fd852b1731219e3c981010a561f2c2fd83f508611f2e29582bb10ce22643e58cb890cf219c44cc53705760264396869f0a5604043d895a9058254042e685ed1965219e08097eb07e22f8a04cc09903fa1f2415d852b0a6232f4080837107be51141f88be68f9709b468446a5975a09b45cd45318a6232f22d3ccd904da34ba298c26d1a1914ae2d385310a6e1ec42de81010be6040429583f30bda2f7233cc1f72a3653322eac04d248914c6295810107e614c4b7f45a7820214ac1f987c92ffd156e08087c90bda2fca298c5f3020114ae04c81fd020217ec2f985ed17ba14dc295810105761e4c2f992d7086217dc3d885bd1b0619e46c0452b820217cc2fd87c917cd10c6421932c868310c43528656863b1cf4957431b855a2f0a173c69713390b6e2f68100852f17ec08041fb8faa113c3988a5283232014c714101820202643e48c110a6e06448ed9355282e) (ReplayFast.packedGroup 6 0x54401c82fb0232002400992f29d9b032c7798117282a3ab4b2f8e8703aa5c924a0c0cf01ae03740708e4b1c5a3a6c005c09b2abd001e3618f331156001c07193c91daa491476040078d863ccc44380cb1de6054401c8865009a3b0400380871281001e01c86c31e66221c0658ef302a221940278f310016001c4558871022e491c79a85611e6e55940568ead1c5a50540d881bb1d99221e235847b08de509c79a46c38196045c3d587970d860c9ca0a8ed51de6103c9f546c381963bcc7948e9b2752221c74380fb01963bcc0a886c3023222144558117282a3ab432286492bbe53347604f2981963bcc0a886450c923ca48f695df1d813ca64438e8701f6032c77981510d86046444288711daa3ca44ca8e2c9e533b540658ef3035e102478846c3910e3a1c0658ef30d86054408b80390f3e1ea43d587a50c86191432486470f2e0bec17c8ead1e22010ca0a82232be24254195828b1daa021c79c8ec11c5a036c026961910de218caa092fb1e6257f49bb48878196045c3d587971e52221c19391692c59221e4438e9b1e52032c08b86f90dd250540cc8292a2d3221c8b44f29910e065c74d4887910e034c794488781963bcc0a880390c8a1924205840f1e223b5413f81a32bbe3ab47168ec105f607dc44385d48d87190c322823d04a2093479c8ed50ed6124436140cb9e76032c318862b1e6a158479b516983323a6a794d72f1c95265606d961883b705a495e40cb822e1ea43d586490c8e45a476093f71daa502474d84071e520a7c72580510196076c01f80e5013600d49a380c483b7032ca0491691d824fdc76a8241009a265401c917281974fdc76a91691d8200e402680cb114e4f2412094091d36053c7998995080e3ca414f8e4b275e218c48c81db270e4efaa15c4c70165502606588a722d23b049e492ff285638b40d88f370ac25022a15c0ab2c3202cc74392af03363cdaa06c08d01594fdea068e4b27ee38b404680cb114e45a476093c925fe02b29fbc28505023ab48b48ec10196229c9fb53ad81f64eb2a06c0cb114e45a476093c911020144a158ead281a3a6c0a79441007e026c93580f7050a3c4417e8118a88300e48b48ec10196229c9e4942b1d5a08fc4ca804d281a3a6c97f8e2d2c463c448b9948328634abc0d38f36a857014406592ff0086580c14082ef1c5a0034b0c81471d0e45bc73a540d8196229c8b48ec11d5a50349fb8e2d0196229c8b48ec127924bfc0cc81b31d0e3cdc957969aa81b06bc9fbd6231e214f2679980e301ba038476a8e2d1d3606bc1408f112c463ab28b4c2571281265623593c881972234065942b25d9032e44680391d82013406589951cea051c9fb916910be5034a208f32a81b265473a80f9286222342478483281a3cd2a20c0e301c23b54c468e9aa863265473a888d01f21e7c3d587a50c8a1e5c30c8f352bee4de4a06d6611e6145a673a86450c8e11ac9e491691e7211cc79884650ae2261a9e4c6430c8a50c24cad3c9132a3b529e4d40d1e524f2406780db01be03547168e9b1c96026c0e680c4a7933b04120940d1e52032c760804d0072190c32293c910be11aca2053c98df2053c0a98e9b1e6a0734b2483f527920e1aa18d67b1d6d50360af80cb1d820a74bf88ed4a75f190c32287490e9e1afc79c49959e7609840af80cb1d82013401c8645132a4ebc79c83852d1a091479a815310be033ca068f330edb1db4165540d8f561e5c07080dd1d3638b4140920081973b04065940ca79f03840f640cb8196053c0a994091d35032e1a58f29065a22cc01c93cf27ee50c479c92fb27c2032c0fb8ead0086580c18797eb1e22511472580d501a2510aa22c0530c8a191c8b78e8707262ec433a8f310a1a164c23440cb855208b4725867503c6032c2868f30a8634f3c1a58f2902be013413282a91c960a740f180c51daa006404d96831c5a11aca18885ea88738b41408ed4a7ef09041228ed527ee3ce29e7c15f00a6190c3228081288608fc12082451d5a3b5479c925d279d510e0678081009a190c322885f28834becb3d8f38a81b0cb4446940ca8570d3c196940dac2e39d29f0c04d048a217a9c7c1cf028147b68f6832d066e0ccc73a8f2902ba4e3c0a085f307f947b6a0691eca71f07340e58f29271e392a8f6d42b1d5a07dc12193e106fe47b4107542b8486013412d82812c1238b4177837f11ae50ac79d543181ba03447998e4b00a219f2a15c03701e20b2c3b4876d1e663adc06e8864a75f190c322846b25f64ebc79c52fb88d64bec2399427a48e3cc2a0ac7ab0f2e09fc1929608a7c30bbcb048ead05f64f82a06d3f71e721fd4a04cf350c6a3cea9fbc6430c8a588479d53eb9d3618dc79d53e185ee39940d58f10a75f098c3b486c2a75b053c08c53a9881e3b529d2c18124d54e3e3228649055208ec760537f8dd21e5cb144e4581a6037c722537b8d2e1a541cf52618ea6498447142378c8a192412a8236a6b701043248647013e041401a534783c2045299eca4519054c66322864904b208da989c5f51aa93a9674e8e8d0cea3a9297dc47908fe3cd2976c6450c92577270cce2d1c66158c70c520ba4163a9291fc6f90f5648fa961c1df07654afe6528d7904da33ca95dc493257145a61329168a573098c4b552af9c5a131c79952a9877234da94ac3bf077630da941ce2b1e22)))) (q (q (ReplayFast.packedGroup 6 0x18ec9844e458e1e6362721c7071039390626196da9c7f31dcbcb4e3d86e20de45084e378f7a1c1cbc84e2fa13e42a47f24e2d8e460a42711c155200138868cc91b10ac6408a70ec44f246d29e653c8def150d298652a8def14c11ff69eb87fc9c37178c9a84e19b2a248ba217c7ef01320b742174e178e0e4a3243cc3dd10f137be3e392da9b730f4c63bc09905ba627243cc5cd07764954926948e8edb015402987ad0f420d92315d6db09da4892282c0370092581a150d5192cbd08de06b96d681370bec80940098a02001c004809b1cde06c40d48e7b0ace397208ac7d10f7a53cc3fc409b801214040678007085a1bdc3d486f90f561ba43cb8115035206740db81b51cfe3a8c41485c71d2e0ecc11b8e9f09ba035c25f8e3f054204742828cf10726026c74c45059d2e0efc2e68c3a846f002408a81a90a02187c7534115801214040038115032e06943b68e5e822b1414004803f0a0201740678007085a1ea43d58115054218ac72f8e3f01f2035c06a8e9f1d1e123c1408e2d046e3a2c9058e8d10f206ec74b82fd02325464b2248798a02397c003876d8ace3a8a315c7a90f560454282800903623c2431580d70c661db2315c2a11c7a001c15081b10ace3952282c0090c5606c400385051cd2159c7a8476d8f521bdc2e38007085a1ba426e8f4903de221a282c0070a0a157c735462b8a023a842828e5e854300fc3248647054114162b1800680131414004861901ba140474f86351e9d002628280dd0a021e7c3d480090b3217c473088791d3d0026282850100121db43158db918ee18847374db98c423a82315c007085a1bdc37484e50c5a18ac7534c7781b6140400386430c8a18847478e9d1c5a49142ba8ea51a9210cc6dc476d8a0a03742808e9f0c2e3d14003855f1e91002628280d101ba1914323800908d2143472845058a0a001c2808e1f085a187470c45058a02387c00381ad1c6a157c30e8e328a03018400380d901a6388c28096131c2e38b49228e371c421414717841d0cea1db470d972f1c3a03fc63b84552a9a57e263bc5051c5e15d430c8e328edb140406c80d31c2e5cdcb09450181c214047118e7d050a3c5c067809b08023cb204dc09b18ed14063248e230c8a577c0698e450c32140472680071c4638b472b82811c8219440678e430cea37bc130876d1cb137be7298e570c86191472387f51bdd39c60fb806100be22dc4568947045a59141b686ae846f015411b92e5247514062808e608a0b1414730c6450c8e5c12716c4911c59391604d80cf0a0e0322711c0df1c8a388c0708ed71ce257b4028803f013649ac73081e71da539867688ed5036a398276ac1230f521eac08b98749ce35b347384ecd88de219275dc47310c93aa675d82811d51003600696bc9d87099495b4eb184a2092c77b960d1d613b0632186450d3e1a645944e2381be03647114e7982ae052473c4eb7809e01347614135805204d40624ac395863cfa756d695108d3a6e0aa8efa9cfb0384b184c7783ce031263acf531cfa3d02637c64518de31dc9bd869f18e93a1e17792269ceb099490c4c778c8a31dc6374e658dde190c37486450d7e4ae43ba496b9e9613b47a04007800e49044b5499582fe4e924b5c007132a02f44b54995932a25aa725c1cd2dc138b632186450ed64e4a709c34f25d92b0e7a885751cf526562f186f70c861ba4323917692d7190c323844090ff0cdc52748798c463d3a2acc7bb0e1615623c5c15d2d251b0e43c80ac82f713b4a894007800e186c79d4007800e187c79d40079e6a1e2c74d81570d863cdc0038e651e66038443f8e87002606747258e2d255e05ecb6d487f8f163a6c79980e10d861ba437b84dd1e6a055c3d48f37000e3994322864702e2171c43f81b526fe07b444d8877110e17d42fc84691e6259d472581e31cea15d4b4b4887910e25062e585d117e5221e9db8bc890ff1e2c3618e9b1e6a055c79b8e2d255e45f23c5c6231e751b0e0038e65035a3a6c36181571e6a189c79d46c3800e39940d68e9b036e38b40d096051d0d195e3cf87a9097b014c02b859888cb01c4039896a85430144a32420f98022f942278bd68197040c32b401380a24d6a004c6450c8e2b0a003c00701963bcc08b824d04923b54a0a8eac800f1b0c79980cb1de605440038e7501f2004c716820f0232221400488ab01c64f2476a8ec1247608da107c0cb1de60bec17c8ead05163c42009c0071cea03e402586c31e66032c7798151022e384c37786430dd20374004811905de0bec17c8ead282a0cacaf88ed51d82543c79c8eb70ee658ac19b874f2422333466c84bd05420a643c5400981f2012c79980cb1de6054401c86450c8e21fc442888b10ca11ac75b846f1e6211942b88129065a0cdc98c8ec0800f1b0c79980cb1de6054401c8887000e22144a080091c96012442f88a7132a3ab417d81190026083a4cac6c31e66250401c888701963bcc0a880091c96012442f92ff000e221402981170f5619243238797008626541778325023203dc07d80351d0e027471694312db526560658117282a3b54321832b053e3b02004c6c31e6625040038885110e014c0658ef302a200e43218ecd1daa0024756804322de3a1c07d811905de0be419595f11e223b0479c828b27c238b497f89948013001c44286c31e66250444380cb1de6) (q (ReplayFast.packedGroup 6 0x253c3fc87d5160217d4505460b80d60f445b68b75008201145aa87d30ff207f44c8914f200e215c2b388168bff010c0228a5a8037010c022801b14b601e403b838f0bfe182c00d8655168e007411a8b310e16235452e867115020f6cbb446718fd20fbc9934655877e1cf400e807900f6191410d87e526561a24598823326aa267c8f5967115021c5c90783ef05ca142c2c9835e803701e403b838f0bfe182c349801b0caa2cc200dc07700360074021804500f21c4410d8671046a2d1c3c9879b268629741b0835d0be6559a32ac60b077e1c5c9aa899f23d659c49978a808c170de442185f30082401c022914f00ee01ec2d7856322ad17fe03c8077071e0f4400e8043008a17fc59c8711043619b43388235169a1a4c3c9879b2686298499b835c8bff0f445b283790e2e3a2c54388430bfe439415c97288bff0f445b2807900ee0e3c7458a872ce2237c42186930caa2bec30585fe8cab253c3dc8379309117fe30385ff0ca9007e3f2873d003e01ec344860b0c1a11824eec2d12ce2580436f465584d2201402180450c7627344f589dd2ce20de439c849d11c2453c860865512e1026e04d913b05fa4012411c22b0ab50f46c55806b943e0f44035882313fa28aa411c07500f2208c1658a1f008649c2035c3d100ea01e441182cb143e01ac02197af148e49c453c4a4787a25ebc50f8def00d60d0cc2a8a611b72288a1e8c823073e0f8cb4c8a1f00ea01e441182cb00860f449388a8087a3208c50f89b111ba59c41e88a3094571f4450f8def1046010401f8b2b14fa28ac31d87b507d20b445088831076e26c446e92e102e25f040e285df1621287e035882316b60b045238a4900d62d9403b80793052287c54383c314720e3c1bc91089493208c03a80790595291e411882b108d2846168950893fb0f4c71f48238e6e01ac5238a490e2638fc41198292c3a0ae41338271150229e450a89fd0fa21a4c34b83e306f2625c5d889b5136622fc4a782af044a3be4beb8a70904701ac5238a49108a291cc1482b907d21cdc0358a491c7e29a451887d1312e26d445f9249044a0d0c5088077007e4af41c887131056010441187930f360d841ae83fb15c207340de4a6987d21cdcb388a55a47a5bda524cb6530521c5c15c961d1c7e09c451c84bb150d291e03583d516ca1c5c1db806b007e010c3e88a1f150e09c41e1829114720f8cc4b82b906f24b9a50fc7d1076e01aca8482d1079e28e24fec06b150229e450a87d10f6a0de4c8d87f887a301d403c83d114a9026e17b809a80d701ac3a489fd149227f43de806b0e0e1ca450f8a4714d20edc54e84a7094629d443c8a6c953b01ac4fe87bd0e5229a41db88e3134e25a43838723007e01142708511291529a63918707007e010c022828d22620ae427284e10b921444b8498f6943f27f43918a1f15ea01ac383803f0086011450a83af076e44c42f184e4948f0ef41d74a1f94d201ac3838a1f162e291a534c9fd00d61d24524c075007e010c03c872304e20b2c14849fd87c62a7452489fd14d12a7652487bd00d61c1c3948aad0fa24ac4a0189b1076e31dc56a49fd80d65e6c4cf91c72562495c3ed89fc949301ac54e8a4914ba6204bcd4a9d8f7a29a40358729008200fcba9941b076e17242e885cd153a063c0e24c7780d6215ca9e4a6980d629a463b9359148e1ef416a4c7780d62d9e3838b1694d301ac3838a69162f0eec1d74a6994d24d641f1806b2f36267c8e389a712d21ef4383928d24ae2ec43ed8a7105825bac1d2869308be29b257ac06b0e0e1ca463b83b7075e568c54043af87d20eba534c06b0e0e29a41f483af2ed20edc56acc77142d2a8e42b88e294ab0b2cc144a51879e38fa1d7c269075d21e63de8b6684371c4473f406b90f2287c3de806b07c629743e88831136626c44a7885714aa5e6c8ed8a491c7a2942035cad50f7a0f8c0358a810e6e09a41dd94e1105e1c3c4cf8aad291e38f458b406b80d6086c63b406b80d60efc1dd8a1484370edc035c7d107c61ef4035801b0032007c39b8831280626c4385870f10ae523c2e4935114d22a8ca85821b142d2b5656a83c318ed2b56172803f008a0f8c75289a7133e25448e3883125161f445a38ed10fb62b5457a931708be623c556869313262cc2768d38b13fb27f48078af49d4b00fc021979b1d4a0edc1df8a1704e25752752d79b291e17242e69351315e2a72745c717265d21e643c899f238e625c3e8839e90f31cdc03a804500f20e7c3e8979b15520b2cbcc92a3162221e453e4e7f808601149554a1f943e3a2c94989b110ae5e6c3de8e5d1d4a285c73f8a689d4b0114bcc4e8ba52626c442b979b0fba0cb403b804500f20bbc1c58e8b2f322ab274cc22b1b413a3e1df94029d1726cc4a787bd008201141b687fb0b36176477e4a1f9d1639f41f08e8f1d32287c39b83bf2cd60ae474ec3c930513a661f087dd0f7a63f416682cf2ada2732747c7dd0f7a285453a82cf31f93a2e3ee87bd013239f41f08e7f14ea63f416683cf313939fe04c93409cfb1ef472e4b178b9a2c5a723c2cf1c8d39862e692b49cbf150cc3c4e5d8fba0eecc434e59a5ce20ca72ac7290ea5394e89084c31ef138f601f8045094e1774b1f4a5b8e2219b252ac043008a295452d87110cda553c3498e3d0ff1394624d85cf27d9393602593aa9c8f) (ReplayFast.packedGroup 6 0x6032781cf091e061ef42e6854311ee2484bab4f039e062d0439f803d000e3c445858f2b154a4a24c2f4f2b8f7a17342a188f71246242c794c037007a1c3ca584f17807600f43dd865c9e233c0c5a0803d000e4a74c2f4f039e063c262f58b0a9e071c1c01b803d29f22a942e7849b09a2242c4d3979a9dff0efc1dd8c24932b588c17e88ab110a153a00cc01913293bd600c923e9de700648f24d458032351276bc0191f293b5600c94348d6300643584daf803236ba4a6c01912993b4e00c947085d300641744ed1803251aa13bc01904ed165e00c85969d9b006483b4ec580325fa2759c0191e053abe00c91fa9d4b0064bb84e9d80324c3a748c01925f13a2e00c97589cff0064aeb4e6780325c6a729c01925c9063600c818c8cfb006433e4e4f80324d8a2e0c0190b8138fe00c94be9c7b00649ba40a9803202a270dc01924e537be00c92fc92ff00644bf4ddd80324a3a6dcc01924ed34b600c920c9a4f00649034035803200d2044c019011133e605384b498ef1eec9884b75926e2a044c74b6d80321e9c17682eb04e251c25b2c63b0f860b3c4c146a18d42238a5afc74104692d6e00c848f25a904960a58124843f021c26c821f088522ee1ed88ba96ab1c3c6934b4d8ffe51a250dc04f1435266e401899a801f091c0074b4781b2563a2eac03b0ba92cf6386970a8b7b1f042de41fb8f6a07ea59cc7292c292c264018b0896631ef4bc844598f76116211bc049046d249638589248f971bcc3e543418e6e0d0233cc23f0cf10c4e3e0831288bb1c3422e4a618f6a298251cc0992405153e0a38a388a9703ecb12423385be08ca24fc54b093d10ae2a7842a96570264bec4b11813250fa580c09928492bee04c957895eb0264ac4432381320c8a194c09906510c9604c83248f9b02643e64aef813254ba3cac7950f2e1e643c9830a95c302649ee4ad58f6a3fe222cc7ff08b12b3e3de98fc955b1c4477f4aa98132480236fc2d10dbd2a763ff975c93131efc4c444b38dd612ca547c80322b92a1e38894ac95031ee4ac94a7d8f663a4253cc3cf300d1d2e401874a94eb1ed48864a718f6a5e22536c7d12f0129863e8978294bb0f84bd34003829a000a52dc5392a6d294699a80069493107ca994a478e1243fa520c0190926098c97e4a3981f20462518c4232d5d28ae5118a278d064de2511c0992cb9287e1a793d2943703847664a17a126101489e4a1590ae237416895710da60e724a4c94927450aee3ed82ba94171facb284a05b1ba4d7cac049fd879a51724f5c6e70dd6143a4e6c05700a2014c7cc84ed205525de3c987990b311c6638c836292b3055c0aa87fa91eb2554acc899291ab079409e432781320c9a43ec58728911ade0af964b2a5604ec0a085952ac5114600c8cf8801f5d940078210802321f447a80c100221142331c25d0f5e0c5ca9786630d9259ec39d8a648ce300dc06e88608cab07dcb2286970459182e0b396aa8103020403f86c68bff1f54395844f0d3216ee33b84f392b213c2254c35b29120d7a1e8d5572a8a137c14886652e4d0b8e3e887d91bb90a9e23a847d23210a6639589691226144ca0242338132475210dc21b213a100c844421b881e4e42100c1d7300901ee04c82e3065101e60a6812680ef1c8414682930402088a03ac01923f65042035d0811f5213b483f40438032014c98d40418f7a17349da85ba807f00b42549821321d007e35b876e80371b9c37a82948033294400f869300ea01e400d82cb0032086c035807700f600fc55482c103fa17cc1c7937d1559007e00d8019003e00fc554401f80ea01e400d82cb003e0f440358077058201141c78b6506f207f4884403f80ea01e400d82cb007e010c0204045b02654f2020c7230522178c696401d9fae463415490fc8033006403581fc8033006c03a803f008a01e400e80190596394a00cc5ff0032006c1608ace803b17fc00c801b159e0b0403a801b00f20b2c2ff801b00ea01ec25b853d2249006610d801f00360f4400c8b5b0f7e17cc2f68aef273e2c4200cc07500f6006c2ff84b70a7a086c00c80c907a2007402180790a2608cc0208eaf1d663ec45028299218e59bc85b82cb053e42ea14cc70905460a9c1d298c712ed010600d829900ea010403c82cb05823fca14cc01f003601d403c82fb05320b2c1609100853301dc03c838e8467144c384807500f6006c2ff84b70a7a007c0208043008a1ffc3df8233102a204c14c84c9219a0bf480d4299808200fc0218f6905fa3dd2119c5130e121ce424c807500f6006c2ff84b70a7a086c00c80c9003e007403c89a7133e244c4b487550ea21a4c11984f31c9e1114c6396ef053208d47dc42338a261c24020801d008601e4151829b053e631c7628f2b1cce3abc119834905f63bd22ffc5f7043701ac00d8b5f003e01d403c82cb00d60f445ba953d133e47acb388e9d151d007e4e6806b0bf6290200dc01b1462006c7458a1507a228e41dd821b2cda006c00f89a5129e01ac520922f0be6286a10dc3d1003628e43878e1b142d007e00d8a3100361a4c2ff8a2300d6290434b8a27003e273200dc3d100d601dc03a807900f60e3c00d8b75077e086c34985ff25d64d544cf871723d659c49978a8e84370f440358b75077e2db41bc87bf0caa2cf410d860a8cab0f440358b75077e0de43df9355134a))) (q (q (ReplayFast.packedGroup 6 0x3e7a83fc0f9025141de06f80d51f5d3aee0278ebaa0cf042c09f502b8e2a470a644c0ff111e57e21f5c3e907d63222270c6e90dee1382811c099061a1eba333c6670885407e80f9023049e09048735023a03e436c1229106a03f090c128824d21c1405e1a598e6a0270944bf6427785ca09da807c3eb1729401e3f585988ffb1ecc1df83790ffa59b27c4d007201e3e3c25f8f88a01f130c26391a2a00f466c7c684c9236d40167e084ed224540067cb84ed203d3fe6124824d21793fce22384f09fcb1cc4ac54fdf8a924f0cb0d4fdd96ca26c27d8c16901e611427d4c6430e3a1c027ccc14d0aea16a27cac25100720544aa04f8782a6055c0ac8fdc8a1f1bc437d850e9f031bdc377850e9eeb03ac028816d08a13dce07a876b092214f26dcc1ff0cfe01542468665050636e4b3f4f6baac6572215dc2d107721efc15d4f69a192451417d90169e831ba44104f3b81d2022279cc4a30e86143a79bc05300aa0d6a79ac05504b20222799c7291e631f6cc944f2d8f821f146394f2ba0aa41843a79066867b1f7419e4f17990e0b3c61243c781320b7c1e396f89e131efc1de92309b7f1f446754c7787d226225b5c7b31b7d2d8e13483e907412d4e24d85be96970b441dc839c968b2c3448f4b41ab1a24fa597c7b5128a253c32c87f904160d9c191436d86da1f5c3fd4305918e0c1252ec3e10fba0eec1698a5d2e8e267c7ef47918f8a0b443c84b27aca22d22585c3dd24aa477ca5a4add84de5bca569c26104ba0a3241fc7130e7a20fc3b74acb806e036c4324aab876609d43d582ed1da528561de8a14954b177ca174a7f81c21fec3fb895928411b5636c86d5319905e607f817894eb0b741914a2f8072053c06f8854944b161c4eec1cf2f59271612d832285e718ec17e82f32ff619723c6c3db0f1927063c088e28f1b0eec3c646c3822e0d9c1924181ad22023436140c384e602d40c080c292a70f0cbc5827105be51f438e822130111a0634091fc916b0edc47147858f0a09a43ff87070e5a0b0440e89a7133e26ac45f896912e247ac42d8783055e522cb08911f082a104406b84eb048a22d2493c803302d243605e91312821242686c90d10cea42e2464c7bd0b9a3c0ca0098f69033122429e438584ba0e122edc3bb07ba49544d888dd10ae205c3c08818899b144c5aa445d8e163c5c63b43cb87962c542f789fa87970bfc1e5845d006e13347958aab017a17340fe8f8e8baf0efc40d445d8fb21174a038b14899b178c7958aaa88bb1cbc3ec89c51d9a29fc1dd83dd1e5a495459789b1142a28bc51985eb0bd21a4c569865b15e50f2e17f8b63007a0f2c58a84cd0fb211742f085d7108a0e7ca6e94f9165e2b4c464935f2ae5117617f8b6307962c5401b803b155611747888b2e899b00dc01d8b6b03fa175c2668aaa8baf1784c7644cd88ba521c59743cb8e4217b45b587d91002175c31e803b007254ec51787c5099a2aac2f48af30a82176c1db83cb14fe0b44a2383068bb717a457985ed16d6175c2ed945d108a17ac597937b0cb62b4a266c5ed16d6175c01d890928ba209c5978845296e0e7c2f5895315a624342664909aa7628bc3e2803b00720edc1e58a7f07ba0b4456e48cb87c261e2464c7c12aed1fce01d803906d20b3c3e28304899b00dc01e84990e12144c266465b933a49b49c543d38ffe150c9ed91c885ff0f4c5858acb1696177c17f953b14490bfe17f8b5313820f4c5858acb169625345d8950b16890bfe3f98a250cb60bfa3f9cacb16960f4cc548b0a85ff2b2c5a583d31616177c3f9945d164e27044a68bb1007600e416883b905fe23244a88f330e0a5d445a047f395960f545a5465b86f22d121e9cacb169600ec1e985cb154a61145a28a2506f21edc32d83cd13ba2ec232dcacb16960f4c2e58aa5308a28945a283790b9200eca2e9265164e21140fe8b410fa229d21e9c3d3144a232c59387c30c763c245d882d1100600ec01e80390a8623dc491891f124e254446088cd0cb60c143f98b4491972b2c5a58909154a179c7848bb107a62894168803b007251741db85430f8a23dc465830692130f4c5128037007a126c79884d1121224842a187c511ed3cce01d803d0f861972798cacb16961c345938f118bca53721e9cacb16960f4c78897c9164d3c465658b4b308a2a9401b803b08b93c265658b4b079a1c8479898452a763c445528f090e1a2c9a798cacb169609c41e68037007a00e45128f31154a02f42f392df1ed63e1cb2995029e632b2c5a585430f8a23dc49388cd123e24e413883cd007600e44b9817107660b345a2837906093c465658b4b006e00f4c228aa50936134448489211e061edc5a24f0985be47e2781c54311ed2b2e4e08f3117622b2c1db83bf144a5e2c7668daf02e22c2c6fb8aa495972b2c5528f311762270401b8ecd079202f42f18b0b0b9a3e02565c9c11e622ec47968b271e6628943df8f0315961c3c40a89a712163c242e78f109e6709c401b803b07860b7c51982212b0a3dcc8628263155a48a2798c7bd07763cb45938f31144a0f6c1348f0315961ce44e08f3730663cd44d38a9d1e653cd67968b2713823cd279bc3bb1e5a2c9c7988a25138248f44d58f35902a1c3c799ce7f15493cc61dd803b00721efcb3882d131a93cb638593551e2f4c7478b4f119d9a2c2a784c037007a) (ReplayFast.packedGroup 6 0x42be93e91e3102d41fe83f84e2a103439c853507f894a611a721c70724c6390a838c7072e12390a14ed1a5053a0a8c7dd501f883a11b422a500991fa11527f3c3cf06550e5e1cb8c0c9f53226c44e888b25fe547c0934b6d81fe57e2350c7ab16d902de39486a0807f02dc01f4daf879e36ba37bc0dd285508e611c86f69c47053c7114f9981b602ca7c8c70b218d3d962388f989e8308fca8b4ec5828e41fa5afc0df216d12ae11f938084a7094c5af442b895610aa41bc70d106d165e0178596831b1c740c64655848a19521e8c71d07a116ee39885ba9d171efc8044e5b8e4e396a6cec7231d8935ae37f8e8a9abf43a48c14bd387be0f6c5c94b738f2e3d0219ad11d206e0cd4884421b843643220bcc09302f118ae6af862a904b0d0c6604819a4ae497c72a471ba0e2420237bd38d04760b841914661aade1d52315cd6b1ac512a626c8818874f33fc1dc8c508637035c0718fc0861b036c06e9124841f365c34a8d9c8407446c87841fb8936010204ec1fb013a067410181fb013a06840b385af2e7212a2101c09d03f604140b381210b5e124c9fc861b0342067c41285fb0bee59049d385ed0d0e186410740a5861a097c101409d814a02f43a4831b22ee1f943a0861b25ae45cca4c85f70bda07ec2fd80a5013a20241d3827d1f5212d43e58bf700660fbc91143a786365aa40fd80a50c36068c30e8206863707ec05281a5063602f4052431b8c3617ec2f6861931da3f9a107c8871faa47048db91ab09da083c34c8bd2814b07ec05285f722dd029685781fb0c361d242fd85e3063645dc30e92d7038e0e9c30c91770fca1d04322880909be02948c885f727f9029626f871b0cc24534052431ba15e178c30c861b215e12dc2fd831b0c3a137c2fb93fd2dde3d8c7b2877923723e447eb862b235912a624584de863717ec85781fb2ce6186c38d91730bda17dc30e86190c222dcc0e3954509be1b0424585af02da12a41d390d9046a1d24a59831a89531d2441e84a90f26475c8fe97bd06371bdc8c7901f006e0c6a8c8c49327e942be30e8611038e17ec0fd91910bda00b430c861b215e0f3c7c491a2a323184430e83c9038d45beb20972c9ee33dc485884c7214d0ea641c83a8a23f034c06c8f66a2370cdc825506faf26155a7cfd07b1f5e0a7c837431b9f3e3d9488d8fbd2d8d07ee88f86110c3207ec0b385af09160c6a88fc1fb017a184430e81be969b1ef45a6511b8292055482150e98e9e463285dc6e732593e9e7d3911ea173449487a829f1fa140ce19d8337229107ee30d81fb0c3217b42fd861d0c2207040b398ed0c3616bc2498fe7a1721d248b74f6f848643a2795c40b22b51f3641d8700840f42ec7b741fb9e56446c0b385af0b36186c30c85f70bf618449fc8493091606d413f96cf31da0f3c3e682071fce3e240fd4f2ba236059cb5386110c3646449f4911b0bf65eb430e86191e5645ccacf94e3036a40ca8c8d11b02ce5a9c8c851a3978e2dfcc2a8ba6a32317ec30885ed0c32186c85c5033a31e1bdc8198f8922f9463e7bc8f910e9e3e3288dc6112236187485f511b8bda17ec88d861b31d9446e30d8887058244b285cc887236e44b43a791c0a12342e489246f7a40a41ea26ec6e90dee1372839d07321212dceb77911b27fa2dca733ce67064932de08199068faf1f543eb87d3196d3e7e0258f9ea01b0a9c80696c6a2e7021c8b9517789261b1c8b9c0830b5d45bea9f94b30b5d45a60b0906696bf07fc5af513b84c63cea888c6e90df20a52883c27d05121c02846d111227610348835073a0e61d3c846515d8dd6513289ac6e73189357e34f86991abd446e9fc8684a1b7121423350c386d232b2342c809305e5bbc88d8684a0eb5a14b41819298db1baca8a4c6b8e9231b434f8c6aa01b11e4239918e9fff41d486d840f080e45027f5cfeb1ffe403417d90c2a17f06fc14281c09fd73ffc17c82f71fd537c6af3957f1be13ffe85f8fff05fa44d27dbc04f009a01247db50d9805645a2843d6ad0406421a7cfc04f1f3d410686c8407081e451a819d15d02920554819874f20812fde25a802d805a60521d4c3a90f5d1de63bc8bf90d322fda3bcc69f0ef145a60178192a03700e401e901a96e71bb45b9515d8292055481e44a98fd212a28a7c0e100960524b6b96c49f37012c7cd42a781c207b444f88a110c6286c15341fb978e2f0c5e081fb17793f9e5ec8bd317ae2e0493f8bd09f4f037c7d34fe19fce3f8288fd0b71f4d3f1607080d31f8942de07190b6a10f19243d74fe79fb61d3c7f35071a0e21d3c8435111afee102c888511b884a118288ac04d242144360c580349f3701340248f9aa203229c10950ff80aa095404450fd81ba03447e850e7a2a610148c14e239f0e388a872c0dd01c23dc27dec0e11f7943867c6940d1fa13eb6b1380ad011a3f3279dc0511e753dbe83d9113081644227b2cf65237211cc8d34f6588fa11bc8d64f639eca3dbc06e80d71ec53dbe7b780d11f593d9606c80e101a63d9286dd101080a445286cd107080a446a868c05101ca02227dec0d31fa13e9ea728fa71f791d660f881f301111d5e3ac86cb0ead433638387b324c14326884907b080a4472863d3550f7653aa85dc2b926e210342049088a173454c20790a6a16f03547d650a980ae1204044509f82be0d3c09f4f9f8092)) (q (ReplayFast.packedGroup 6 0x3c8a149c1b70152189c37786e903760a4c14087ab06524aec3b7905318dd0a4e0548627037618a475340a98c2e0a4c73681a103723d5c9908007210e1be474992451d7a02a474f8e1f1d1a0374261911481533d5c73681b903420a4c37c8e93264238ac32486472c5a444408e825b006a02a40458007085a583c20587491dee57fca558e26a10f190c32296210df23a4c8ee8e2a8df3583488842939cda06e47ab86f90dd20a4a791c6bf1e4649e27abc1b71cdb1854003842d1cd93c163158d609dcf12fc7a74ecb8abe3d5a734ce69000d3af67658251048a3af2765cf0504863b2a753cee71d4d3ade9228eb69e47001c216879f0f521e94321879704ba0c3c8434ee79dce10347914e698abe159c7344e9b83ca537a74bc0070c862a642198aea9d0b0c44c7a4e2b800e10b474b92831c5645f47424e79a62632da737ce791cdd3a4e7498e9b1d414c86003847508ee3d12977c25f06453a4e0ac81571d2539be750814d1cdd4b0e33a8aeca4df0794bd651bb87c60f6c679515dab4246ea66fc4ed25dd0f6666f83d91a691f368f18c108b8b202c2e243ab901a0eac3e64223a26a0a348ae92510445462693b8b7b06e22e32283c507273546168c491850fea45128ddc7772aa61dd28dac7ef06c146c63e8959b0ff546869a88d1aa33b091475d5199873e291466d519783ca086a75cd2c30759397ebe693471cbe3052637d7ef1d7231ba14ec29d223a438c1548fc0a32b1bb499d5129853e3f527b7c2511edd21a6341926e84774fbc434823aa1ef4c842935021a35e40842b19196a04f409c8dd85632341376e1608ddaa18746d423e91ba982b4e4c60a90c2a0e74dfc632471ba0e61c6c17c8fe0a1071fd4b6f4f879f0e46648d8847923293f8e07c8e4c9f0f11ec87b4e239c463e1c7f14cb1996234027f1d08302a205547f150f788ea11f48ce50dda1ba44a412090f6a1bb091412790dca33311dc23f9198a7530a049d453ab84e249c49d4d24f04114c2e1f087dd26164a42148d62b04e21c8489a915d0e01094e1298290a74b305c1b88c58a7273054627539186d20de465d5381a6864e22469c2cf06d2234a85ac3790fa242d270ec7df1c394dfe615826d18314df63a087e505314dde1f48a55119d0db63dc836ca5df11bc97752038a92480a5a2cb450aa5109e2138468a6eb0e7c1bc8c1e9277152449d537186ca0d7cb058d2ca6db1a641b883df2f8a1e04a2d536386e24d8a9a3d34718320dc4632531b8fb64c6a9b1c3df08214d7e31e82cf04560da41ef973e99671ecc3df8c5888b736dc9498cb284631fb4c2d967908b608c298bc44f262d4d1e1bc9346a6b716fc8f4d1e9253d4c6e3ee931aa6b31f6c90253519bd609b4665534798ca0da4663534390b226dc6e45341893a126c67148218e26211441050c98c7a432299bd3e32b2d4cd61349590a65f493c131982ea65714c46e5530da60a4c326fad4b30cf90c9e16e83269be337c46fa4f0b9bd23c2c6f653278f661fda98ed8311a494c6e3e88cbaa6331f443ed8d0a904b20946ea53178ab64c461549474a61f30841a18c80a613113c74052fd900a0b443e294f0a5f750646d44cb19b5609b465852f99b924bce92694b8a3bf0fa48ef52ed91c242da603c22b180d06468f583db30660642212c42519f14bae14c893e91a71f8c11583df11a6156a3c2c3db0f094b9623e9542a5170fa49455243893a490cb0d52db936626c4c44899aa5ab1efc2a642998e120a622ddc44f0b754b3e34c90cca5731504a9a493b893a24ea95ac7b32b8652e2957c7e305a62612955c3dd2bca20ca8efd1df2f454a762769676a51f285c8b2528b9062477e8ef8b62a4ff1bac379876e89fb13f4c9a4d5f9abe447293ed11f01a23eba270c007085a138293bc37906d22e8288cd11922c610248a251f9a3f20eec1df8b7c8d7b1af435d8088a4e71224a09526d89125f82935c08f01263d9a932c6eb0de61dca90ad3fd242a58fa931c713104d49862468f34a36b11fc23d91b4a22f0b741925099a7d25f92801d8a52006426420791169b03054c08c4ae79b02444c200911c90cf219c573500b8d3e2b825a9c54916a5219e433855f0ac2402a220c4430882021cb2750258ace409281fc155029240fa3d3d1bd20a215d48d5479d8f3a1e9c1af525f81fe5982851c549093a5732836d06d2145491e1f492e0a4830264ac34cd584da335291fc7b5241548ee3dc920aa46f35dc1a18ca2a44b0fa45db520d8f665272905c7d1259e1fe2903c7b50ff1478e8f18c0c987f310c34b8c3ea40b1ca493a52038e52636c2df520188161004b1787faa3fb1ef447151fb90ae5e6a8fccbb707722e3a8f6c3dd07f6458a451c8a30a49479e24e893b3231479637586f30ee9478e5db83431745475e1cf8d3104da336a8eac7d1106942d61f190b5312d38c600384c9097e38c28e1d5f31ac5399637786e91cca1dba8e0c7d107ba0b44c9591cca0a705b495e5031a096414c33a9030a36f37a48f38deca34b124c2478776982b0dc41bc8c148af715ec70751a3898605ea8c8c7dd07c20b3c567518f9bfe476436c89b1106508c61188034a2ef150c9b6516fa35655ac87d514d87b62622163c2c70592022288dc3e9176543a65d996711715232e3ee88caa1cf173485750c990021f649ef92c6a18f47ac85bc3db119d) (ReplayFast.packedGroup 6 0x399616792da855b2edc1568c0c9caf0b046f245bb8fbe16ea727c9531bb120964128d108b8b03ac9d34007800e17121d5c0070755390e00390229c77001c8834e35800e4902719c0072d1d38c60038f6a9b73001c6dc46b7800e1ada141c0070505198e0038662885f001c2174e2b800e3b5a713c00723dd387e0038ed29beb001c9444597800e165a050c00701412c060038b008a13001c2844113800e044a18bc007062d0c2e003830a9b1b001cb724d8b800e574a6b4c0072ac531d6003949e95eb001c57a4107800e041a2c2c0070b0931be003920e8e03001c38047af800e1eba5fbd1e927111e0e16087370a8620cc4da89b1117e25a493d8783290216dc368961125ca522a352c6a517e12dce5c18b8910462dea593cc0d164e4d0c5ec4b27a7122f6254fca9f073d2c666c695a11b152c563948e42926b107422a46ed8dda1bd43b747cb998e297468b45a7923624d2292c8ff0a4908ee2d3839e8057001c38b920f0f9608ec019802b09690ea60038809075124c64988e80958b49346e44ac38fa60dec34e87f89583303c2cf8be895571e5c418496b982225ac5fa4a9f9bce33141a18d148f3f1e7c6984a9b953e2a6c2348ce694a333d45628ac108d11bbe58a8b1908d2345a2ffcbc9093617dc2f98bd90dde17fc5f34a2ba66e1eae3e987aa8bff586c2ff893f26fa300a4b5cc0f17964e845f448a3978e2ef45dd87b32b8d20de1ee8bac8f571c9cc6f47a997ca4e2c5eb47a592d234aa3cfcc8d129233b23cbc7d10fb62f923c2c7d10ff11be6bdd8e0e8ddf2f642898bc88dd34e449d2423ba44608ea36bc07f265d1b5639b93348d631cdc9bb46a1b00248520c6c80b0319195e28890c28c931dac6fa4647815649f20c0c0d1030119161dc91c080131cb400446438e2e1a822eec157207d134e269926c8b33173c92c92ad0ef6126c3c3974b0b6d14063e0883685e71f0c17944dd901a2aaa24ac6d70da90f4e3de83d288d30eec3c24465890e28aa03ac5e300e90a4e1e786b0831b17740c640a9814e2fda00cc1eb211900261ed9232800f002430e800700320a4a003c009000e1bbc3748469092a119424a80a908d23bcc00481ef000e1ba43cb85010abe39a471981ab099220a477a84dc8a0300240d48e6889bb3c6c5e483bb0b9a339a24ac0090c4631ba234c0090152001c21684dd0c6e18cc63a44658c6a18cc232876f1dce11a2232c6450c861afc00486350c66124c73244638ca22ca2009d00910a9002600980090c32006605480070c861e5c23184650a6a00642e8843310422cea232c46308ca015c02a80070f3e1bbc3248e6d1d82157c7638b2688c7195c232805700aa014c05486451eb23b2479f8ac32585002600984650dde1ba4004876f0c360a4e0548007085a137402b80530cae3a5c56184950033015c23286571d2e01543228ab1154e167c7634009802602a4003842d09ba1be4029800908ca015c02a8047007a006414984631c6212fc7548e9f1cee0524806429380a2015c7c080a9000e10b426e84651e96395c25f896b1529004e054801316e6187c00980a916e6186c054800700261914321879710421afc3748829052639ac0548007085a137423184958abe1662149c0a9000e10b426e86450c861afc7a48f591c4e118c26181b51c69004e1498619002511a6bf784638c8a190c3158d6126f635a2149c4630dde1ba4009861b0ede0a4c0548007085a13747158a512fdd118e00986ef0c861ba432292bb2d721afa149c013003302a430d8f5c802731d430f80191c761d2400380131cd2118c45180092642001c2af8f45052612fc87b446388c6021432286470f490a4e2808e6f03d9004e00380191146001c2168c751c761d24421801901521ea414984950dd21bbc3b984dd1de6387c73c924508d21e7c3d5801324de5eb41ae81e31c9e03b4a294e1f9d6e4c847378e6d0a02001c01e842d03da40344508eb111fe384e25f85268527001c32186452c420a4c451c55f1d410a4e003855f1db210342078f1b05263bea009c0a91de6004a3d4ce690031166625f8f4488d317d4443401998ea187c0548ea31ea2055c00384771c761d2432286471e92006423180850b3211a473d87a58206164ca9496e288d3140405480070c8a191c3d284690ae25a5c744819d1c6a130c7d481ec8f4b140427488a28b3302a470f800688c71e7c3d587a50c8a191c3cb93790be2118a00cc0a91d463d440ab800708ee140463a8e3b108600f421686ef0dd23cfc713801902b639e4913832d05de16647ac8773092a49749228eb52cae3b222ccc5010152190c32296211dba103c780960d1c263ad42ea8ec8803302a477985010f3e1ea473d8ac30b325a5c7448013802600647c0860e94a3190c3228df114a217442e68d529cdb001c735c55f1ea538ee7568c749c5702a47794e278152001c7a88e1f8ac639aa63ac0071d9631be0548f5c8df3014c02b84650cae3a5c63a86430df21922054c5e30152119402b805300e6190c30a86110c26399432b86491d2e31d437ccec114a22cd2324c65708ca015c02986430c8a2bc45968b4326f631d2270c0f5091e394a149c26529c502a6309829309c21bbc0548627000e190c37486450c924aec3b78f611e9e38ec52884c31e09192614986ef0152189c31486e92aa23a9caf086450c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c39e85f30bb2178c2f286a70a6e1f9401545378f7a2d5c2a187ff17862dfc29b935e8d4f0fd421887cf23f22d3473082d31e2d17fe2ec85fb268e0e1c42185f317ba610c5f845b9979e2f744ce8bec87b32e5439e89551cc224fc1fa895b00560f622cec2cf077e2d3229bc7e30fc235221ecc3bf16e62e021d2c5e5074a0f6460885e5074a0f6429b978d0af514de2f283a507b233845228e0e87b30e942f283d917460f641d285370b9217942f1859d0b9217941f0854323c651ec0b897db0b7116761f085430fba62544b28e65188914de1ec83a50bb217945f943d9874a17642f285c907b2332466e93810bf232ba1ecc3a50bc617942e483d90b3a17e42a187dd0a6e437c1eb987908d235022cec3d9074a18542ec85e50b9217e41c385430fba1cdc1f098791cbe314416792551e0e1a9a29bc8cb25f50f661d285d90bca46dcbc683a50bca17646f491b703063c2c1c38c67059e18541b885f920b242248ab8d930212167c39a889719124c2a1d2c3a50b3a178c1ec8b5717950f661d2859d0f7a02ec2f185c90bf214dcbc692bf19620f64387878d19250f661e780990a861ef495f849b0e1e0f6453e88131bee269c4d28171121624844a78501263a5d521ecd2bf0e1e1c5c3de83d91a6a0b4c1dd928723e663fc4d387cf0fc2099c3779137150e37ea29bc1fd0bf2178c1c397cd0bfe0f243e58a450a6e308a3e5cd791b56320c38783bf10f117fe95f8cb1252a1c3c43c459d874a17645fa91a11bd6332c0c1978b14890e961f185ff074a16742f185c90a8650745d087dd159e2f1c1678df72ab22e322ffc3e30b3a0e9405d85e30b921f2c0c1871704e20f2426e87bd0bfe232639a99228bff34fc4a48cac874b176446483a5119217242f185d90b3a1ef42ff87d10b920ff435491d32fd60b340d08387268e55ec8a1855d1ff523262e485e30bb216743de85ff07c6060cbc5879f29724e8c321c3bf187517fe6ac8949198d16762ec85e30b9217fc2ce86428f971f44a03464387c61f2c3218ca107762bf23e5c7bd191e2524677479f933e471ca5746438fba0b4c56745ff87d61f2c3e8873724aa176c4d891fb19cd16762a1941c899b1c3c3858d52874b0f845cd42d58c861aa205dc2990bf617642f185e505aa133405d8ded1a3237946ad83dd0e12395c6f487d130aa5ebc40c993718cd02ee26682d50532178c2f283a51c1a35cc69783dd01761cdc79843a5874a133416a85e50532178c2e485ff237616747a645ff8b92179414c82d5099a0e9424d870926b217d46868dcb0bfe0b043e898552f5e1e7c40c47a5842e0c8a1d2c2d50bca0a642f183a48f3f1a4cc8b8c5a8f07353c68e8d408bff1ca49f683e91a19133616a85d90bca0a642f184cd1bda356c2ff8cbf199117fe6f2957d136a25a469585f91b25133614c82d50bca178c2668e0d1ae617d46e3873707c63cc2266c299197e13322cecd1d0b3913362e485e50bc60a6416a83a50a861334651957d07c2232c4d98d41129e16746a78d770f6e4db4baa93831ad9167639493ed0dc61e0a266c5e50bc60a6416a83a50bea4d6465e84698fba116e1f09894874b35ec2fc89551b5a1e9449f42d5853217641d282d51bce17642f18d572f36267c8e385f5327636c216ac3a50bb20a642e482d508b617d43de846931ee269449084cd0f0e1f6c47b8ae2899b1ca42ed44698f7a63dc4cf91c73276340a22dcd1b163e2c8c23442d58f3e0e9414c85d90bc617242ff87bd08b60b5464c445b8f7a5e6c4d3899f12d2471c22d83e331ca385c66184cd2dd64e0c653445b8e520f8c2ce845a8bff35743de84cd0bf236521d2c2990bc617fc1d288c914a25e542fa8d4a94a317d43879795162e3422464cd311aea16661dd8e60874b17fc14c85e30b920e942cc9795119217d454b846919c916662cc83a58bfe178c2e48b57074917fe2ff879f997e0a62377d9411c0917fe2f185c90bfe1bbc8eb879f193e323424d870f1d111e7e3de8a5d0f3d1bbe2ff82990bc6060c377839f0fa2228c64f91912f163102451c5a32f351bbe0c1978b233117fe14c85e30b9217fc37783e31cdd1bbe5ab92be8bff060c2ff87bd31ee267c8e3859905aa628465045ff8e0e1ef4c7b89a7134a26ac4b4894f10b62d5c1608d79194a3b849b1973d148a35bc1db8d5101320b7c76843a595762adc2348cf2853317642f285ff17e617fc73b85d911460a645f741918322267a14cc6150bee519c3f485d90bc617245288a9b0a261bbcbcd8e5b134e25a41d28ddb0e820a62451c5ff1cee17645cd85e3177e17cc5ee979b134a253cb9e8bf08bff39dc45185e51812178c2f285c90bfe3032451ce770be6228c2f187bd178a4e7c5f14e9787760efc61848a38bc617242f985f70e0e2d5c4514e8da3922eea1b7c26d16f50cf61b78245067939de2f285d91cee3a345f94ae395c611a2749c18722193a3673b85d917de3a3473b85d90b921ef4c7b899f238e62845f84e8d9cee17645fa4e7b9cf62552744c3bb0da928366058a0d08d139de2f185e50b9239dc7448bc9178a1ef4bca872922ce0f8c1608e17177a2eeca80938317853a262f28b57181225541f18e7b90b226dcb4c4e778bc62f2c2f28b57182139be3949922892b150c24a99289cdb34841b88c8a9cd733bc2cf8ce49cd32e9c5ca826d178d) (q (ReplayFast.packedGroup 6 0x17442e594132fc25f942e393e91b6932260ab80d9187207b482a889d2e5e4bfc620d40d1f8130e6896815701b207b42af91211136222c01b856122fa3fdc25b8c39206e03fcb4b96610ae229248914c399dd639e4081815b187232242c78595188132260ad810302ae07b444f926f027a44740f181431f825b1c15490e3213e4424b838ff929f644ba620ce350241088e17782228b0711ec23784752256448c890850d0b064ff261fce35244d30e623b84712242448c20f952098633bac0ab81550292053c8959109206e3fdc3cacd5502065eb41a983470f2a16043d74c1f8b9617446eb4975a1fa438487e8fac887310e413883c9030e4a8c4ba8219017a178c60f97fd0242594c26f85352965307e1e4827112ea10e410c8c1f0c46653260fc1f3079209c44ba947725450bb687e9210830f0bb40c3943c887302f41e482712a060f246b5925104e225d4951825b017a01d42f181f12176070c21c8e9298274cf46114bc38ba24a1a5dec53b2bd52dce0399720969b27644f788f513e12c8e55e8b2511ea2cfa1e9c9f313de279c31e87df07a52c7e070981095f3131c8be4ae39f760cdc7d14abb9ad221b24d0c7bd13412ade26f84e30cca44c24acc95906fa104a224c4490d36535a547d42d19d528462e5849b0e96099c89b49a1893a17348bb4943a87a47448e9457f8afe0272367c7df0d9d1e361dd89a08efb0eec134878d0efa1e0454792ec87370e6c2df4821877647f2372d23d0dc91c661dd91c910f2250c369923d25951b7e06980e109e90f9e1ee88c8878f0f9c25d87db078e0f8c92b89b3129e1b7c1e685e513fa1c64c41872104e254ec4108d6323865f5a410d575178d1c666508c9b0b3e2be2118d85b00ae08c21f3c4bb0fb60f1c1f1925713661b7c899894f0fb620042a0973d1886391cbe58d62878f1b7c1f184bb078e17941e683e6878f1f6c41889b3129e0e7c1e38c4106f25f5a1e3c5e5078e060c5e246df8dbe44cc1f184bb0e3220846208c430fb6495c4d9894f0bca48bc34f94dd1879208638c83e30976310c2f2884510424fa43c98c3d295e28444d98c3f30792846a5798f913651c6625d83b90fb6284236fc4bb0fb633bcc4b89b3129e1b7c38c8c248dbf0f8c36f47199cd6473236fccef0bca026438c88211cd633a457c8cec89771b346a883e30976353c2f286df2a7630e236fc4bb1a9e2adc6a688451a961b346a892b11366253c46385e50fa21ee41bc8ceb14c21a4c6a3925313fa082c36f8ce4956f12ecc428d4e95374dbc58044bb89762ef23e4c7b30fa261f2399c369077e1efcb3584110d9656dc47544bb8e66203c25d47338bf63544bc68c3907921efc1df92dd252e0f5c64b98ad0e6e4a4c6a5966b13661c5c15c88c72f665e1225dcce51a9e12ec6a3870b07760ebc6a886cd8bf62ef225dca9b19ca35343668733097630e2399cd4d19ca353c1dd8a330d261ccc6a486b51a961cb48664733946650e4246869305ba35346a78ce507762a6439990cd1a96613407e8383058d1b366a78ce51536353415c82c11a961b3434986b51a921f4c3e4836706f253b461c47c98f660eec1ed8a990ff2264446e8a15216e30e416680fc8d9b0eec1ed8805146630e416883792ce25da43e488df0d9a082caad96cf0f265a8cad596e90fa635224e0c8dd10ae270485b4a9b99ca325c1368d4c8d9f113c31e88050a9212744c1967d2b3a243c98886ce8f4b18f43ef92b913390b8617087a4952f30c41368c1e94fb1f6c9338549253529763f6967892d71ee435ec37923611666b0f8f788023035c276801083231af44b594670bb2178c2fb85c90b32064452e8b6b133e24e44aa8e8c83232eb45df8bcf07762dac38781908b332fc45da8599178d29763d99341239624f442c8921129e26a4a5c941710264e8c67487031dfe6424672496b817617243a486110bc61764309860f09d229744b583bf14fa0f8c55589b110ae47643de881314ff1c3c2668953187529f63de8a7d14fe37349cf8d7894ff2d5c8ec8ab7157635444c887d50b3e46cc53f90ac94fb36dc6f58d5d18d24dcc727496b8bb2178c40785c9291e267c8e3896b0f2e625a52ec80f07f629f452e918707761ef454b8e6b263251ba53ec80f291e267c8e391eb12d60f8c53e4a979a362d5c6794a7d9062361498c4a5d87c625aa528d7ad03791af630886bc912f1c0c3d986932b8917fe387870b1ac10e962278fde805702ec2ec85e30bca0e942f985f70d7a17fc2fd861300560ab22ffc6bd07b202ec1d288430be617942fd82ad078a08e45d18be7180630342cf85fe8fcb33246f4826d1a311af605d83a50bee210c2f985d90bc61af42fd861325ae0fd4015c7e50e7a00aa35ec5e30bb202ec1d285f3108617dc1ec85fb0d7a1cf444b97eb10722c0447bd36f0f95225e5ab8e688f971c5c63746bd8d4a2fc45f68bdd17360f142cf82390bff08ac87c45378e221af43b743d981760e9442185f30bb2178c2f283d90a6e17ec30995a10fca1cf42e485ff17922f9c377cc0d27f62fea2ffccc91ab637a46da8dd70fc663ba29bc5f30bb217942fd8bf31746150c4018be7171e300c3f187c526bd0f6605d83a50bfe17ec42185f30bb2178c30985f70a6e0f643778e61192a325c65093c519391bbe5ab86a687b31f941ec92d68d4f0efc60945378bee) (ReplayFast.packedGroup 6 0xc3620d805500a63eec7d1814b061a03fc2058fa5033e3f22094cf67083601540298ae31f76090c7d1814b028606547d280ff0252222c310861d1fa23f4c23d865e8aab06a40da85831f5d0a2e2aa8fb50b320a2c1408fc90b571024008459985de00942aa8fb5083601540298ae31f76090c7d1814b00ae3f3c0a18f67006e16647cb8ec505f222447e4827f0022036c5658ebb08da3f5cb958fcc8b330bbcc7a458388163f222aac41b00a63e8c17d82f71f2e3f240d581b5033e3ebc88f96971f49152ea928fcc8837014c7d180571f9e15d47e985711bc50cd602a8fbb00a63e8c036807115c60cd47cb98f505de5914454886f1f320cee1658010866b0bec18dc5551d890c4611e8241002203d43b582ca861b090c19b8e4c85a701349e0423782ce5eb46aa8103244e487c2c08e34844755345b641d782f20b4c0ea840b24924ce446741d5866e05e60a494e6824707d411a40c7809e00f423696c68023031c81b8011024644ac0a98ff702060564884815720f655540d481ab0519048e00880c7206e3bac30e907b02aa053c8848ff70206048c008861d20f6055488480c7206e053c7fb8103202e489c1888ae682471634084c581061500460639037002244ac084967320a90426008912b0c32048c084907b002244ac89680c7206e44940708af9279e161c7bc889d114223cc47f817909d207540f281e3223a3f04802968b27fa0aa4019841b2242438c25f823708ea10d443485270d4644ba0eac4e902c204f4a8880312d1640120bcc123021241ec8969125279e226c43b8af91ef2038406390371fd23f040f1961e82130424008c0c7206e05e47fb81d50b36048c00889dc83ab05e47fb859b02460044063903702f23fdc73c815b02065eb446a81e3223a3f0415490e3069e086a0dcc4911e6905e609185612259048e2f2812320f618b4314819b03de06c40d681b322563de47fb830d02a605e20bdc2511d7505e682a91131ef205e444196550a960bbc17e910923f242f412e8275044505e643796188247048c618817920aa06947bc80d903da227497f8c41024605e482a80c7206e027ca6d94a9019b17c40664179824630c4b028f79017202d40bc80c51f8105e60918c312c0a3de40db8ff7017203ec0dd911303d6031c81b805301a6024c90481ed05f20bf444d9109217a22540af825d02ee02241c9911d29be0d2c2d5802a8247031c81b812303aa41540bc8ff7029e05ec0dd96051ef105ee0639037024607845734179818e40dc09181e103722b9a091c12320aa05e40db86111ef2610489541799f82048c82a80d30bc63fdc0a781ed113621dc7f48613224a4014b518611292d048e0639037034e075c57340c78246031c0bc8613224905e60bc8123018e06dc7bc8179024641ec070814903da226c44e888b25fe05ecb5080af224212dcb5191230246031c0d0861120aa497c895417b8246031c04781a120a905e6091907b01c2031c2e481491dd23b947fb80f902f23de40f6889b113a222c97f88812bf2585c2a78541065a1f8c16787c51182247ca068fc100a200ac2cd96270ad105e609180c702f218448954179824641ec0638179034a41520bcc59b01c2563c44d969710ee15c42ba94970636448a091c6170c42048c7fb8179061a0cd20bcc62102f244b430e912b02463fdc2af9121224a11ec0b190550676448c2c181a91ef200dc047817b015e3f04437887500a2039c4999733123a3d9411e85270d564adc8974583898e0cd219dc62102f244b430e912b02463fdc2af9121224a120420f912b08f6415400896a32c8e118425b8fc109d2550a19ac1a91ef10c6eb1e93fd1f820c6cb6a4179832a3fdc0cd8123a25a1584084c61d2255031e896907b018e1864084912b224230e42e38c88818f031c31c4109a25a18642af912a818f41ec0a4912d224a4f3c44d889d11164bfc44080c720aa04247e096dd1ef206740d18ff7222603e42a796172c4a0bbc17e832d221242f40b683848213052489693cf113a4bfc0ee81092a221bdc7bc41098b0607740a4912d279e228447f80e109d2147c2638598818f41ec0a4912d224a03840b88af92c9a031c7bc85b50b66048c7e081092c3d048e07096972c9a1f8c2b880ff02924f3c44e88f31136225443b859b1dd23b94b3a80931fd2448c2bb81770e7209a4274848527fa1184497892b05a6448420d8971130612fc23a865308690426196812303ce447419a833b02da438c12b838c818f41ec0a4912d0c3244949e7889b112a4154070964d15f23de4450804b024605e4b9181091f82160c432823d018e17e42f585f717e20d0c5fa40c7865a54440f3968d06690046896912b0abe44846499037225644b42b885f10bea30e4892863908f630fc0ca912320aa03fc03c888d11224bfc0088fc1018e54440458f79061a5a72649ceeb0206056c91380990bea39e416e8d8c987f44b42b08ff7187e157c8904c3f89021884892847b0b2640dc0a6804b00ae15c40ca905501fe01e444581a90eb23de411e865e987317d42f885e90ae2188483d912d18723de461f8c898ac23fda61cc62120f6055c89680d9187207b482a889d2e5e4bfc7e096db096e42644a04c3f9dd60674a8890551f82034cb4b90371cf2040c0ad921f2c9630fa2e3c489225a32247bc84d9033a292489185750976))) (q (ReplayFast.packedGroup 6 0x185402b805500a263744d9894f124a3ce456d871f308a286467586930d3e614c3478ac9149a1e4ca2e83b729092496c6e89b512d218544928adb152a1c24b08869f29ba2b22492d8dd136a25a402b80550be21d0c3468693124a0f1c55a49258e1220a61608e548f9f37e495247038c2a015c0288acd16862d242fb89eb16b21f44c6e89b3129e1c0c9528b508e071f3c1b18ceb1451160e2c1969516922d6430a8dc9136a26c44a8885710521c0c3e7884716a21ecc4928a2914660f3c594870b2f3626b455349259b9226cc4a787d1146247323e7c84516861a7ca6e8b288e0737244d9894f136a25a43e8861519d628a43e78b51108a61141b18b43154e1c0ca4d47cf9b9226cc4a787d10f9d20a66e489b3129e1f4403880730d261b1c4228b510f9f28c499345838c46186c30a805700aa37e42c188290d26249442288cf0e761ad434887a314d61f3c0fe87b30e6a372490589b313620de41b8885714ae284c9aa870b076e2cba535cb7914c62cec39a8371247d249630a861b0c46160c4148df900e201cc4928846905337e4037806d00ae0154028807130a61a3c3469911071a0b2c3c986e7108e20a41e6954b07ee3ffc8018fab20821fd489f84ed1f85160e30a805700aa160c5b4884514b61a3c3c9942e94b701c40398925a9ba1b222c1cdf916e2015c02a880f108e233cc888a5f0d6a4a4c59a89b10f761c2c4928857102a204c5418a01077e5e342c149dd93ba2d8251ac06f00ae0144029807105de0de41c7903d207613b47ce4a318fa2167ca038aed0bd22c3a508c6932dd527765bc8e37164926566fc85f315d925d64bb942e925f17d44fc492980ae0144029904d1f4213b482448d58fa24802467c05700aa1cecba2433b8e9201b403882c1067521c65e38bc12f5e2f12429c7d12b664ac2413d42906ae1a3c24994992e86097c938481f86e20da416a46d7951e59c2209c3790f661f541dd8a1511d626444ac8411082633ac8e680df08fe61ba36ac853102d1b3e1dd932908221e0455188ea8d571b5c16546538c4e0f62323c7c53069171e2d98c848b6b17bc8fc45b3a52a4aa22c6d2951909152e77f8c44887b288c3d7441b84d21b3a16ac41b19020b54c42441b887a4b24bca858c870b0f3459b42d583fa20ac1c28c330836319451a84390792310c5c692970a963204423928105aa313a2a5c38518662e340c185e519710e1620d8c65070a152c2e58c428aab23844da8d84870b106c632855507091666508893e8aab15546408841190621141cf87290836319424d93ed0b1b31642fa8b8c8aab0eec2aa4583883631942e78385870a310a2aac41b18ca5a54641854b1886126c38786d48a970e1421ecc65083717bc5c643858bc6106c1ea838518f5106e6408a35087230cca7c8c4f0776173485781fc870b53e4627849d146a10e4619881f1082320c2a183dd253e26c493d85bf02e260dc5c643358386188c413431b849a09443a943118fde12f4715430995761634a24428b86ea0ddcb6841fb8e1e07ea110c10b287504a63328a311c850426081813f2e820422063c0c71f9204a47e382211d0a3e5a110c0531f4604a47e3806f00e20884196966705de0e3a110c1291f8e01bc038838c818f0c441dd83110612031c7d7828b03523e5c0cb80551f76014c7d189951f6a0884bc580bd14f624a45354311818e3ebc14581a91f2e014c7d183090362294c02a8fbb004e01cc4ca8fb5044202f459d843d156a10cc7e6428b851663d47b380c71f5e0a2c0d68fd506223f3426481951f4a49ac0948fc700aa3eec17783152a4e3ed2188c0c71f5e0a2c0ca8fa524d63d9c0948fc700aa3eec013807306120bbc18a8fb5087612dca934309b1ea0a2e1db81291f8e015c7e780551f76014c7d1806f004a3e5c4ca8fb505160c2484a972b23ee3f5c33a838530a628a41df8b508613009c039843f1f2e014c7d180551f7626547da81291f8e0c241db947c85173f340638faf0ace158c7ea86291fa5031e1db80571f9e01547dd80531f4607ac0a480c705163ed484a864b06363d9c88f98f51f2e071c19a8fcd083a106c12295491fae130c1888fd08837015c7e78fcd08da014c7d181490286484426185631fa218947e9433580ae3f3c02a8fbb028619947eb824508e6484425b8b7286370a2c7da8281081a0042145c28b1f2e031cc7a428b80aa3eec02989951f45031e02a8fbb00a63e8c0638f970516447c06f8011050226547da428b85de014c7d180c71f2e153c4428871110200e40a480571f9e01547dd8027028646747eb828b1f6a0c6c42f952500aa3eec120801105023d9c18889748637015c7e7802708da152a145c2ef00a63e8c0638f970a9e22144558055299a3eea063c2ef00a63e8c0a481291f8e015c7e780551f76009c03983151f6a0a2c0638f67299a1754454846d10de3f34b6180b2818f0a2c02a8fbb02523f1c18a8fb5047e00ec0298fa30292015c7e7802702860c347e896c9018d0c3623796c6818f031c7e6428b82523f1c18a8fb505de015c7e780551f76014c7d1911f1f7a06747d280ff299a229444596610c323f4a094c05500a63e8c571841b051604a418d8f96825315547b380370836015c7e7806f004e01c403981291f5e191c186847308da11bc7eb8fcd1fa210eca9296af096e3ed43258a5b0669) (q (ReplayFast.packedGroup 6 0x9402880c707ae015c02a805300e201cc17b82a50d261b1499388cf0e76282c27784ed1e86080c52b870b0cdd13be02b805500a6469c82790f50aea21fa152c73510020144063805700aa6444594863b0e1619bc8d390f509de0a92337c051018e015c02a84ed09d643c4152c2a507110bde4ad802500a2031c02b8055008e014c03880730ce611249d886c52062052c19189bf05ee0f9c8d380d72026218443788ad004a01440638057234e035c02a90f10eee12ac4848281281a3e2a1f3c4ed0cea43d217bc2f729ad0c8e34b898105ef13b48dc42ed804a075c1a283d7253e26c442b89b512a22da459a935505ee0bb45a442f7876e0d9c02b805532221cec34886930f465e9410582f706460b521a2c3d7253e26c442b89b3129e1cd402880c700de015c03885d5068a2da41f38b49119e0e321f3cb350f761c2c037807100e619cc3ec86c50eee5fc45a78a8307da28021a2c3d700de015c02a87d107ce1ecc90586930eee49fcc8882b92fe239641a283bb0cde4f3453d83ed13e119be5948bb1282e62bc2e494110cdd0f9e02b80551676481c9e6869332222d420ebc02503ae2da434d87b707cd1a6e1b3837106f2298ca768a3c83af0094ad081d716921ecc1f3836706e20de452c94ed14510f9e39a8051018e01bc02b920b0baa1a4c3bb8a332579075e1eb929f1372216c39a802500a2031c02b87d903ae0bb42ea8a0100de01c41c783d7071a0fb454183bb0bb60ebc20885c90e1e0ae48828ab085db009402880571402074c9f881df0fb21cd41eb840b05da500c1d787bf15065e2c16a42ed881e28043ec83d70da61c3c41a8ab1045650cc52f8b1b07da0f9c54141d787ae4a7c4d9894f136a009402880c700de015c03882ed0d261ddc51982b9071e075c2ead15309da45420ebc051018e02fc02b805300aa1a4c818869d07ae112439a80470fea052c1b891bf06f2273c4dd8a1303a60fb443293f1151622440eb8b0685db009422487b30fb218f44ad873500a2031c3fc94d7264e26349d8815909da33ac0128051018e015402380bf054a42e42ea8a9d21aa0bb41408f8c8d1b0f5c56b8adb0f6652bc3e889b5136626c44a8895b129e215c34d8ac92b422b3434687f906ce4d745268ceb29da2862346d5a1159a26c402b805515ae01bc039868d0bd22afc2d7859f23511a6e3e8805700aa505c34d86930d2e6444566469b8e164c9c2af93e68d1b2b1c8ec8ada8cdf2c3c2e78aa68cab17444ec45dd80de01c41c6838f0eda38d22c1c9e709ef28044ec93a113dd12f659283e914ed0d8e15c8d1286230084013876d062101ae3048a0e804b1a3425e8025073e21145b440258d1a12f401281fd258e26cc4a7861500ae014403585f913d628241b1858280d71a3425e84f70d9200940fe92c7136624b430a806b06ce0dc4a9d805500a6298c16e91b526122bfa27bcadb108a2b42035c02503fa4b1c4d9894f0fb201ac3db87f880d700940fe92c71366253c9e682ef0d1a12f438189b512b6188c30d806f00ae0154023805100e21a4c34e869b00d60e3419684f70cde41b42ee814d2cce21844328f93116e22b444883150256113c2ad865520d119be02396c70292055c49444f78d2600940fe92c71372216c4da89130e5e188c02a80510cde038406984f70cea3ee2337c05116be3d8c196809905de015c0138073082e0f5c2ee96671f260c540ce96d931e619bc4f845dd80a62734816406b80ae011c028805300d617747e296c68e07272442289c28d9312f4346802503fa4b1c4d9894f136a244c39787d90c4618540378057008e0144038858313922b6c51e87b9071e2b0c1bc8ceb146a4734035869b029a2824b6385ef0dbe127458e4583908a28b41bc93cd29ba2cb225ec68d004a07f496389b3129e26d44ad87d90c36185436487030d32160c25e87ad0cb633ac50c47ad80ae014c6758975143912f634c92c71366253c4da895b00aa014c56d8a3d32421ee449b8aff29ea298c1b391b50fde1eb425e45838c2a54ec56d93e50b051c0e56b8b690e06537459a470380ae014cbc7897515ed1b262fc8a010be200940fe868d258e26cc4a789b512d2185434c82c11dc21c149178aff29ba2baa346c1fd101e20acc3d802503fa4b1c4d886c90d1a1c7c55f85e923b21c0a38fc5eb0be22bc45728e0924b22a62346c02503fa4b1c4d888572f361b2434685eb28662a52346c6c9004a07f430a871f092e1a34a088a948d1b4b1c4d8805700a264d4346471f8ae207f4415871f0c1e27e470489d88e3f1b2401281fd258e26c493d8623008e17e44de8ad7152a2b1c3d985492ba243240b882cd31e650f41eb985d14de104c50c46c983fa0094364991f258d1b2696389b110ae1b2438185e928665e6c54c470395ca17d44f746c98d922c6c2f78a008d93113c96389b3125a3a02346d1d91625160e57f85f5141100962c1802503fa211402b80550d1a233cc8886b50d261b2456b8adb149a1ecc94994cf2ea91b262f585f91c122d32346cacd16922d442f585f11c121ecc5878aed273e2a9a012c5830c2a015c02a805100e201cc3818df9004a2b7c5b885eb0be23ce43a18b25160a2af4ba2868d0d924e845338b7913fa09b454940258c2a015c02a87cf004a2b5c5b4874314b61a32012c02300420094013871f1b3e17e44fc471f8fa2) (ReplayFast.packedGroup 6 0x29ca023c021296a2884a9d8b1d07762d8a012c7db283d0086010861f000500860128021008d009e8758337227900862fd873d000614d42968021004e02542f684b50f9502562f980030a6a14b4c4285ed141213dc4ca8ae50d9a2afc539863d0e1e075a012d885000618643098b79004a2af42e8809500aa2c12012c00300de01b403880730a6a14a456f802513b90256037806d00e201cc2fa8a0e80ab015c02987a6804b17bc5074003804a000c02a833b012a62145ae4095925e2d8457887db13f217bca038b1280d75e545894055804a000c023cdf900e201cc36380550bf601ac2f98a01068a27cc34c804680ab0154035c5fb13f101562f9809c808f015c02a8053235a46fc2ba903080470b040084003804a01ac11380030046011c25b8095265a1f9c3f4811903a6180c17b41d3949a0f945374119a65a031e3d194a6812b01bc036807100e6025496e83e3141d02560288057018e64d425684bd012a2a4c39b89d30c1239445394095818e01bc036807100e60f745078b710c124e8458240478046089c0238095018f0f8c56f40959c120f8c55e4047812a17b402340959c1218344ec404780d6009499687e90fce37e400187ff044e2a545668abf158e2b5c526831d0c7a15243498b751432278486f826d14dd008e012806b044e000c01185ed012a4cb43f4874900de015c02a804700a2014c0639047230643b48c080d708de074c2909019123200e407c814711060b4c4318119231a090c177877f2291025604a85f7158d025699687e91bf2015404a87b31692513c52f4095a65a1fa43f38df900aa43b49cf8a4f04562bb2011c0030ffe089c035802500ae0154028802315be3824c9a8abd092e12b43878b2516e21ecc58180c71e5e43b415589a68047089c0358749004a015c013805100e6031c8c1918108de008c80c81d3096e025421d917e8047008c177806b004a460c02b918108de014406380d700a6411c11387490a9e1494442402380d600948c18057230211bc02880c701ae01548768053208e000c1138749008e008cad098f5203200e40a381f70a42337c48b8241047e4bfc00890cb2db60a047c241f780ae46042378051018e035c3a492d30e1e014c82381470072015487680471106218c169854f04861efc2e88115251a2d220e9c0d70a42245448b887725fe3fa4b6d905d033a3e12011d09521960154876823f0076015c8c08051018e014c823802331ea406204ac4bf0986462c0db8f848047035c0a3922a8007089c0358749004a01bc02b8055008e008c013805100a601cc06380030e2652340e9947f0242425421f85230452411c8c190ed23024064865917f01ae11bc07c814703ee08fc20e806910be337c4268903097210cc260809508a625b459f42298006074c1f1832280070a9456d805100ae13f428780c72306035c02b918100aa43b4029904700e20ce453188cf1e6e2d441148003230e5ac4afa85dd28720f3c16e947d0fde182a19cc05521da014c823806f00e20cb41c69032864701bc036807100e60f7c1ed8a671526620c50742a587be0f8c5bc83391411089e0358025044e014406380570552080e8c184ed2301075e58489d913ce24fc9cc41d3a8fe01c40398df90d8a20fa035c02500e201cc0eb806b03a60a946fc820315b620fca3f86c48407075c03581d3054a00941018a0916d260641918a628673606453142a596f2080c56f422780a2031c02b805521e213b487a41d383ae0a94037806d00e201cc50781d700d60a940e981df0bea01440128adf00ae4fc47de8b710f66272c3ff805500a62c143ea85ef164a4e842a48abd0632166c1138f43209643c482f85772c9a0ce4495422780a200947de80c700aa011c02984ed088e413c87a90610292593411396c6854b17b42f9802500d60d141528ad7158e1ecc4f0981907e22934c058a6e854b009403582a50e2a0c742fd8a010bc620e46fc807300e21b14037805500a60c8c4e880bd156e0f3c1c78361059a0f4a191c051018e01bc02b8071065a0e3419143458bf6279a191c3710ba90a966fc873d10121ffc0108027096a0a9457b8abf0d9a2b9457687b309321c3c58189a730c2099c38b8700854b17ec27b406b83ae009402b80511c1264d425682a500d6181c17bc60d0b0501ae704806f00da01c40398b71157a2c949d0806b16090a960288057326a12b427e86931c1201c403982a528fe2c8c6fc86c4854b2de43068a0883af00940eb874907ae3824028805709fa1a4cc9a84ad054a0bdc5b48b1b16ae2ac217bd4af136249ec17689b3129e48bc38f42ed956a255458e42a580a2015c27e873f13d60154038807328fe1b14348879327e5075e1eb802503ae1c4ca46820315ae2864a5789b124f60a9493183cd2a1629ba152c5e70bbe2a544aa8ac684070094389948d28fe01cc013843f004601bc0908051018e015c10184ed2002464c2b385e52355080e152802700e610fc84a919b04064352152c051018e01bc02b807100e6233c39d8a0b071616bc2ea84ef2365080e02b91a700a2031c02a807100e61b148dc83e708c5075e0128051018e0f5c02a805300e201cc346929f136a26cc4d8895b129e075c1a282ed054a2cec10184ed209e43d419b8a63119e1b141918b508407015c02a80530406260453188cf16a10a963e887351002)))) (q (q (ReplayFast.packedGroup 6 0x1e4c3cd8cb903061aa4148927108820cac188819d07ae0d7c1b0860f0a5614de4e388268a57117c2c99699000a26d4349896910510a46a5993a92452493c95e95db06c23acc09e4121851e061c03b874907aa201c14894b3024254fc1388721052a096c02880f10bca071a22fc7090e0a470c77e4365803242ac7f0856321410d7e147872103fa0e1219ac74719f231ba183d7f903850c0e2f2884131d90a3ec558335051e1c841af8d171e22348403b83d5060633bc2cc895486070cd4147835f1a2e3c44690854329f233f424e926900ee1ca440089b51362266493d82670a6e16fa147c33505aa0d7c1dc83dd051e2fc43c885f51b650a3e1ee82d507720f542f28c7b0f6263b4a6e82d100ee1ca43909699255615544d989b1137205c44b48921118e237442d8b4b04ce1b4c295828f022e07040f581ef211e172c5e3428f86060c1c1ba8377041600ec14782b90ea61d5420a847d01c25b1c5998313155d0d7e19a8aa50f621f1c2f585ef17f22ed416a85e905a218ec5f288010fb615044c289b30f510cd619a8aa50f8e0d7c2f78baf2a162e1a1afc33500ee0d7c2198a0486bf177cc768aa500ee1d2483c85ef0f8e21c219ac0770f6e3c441af836506f253d41f183652a1601dc34c8bb10d261c841ea85e52f5e150c78887b70fa21ca492a86bd1362167c93d8d0508be33dc24e92750b7e33a40b880bd06690d961ea80770bca31ecbd787930a863c443e88729185a0d0c1ee8c1b24aa26d44d888bf12d249ec1b2869318d600241128a5d0d16313437a849d1a5616fc29b8c3c86cb2ce462b85f5170d0d7ebd78d112a16317a03bc5e1073e1794a9d94dd31da07f430185e70bde1f44400884100ee2a7c54b85432a16323468f83e11fba259203bc3650bce07641b286030bca63b442081fd29ba0f5463d953b0bce178403b80b9033a02f41cf85ef0fa21e6c3c981ef0bca077c1af937102da582c2fa84430aee219c30385cb312a1004717460798c6542c68a40778bce0d940bf83d50bca31ec3cd87990f265374a9d81ef0bc2201c0e3830b02420d84041807d249e01da1b2c5e107aa1794a9d94dd31da07f430185e718f607bcc1b81c1244e17e40f785e5038217bc3cd879310820e7c2fa85770c0e19241af836504ae58ea324c7d107ae52bcc4a89b51ba634549ff8d8e8c0f0e7c3e88387153e2a5c2e5989506f24212301c5e519ae179e2f085e5073e54ecc7681fd0bce0c4430145e78bca63b40fe953b0bc20e7c2f384390c07446ca5789b111ba43a22f3c5e1073e1794c7681fd0fa22fbcc498bc48bc30f54a4a45dd80e2160a2eac2e518ea0d840ff806e8b830b7404c97ad1c660d4c192421d8702087453a45838fde38d21f3c18304e20f9a2bbc3c71ae914de0b8852b8bc202f496f83d52a06070c0e2802f03e2048200fc73b0a72007a294c3bb138114968ca84b50ee1148639e87ca8a1f5fac29544fd8e0e1eccc90844f12ae492c515885712f6238c2048ee086470c8c21c44f78f7e1c3c74744ef8e4e0eec967412b82924c1c09544e182c20f4a26ec7371b45000e00186528873000c21c44bd800614da1ecc00307b102ee00180ba8057000c01541918006064225cc00309c112d60018fb08967000c32444ad8006514a163c003058d118e00197c288a3000c733443b80061d621f3c00309b90f960018ec280eb000c03a43d380062d6a1e6c00314810d1600184508677000c73a433980063b52149c00305250c8e0018dae8623000c4a642f7800653ba176c0031c3d0ba600182e885a7000c2594277800609da155c00315590a960018ecc8457000c6ce422980063aba07ec00301f9089e0018ea483ef000c74e41d7800639fa0e9c0031ca50636001818c8233000c33e409580061702044c003256d01ce0018e3e80e3000c71e406f8006386a035c0031bdd015e001897e80ab000c6ee40538006486201ac003006901460018088808f000c39e8d9c80431ca433040038006011c02a805700e62bfc010805100a618844f385ef03d217e457283d711922afa02bc0730042000c30f86190bea184c2f885e913de2784504849d1bfe17347af805680ab0084037938b1362215c93d80030c32187c309805500e217bc039806b05da1734bcd8aa080d701c403985ef0042000c29a809500d62d7204ac0030c3e0cea039c0030c26187cc764071804201bc9c589b110ae000c30c861f0c26015431084e90ae220ac307807131da2822038c04700061ef432a853530e622d44fc406f80de000c30f86190c2601c429485f931da221c02a40718006184c30f806f00422b1cbca98ed15b501be2f585ef13c101b63e88296808f05c4010806d0bf206140c185f5008e01bc03983dd160e2c740388ada80e729dc8518a6e808f000c30f80470b9263b2038c93b2f4501b6036804680df29cc5838afe80db000c30f85c9023227bcc7685cd1411011e02385ef0231011e001861302e2008403689ef0bf2060c2fa8ac714ee2b941ee89a3008d01b600186190c26187c0b8802100de01b40388073012a41d4406805513ce17c44f0971110b226dc0e9805780ae014c4bb83d707c20c444e840958006184c30f85f903be060c2fa8021012a00841ee918a823305c4010818f13a60f745838a09023248f44dc81d3a95e280208cd4b53152273a04aca6f1a3a) (q (ReplayFast.packedGroup 6 0x1c148054091877e33ac9eb91ce80830244020864b03fa6532022c5b30b19010609080410122001421c8d311a6e34d434f8044824301040908c368083192c7968091027a1c2c0fa85cd0776206c4cf91eb1272269449080bd0e4607bc2f194f903f6045c0df817100825c441688c5283f717342a1856f085a452c27241f5827a17341dd845d141904f60028e0d0e0a32141c885c7012218ec16880050a8653e46d6849d0e560f6c13490b70dca4bf2020c3a30081048621c80918242150c09e849b0b9600140488271079207d44aa8433127e08344859137148e1c5c70641f58122061c1e48271000a04f42e5849b0a8607d434981210c9607ec172943d02e2062c4b9893f041a44dc6d687170462440c70641fb82421f0c09e85cb0a8610cc0fa8091041e15a42b783c904e20014386849b100607ec34f87f105e609d44a89137296e1c5c17a84591c1907ee0028e0f02421f0c09e85cb03ea02441078f0316de07ea13ac7c30c76269c4619287059e3382107c3c904e200142e584330e1a126c2a186930f8618ec4018923123e24844a8890b226e24e44d294b729621b9c38b8973041602ac0b8828d287a09d416687a305ca2304911868b041e1a543f08cda841f5e6c7034091827a048400280911a6e07d45468a9103f5083621987c3127e24f442c8951124226a4a5b856f05fa4a1a09ec09103ea0484679820d027a194432680051af608343e183bf1036269446394ff194a32fc5e5420d8b9a0a4209ec1f502421f0c09e8921134a083400285d71af508363858290827b1f0c0028d7b0e1604f432e8945134a175a09ec0051af61c2c2a187c30ade15a431d82fd05ea206c4d2828f133502460fa81210f8616c4107864f0606267c04880051af661a41de881a81230c0c4cf891f120a07d4107865102420834327803b05a21f0c24d82e30a86172ca588313027a15a426580dd05fa11fc186885f25fe5864056809125b10c360028b76860704840fa820f120e00143e1863b0a86194432785b11af661a41de881b134a24842b482d11006150c460828f8fe235e2107c269041e04844a594b7051d0b8e2e783bd250d0a3e1478291800a35ea147c2d1077a4d5a107c12105a247ac61780051af60ef41ce8391237507ee2e584330e1a126c3e183bf103607ec4d389a512a2242c49094b709a25c5409e820d011e11f406e931483eb23d409081f5000a01146bd41f987925e1a0fac8f502421f0c0fa8d7b0b9a1c2c0fc83bf1af2206c1bc89a51d16253c3c48cea83f304846bd85cd0e1607e42b1855883f31ff46bc41f58bc235d2090c121188d04f62a185cb08660c4c0a9856882431c342e58433093628fc521863b12aa23d41178c2f127e24f442c8693049611fc48589211352132ca5883130a2203740a9885f114e07e4493874b0e4a31fc09091db190904860fe87130edd02e630b8611005502d62e68ef081372df41a18b7a810f09bc7f840778e8637ca002d133000900661a48a74800b0c0c03b835f0e520a3c21c818706221d241ea8721024202e405a85e518f65374b7e8cb90f261e6c3d883d70306065c0ce93d90d52001400c978527560ae4a9f94b32452493c95e8035088608f41b08523027a15c42158747115e31bc2128fb7010e388c22f9699136a25a472a87550c5607d428d90831df9021e3a486bf0b36021c0fa809b10a60b520fac7290c5607d435e8feb0a26083a043c7490d7e148c3bc808683eb31ac16a4087a0d63ecc7f690cf21a6035c0a7830c8033001414783d50bca31ec65c81210622067421c81972dfa0f5c3d8807729ba63b41af820b0502110400c861b0e921afc04385f1078e1c24b4c89b5136625444b4894f0cb239540fa87d12fee1fe20facdbb1e663752043c7290c560b043848ff50b960b8c92a89b512a225a4a5b8dd51dc2374200cc28f0bca32e40c194dd00ee00143bc83d50e421794a6e80770e92001435f828f062210e409080b918f632e419a80331dde021c29e81970502578c0ce96fd07ae1ec41af81f50b36214c16a80190e3507d614785e500ee1c841ea8439024232e40cb8749017231ec1888005066a00cc77780870a7a5374af18441033a0a0435f8364800b0a3c1ea85e518f61e6c3548cb903061e4ca6e8721024202d405c8271030e01dc3a48807052249c4195800514ba01cc6bf94c4800b1794a6e828f087201dc3a4818704e2048405c80b507aa5bf463d87930f3632e40c186a9052249c4220832b04164f64188819d032e0f5c3d8835f0a5607d41b0860f0a6e117c1c785930e5200143499699136a26cc4a88969129e19643a885772386526c6cb8dbf189914de03b87490a6d0e3e220832b08be0e3c34985930d1d0e3e1058e55103225ec3e889450cb22fe20fac4410656082c339832d07ae1d241b3960b04ba0e3c1a592352bc65dfc29e81451f3600cc0fa868f1f0e3e9ca9885712d3226d44a885990bce177c2b090dc8bcf3f6c0958fd88bbf00e47f18561206916667c38577203638841278861116e08b47f7856121e515de3a6874f14da19646b185cb1ba914ae2f294dd051e10e403b8749030e09c409080b9016a0f5463d87930f3632e40c186a9052249c4220819d0a56582c12e92352efe14f481390210e9e3fd2295c5e529ba0a3c21c80770e92061c1388121017202d41ea96fd18f6) (ReplayFast.packedGroup 6 0x2e078815d01123bb478a805908f602bc87f80511d7e08f4131825b009a3c7c75581090076259c4a380690ce2035c714800b1c9102be23d815d00ba18fc31e848d09023c7c789810912c223f422a8571271d022602e815f2fe101760578ebf02a2057c1a58f0d02663c3c02e823d048a090478f8ecf011203a4109c2a91c9101761098e63007204cc787815102be02bc75f804d00ba3c6419680590c8218fc31e822d117222c445b8903044209741188ecf00863c5423d865f10c238a406780e101ae42a474a8e491e26072ca8884e908a5010e24480f5008508c60a8822104ba0cb4320863d015e3afc11688b10426398c01c81331e1e0d2c786804d00ba3c6402c973b1e2a122474884071d29088619686410c7a02bc75f822d1166229c31d84ab1d55003e45392ff0c765c74b518e29096e003a109c151015e3afc19686410c7a18ec08192272aaa0bbc755823f2a3904ce0a880af1d7e084c7318103026608fcaaa8eaa842701740ffc5631e31054602e8f1902a2398c0ff820f8ac63c3a0ffceed015e3afc121832d0c8218f411688b3114e054473181591d56445c02e8f191172259c0848f1f091a1994b958033087d0566320863b05f6084a0a8c05d1e323bb419686410c7a02bc75f8243045a22e44b381091e3e38440998f0f0252489a09bc263011104a62468a750252097c33296b682670cb4320863d015e3afc11688b1009a017478c8059007a11dc42a855f1e3a06b40db8e95021f036471441098c7a18ec3fa825108fe1aba057c3571e1a0d3c776805d1e320cb402c863d0c7602bc78f87f504a211fc3578967128e23641bf840508060bbc74a8ecf244e057407882551cc6014417d8eab050238a42b18f0f090212247898f15009e19c2057c3571e1a0d3c7768151021e04dc09c813302323c5405785911e26042406b80dd02b102be02e8f19021e04cc08c8f1508f615c4057825906ae3c341a78eed06b20d5470886410c7e18f431d85830f5e489c5118e631d560bec10988a511fa115478984051a4e03c474a410f86ae3c341a78eed06b2017478c8e11021e38d49138e63080a3a540e4cf210c5e158478e410f86b20d547088799021e07240848f13090e289a0e4c3591c22072478a80e101ae3a5472481cb1c610726067825909223a440dc8e950262036406981599c52587c724410980ba3c64238804f015e0d3c77680591c22190431d81091e1e36e453a8eab244e00ec731885f05f64402084c05d1e3211c4027832d00b218fc31e803d2c7201a446b890308aa167c2b1837f1d0e398a057c34f1dda38440578249049a043c7558ecf03fe19fc2c7828305a610a202ec16100ba042475f834f1dda02bc12885812d4e3c7a084c05d1c22090c11f824502123bb47558f1f0fde16042c583470926198a084c243048a3bb4b548f1e80bb161c02e8e95065a190431e81091d7e08b4458889b02c201649e797391e2901762c3832d0c8218f40848ebf045a22cc026805d1cc600e431f878b1d0603ec426808b01265584724410982123a5431a8f2082a3100c767414b84aa01aa096c58b1e26013c02c806508e65b2a084c3571e1a0d3c2028eec81cf038406f8f151d9e09541e940af9c22090c12882491d7e3c7c755835506b210f2032c63f0c7a15c42c58f1308e6115202ec05d00ca3a5470881ef046d017602e8eed02c2384411e824d048609441248ecf1d7e3c7c75583d306aa0d6491381290926390c78a8f0f00a23cec2c080ed1c92119471491a31e250196913805d1dda0cb4320863d00ca22c41168ebf06ae1014786406580ba29d4776816100b2226c2078ecf04b60f4c031d3cf1e2901760b080591c221e541a78139244e3afc3058381062a0134b208f0f1a8a3aacb549739007a08fc0f78f15054e3a5202cc6410c7a018c02c8e95029e05540a48e631dda39cc02e832d069e489c75f951b01cd017602c8e95029239cc0a78e6302aa3bb40ab8f19028a3844084405980ca016402d8e73028e0654731405b8392088202cc0591dda05640a8814b1e32398c5128e7280b33a0c02c8e63028e39cc0a98f1900ca384402d809903de0c2202dc065070d0166032805d00b601640a286410c7e06b40d48f1d1c52023c096820f1ce6053407f8f19109221ac05784c70c663c52107cd550206392c0e58f0d1c924f1c1518ece825b06a4714808f00ba018c07388a910de02b2073c6410c76039a032c05d00c6190431e832d00ca3c640a9814d02b2398c7398eed032a040c1a783531d063afc11688b325fe04b2073c2ef062a039a096ce11035a06a478e8e29011e02bcb4084b7098e3c3c78a9273061501960328e73028e398c196805d00b60164320863f035a06540d48f1d1d0638a407f808f1092214443588912d0204b478785710c15083604781fb835238a209ac0930217065474140e784263aaa032c1ef065a016c02c80630c8218fc31e80e71c92019407b810b02063a0c731809302a2213477688b3069e08b475f4065865a019403181451c22190431f863d2b92139c90f85710b023c4c71a8455120222dc116820c81cf019403181451c2218fc31e80e7026a5724273921f0ae216047898e3508aa240445b81fb041b3afc1a78eed244e054473141fb8c8218f4116832d018a00a443641f589ba0d04c67413dad8e055c0a492b28243))) (q (ReplayFast.packedGroup 6 0x1340d28e82809b00a431f863b08ea10d40248e630ace3c742618e2903623a54070804d1dda002c73992092c9a0dac8a7404d8c7e18ec0148475086a130c71480491cc6159c78e804d03623a52026c63f0c7600a423a8435098638a40248e630ace3c7401e80e102da002c739804b00b20694741804d11024eb417781ed1136227c445886302f208f4196838a809b012c446885f02f208f479e4049805218fc31d80491e3e11e421a804d00bd01260b3805d1e2a046476780491dda103c3198e9480cb0684741404980ba3c5431f863b0052012421a8167068a18940778f1d099238a202ec63b0c7e00a4024805d0869017e78a805d898612fc71481b71e3901260b386410c76019c23a846d1e2a3c4c02e8e95009203cc4598dc5114e0844755405d82ce0464767805d1c923dd4086405d82ce0464767849300ba3cd402f405d80ba017e14f8ebe80bb1a0c034852f010100a647c88f111f622dc43b8889005211ac033847708ea11e42368f191e2a3c7c789805d1d9e017c731806501d603bc7248e292d220a7c2748ebf00d35cc4019886880bf222c02f4065801639cc320863d02ce0cec79a8eed1ae23afa02fc00b1ce6585c2a7832d05de0da49b28eec80bb00a423c8f1f08ea3c5423b8f190232059c02dce630ace189478e402980523a54478888b001639cc02e8f1900be398c0b3805b01be038407380651d9e3c5475f8e8309720754776405b80be398c01e88fb00ba3c640058e7300960164034823d00b63b3c12682471dda3aac18a923480b7002c739804b00b223ec01e8069047a017478c805f1cc6059c0148e9511e2222c47e88f30c7e18f41e98f1500b639240748f3b1a8a124c7898f1f08a64f8412584e91d7e3aacb96938d1d060cb40bc405b80ba3c6402f8e6302ce23bc43788f111fa00f40448f1300b603b47208e28811318fc31e808a80bf00a474a805d1e3223cc44e805f0111022e276845280bf00a474a88f9115a017c06f80d901c23b3c7148f1509723bb40ac82811d550226005958f1ce5017602e85631cc501ae2ba901e80cb0364031c19d1c51017601e88f100523a5402e8e8300523a54479889d001639cc0ce8b471c510176445800b1ce6012c320863f16da03fc2ba88491e26022c049808f1c9238a428680e5019100a6478803d0c3a3c642b180291cc5016e47d88f9001639cc02580590c7a18ec2428d45047a01a406b80e31c923b3c89d90ff03a6096c78f8ebf1dda39c47554049801639cc31e847708ea11e42368f191e2a3c7c789816b01e606e425a8dc51d7e3bb47a08eaa8053002c739804b0c8218fc0d481951c523a0c04780ff1091002e014800b1e1e01740e78d5510fa07fc731402980163c3c0148f1900ba158c73c8e62805300a474a800b1e1e00f402e805902c2161c8338e8303c6392402480d3012602ba026c6311e4100a674a800b1e1e017402c863d1aaa00a478c96492892162c2b88f1308da24d447e81c111361894031402980ba3554731820f001701740328d55009a3c540058ecf0c7a18ec044815d299250ec02d891b115600a478f824f08fa1d3c3564029805200bc0188e631c2204b47768451049a0564b958eaa80b7019402e8089287600a401780312992057402d8e831aaa398c708888500d63c7c0968eed08a25cacb2f8eaa825b15443bf807b062e1fac00a406b80ca017404494c91aaa398c01c800b1d9e013478a80e3049e04b40e48f1880b701740328d551cc6016cb2481331e3101960058ecf039e01aa026c04d0c323c62026c48900163b3c0328e95009a05040a5815f0219004e31f863d08e2004a0a5c05d1aaa014499180ef037901ae0358e948283019474a800b1d9e01ae0f2806a818b107c28184d72d661a0c10284fb0e0101360058ecf00ca3a5402680c51d7e095c086c40f1dd9031614f8e4903c201ae2038f0c809b08f4041807f00ca3a54244800b1d9e0174320863f264604ec0a08d551d0600a407b810d1cc601ac01c8eed07ca34b478f8ebf08fe01340628a2f1c92024c42440658912002c767805d00b2190431f815d1d22016c079823d1d060194a64943b1aaa00a407b810d1cc600e40358eed07ca34b478f8ebf08fe01340628e4901aa024c91c406b805208f40358f1f03723afc14f80c51c9101ae73180290ae21224708863f0c7a11fc084896112c623f445384550ac205647898f1d1d56165c26a866680cb002c76781cd03963c341518e4880170174320863d0016122407a80431dda019474a815d1d22046487f823d04b63c7c75f8eab0c663c64084896112c622c4453822d02b20ccc7318f0d039a3552032c00b00863bb402e8065196e398c0a58f1909c245a411e825b1d0601ac755414b80ba019465b8e6303d604ca032c00b00863bb4244806502963c62032c0f502c2138408c90ff047a096c78f8ebf00ca3aaa021c2610085052e00584890296398c0f5805d0267166c099414b8ae203d402c815b095a046402890ff1dda3c7c11e825b1d7e3aac0328f19027f1fd423f85a70211002e00580898112017473c8f1900ba398c099c56100563c72057c6410c7e04fc07b88492d8102260b0848b2d7d01ae150815880170224776805d00163c6424583cd00d6052c78f8f6f04b63afc7558065289207340e582131e19019601d863d0c7601940968e711201) (q (ReplayFast.packedGroup 6 0x2274450823d11e623fca258e1322da107427684351f921a8c02640598c3245c4849803b1f0600a4822814903da227497f962680a700a4822814903da5a5c7d4905b033a3e0a027c48500c64bda013c32d00524114b549217004d0136868849322f500ee070917101be036406991131f0600ec7e4403783523e0a014c0290c3a45d4014815d039e592c7938037008740542b0861722f100debd680531aa900a6026802916423a6c8b2804322da00dc7e482a30552444c8758261069e425c84f40378a1a078ca888a508053010c8b6804d009e00a40f1963d2f5a61da014c04322da013c8ba80292126013402d8143006e49bc947404f808645b40268ae88087016489e80432ce6416c02790152126053c0b0805b241207b49a9889b113e21dc7ca861922f645c4249825f2cea01442078fc901d2444a02cc0432ce6416c02790152126053c01c8161009a016c0f6889b114221dc30c96a922e245ecb3a8a1b233a093c7e4823d21d6444c79d834f2e69013e026810324de032c8b28fc9142e427c02f4043809a010cbd6926f196e078c8b28fc9055243ac1a78a16808745d42389093009e013402d9015006e3a6c2b0987722f2424c02d917502ae0134590905b03da226c43b847122ca01640f18fc92cea0a8c8b8804322250166849805b22ea055c02681ed114223fcadf83530c2602ec2ec91710e9210c49c3860e806f61dc02c913d049200da02cd175202a00e484981572d8d013684985870b2645d48b68059202a017489e804d00c2103c2b0911322f244f480a8039009e45d484998770176184c2f88749037a45c49628fc909da53f4b3b8037806e4312030c04d00ba01642c3859322da44f480a91752126103c2b0911300c245e2026c05d0099018689e90930176184c2f8874922e254441408fc9253a431202ecf270bea1adc04c805d00b240542c391750ac245e41ec85f106960d3ca88806122c901762fa8059037a08049ea805d22ca0d3c030cfc900bf0aa4875405d813e033202cc5950b1e3c9c081830b00b1016e07080d901a645c47c196cd1f9101660ad81030b1e3c9c026813b00a7160c913404d83ca4a3a014c47b005254848b8403b9e4e09f414485091dc500de89e8f270486093412890eb2226014c8bd403183a2141a014c47108ee45b420f916a8027172c2e88dde801f1fd4783400b80ba3c6401d800b1ce6003c73180f900b600a47878079111a224c0098e290ac23c74b8e805f08e23c4a009c01300ba3c640058e73001e398c07c803700b6012c320863f109a1584047808d1e3a3a0c72482990a5a1712009c05d1e32002c739803b001e398c07c80791116226c449805903de158474a8f1d03da018402f400f80ba016c0148f0f001639cc78c803b002638a40078f1d2a463c4c238804d035a240c74a889316da0192009c03b00b600a4787800b1ce65c740d4819d1e263a54741847104460132007c5c900b600a478780ab001e3aac018825d002500c62e480ab001e3aac03580291e1e002c7398e110c8218f4776803101023c7ca9286650066108c20f80a531c22bbc78987af025211c4026868112023afc45b8d70810300ec02c813e806300dc0148f0f001639cc02586410c7e00c407b81052a4a3a0c78f808f086e0422035c05b00523c3c708823d00263bb4128824d04863c7c7678ebf00a754940188db880270594aaa81052d4a070a007c0291e1e016c244800f048e09247678eed01ea12b2007c03b00b6002c7398059001e3c7c23f813f1dda004c4508f210c6e2d1c74a4013806e00a4787805b0912002c739804b00b2219456580cf095a3b3a007c03700b600a4787800b1ce6012c320863f0c7a003c77680131d2a03cc0b1819524c23a0c75f80ff011e45647a04013807600dc02d80291e1e002c739804b00b2384406c801302563c4c1968337018a3afa007c03b006e00a4787805b0912002c739804b00b2059425a833b02323a540678ecf002607b4789800f113900ee2b8805b00523c3c0058e730aea2924789403780523c3c02d80391cc600ec75580371c5201ac78c80ef09b218f417f8489001639ccb8e821f24e653ec7898053200e3c7c2ba8eed0fea2bca035c0ef0912059c10f805080cf5aecb4b40638fd616ba02dc05b1e32017630d8f2080b7016c74a81c91cc6002c739805d01fe042a02ec05b1d2a072473180631c9201740338195041a3a0a033c00b1ce6012c320863f00f22234035884c80c73c5402d8e950392398c033806300d700dc0fd406381ae00a4787800b1ce6012c02c86410c7e2134031888d09d213b40938f130ae24ff2033c1c9026a398a031c6410c7e362202dcf1508f6038402d8e6300523c3c0058e7300c638a403385751e261584b5184db1e39019e0058e730ac2261c78e805f1125018e0058e7301f200e402580590c8218fc0f6889b111621244c3808d00ba392202fc0291e1e002c7398903009a3c4c2f196a280bb00a4787800b1ce615c42ba963d1e25016e78a80e108f600a4787800b1ce601640f6889b11fa013478996a3096e557427493fd0ae25a5c7d480631d05013631f863d0aea1152014c0291e32157c78e85631cc6002c73981a11d0606b474a802b065a06dc087964c80935984aa6806a805300a478a804900b500a6014863f0c7611d421a80491cc6159c78e84c31c52) (ReplayFast.packedGroup 6 0x2be3ed8549161a267c40e86cb0da24fb2055c2bd05862192054c44f09e6208a052c2c11dbd022e421831c8113210ca96408184c60c6421d80bd091a341a01dc03b0bf617dc2f980810bda00f404585390c42022431d863d17f6300c38886b5319202ac34240898116188401d85390a2217ec2fb85f301022edc5f380890e721cf45e4849b100617b4404803d0e2e02947b982c701561c0434280a9180642fc227811f09e22e3c48882d10c8d02ae139827b04fa0c1a052c03b0bf617cc5e480810e7a02245f38bb704d21ce4c808693014a300c35a86ee811717ec01d808b0be602045db826917ce022439c873d17921c5c3b78693014a300cad086ee814b152424d8803133a16ec4ab927b071213142db408b8c7618f4c9340898bf617dc5ec403b8bf617dc5ec85fb0bee17cc5e4808117ce17b401e8739176e3024c0182690e12144c443803b1e8e22bc76d408187925df201ec5c90c2a02e430985e30bca176405d8081007a17ec2f985f701122fcc5e4873d2946022c6868d2327f634ca045cbfb0c761c345ec82690e7200ec5f340898e7a60741eb94a30e2256843b78693011230349b587b7011636d46c98d191bbe319c16887a48117150c601863d0fa6022c67f8c51074e4bf2045c5430f6e4e2449f893d12b63efc4ce8c5b05a23432044c7e91012608a01ec081007a179430a85d90176383c6f685e31af6255449e894f0c26172404495a11c0e1f4c0458c85239a615c37c408b8e2235ec4aa893d129e248404c8f7f30b102266f68dfd27f66162040c09f007a185430b80890f7a02042f185c901162d5c6a185bd2712359c42c89a9102e2dac1df8cf312a6311a04fc6170c2a17c42fc819081172d5c6bc40818c2a185c044803d0bb202046f540898bf617cc0c840818bb200f405d85e30c26185404085f50bf617e46db8d5d1b2a167c9b9979b1bb22694ad0892d1c3a3782040c5d9007a185c30a81910be62fd201ec5d90bc6185c30986110c2a1724040803d0f7a02242f885f5011626c442b881710264e8c6ac8b6b077e29fc673408b97e237245e74089817617240c885f9011212ec6d98d7d158a5e6a044c7bd0fb602246ac8d3b0b3e4be490090ac81135e6c4cf91c727164b1c6c89373163100f62ec808101720cb430b86110bca184c30a80891b6a1f6c1f198971366253c6f4803d245e5f5c34990b2807b1f6c2ec85e51bd220c401e859f136606ec0d391b3215a24b487290632c9a2ae2044c0810bb217942fa8bf28103185c2f28615010217c42fc819101121f443ed8dca811302042f886170c2a17e40c885e517ce02242e48549272a21644db9896811302042f886170c2a17e40c885e50bc62f22040c5e5010202242e48b26811302042f285e30bea17243c1895510b226dc93440818bc6172404085f516ae5e5425d408196ae2eec9c08bc680f31a44bb9868a80ef0f74c4a406b8bda221a033c3c907cd019640292ae80c70b04367406187c20cf202fc3912619013e2c4804e80bb1ed4700405b901e16d202cc3e10e65014e0198076800718bc001404d8e0e17fa024c22b0871010e2e585008077200c92140399bfa01046f64037a292461c3fa918c80631f441f492f3106100a6982857a804f009c021803b2125009e013917500524114018901501f2051c01c8f25001600f42b2855d006e45b423880491106223c49997331b0254e42d482cf16ea2a041b9824b267d01260189015005241140a3889f008607b48494043804e45d40188042806f00c4013987722ea00dc80a403d804e45d401490450aea45b4018901530ee00de2b094d32d45009e0149045006240540a38f2500161874849803b004e07b444d889d111622044c396170a9e15c42a087c5059e0dacae0913d118a5aa4180824b22f5009e30e9093007600a48228031202a051c01c804b2d8e009c30c9170804f1874849803b005241140189015028e11bc23e916d22f607b444d888b130e585c2b880268063013402e8029208a03fc018803d006e45aa01ec05322e2016c0268029208a18cc8ba9661149245b201bc04d00a645c401b804d035a157c8bc403180a645c40268031006f18cc8ba4031806e3f2402991710062013201bc04d007a034401b403d812600a4822814d1122223407f804d00a645c4079816300960164889811922f652ec862825b00a21224241916b22da00f420e8049233a2134339812321d501660149045029a0134029917101e6058c14f90eb037245ec23f824f0a0a00da029c061009a06b4029917508f63e0c06e9179098e017c82d969b10ea247428f84e900524114437888f01fe016cb30916d27fa0162030c61d0099016e026861d00b5017e0ca804c80bb065482d405b80524114026819520b603fc0298f8322ea15c403c888d25fe023c310861722e25a7c8bc4053835201360149045212601348ba805320b600ecb4b964d0ae215d4196916d017245e431c8a4900b3157c8b540538342424c01d804d005241140a486392e5e3f240f6889d25fe0674a068f82809b01348b5848b212600ec0b38029208a014c033905a80a701348b5848b02ce16bc30c91710c2245e40ce8f83098e424c01d857100a50136849803b0052411402685712d2e416c0ce8058809b18648b8861122f212fc23a90930076059c0149045029201640f6955d229e))))) (q (q (q (ReplayFast.packedGroup 6 0x9f60028e0684f700146e34275800a3362136c0051b4909960028dac84bf0014706425d800a34ba12cc0051b25095e0028dec84a300146f2424b800a3082124c005190909060028b8e847f001462d423d800a319a11bc00518f108c60028d72845b00145e4422b800a356a111c005194508860028c44843f00146784215800a35b2109c0051bad08460028bfa841f00146cc420d800a3592104c00518e108160028dbc83ff1fb488b97ad07f648720bcc0051811026e16a8205013607fc2fd8178840b0b5404d81ff040317ec5be409b800a0b541008c35040a026c61442058bea2df4100c1790bea001416a930f0686305c04dd79520e617bc04d41ff986e09b461141d58a6a1cf40448263011501ae03581d502c107eeb4a802283ab01ac0ea81e083c70f3c5c541e1800a17b42f9970117ba2f8c71b8be683ab0014b4a801100d6600c03585f70b3e15c4b4a80110bda02ec0f0883b1072078c8de809d17aa2fbcc5981d483c717341608bee83c302ec2f6859f2d2a4b5c0f085cd179e2fbc27e8bec83c346f430e908a83ab15c48de809d21b6382c5ff406b83aa0784002873d011217ccb4a85ed007a01ac0f184bb16ae2f720f1c59f0faa46f430c8777112e1dd20f0c73d011217cc5f28bc70f7a17b49cf8bf083ab00142f98be7181a167c39e808917925a542f6803d00d62fcc8de93fb22e6469430c915d17f5074600287cc839f4e6ca638638835b00140d641cd800a0e1c8a495af182a1ba440f81cf039a2ec427e8c8e839f207c9ba41cd8e0e5da416082d509de30720e5c1cd2a7e119c9608a330395073600883b715ce102484e914902d2534423381cb2eda0462014c0050051072e00286bf21da46348c08df10cea617a0e4c0051c0633545d8418b831650f20e1c005182106f61ee8ba68083010463941bb91da20c20dbc6e3073501962a087c100c9032e39d80510d72032a0d6c7491d59069e94b8bf482f30dbc16a416ba0864224b26905882c7456c8a984c71ef90336066988b204a467a0b0c14b073d057e3aa815506362c7a010c7db004105761bc923a82b74b9c4184159ad2a00420a8c7df0749052e0a181418e92052c0a092a48297052c16a9925181a05449808bf106465e2c6cd8bc682a3052c16a9925181a2ed41dd814d879e009a0a5c005029630345da96ed133e47ac8e381410f1a303a0a5cc0d077e051e1e48026828305040a1c005181905062fb8bd70bda38dc5f8413f9262257200dd477003504ee1f08371236103ce05e8387079e3ff40794135879e08747fe8723017a08a4099c08708c504a624e844f16825742091c37918cd037e1e2819501bd03e63f4937081bf0b7c2b540d387c603e204ac42f0b8101565ce80550bea32d2037d78d0871015602a8ccd173a17ec05c8cd3012a1c4c422806e812b33445ce85fb19a617e465487350bde330402a8ccd1ca2326c191829319160aec60d406f94a60e1460d8ccf0b3e1914645405580aa334c2fd8b9c80ab001403780551916306c66880952dd901be0028cd1173a01bc4cf88212f1a322a02ac0551362215c60d953d000a334202acb9d2fa6015204ac99f00df471c1f18055a562333a027c3b503460eb2023d411017a31b2003c047009e469416f80070eee02644068055064a1614b54405582ce16142d7404f82460b7c02781a12795013e094818b05be011c40680990b0a048c094810500aa00cc02780950aad013e091804705be203404c80070b0a04a402a8033024e09c475c92210212059c3d783a900de013c19c99350c1d01be0b396a724fd015616f82711d72488440680990b0a041401a80d3096201bc02a83a90c1d034e16f8007024e09c475c92210212203404c85850c16059cb2080511a8a037c9b399350f421c5c069412985be4f2a091c2df0652040601e807d8502071a023c0c5000f0b7c03e80472f1a04043b0876504e20ecc003813282030404bc6861f008e04a43b89221040e14ec29c812307f904a630f8101040e5e34023807d0252124429d8123005604cc04a84ce8203187c16f85390876049c08083b30ee2149497741338a5a183a023c04710725faa096c56b032a5e2a023c80d01320b7c3d780950132011c40682df0f5e01f439e852d11ed01f62f9978d025a0b7c13883b300fa20342c1801903ee08540994019901a160c16f83b3244200641048133831601c2096c271026504060ca8a3904ba0c9203ec27100fa021416f8099101a48841d98135020217d41fe81230fde006458885d5033a362cc5e410182020b7c042807d026a04b4099413585be0ecc910820102b62c42099c3fd244104a616f8129064a05b4194825d03ed04a60b381f705be059c09481330c621dc413292ee8267059c24781330be616ba099d78d05be0ecc910819500fe059c094848f07fa048c3188206825b048c8da412987a6049e13089c482470e041c18050823328cc1f29438821f406417e90ca821b054c0a690292f5a4142085cf6d05f63dda084d2e92c1e1c5c713410386f2314a07cc3db177103de1df8847004d03ce569838c81d7207c35395ae81d30594c1540e786420ca416e968c81cb12fc32891b881bf5fd417b40dd817618e2066c0cd3115034e0c7860f265a0eac9b783a881a31c5c14a40cf8c761f0c16786da819b158480e40cb858e6402062c03d0c71) (q (ReplayFast.packedGroup 6 0x4f9468b401b8bf65a5400d873d303a00f42f68431018e1a941568bd30b9a462a00dc01b003a17b45f7402d8c52064200ec04f00365a5496b85f30bee20240bc8bff17aa2f8c5d98739093a00742278b8b23b2243c4ab84f909e24c5c411851104062e7c21387e91c6900761de87bf05a2106a00dc5fb009e006cb4a85f70be6027405492d703f600b405381f303e254fc165827f21fe015c14382630296007401b877917a619ac3f48106805b07ec00d96950be6027405d863900fe06fc07a953f2f5a12b407a94b3096643fc0a5835b0125006e01681970035029eb4a83b1004e07cc1c096950be6027496b814b00d60b2ca9f92c1043a0984049cbd3006d006eb4a92d70be617dc016804f03e6066401383810036607411c8bd3039501feb4a85f3013a01fc06e81972d2a17cc04e807f01ba02ec2f685f70152013c0d781a9004e0e0417780bd06de462c7ea91bd20ca40a41c98093021a0c3a03fc0bb0bee5a542f9809d0c4203bc254802d00fe06d4066407fad2a17cc96b96b50c4202ec04e81c12f5a02f405d85ed2d2a07841b787a6805b5a542f9809d017618e42fb85fb039e17b496b80a7009e436403f802d038e12a4066402dad2a4b5c2f9809d017618e42fb85fb039e17b402790d900fe068c01680f9253252a4c0e94b3020900b6b4a85f3013a17b42fd85f70176073c02781a325ae18e486c807f005a1e6c3d18111107a1b9c082953f04fe14f4c3384b30cd5041637a86e72d2a17cc04e85f70bf602ec0e78253053901fe03f80f5046a0a7207cc5fb009e5a542f992d70bee0b041e78011296603e45e981cc814f013c08296950bda17ec0ce80bb005a067c0c98027014e04a41c0872303ae619a094d6950be602742fd819f004e02ec31c85f7070222bc53c821a820f02643cd953f21fe4af41ae401b803644d2054c0bb039d01e6b4a87412946041a027c04f07fa5a542fb85fb0bda20242f980a90e82528c0948bef173e01e45f187e30b3a2e2a094d6950bf60ff40548741294617cc02785f70bda04a419183c9004e0efc5c18b7f17022e149759398815317cc02796950bee17ec054809d07925df41e48323004e0efc16080112a7e22bc06e843b00ae096c0a082330fae1ecc5c18b8923120f4c5c040a98bf62ffcb4a85f70bf62f542f68bef0be62f8c027832307922f14bbe9399180e2e7a027c5f30bf605e4b4a85fb0666013c1f783130bee0c842f682e3093a02a414c812904820da404e83873086050a094c741020f0ff42fb85ed101201e604c83c516025e4c8378079020e4e3403d40a98e7202a428983230459013eb4a85fb07fa17dc19087390bda0b8c96b883d05321b9c37a86f3007a51e412088d306260b94a50803b009e05c4271851102510ff641c80c6843f0a64189814304820b8c3dc82cf10061524a6c4007878a001a02dc05b185504ee5d3841d0276321c10f83fd1dfe10bc302841f19c50ff61fe8cf308061f446774403843e0ff46798409105a26c442b935519d233bc20483fd19e620b44d9894f083a100c676813b190e10942178a3309761a4c35a84231761109620e8c25239a1804735442387fa33cc963983d1365107e25d83fd19e633bc9c589b3125a100c676813b190e39acc698e1d17611076673821f07fa33cc1f1918e88130ff439b8cf2880f1f444d289b3281659b2201c21f07fa33cc20184bb2f2a339c2f78ba68807087c20385cd0805101e20385f119c5101e10f87bd31ee267c49c93890807339c3008ba6827704ec2f884bb07fa33cc10f813b08065e5467344038c0a2e9a09dc3fd19e6338c39a821f19de1ecc09d83fd19e61f7410f8e6b0bd2501c67343fd8bf62e9a1b1c1fd04ae069c68d83bb06c6053463441a787fa0d8c63483c5034d0ff61b18a4b18d10d8e12b83bf06c60f9e1e483d983fa009a1eac36929fe104410582b903f10d8e68d82691a360d8c105967111be231c9a28dea86c7346c12b83bf0f7e0f545a5923d23d626ac474953d1bce205440b83630e1e172437f8d5d0a6a50421b1c257077e1efc40a870f1aba02f46f583631c590f561ed8d1a87a71cacade43c78b9a17446ac430f81f6257cb2a4123861e6452002c00502450ed6002854a81ef001407b40eb800a03aa1d9c005260500ee002803a8073001401c4013800a004a11dc005047501160028044875b00142da43ab800a307a1d4c00525f50e9e00287e4855b001415643a5800a2c9a1d1c0050df10e6e002932a80bf001402f4397800a48da1c7c005261d0e2e002857a870b00149124381800a47e21bfc005072d0dce00283a686df0014443436b800a25021b2c0050a610b1600282c486bf0014c014359800a56ba1abc0052f8d0d56002936886a70014503434f800a280a1a5c00515b10d1e0028a368687001451d433d800a3ab219dc0051bf90ce60028c90866f00146644335800a32f2199c00517cd0cae0028cfe864b00146c34321800a2f6218bc00518a10c4e0028ba2862300146bb430d800a36a2184c0051b950c0e0028d328603001468642ff800a30d217ec00515110bee0028a8485e700146f442e3800a2fca169c0051a310b0e0028db4857b00146ef42a9800a31f2153c005195d0a8e0028ce0854300145db4299800a300a14ac00519b90a3e0028e0e851b00146e14289800a373a141c0051a6d) (ReplayFast.packedGroup 6 0x1c416a8019009a00741918271076e060c04380d316fd006600c804d003a0c8c03a83bf00e23064321807318961cd406f929080e7013403a83bf003201c416a882b003a01cc06385f118a901ce60c818704e2203438e80eb05da01cc631936d18c103ae17586a8818f01d41df8071003a0c8c32182d526e6317a038c01d003262640264019809a00741918075077e0edc94b82e507c6062c0638a7f01d61ef400c8aab1362215c1b78812803309c440685830032085c03840eb877e01d400e8323018e01341f182d501f2190a06fd1fb1361034e38785cf2419031e063801d076e01344159297128605c419183bf1bee2dfa063c01d076e01344159297128605c41f1832312a637dc5e3816f1781013600e83b7009a5d6c1919297128605c403a81a71bee2f2a026c1fd00ea007406381a70646034cbc589530b9a1ef40b880df000e0134409899f12725202069c3bf1825031e00e832300ea0efc1fe804f2d2a503c2fb803d0be6148454d8387170a031c8ad85cf16fd031e1df82d501d64e8437440a5859234a2043c3d707c2569c5bd4075803a0edc113405b831e250a00ec0c7014a007402d83bb076e021c082807501a603cc08340d3876e0eec02d801d014a031c043810500ea034c2f1810681a701d4069810d020f041c09d410d843a2cac05e822902462432083c7bd0e1e041c68b939d19f9041e387920d020d034e0f783fb0c46462a03ac0990b92034c05e8ffd01e62b4c09a8075023a1becbfe81c503de044c3f7860e820b0eeca7c813b014a0074082810796ae0d8a082c3bb014a031ca7c80d302761c3c3de979b134a253c0438367251a2ec48c78d172fae04549c18d02810f021c0f7803d018e02941dd8107020a463c68b4105810e07bc01e81070776016c063810d067a0a4c082410d810e07bc01e810700b60edc57d80c7014a0eec08680d30b9a075cca681351a2a29c44124107814a00741b181fd0b9a0432043c03d020e029402d83bb076e021c01f80d3021b3cac858403f83ae1c8c05e803f060d021e1dd801d020e016c063808701a6629a043c3b715f61c8c05e80870c42118a083c05b076e2bec052803d020e0edc00e810d007a102c06383bb01a60cf41fd911921361da431a91851769043602d83b715f6031c00e83bb067a0434069803d07f64512086c717017a14d42f18132820f075c39180bd007e021c183863708c5034e2e8813a818f1004052801d018e07bc1f1836303fa173401e90b0818f007406940a5814a00742f780d2814b00741dd80c71a6a031c05283bb28c617a409d979b133e471c02c938b19fa18145da40c7814a0eec06385d128c604ea063c01d020e07f402d83bb076e04346929417134a24844a780c6821b28cc0eb8693027638642f48d0e820f02941dd9463020b04ec07cc79f2f35029600e83bb01f20cf40528d31295e26c442b979b027650cc30c85ef30fe50da052c70701f20cf43d983bb003a016c1db80a5102626944cf8921129e471c95880c78bb217a42f7918b1a1e031c1fc40a581f20cf41dd801d00b60edc2e8813b0bde075c05e94332f320fec7fe8229085a2b4c10e80a51cda452207cc39f0bde052a04ac80b16560252077c3f50035031e16e8092803b17ec00e803d018d00761dd801d0e7a2eca063c3b700b60eec063813b00360fd410e8b2b05ba5a5400e85f30bda03bc38b8bbd03ee01443ba876f092612340628f8905022aa2077cd151a124e841cf40c7803a016c1dd83b703ae53e42f680c719f6347c2de8d14818f17b414980cc803b0074288805b07760edc063813b0e4602f404388090132006c2f18463023a071441c8112818f1ef400e805b0776144c39682c10ba254043498a330bee33dc4d78cfc803b1ef41dd80c70276016c38382c1291625e442b98f70b9217340ac94f90e4602f40eb87492a7e52cc83f8229096617b42f98255305e33d400e8d02818f1c1ca4591fb12f1016e1df83bb00b603bc74b80f90276173c0829295020e031c5aa41078276144c2fb8c26820b03bc74b83bb0e5a0efc02d80f90276173c24d928127da309c2f88c2881f303bc74b870707760efc02d94f91662309a077c3bf05aa0eec1df8b7d01de01143e887b30e2e0eec1df805b076e03e461285e3306e53e405e8535121a05c40bf8c271a0e0f8c10584631b9210b442e8219136a2044b7892f481f303bc02287d10f660eec1df805b0b462c0a077c3bb077e0802066d6950e7a1c5c2f180bd0a6a022ca96990f060e0f3404040c78f660b52032c63b00c902ee1dd873700ae176c4cf877b102d02a62f985f70e3a5a54c6486b52b425bbc00f8685149209e433640a78b9a523a04ec59f2fae1504361856c8127154c36197d680ff28544d883bd1b0a4b348f0405980fe373404e80591a160c2404980a7073e1c1c1d740a780b2342c03f8dcd06120b54659809d014e36ec38583ae814f0164685807f1b9a0c2404e80a715fa12ea053c07f1b9a016468583dd00b2342c03f8dcd06120b4404e82970fb2370439d818d1a7236ca049c07f1b9a027402c8d0b06120ebc385870f0125027602c8d0b07760c22049cdbb03ae12ea03fc5fb17c901665f2978d17ca0b5465f807f1b9a0c241f1873719764c6c02c84f705724a8c25d407f80360fc45f2405784d20fa439b882e806f10e425d401d9762))) (q (ReplayFast.packedGroup 6 0x5e545f8809f0f5226c442b979b28c62f1a04fc0592f2a17ac5f840878062303a039d6950032051a035d695028d012601680192d2a2fd4024808b0e6a021cad140498e7e01243878df5177d0126016969517ea1f4400c8072805b0374067808b015201ac04f80492f36267c8e3802d17ba17b46e48be8805b5e6c4d2894f1242174438887b30ffe1f542cf854131d23dfc04c802d28462e142f68b90805b3d6c0168f5481bb0374067808b0152012404f87b300d62f7c5f585d131d217b45fe40dd80d6033c04580a9013e01242e8979b26e625bc4d386930d2e242c5f08b3d0e76144438b876e819f02a4024809f00d617ac5ee8e1926e61a4cb328bea819b006401340a9813e17a42f980cc813f01ac02482e30bd617a438b809f0e760ccc00481c301164e2c4da891312a226c439a84991016200400f80a9042218ec386838904ce1c042588461019e1dbc3498992819f00240e18735100218ec9c589b109321c341c487b51366253c49689b512261f4428884f5019e5ba43f683130a822ae4beb83311305033e3b5829b002102a639d800903861cd440595a131921ad428884f1088a5ba4c8887930fda5f5433484d30e01027e19980090386022c9c589b3125a02a2035c04900d600240e1822d05c61c5429a84a70bd2457c40585eb0666022c9c589b3125a027c10895a101534c2414c409f8012070c9c589b512b60b9c14c873b1c7654b2035c04900d62efc054809f019b00c45fa409f97ea033430780490fa214d43d998270d26123404f80cf0c72166cc8d87f6819f4d84c1382630875033630785e3205502a65df85350f661d2439e85f300360754044831d02121a4c2fb8019004e02a406680cf2b4200f41429668819f022c5ee87d50d2627a44f68bed2a8e113c39891551f9e469c1bd837d01ae11d497840cd8e7a022429a801b0e2a075408485f70116006418e86930be6466c7e68f9109da2fac8c995a1007a1b02054c08b17ba10b47c88beb2b422fb42dc844f027d01ae03580a90e2a17b429a85e922be17ac0458019004e0a145f487d50a6a54b43bb873b0d2630144ce895b132e2b0499340a980d617b45e5406ba8c6006401387d10f660f241e781bd02765ddc5bf40498e92050c4ff89fb17e201ac5e387150bda14d42f4915f057e17ac607804900b254449fe808b0f5226d44d989b112b624b442b935517f25684600865b0ab63874227824508fe16847e786b3234d01ae5f885ed0092009c60781430e1e17ac045806b162e2ed2035c73502860f142f482d50f2e5bd2024c019028500ee0878026801300ec1af806b12d205e4396814300125694108400980760d7c19e801100d622fc0bc872d0e3a0124349837f305e1d0496b86ab044a0f5c0768009055e0a8413394a3271a4c92024c03b028601ac4b481792c221c24116804900d625a401d835f02f21d5c19e80112a7e050c4ad87450e82496c045829925821eac2768fd6809300ec0bc804903ae0a84c2a824080d75a5400d88e1007605e402782a107ea0d7cb388011048252cca9f82dd15ea0f3c0938051087603d42bf80dc807717b417185f306665a5439e81430bee00f4045806b0b3e00ec03c822d06de4fec0a8821101520a6203cc0812b9500ee0a1969500760a844c5831306e2006c2f683d70be60ccc39e86190c3a001c38b8c6f043e007c285969500760a844c5831307fa17cc19981430faa17b417185491006006c1eb873d00f21a44ad08241044a033c108403b8722033415696950bda00ec17140cdad2a17cc19981430faa1cf4ae586930bda0a8406683cf0dae0902063c61b0c321874853408b8642031c5cb808b1752037c73e8bda81bf031c077808b818e2e5c190801901162f543de88e3133e471cabe804f17b5031e06f80f317b60f8c04580df01e62f6c1908019018e2f52079c3ef0035037e190808b17aa1c1c4ed8ba901be2f6c00d83d711765da42948bd1170225e45088a3281bf022c5ea832100322ea41ee80c78f922f5a045cbd70642022c29a8bbb018e2f343ea937301f21c445e840c7864217cc0188bda81170c8400c8bd701be2f6c2f98bcd0faa167c0798bcf018e17345dd92b50d26022a079c5ed17b5037e06f832117ae00c43e88bcd016a2f3c40580f30ebe1d8c07c8bbb094e38ec8b040f98b3e0c842e893732f362f444d2894f269e473407c40f397ae1f441908031179a02d45e7859f0a821ffc07983ff177617449b9979b1eb62f444d2871128464d3c07cc099170103ce1908bd700622f3405a85d9179d037e5eb832100d62f6c01887d1179a02d45e780df0d261ddc0358bdb06422f5c0188bcd016a2f3c30d85d90fa20c8405a8bcf01be1a4c2cf874913be276c1ff8bbb0ba25e6c89391af134a093c32b80e3129e4c7c1be97d681bf167c19080191c324ad45dd85c907fd031e1908bd70f664e7c5e740318be2031c2d880190062037c85780eb86460dba06fc01917ae0cbc05340318032034c5d4803117ad034e00c90e6818f031c2f48019175a20dc03f8b8517e23894a578beb1362215c5e181d7177d031e2f487bd00321cdc1f18bf10fa2500c043c70f06462efa018c5cd006101d62b0918680e7168cb364071935626e48f0404d87ae006a00ec3dd00fd006602683bf00e20b543e88019003a01cca1e91d3059a0f5c5674073877e) (q (ReplayFast.packedGroup 6 0x69622b80d08347630406841a1852603420cfc31901a1067616280d083370bdc068419985da03420cbcef901a10656c8180d083275fcc0684191950e03420c7c2ab01a10636c0080d083174d340684189ab9603420c2c1f701a10606b9380d082fb59940684179a66203420bbd34b01a105be8e280d082d31ad406841618d7603420acc76901a1054e3b380d0829f1d74068414b8eb603420a3c73f01a1050639e80d0827f1cec06841398e2e034209ac71501a104ce38880d082570b2406841298a6a0342093c52d01a1048e29d80d0823b14cc06841158ee60342089c76f01a104463bb80d0821f17bc8c4407980f254b2086c37d06ee0b52084c5e30269041e321822a810f021c0b041058032101a080c78f036d03eec3483b280cf1c5c033406387b6018a07cc01906e5022639e808881eb0064b3640ed8b961252074c33d004d037e2e794a510b24e5206cc5430a8e1514bb340d181be03d406c85ef01a200643de8815133e471c2fc80e901da17d46d840ed81a2006443c85f51b0503a606897952716363a06cc0df0bf2034438780f5003203642f185d901d1036606f85ef01a21c3c07a801901d20cf406c40e981a25e7c6ab90af1a79036606880f501be03a407683e301b20fb48c780d10032009c68a83cf18c6542c1cf40d981a2006407a802701be03a4076832d03de462c84e85cd064602f41e78d151f0a318c06c82bb025636c409c904681eb034400c80df01d203d436885ef06c64d2405340f581be03a421080e901be17e46d38b3101a103b62f780ed01ea03e48eb80d1003217343de90af1cba17e467d40f981a2173464680bb19b503d6068801901da173407a8cdb215e17e465540f5830603b41ef80d12f1650f416691990fba2b3a076c0d10f7a379c6628e5d1a2a0c8cbcf89491aad03a62fd80df81a2006406f80e900365a5402783d71766009c4c481e281d3037c0688019181600c4a478be3133e1f6cc7540df81a217345f782a5176603442e68bef0bd22f8c00c839f067a009c0f189f513ee034415d8413009a302a06dc00d004d034606885f502f1034606f80d101b6097a068c0d102e203a412e83dd04f603b412880df073e52bc4d8927b2ba2126ca7c823081db03440c2817881d305e40c180d081bf03440b8827b04da03a412f80df2146094206fc0df031e0342074c04f01bf09b4068817104f609740bc80df04a21274ae88859136e03a42fd825e81d31f6c39a92d081bf0614068c0d104ea037c12f801b07e605e206fc0df0bf205e206fc26d01be097439a827b0fb60f8c92a89b111ba59c41548179079e17bcc1b8251325208c206fc17901a209d413895ce81b718340bc40d181a205e406d940f04bd036e06d825101a20c8c234823081b717bc0bc40d1865a08ea056c5350bc618e4bf981d2812b1f443ed8058811b30ac62a8c4b23be31a2043c087028501ee124838f05fd00ee124823d1e660882006c0db00320edc006803b213a102c8a480d1011a06940ce80f9012a62c4140807a812b067480c82ef03120254823966700120cb40e84095812a4f4a046c3b7007602340e385c901f203440b885d900320b8c15081f501b9023601d909d1f0a0364068840b2292003417780db023a0c5486597251f960234056886f25fe22a444e94cd21da287c5a3904681a3036c01d909d08164524130800d05de05c415c8019076e037c0ce81a1062a3e148c590cb01b207747e5808d030202b439c886f10e621d445488e511ce53341e090ed01a2492425688bd01ea49ec46e918325c2131c275878f0ba50346a9f871701a2007c90940df81d200ec84e80df034a3e1406c9019029e0034177817d0a9d037e80c80db007642742059149076e462c0e380ed01be074c03a40df801a00ec84e82ef01be03a60ec904681bf053c2a7833f110222749e79183091e120c8c38575230100ee0ca90190336462c30e8074801b00ec0ca800c80774274205914901d2003680c80db001a0be48a481db076e036c00681010075003607c83ad003208f400681a5017a462c2e580de801b03e480c8f8501f642740a780d9001903ee0f5909d03de0e0207cc019076e5fac07c91492eea0d6207cc367076e5dd428740db81f63e1407c83b715ce42740f9801101b618748c38169007a18848c59183098e1bdc23d8875123a149c6af855f07ca45fa07dc3b715ce427430e9187035240640d88561231503e62d5914881870064a5c4053af9a0d649a397950dd100de19a805904f60e6c0c1936d051a00dc1928187287a030c3d182eb00a600d201bc39b030609ec19a80f905124a4c4da89691a565e2c01b40f9a81e0e6a078c3db07c60a0a06fc3b5077204ea06ec0090385033e3f686888153173c0019138811f00b42d880a9011e006401381af019e4a9c1b740cf8de654b41b7408f8152023c37586f32435023e06e8f8f0c3a46f406780a900224a9c5e389d513ae036c00c94b9004e26940cc81ab118e419481480fb011e5a6c0a9886f10d64bfc44188952caa05dc2d29345048e217a06ec1af0199033e06683b71cc200b2054c02d0032033c73080a8819f0064013853501e207c40d792a71a0e04dc93f40a98032009c0168bc700320ae40f580a91356216c20c841506f20f5c5bf801b078a06f45e540a98032029a04fc1b30321021e0438c0f00b2) (ReplayFast.packedGroup 6 0x4c9a04bc0090e0e025a05fc5f3016302c405f80c081b300c400440bf8162002405f85cd005902fe5b38008816300240368bf50b9a002400c8027079e002400c8b9105a2515c863899e80db0024058806d2a7a267c8f5967080db17b405880090b62021c01681fd05a21efc00c83dd00d902c605f85b10722002400c85ed0bb200b405880d9079e47b40fe40d9801202ec5c840b1801202fc0e280b10ba22dfa058c5b1005a02c42f68087038a0b740c780d1133e002400c805703f90346004801926aa473c5e040bf817e17b400480d10a5226c2068c391172258cc92b87db0bd22e0a05fc00900320f3c06840b187220fd400d8009015602c400c9231017e2fa42a091f0817f02c400480ab003248c405f808b0bfa2fd436a85cd001102fe2f480b1001202ac00c92310e322fd2058c0b100122dec05f8ba5057600c45cc40bf872203ba058c0bf016202ac1c88009003258d45d2803117321f6cbca987d173603042e881c51729030605d8008817f002400c9695029902c600480ab003248c41e783d881571ef400440978bee1df40454017801200c40fe400981ba050c3e89897021e005c1508009012e090404c82773072037408780170542025c12083e300121fbc580853f085e0b8c0a187d10155025e177810f002e0a8417289b124f610e4c57943d045a0b8c0b88972802f005c04b80dd07ba0b8c00480dd02861f442a180aba3ce03f200bc097002e043c00480dd02861f442178b0b0481025e0048171016208b40558097016208b405f81430f6e0e444d8801701ba1f441a9834f0a8605d40b985c30182022c1d2812901fe0a64864839905ae0e5406ac4491372216c4d9894f136a244c3e88ac312b20364225884d10be1b7c20a80e301aa13d207fc135136a22fc06e8119070a03fa08cc009034a172409a8169017a41fa07fc017039e043a06cc9b910b626d44ad89130cee19ec27884f9163e0a7c20a40c18be20022058c0090be2037405885cb074902c60ea8008812f02fc0a187b7136203743e88353069e02c404b85c304d6036205fc1711366002408786dd018208b405f842f05c6127407ec5f10115030600484990936022c2fe82e28163002406e80c1016203f4171836b03a503f62f48008816305c4004822d2ad208b4320863f06a60d3c171817502e6212443580bd016206b471c40c1936a03744008017133208440b889b312e21c2411681d7017f002406e81430fa20904168899b015755a4171405d922622fc0ca8169088a4f440e740178e6e0372004c0dd0e6e002419980dd02861f44087832d06a60d3c00b808b271626d44d988bf122625a4496894f00ba0a642a08ab91d025f5c91781c301fe111422392e3024a1a4cc298891044a02ac0bd80bf0a2e47fc158405d81ba0ccc00b808b271626cc49693090285005e2f58017045a03740a187d124ea0b8a00bc01704220ccc06e81430fa201744d9882c80bb050c2cf80dd0fa2043c4a7805d2b6a070c14c40178bd60ccc0a1859f0a821edc32584b7001203743e8810f065a2004171926714fa26cc2228921125a253c2bc97d7245e03fc092869308e62234c2d888111e60a6428c844d086a15b4178854e80130ccc0a181d1136a26cc4d888bf24f6048400482e32ba2127c37186d90dba127425087b701ba20040a187d105420b8c2a4808b129e24b4087832d06a60d3c4c282d905ae213c428801710f6224448180fd0ce61fb408c86932cf20e1411282af056e035406041198ff21fdc092857c81fb050c9178299028606a434b81188013048415081d11366253c19980dd02861f44087800901fa04ac12097d706ce4a2c1db81fe8257074409082a11362237406e82d1248d03f64d9894f02860a6407e81a9245d03f606e872f0542050c3e8810f161603f412081c504220b741e7822d0d2e1c345704119842203f606e81430fa2043c5858241079e0b74c2680fd165604ac08c4121854a0ccc0e881210292037414c872f136249ec171897d2ba2172424d849d045a022c09a818d028e1b04b0f88da8293043c17289b3129e03740a187d1035233ac120895307860522090c10f05ca07444d9833301ba050c3e881d9078a254c1088121038507660e889b124f60ccc152843905c62d4c11641d181ba62840a1414982420842087c313021e0ccc0a489b3129e5cf40a1410f862605244d8927b021e17a42f882e3011612740e841d38be20e92087c10f04220c4c12081d30a8607562f482e283a703743ee880116ca26c40a441d1855a0a94171800928f605c42a185be82934a4c06e410f821e0ab44a9831301ba0f843ee8439045a089cc4a82e280c31c243ee83e124ae26cc46889b512d21ca420681490eaa206423e851b00c25b1a087c3c9055903a649c85430b9a4e140454053a31217ec08783592f9a4d1c8c4801921ce30543048052809f1d2402740d18e9203a2047c08f01a1012602480d0806f1d2401b407980f20342016c02d01a102b605680d0839f442c0684007800e0342052c0a501a107361ea80d08197032c06840f78e9203da044c08901a1072e37680d081030204068401f803e03420e3c1f901a1019e03380d0838b518c06841c3b1a603420decbbd01a106de25e80d0836b1a8406841b3a4ca03420d8d1e501a106be16380d083575edc06841a98e920dfa0d3c3d101a1)))) (q (q (ReplayFast.packedGroup 6 0x2c5c066828505720f3c00c87c90e5207bc3838cfd29f201242e7881d162a41c44d389ab08fa439448588bf12d2216c79482b50822105418d810d2d8d02a624e8ff280f31cb403c809780b60e2a03cc05b00120a0c02480790c7618f419d827d012e092404fd855051d025e3f681fd1c2a608a03cc2690bde095c3848927127e255202bc49909360962024c0570092016c1484057803201241ec8057079204ea02bc00907b6016c02480190bde07f407d802713120f3c62340498016002402485f5097501262f7813b0092006415d979518762c5c02b84cd131e0d3403c4049813e088c05184bb0fb6012409d98bb13622374b388221079e0b744d9894f0622025cbeb80a906ce4eec10640a9936a256c4d980a30976027c11180a9038662fc10a4097879e06b404b80268093027c02482228153253c4968e81245e070c33a8214813f027c25d80a38bea002204fd2931366253cb9e8310812f0f7400c83b706220e5c3e887b7256229c416e89b3041a253c51997b12775023e2e5822081171bf4139826f0bb9022600c80ae810f05c48f3407382163df2002c0730b3e1edc2a08087136a26cc4d88951124249ec56a856912aa084c21694390009021e3ea989680e71f5403940799ab25e54188406d876e089c1d6406b8bde0022033c5e3017a06fa02dc5fb0011013e2e885cb074d00de0f780088063006405b400f814613fc8fa400b80165e34004400b8006503c004400384e200c402782a50016003c21c804d0792000a007c439009a003c179854300920a54465830d00ce0022005c00f054a013c138800b006e00c421c822b0a8608843e8880104460b3c1f0974f042a1aa4418879b0f4626cc0c88e47041900de005804f0fa21edc00782a50092014c35482cd0e6e016c92a91b1006e26cc11e833711a2253c2cf8da11d3224dc1618225057a1a4c0cb405b87ae4b741ab40378fa21edc076400b809e002cbcd899f238e016ca57400b854a09c40188439009e00dc3e888010792014c35482cd159e041c61d800b313e625a027c04f051e002465f80788007014c1c380192272000c013404f879200641ec400f8792013c03680f7001d00de1e483d725ba5dd4807400f84e200c40438439001e0c4414a87dd054a4814179400f810e01b43dc805300d6014c04387d100da1ee4394804f054a0d5400492dd07ae06b41c386a9106246c400782cd1362260c2fa803703ca15cc8214087809e0a3c1388031009e01e652282a280db01c416a87b700d901c61e481ad019901b613880310012092c027824908724b741eb80530d5229849b6806b041208dc349871d0f361e8c172928480d729b402dc3d725ba0022026c3c705e6172c188404984e200c6bdc8008805b44a487d401f8f661ee417f401b8272007c06540178e525d1c20a841102be2062004c01b005a005c0048019006201ac5c84031809a006c01682d5002e0a940048049003600b416a87d1280e0022016c04d0272005c138880d0036002400c802d05ca00c40c38439294e0f5c043837900b6051c093819900da5e8420882b9038e045410c869301a24f5c6df406d801200641f3801680b701340168031002e016c00480190792021c02480270116034c0fe403181e6005a016c01700120064035802d24ee006c1c380170012006402d83c908720d8c01380a9179500b6016801b070e49dc00b8009009a0064415805b079210e40138003009244e42e78071172900b65d0801700360024016870f08722f1a016c3df002e00243de804d003220544d289ab118e01b200bc04d002e00c45dc814100362df45da8379001200643ff85f32d2a17dc5d58027005a06f404593a1013e04ec0478089031201e4056827f0d26166c8608f0713420bd4bb740318012005c0188017176a1f4400d8b7d06f201cec8d97d680e300243df83e1009a006403888cd00db216c0e6404d80da07f40048019004e0f24026406d81560024036870700326512036c01b01b20f8c039806d0fb62e0a039c0090e0e00643df953d30fa269c4d587db12d2216c4f289e329164044c97847d051501b639480090e0e00641f187bd28050136004801b002e2df4a9e899f238e2ed40369897095e01345dc406d802e1f443ea8bb90be62eaa00dc01700da2ed4004801b0e0e03d44d38969002e01b4bd580972c21006e036801b002e01b45da807317722eac00b8009016a2eb42cf87b3020a51544968b931d02070c5d885eb089e022a04bd831175d00c60188baa80e701cc036801700125a545da802d01ea17dc074899e80e701b400b80090e161c3c5d781d7027501b60048073260203ac1e280870012030c4cf91c70032009c019d8a103f9006e00b8009006217cc5dc40178012006c00b85c9017607f200bc09700da005c019860e802f005c00d4033816253e41e78097003601b41c88009003207f41b791ec805f0f3c16e8033005e0b8410b976106520d442ab830a8163025c00d806d017e02c40fe800907ba0b6c03f80df170902fea7c808b003601b400481fd07ba034c03f8b84816300245e5801d16fd025eb4a801b8162002400c802700da0f3c05f801b07ae025c5c289e913da2f742098bf0812f02c400d809707ae34e40044097816202fc0048019004e0f3c5c182d5012e1f540a093a116fe17dc04f818900f21a4c2cd80e9131e) (q (ReplayFast.packedGroup 6 0x9402882d50fa208f401d805f00020b5c16c87810f1e006c1ee87d106860d1c44c8555295e040445f89b3136223741d081750e6e04e40318317093a61e403085c9046e1fb404781c3025253dc05e823f0316129426f805d2d5d018e00d87d129f262540244061a95e127406a405faa12006a028ca69003500ee00d802500160e9c03d803b059e0144181800d0d610146000801b005201ec01d9293136623446d08225129e0b3c1b689370d26167c1b2974f032e072201dc061003500e623f9870804b000401c801b004a0bcc3e883cf0026002c1d382d305ba087459583dd031e084c02f9255136a26cc4a88921129e024c161803b00a2069415e93bd0151017e39b801a804b004c0124057893a4d6a025c3e300350096004804b0072437c06b8024809700241eb80258bea009201dc001079e022c0524025801207bc01c801b0a860254c3c803b00960f3c0e08171004a17e4192404b8072006c04a85430012045c2fc8325168a0c3201dc5e3009200e400d8095312900e6004803b0f7a00e4b8180d30026012c05d8d1680970064009832f102d00e600980190076002c06983eb079e07bc01c803122c500ee000801900260684a478049133e126c99940398c4e00aa00dc01b012e01bc03881fd0182000416f8007078a04b200dc0090bde006c0518064803700040fe857100ae006c2cd804b0a8600bc02f803b0bc6064c2d780990262059c04386931fca018c0b487ed0071021e0008129026a044c05e95448077015c017806f0faa017c2cd804b00920344117803b016d015e0008571009601bc0fe808700ae02760cf81ef0131015e2b880c303fa01bc3ea804b009203441178057016d021e00081fd024e051c06281f103e606dc05b93fb0092178c251819a80af0004099803b00be049c0bb817d018a098c0b0843a807700040a88fdf00c6111409f8169019d00e601d803880830104043404f825e046a009c06b00160f3c054804f165601ac00080570152002c02782dd031e0eac38687c1018e004c1e7821d0ba207f40c285cb08660bcc16987d107ba20c409f83cf13662b84490894f0d2602740c082c3034a06ba063c05700d6002c00080a90ba207f40c783ab0b960bcc16983dd156502a600080490342002202bc037000201ac00583cf0b9200fc02485d1004e00242fc80570b96013c06882f305a6067405482dd165608741ee87d10f6e1cd40c292550c7226cc2cd85f51242253c46a93b30586027426080c6807f002c00083cf034200fa06cc5d11c89016e02d810281af016c078407b80b601ea046c05b0119034e02d83628083016c020402980b600a2068c05b01f500e602d8038808b016c02240cb80b6304a061c05b0745030602d8a44817f016caa540b780b60cea058c05b1a1d02ae02d8c5c813f016c6f5409980b6183a043c05b18d101e602d8db680e3016c151406f80b60a3a032c05b0511018e02d827c80bf016c132404b80b6095a021c05b18a500ee88b82dd064e3f9c1b0403180b60fda017c5f90011008604a802105e6116c14a40218f6e0254c8e800100a60dc404c8337066a172c9fd895500aa24f4099934e8037186c000816d0c3a5aa48b996412e721a1c2d781110916414c056838d009201ac3088f890502008404c81a3065a0bbc0e581390036044c378802f02de00c400983ab21de03944844031a1ae43ec8b7867880430a140884017a7fa06d408e84de80030004004400d85aa0ee41814003879e2caa000c5fb0002005c0fe80032f1a0f3c1418079306e009c0bf810900be0fdc00640038bf6005c00082490006027c14140178bf6018c0108729058217ec00085f500860d0c1a382ff047e17bc1ee85410fb608f492b89b5136626e401d891312d224b442d94f9002e12748f3803102e260dc1db841508221b7c09e8243063d010e2fa82c1000201bc1ee85ef00860b0c3ed92571366012c02481d730ba02ac0bf806502120cda025c7db0e1220643498a3301566244179404383de0f7402594f900924d6402192b100b1010e38483cf136a26cc4d8890b12d2248493d8e5512e61a4c0b88a3300860812025c04b0e520c944198e7b136601240eb985d041e05fc0328109054d01be39483010bde1504169807126b226c4024927b30ba53e40b897e70655012e24e8543253e39ec4d89949009100862f7804b197e000401082d32a160bca010ca69000217e40258cbf0bea1ca416082fd05f60c04195807126b212744da89b30092480c45f891312d224b40b89837076e00c4010851707c61f6c0dd815b06ea04f2010c72900421b843ab84f10da62ec4349844530a60f8cbda404b80960bbc2fd80010006018619c950b0529012e177872905820004abe87dd07c20da4167966b136a26cc4dc930b076e0ee44b488c710b6012c3f9841700c2012403785ef05a653e4c1b8543010e005a055c5ef042502a62f7825880e3499c1804063af1a000a018c5150151008e36c86e305a20ee41ee8a550739005e18b834b065603e41ee82d1002d00062f7805b00460d8c71b8000804700643de88e3133e471cb8b80018bde016c00083630f7a0f8c018400180e2008c02d80010bf23402000c2c10e5a006438382690a520f6c03188bd11d625e418d82b5056610543aa875301ae055423e81ed2d8e226c000884a804706b401183e30e0e) (ReplayFast.packedGroup 6 0xf8ca5789b110ae2054369907f034e0ae40ad8367002200d456e822523a900460f8804e801f003c035803a801f0034000800905aa006c3e881f1018a067c093804900d60c5c11e873524e9002600381f1023e0e0c8878008800f01ac0008015003607c40078011004a001c062819f00520e9c093804907524ee494f401580220064035802502990046006800b0135003e006859b0b5a003c065805305aa02543db991c801f186c1e7816702da16b40f88083040e039c03e80270bc601242ec859b0032008400d400d801e0bbc0368031001e0bbc036800d0016004401185cb0091003e0068017002a003c024806b0076173c38798c301a5003e00680170c3e50cc01d800f0b9a034a007c001001e005c30f94f703660ae400a873706f20f8c72c4015802e187c006800b03fa0054a19803b003a173468b4015801a07f4024806b007600542e7807f006d005e00880170059004605e8010805b006c00680490b9e01ac0694017805a004400b8039001900b600680bd005a00e6035804c806f01ac68b402d817a005e00b80490e1e630a00bc00b31a200e200ac0d70b9e00da008c001001a172400781292a8a0622006c0090bea0034016801b002245340584011801a0bbc016804500361efc00485ef01a60054007803d28c2021c024400d8012005c65f80150022003400485ef00a2011c05180bb1a05014600a800d00a200242fc805901ae2fda02cc32b31a20c32028c015001a0144a2b90af133e471c1f18c77295e33f2028c001001e04e40bc400d8002003c09c8179003200242f782ef002e0edc94b802301f24e0400640118002005400485ef002e003c17787db00220edc94b813902f2008c2a4805101ae61e407c4051801217bc1778017076e4a5c96a80238032017c16940118002005400485ef001e00b40118037027205e4008804785a663441794011a91e267c8e38010804700040168015001e04e40bc80af1a3a1cdc195802327d900b60048cbf002d005600485ef001600b40698037001217bc01d8019291e267c8e389890bde005201bc3e301a500b60fe83e3001217bc01d87bf005a53e402493a303fa267c2a691c7295e00242fa8058805b000400580090bde00ec007802d025253dc0d982b903fa0064a4790af1356216c68980bb19f900b600485ef0076007e5ab8048802f002c00082ef00a60e1c0168017017e4504007914708fa02e48a291490c4641f4070801f096e02f42938f7b122e4bfc37b401f85de0e1c02980bf005a02e48a29149009201ac00f80190b9e036406989b1292100ae0c985ae802f005c3168625005500c600c803a802f005c1778053070e187c004818303be02fc8a44017802e00b60058030802f00dc30f80171cf20bbc1c390bf0435005e000812705de014c1c3800903d2002c05f8ee320ae3dec81c976320f90056a578d1680235e8c030400f814601ac007802f0d26004400d83250e6a057402c40118032003c349801100b20de402e81fc80230064007802f0d260bbc01e801100aa0164b58837900ba456c2e68078802300643df800f0d2601243878815134a267c4a7893900b202446df8787272e01e2007c00900020bbc00a81ef001e0314b58800b0ae200bc00b802d03560044848821b027e038c0189547065a079c0f2816b049a103c1bc837727e242941e5922c805b000424981ef035e059c30890be802f0bbc00a81ef001e0314b58801700921844177817f03de031401697d10016077c02380cd01ae036a023c28504fe058c7b8908100e610142638f68805b07bc023400f801e00bc00b8f7303de0054016804783be086a016c01503de005c035800b005e3dcc00786130022012434982ef2d625a1c0b281df211600b406b83e30f7e4e7c023809e805b01d480c400f801e00bc00b8f73001607bc00a82ef070e00c410d400f802a00bc00b82ef0c263dcc0f7800f2d0e465c0008619065a048c0f7805103ce0192007c0010c320cb47b98011029e07bc03580490d2604c400781e700ca0d9c1a4802d0ba2013400d873700c6482a032c01120ee05ac2078f9f00d240ba007c0010262048c09c81ef03d23b8c064800f037e09cc38081650f390156000809c802f000409485e3026a12dc00a8571005e53dca1980bd0df61bcc25281b10102137c00b81bd0132187405080ad026e182c85f8f632a4a051403981df0166420443a92ff123a227428e81ed27e1005602a85e300290156349804900d600ec3df81fd0fb64e7c0058064808f1f540484015864607f4000806f001217bc01d815902a6052c2b8802f0d260bbc02380bd2542137c00b81a7076e10b4b9580151f222994029805500ba3c24690406f8002054c37f94f680cb0aec0488d1680c71edc3e282d480c352bc6c8405f875a0ee411e405d8f661e1490589910d9656da028c34503720d6a01dc00b003f009401d82ff0606007c01cc37900361f4417e82fb07c61cdc85a989712d6055c4d989b9129e216c01c8dbe803f0004012803b05fe0c0c1bc801b0fa2007c16983b7001207bc02885e3025253e4c1b890d2ffa0cac0b883e30416045c6e491e713661e3c182405180760c0c169801b0fa2624c024403b804a014416a823d007600241db801b0fa20f74a5789b124f6000400d805d009204a4c1b94f702e2125c1a085be80bb625400d403b8036))) (q (q (ReplayFast.packedGroup 3 0xbc00d80090b5a0b5411f83172dce48ba007c06b000e000c0068001003200242d6859b05aa1ef400781fd01a602ac02087d5014e17344d2899f256a253c49c86930ff647240be805a801f0034007804900120b5400c81670b5a07c400594f900ce05c41f1808d0a86015c05a8c48801f003416a87d10032168c8e74009800200340f8800905aa003c00c8011033e01248e7899f238e628400680010012003c0f88011033e0124387806b018a049c0698b3100850046006800905aa003c00c80110092473c4cf91c700650046006800905aa003c3de800703fa000409a81290bc6643ca7b84a505d202f43e88019010a) (ReplayFast.packedGroup 2 0x12400982f3058600140694007801200ec0018049003602540034009803e00342e68019000600940fe808921ce53e462440038002000c2f1802f00560152003c04b3129000e0068011009201ac00485ad001e006c04a80070016000c11e807705fd004603581f10bc600fc00685e3001e01ac01d80870d26)) (q (ReplayFast.packedGroup 1 0x3400380d3000a00240248003004a0b5462a859f001653e404d8c4b020a24b40e18e1d18c10026003800501a602544514005801a001c01d823d0006) (ReplayFast.packedGroup 0 0x3580a30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41916 : (runProg 6 (evenMask 217) (s41916,get4 s41916 0) p41916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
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
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 45] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h64 h78 h86 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41916 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3116 53) 57),Z7123,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z4112 u15 15) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1609 32),(R (R Z5048 u15 15) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2440 111),Z5865,(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3413,Z7438,(R u68 Z170 68)⟩,⟨(R u86 Z1114 86),(R Z4410 u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u68 Z1848 68),(R Z5415 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z6249,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z404 1),Z3649,Z7637,(R u1 Z404 1)⟩,⟨Z1310,Z4618,Z1310,Z1310⟩,⟨(R u111 Z2008 111),Z5541,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2752 117),Z6518,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3833,(R Z7781 u64 64),(R u78 Z627 78)⟩,⟨Z1422,(R Z4941 u15 15),Z1422,Z1422⟩,⟨Z2219,Z5720,Z2219,Z2219⟩,⟨(R u57 Z2918 57),Z6844,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3205,Z7159,(R u65 Z24 65)⟩,⟨(R u86 Z908 86),Z4284,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u65 Z1692 65),Z5325,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z5978,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3472,Z7466,(R u65 Z213 65)⟩,⟨(R u23 Z1136 23),Z4484,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R u53 Z1891 53),(R Z5451 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2678,Z6330,Z2678,Z2678⟩⟩,⟨⟨(R Z490 u106 106),Z3710,(R Z7666 u64 64),(R Z490 u106 106)⟩,⟨Z1335,Z4646,Z1335,Z1335⟩,⟨Z2053,(R Z5574 u124 124),Z2053,Z2053⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6565 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3874,Z7813,(R u78 Z685 78)⟩,⟨Z1471,(R (R Z4963 u15 15) u124 124),Z1471,Z1471⟩,⟨(R u42 Z2246 42),Z5746,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 Z2937 121),Z6912,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u112 Z3293 112),Z7246,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),Z4310,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u106 106),Z5359,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6046,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z3553,(R Z7521 u64 64),(R Z303 u15 15)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z4521,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z1936,Z5482,Z1936,Z1936⟩,⟨(R Z2714 u124 124),Z6418,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z544,Z3739,Z7699,Z544⟩,⟨Z1366,Z4693,Z1366,Z1366⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5661,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2843 117),Z6646,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3954,(R Z7851 u64 64),(R u78 Z701 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z4996 u15 15),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u111 Z2322 111),(R Z5808 u124 124),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6981 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3352,(R Z7387 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z4362,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,Z5392,Z1813,Z1813⟩,⟨Z2600,Z6122,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z352 4),Z3594,Z7576,(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z4590,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1973,Z5508,Z1973,Z1973⟩,⟨(R u53 Z2734 53),Z6480,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3793,Z7736,(R u68 Z581 68)⟩,⟨Z1391,Z4720,Z1391,Z1391⟩,⟨(R u42 Z2149 42),Z5694,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2895,(R Z6710 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z748,(R Z4080 u15 15),Z748,Z748⟩,⟨(R u32 Z1560 32),(R Z5024 u15 15),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2388 112),Z5831,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u57 Z3014 57),Z7076,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u117 Z3142 117) 121),Z7128,(R u1 Z9 1)⟩,⟨Z859,(R Z4116 u15 15),Z859,Z859⟩,⟨(R u32 Z1617 32),(R Z5052 u15 15),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2445 111),(R Z5869 u124 124),(R u111 Z2445 111),(R u111 Z2445 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3420,(R Z7443 u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1118 86),Z4415,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u68 Z1857 68),Z5423,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,Z6278,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),Z3674,(R Z7642 u64 64),(R u65 Z422 65)⟩,⟨Z1316,Z4628,Z1316,Z1316⟩,⟨Z2013,Z5555,Z2013,Z2013⟩,⟨(R u53 Z2756 53),(R Z6530 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3840,Z7792,(R u78 Z632 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z4947 u15 15),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨(R u57 Z2922 57),(R Z6862 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3209,(R Z7169 u64 64),(R u65 Z28 65)⟩,⟨(R u23 Z924 23),Z4296,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u65 Z1703 65),Z5331,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2493 112),Z5989,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z225,Z3491,Z7479,Z225⟩,⟨(R u23 Z1146 23),Z4498,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u117 Z1907 117),Z5458,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2683,Z6350,Z2683,Z2683⟩⟩,⟨⟨Z517,Z3716,Z7680,Z517⟩,⟨Z1339,Z4676,Z1339,Z1339⟩,⟨(R u112 Z2058 112),Z5579,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2808 53),Z6570,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3878,(R Z7826 u64 64),(R u78 Z689 78)⟩,⟨Z1485,(R Z4968 u15 15),Z1485,Z1485⟩,⟨(R Z2267 u48 48),(R Z5750 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2942 121),Z6935,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3317,Z7273,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z4322,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1771,Z5364,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6061,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z330 u87 87),Z3568,Z7535,(R Z330 u87 87)⟩,⟨(R u86 Z1224 86),Z4532,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1942,Z5486,Z1942,Z1942⟩,⟨(R Z2718 u124 124),Z6434,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3763,(R Z7704 u64 64),(R u4 Z551 4)⟩,⟨Z1372,(R Z4700 u124 124),Z1372,Z1372⟩,⟨(R u57 Z2095 57),Z5675,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,Z6658,Z2859,Z2859⟩⟩,⟨⟨Z732,Z3966,Z732,Z732⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5000 u15 15),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2348,Z5813,Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R Z7000 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3359,Z7404,(R u4 Z158 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z4374,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1817,Z5396,Z1817,Z1817⟩,⟨Z2607,Z6150,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z366 68),Z3614,Z7595,(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),Z4599,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1977,Z5526,Z1977,Z1977⟩,⟨(R u117 Z2738 117),(R Z6491 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3800,Z7744,(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),(R Z4724 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2157 42),Z5698,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2903,Z6742,Z2903,Z2903⟩⟩,⟨⟨Z752,(R Z4089 u15 15),Z752,Z752⟩,⟨(R u23 Z1568 23),(R Z5028 u15 15),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z5835 u124 124),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨(R u121 Z3038 121),Z7087,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3178,Z7133,(R u1 Z14 1)⟩,⟨(R Z887 u22 22),Z4254,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5056 u15 15),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z5914,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3427,Z7451,(R u1 Z181 1)⟩,⟨(R u86 Z1125 86),Z4419,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u68 Z1863 68),Z5429,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6305,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3683,Z7650,(R u65 Z430 65)⟩,⟨Z1326,Z4634,Z1326,Z1326⟩,⟨Z2030,Z5560,Z2030,Z2030⟩,⟨(R u117 Z2780 117),Z6538,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z641,Z3859,Z7801,Z641⟩,⟨Z1447,(R Z4951 u15 15),Z1447,Z1447⟩,⟨Z2230,(R Z5729 u124 124),Z2230,Z2230⟩,⟨(R u57 Z2929 57),(R Z6883 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3234 u47 47) u64 64),(R Z7226 u64 64),(R u65 Z32 65)⟩,⟨Z958,(R Z4302 u124 124),Z958,Z958⟩,⟨(R u42 Z1726 42),Z5336,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u112 Z2497 112),Z6006,(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3498,(R Z7485 u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨(R u23 Z1152 23),(R Z4504 u124 124),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u117 Z1914 117),Z5463,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2691,Z6378,Z2691,Z2691⟩⟩,⟨⟨Z525,Z3722,Z7688,Z525⟩,⟨Z1344,(R Z4682 u124 124),Z1344,Z1344⟩,⟨(R u112 Z2067 112),Z5583,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2818 53),Z6602,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3882,Z7835,(R u78 Z693 78)⟩,⟨Z1497,(R Z4974 u15 15),Z1497,Z1497⟩,⟨Z2295,Z5792,Z2295,Z2295⟩,⟨Z2946,Z6953,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3323,(R Z7289 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z4338,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,Z5371,Z1787,Z1787⟩,⟨Z2576,Z6078,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z335 4),Z3575,(R Z7551 u64 64),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z4540,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1949,Z5497,Z1949,Z1949⟩,⟨(R u53 Z2724 53),Z6454,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3780,(R Z7717 u64 64),(R u4 Z560 4)⟩,⟨Z1376,Z4704,Z1376,Z1376⟩,⟨(R u121 Z2125 121),Z5679,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),Z6674,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4064 u15 15),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u86 Z1544 86),(R Z5006 u15 15),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u42 Z2365 42),Z5823,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u57 Z3000 57),(R Z7026 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3376,Z7423,(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4386,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1827 4),Z5406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6186,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z377 68),Z3632,(R Z7617 u64 64),(R u68 Z377 68)⟩,⟨Z1291,Z4608,Z1291,Z1291⟩,⟨(R Z1998 u47 47),Z5530,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2743 117),Z6497,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z599,Z3806,(R Z7758 u64 64),Z599⟩,⟨(R u32 Z1401 32),(R Z4728 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2189,(R Z5702 u124 124),Z2189,Z2189⟩,⟨Z2907,(R Z6792 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4100 u15 15),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1595,(R (R Z5033 u15 15) u124 124),Z1595,Z1595⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5855,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3060,Z7108,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3182 u64 64),(R Z7144 u64 64),(R u65 Z20 65)⟩,⟨(R u86 Z897 86),Z4272,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5319,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z5958,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩⟩,⟨⟨(R u1 Z193 1),Z3446,Z7456,(R u1 Z193 1)⟩,⟨(R u23 Z1130 23),Z4480,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u53 Z1874 53),Z5446,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,Z6314,Z2671,Z2671⟩⟩,⟨⟨(R Z461 u14 14),Z3691,Z7656,(R Z461 u14 14)⟩,⟨Z1330,(R Z4639 u124 124),Z1330,Z1330⟩,⟨Z2042,Z5564,Z2042,Z2042⟩,⟨(R u117 Z2784 117),Z6549,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3864,Z7806,(R u78 Z681 78)⟩,⟨Z1459,(R Z4957 u15 15),Z1459,Z1459⟩,⟨Z2239,Z5741,Z2239,Z2239⟩,⟨(R u121 Z2933 121),Z6902,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u111 Z3256 111),Z7239,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u87 87),Z4306,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1744,Z5354,Z1744,Z1744⟩,⟨(R u112 Z2506 112),(R Z6025 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3506,(R Z7500 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1182,Z4510,Z1182,Z1182⟩,⟨Z1925,Z5477,Z1925,Z1925⟩,⟨Z2699,(R Z6398 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z538,Z3733,Z7693,Z538⟩,⟨Z1355,Z4686,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z5654,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6622,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3886,(R Z7842 u64 64),(R u78 Z697 78)⟩,⟨(R u32 Z1501 32),(R Z4978 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2318 u47 47),Z5802,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 Z2950 57),Z6965,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3337,(R Z7352 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),Z4352,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5387 u124 124),Z1802,Z1802⟩,⟨Z2582,(R Z6098 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z345 4),Z3587,(R Z7566 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),Z4547,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1963,Z5504,Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z6474,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3787,Z7728,(R u4 Z566 4)⟩,⟨Z1387,Z4708,Z1387,Z1387⟩,⟨(R u42 Z2137 42),(R Z5684 u124 124),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2885 u64 64),Z6694,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4076 u15 15),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1554 32),(R Z5010 u15 15),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5827,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u57 Z3010 57),Z7041,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3384,Z7430,(R u68 Z166 68)⟩,⟨(R u86 Z1103 86),Z4398,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u4 Z1834 4),Z5410,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6214,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z389 1),Z3639,(R Z7626 u64 64),(R u1 Z389 1)⟩,⟨Z1300,Z4613,Z1300,Z1300⟩,⟨(R Z2003 u47 47),Z5537,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2748 117),Z6513,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3827,(R Z7765 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1407 32),Z4732,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2212 u47 47),(R Z5706 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2911,(R Z6828 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z817 1),(R Z4108 u15 15),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1602 u96 96),(R (R Z5044 u15 15) u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z5860 u124 124),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨(R Z3074 u64 64),Z7118,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u53 Z3122 53) 57),Z7124,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4113 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),(R Z5049 u15 15),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2441 111),(R Z5866 u124 124),(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3415,Z7439,(R u68 Z171 68)⟩,⟨(R u86 Z1115 86),(R Z4412 u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u68 Z1851 68),(R Z5416 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6253,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z415 65),Z3651,Z7638,(R u65 Z415 65)⟩,⟨Z1311,Z4619,Z1311,Z1311⟩,⟨Z2009,Z5551,Z2009,Z2009⟩,⟨Z2753,Z6519,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z628 78),Z3835,(R Z7786 u64 64),(R u78 Z628 78)⟩,⟨Z1423,(R Z4943 u15 15),Z1423,Z1423⟩,⟨(R u111 Z2220 111),Z5721,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2919 57),(R Z6847 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3206,Z7161,(R u65 Z25 65)⟩,⟨Z914,Z4290,Z914,Z914⟩,⟨(R u65 Z1694 65),Z5326,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u111 Z2490 111) 112),Z5982,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3475,Z7469,(R u65 Z214 65)⟩,⟨(R u23 Z1137 23),Z4490,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u117 Z1900 117),Z5452,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2679,Z6334,Z2679,Z2679⟩⟩,⟨⟨Z493,Z3712,(R Z7672 u64 64),Z493⟩,⟨Z1336,Z4647,Z1336,Z1336⟩,⟨(R Z2054 u48 48),Z5575,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6566 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3875,(R Z7814 u64 64),(R u78 Z686 78)⟩,⟨Z1472,(R Z4964 u15 15),Z1472,Z1472⟩,⟨Z2250,(R Z5747 u124 124),Z2250,Z2250⟩,⟨(R u121 Z2938 121),(R Z6916 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u112 Z3298 112),(R Z7247 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),Z4311,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1764 u106 106),(R Z5360 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6050,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z322,Z3559,Z7525,Z322⟩,⟨(R u23 Z1192 23),Z4522,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z1937,Z5483,Z1937,Z1937⟩,⟨Z2715,Z6422,Z2715,Z2715⟩⟩,⟨⟨Z545,Z3741,Z7700,Z545⟩,⟨Z1367,Z4696,Z1367,Z1367⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5662,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2844 117),(R Z6649 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3958,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u86 Z1531 86),(R Z4997 u15 15),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u111 Z2334 111),Z5809,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 Z2955 57),Z6983,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3353,(R Z7391 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),Z4364,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,Z5393,Z1814,Z1814⟩,⟨Z2601,Z6129,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z353 4),Z3596,(R Z7577 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z4591,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1974,Z5521,Z1974,Z1974⟩,⟨(R u53 Z2735 53),Z6486,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3794,Z7737,(R u68 Z583 68)⟩,⟨Z1392,(R Z4721 u124 124),Z1392,Z1392⟩,⟨(R u42 Z2151 42),(R Z5695 u124 124),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2900,Z6716,Z2900,Z2900⟩⟩,⟨⟨(R u111 Z749 111),(R Z4085 u15 15),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5025 u15 15),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z5832 u124 124),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u57 Z3015 57),Z7077,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u117 Z3148 117) 121),Z7129,(R u1 Z10 1)⟩,⟨Z864,(R Z4118 u15 15),Z864,Z864⟩,⟨(R u32 Z1618 32),(R Z5053 u15 15),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 Z2446 111),(R Z5870 u124 124),(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨Z175,Z3422,Z7444,Z175⟩,⟨(R u86 Z1119 86),Z4416,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u68 Z1859 68),Z5425,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6294,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),Z3675,Z7643,(R u65 Z424 65)⟩,⟨Z1317,Z4629,Z1317,Z1317⟩,⟨(R u111 Z2014 111),(R Z5556 u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2758 53),(R Z6531 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3841,(R Z7793 u64 64),(R u78 Z633 78)⟩,⟨(R Z1444 u124 124),(R Z4948 u15 15),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2224,Z5726,Z2224,Z2224⟩,⟨(R u57 Z2926 57),(R Z6868 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3211,Z7195,(R u65 Z29 65)⟩,⟨(R u23 Z935 23),Z4298,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1706,Z5332,Z1706,Z1706⟩,⟨(R u112 Z2494 112),Z5990,(R u112 Z2494 112),(R u112 Z2494 112)⟩⟩,⟨⟨Z228,Z3493,Z7481,Z228⟩,⟨(R u23 Z1148 23),(R Z4501 u124 124),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨(R u117 Z1909 117),Z5460,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2684,Z6361,Z2684,Z2684⟩⟩,⟨⟨(R Z518 u15 15),Z3718,(R Z7681 u64 64),(R Z518 u15 15)⟩,⟨Z1340,Z4678,Z1340,Z1340⟩,⟨Z2059,Z5580,Z2059,Z2059⟩,⟨(R u53 Z2809 53),Z6577,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3879,(R Z7829 u64 64),(R u78 Z690 78)⟩,⟨Z1487,(R Z4970 u15 15),Z1487,Z1487⟩,⟨(R u112 Z2273 112),(R Z5751 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z2943 121),Z6937,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3318,(R Z7277 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z4324,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1777,Z5365,Z1777,Z1777⟩,⟨Z2560,Z6070,Z2560,Z2560⟩⟩,⟨⟨(R Z332 u87 87),Z3569,(R Z7538 u64 64),(R Z332 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4533,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1945,Z5487,Z1945,Z1945⟩,⟨(R u53 Z2721 53),Z6442,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3775,Z7707,(R u4 Z554 4)⟩,⟨Z1373,Z4701,Z1373,Z1373⟩,⟨(R u57 Z2100 57),Z5676,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2865,Z6666,Z2865,Z2865⟩⟩,⟨⟨Z736,Z3970,Z736,Z736⟩,⟨(R u86 Z1535 86),(R Z5001 u15 15),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u42 Z2353 42),(R Z5814 u124 124),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u121 Z2981 121),(R Z7008 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3372,Z7409,(R u68 Z159 68)⟩,⟨(R u53 Z1041 53),Z4376,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,Z5403,Z1818,Z1818⟩,⟨Z2608,Z6154,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z367 68),Z3615,(R Z7596 u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z4600,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1981,Z5527,Z1981,Z1981⟩,⟨(R u117 Z2740 117),(R Z6492 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3801,(R Z7747 u64 64),(R u68 Z590 68)⟩,⟨Z1396,(R Z4725 u124 124),Z1396,Z1396⟩,⟨(R u42 Z2159 42),(R Z5699 u124 124),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2904,Z6744,Z2904,Z2904⟩⟩,⟨⟨Z758,(R Z4090 u15 15),Z758,Z758⟩,⟨(R u23 Z1571 23),(R Z5030 u15 15),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z5836 u124 124),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨(R u121 Z3039 121),Z7089,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3179 u64 64),Z7135,(R u1 Z15 1)⟩,⟨Z888,Z4256,Z888,Z888⟩,⟨(R (R u32 Z1629 32) u64 64),Z5315,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z5923,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3430,(R Z7452 u64 64),(R u1 Z186 1)⟩,⟨(R u86 Z1126 86),Z4420,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u68 Z1864 68),Z5430,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6306,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3684,(R Z7651 u64 64),(R u65 Z431 65)⟩,⟨Z1327,Z4636,Z1327,Z1327⟩,⟨Z2033,Z5561,Z2033,Z2033⟩,⟨(R u117 Z2781 117),Z6541,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z651,Z3860,(R Z7802 u64 64),Z651⟩,⟨Z1450,(R Z4952 u15 15),Z1450,Z1450⟩,⟨(R u111 Z2233 111),Z5730,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2930 121),Z6886,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3235 u47 47) u64 64),Z7227,(R u65 Z33 65)⟩,⟨(R Z964 u87 87),(R Z4303 u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u42 Z1729 42),(R Z5337 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u112 Z2498 112),Z6010,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3500,(R Z7488 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u23 Z1153 23),Z4506,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u117 Z1917 117),Z5473,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2692,Z6379,Z2692,Z2692⟩⟩,⟨⟨Z529,Z3727,Z7689,Z529⟩,⟨Z1346,(R Z4683 u124 124),Z1346,Z1346⟩,⟨Z2068,(R Z5584 u124 124),Z2068,Z2068⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6606,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3883,(R Z7836 u64 64),(R u78 Z694 78)⟩,⟨Z1498,(R Z4975 u15 15),Z1498,Z1498⟩,⟨Z2302,(R Z5793 u124 124),Z2302,Z2302⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3325,(R Z7292 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z4340,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,Z5372,Z1788,Z1788⟩,⟨Z2577,Z6082,Z2577,Z2577⟩⟩,⟨⟨(R u4 Z339 4),Z3577,Z7555,(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z4541 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1951,Z5498,Z1951,Z1951⟩,⟨(R u53 Z2725 53),Z6458,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3782,(R Z7722 u64 64),(R u4 Z561 4)⟩,⟨Z1377,Z4705,Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z5681,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),Z6682,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u111 Z741 111),(R Z4068 u15 15),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u78 Z1545 78),(R Z5007 u15 15),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2372 u14 14) u48 48),Z5824,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u57 Z3001 57),(R Z7030 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3378,Z7424,(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4388,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1828 4),Z5407,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z6193,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z378 68),Z3633,Z7618,(R u68 Z378 68)⟩,⟨Z1294,(R Z4609 u124 124),Z1294,Z1294⟩,⟨Z2000,Z5531,Z2000,Z2000⟩,⟨(R u117 Z2744 117),Z6502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z618,Z3809,Z7759,Z618⟩,⟨Z1403,Z4729,Z1403,Z1403⟩,⟨Z2193,Z5703,Z2193,Z2193⟩,⟨Z2908,Z6796,Z2908,Z2908⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4104 u15 15),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1598,(R Z5034 u15 15),Z1598,Z1598⟩,⟨(R u112 (R u111 Z2433 111) 112),Z5856,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3061,Z7112,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3183,Z7146,(R u65 Z21 65)⟩,⟨Z899,Z4278,Z899,Z899⟩,⟨Z1659,Z5321,Z1659,Z1659⟩,⟨(R u112 (R u111 Z2486 111) 112),Z5962,(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3469,Z7457,(R u65 Z202 65)⟩,⟨(R u23 Z1132 23),Z4481,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u53 Z1879 53),Z5448,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2674,Z6318,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z467 78),Z3692,Z7658,(R u78 Z467 78)⟩,⟨Z1332,(R Z4640 u124 124),Z1332,Z1332⟩,⟨Z2046,Z5565,Z2046,Z2046⟩,⟨(R u117 Z2785 117),Z6550,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3866,(R Z7807 u64 64),(R u78 Z682 78)⟩,⟨Z1464,(R Z4958 u15 15),Z1464,Z1464⟩,⟨Z2242,Z5742,Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z6904,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u111 Z3257 111),Z7241,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u87 87),Z4307,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1760 u106 106),Z5355,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3536,Z7506,(R u78 Z269 78)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z4511,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1926,(R Z5478 u124 124),Z1926,Z1926⟩,⟨Z2704,Z6402,Z2704,Z2704⟩⟩,⟨⟨Z540,Z3735,Z7695,Z540⟩,⟨Z1358,Z4688,Z1358,Z1358⟩,⟨(R u112 Z2076 112),Z5655,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2833 117),(R Z6626 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3910,Z7844,(R u78 Z698 78)⟩,⟨(R u32 Z1504 32),(R Z4991 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2319 u47 47),(R Z5804 u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 Z2951 57),(R Z6970 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3339,(R Z7361 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),Z4354,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,Z5388,Z1803,Z1803⟩,⟨Z2584,(R Z6100 u64 64),Z2584,Z2584⟩⟩,⟨⟨(R u4 Z346 4),Z3589,Z7567,(R u4 Z346 4)⟩,⟨Z1256,Z4548,Z1256,Z1256⟩,⟨Z1968,Z5505,Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z6477,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3789,(R Z7729 u64 64),(R u68 Z574 68)⟩,⟨Z1388,Z4714,Z1388,Z1388⟩,⟨(R u42 Z2138 42),Z5685,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2890,(R Z6697 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z745,(R Z4077 u15 15),Z745,Z745⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5011 u15 15),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2382,Z5828,Z2382,Z2382⟩,⟨(R u57 Z3011 57),Z7070,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3385,(R Z7433 u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1104 86),Z4400,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u4 Z1836 4),(R Z5412 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z6218,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z392 1),Z3641,(R Z7629 u64 64),(R u1 Z392 1)⟩,⟨Z1302,Z4614,Z1302,Z1302⟩,⟨Z2004,Z5538,Z2004,Z2004⟩,⟨(R u117 Z2749 117),Z6514,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3828,(R Z7768 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1412 32),(R Z4937 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2213,Z5707,Z2213,Z2213⟩,⟨(R u57 Z2914 57),Z6830,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4109 u15 15) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5045 u15 15),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z5861 u124 124),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨(R Z3075 u64 64),Z7119,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 (R u53 Z3123 53) 57),Z7126,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4114 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1612 32),(R Z5050 u15 15),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2442 111),(R Z5867 u124 124),(R u111 Z2442 111),(R u111 Z2442 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3417,Z7440,(R u68 Z172 68)⟩,⟨(R u86 Z1116 86),Z4413,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6254,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z3671,Z7639,(R u65 Z418 65)⟩,⟨Z1312,Z4620,Z1312,Z1312⟩,⟨Z2010,Z5553,Z2010,Z2010⟩,⟨(R u53 Z2754 53),Z6526,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3837,Z7787,(R u78 Z629 78)⟩,⟨(R Z1441 u96 96),(R Z4944 u15 15),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 Z2221 111),(R Z5722 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2920 57),(R Z6855 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3207,(R Z7166 u64 64),(R u65 Z26 65)⟩,⟨Z917,Z4293,Z917,Z917⟩,⟨(R u65 Z1698 65),Z5328,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2491 112),Z5985,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3488,(R Z7473 u64 64),(R u65 Z218 65)⟩,⟨(R u23 Z1141 23),Z4493,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u117 Z1903 117),Z5453,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6342,Z2680,Z2680⟩⟩,⟨⟨(R Z514 u15 15),Z3713,(R Z7677 u64 64),(R Z514 u15 15)⟩,⟨Z1337,Z4648,Z1337,Z1337⟩,⟨(R Z2055 u48 48),Z5576,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2806,(R Z6567 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z687 78),Z3876,(R Z7817 u64 64),(R u78 Z687 78)⟩,⟨Z1473,(R Z4965 u15 15),Z1473,Z1473⟩,⟨(R u42 Z2256 42),Z5748,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2939 121),(R Z6931 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u112 Z3304 112),(R Z7256 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),Z4312,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6054,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z328 u87 87),Z3563,(R Z7530 u64 64),(R Z328 u87 87)⟩,⟨(R u32 Z1202 32),Z4523,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1938,Z5484,Z1938,Z1938⟩,⟨(R Z2716 u124 124),Z6425,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z546,Z3749,Z7701,Z546⟩,⟨Z1368,(R Z4697 u124 124),Z1368,Z1368⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5672,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2846 117),Z6654,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z3962 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1532 78),(R Z4998 u15 15),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u111 Z2336 111),(R Z5811 u124 124),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6986,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3355,(R Z7394 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),Z4367,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R Z5394 u124 124),Z1815,Z1815⟩,⟨Z2602,Z6138,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z361 68),Z3603,Z7580,(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),Z4592,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1975,Z5523,Z1975,Z1975⟩,⟨(R u53 Z2736 53),(R Z6489 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3797,(R Z7740 u64 64),(R u68 Z586 68)⟩,⟨Z1393,(R Z4722 u124 124),Z1393,Z1393⟩,⟨(R u42 Z2152 42),Z5696,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2901,Z6725,Z2901,Z2901⟩⟩,⟨⟨(R u111 Z750 111),(R Z4087 u15 15),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u23 Z1564 23),(R (R Z5026 u15 15) u124 124),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5833,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R u121 Z3036 121),Z7078,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3149 117) 121),Z7131,(R u1 Z12 1)⟩,⟨Z879,(R Z4119 u15 15),Z879,Z879⟩,⟨(R u32 Z1620 32),(R (R Z5054 u15 15) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2447 111),Z5871,(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3424,Z7447,(R u1 Z176 1)⟩,⟨(R u86 Z1123 86),Z4417,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u68 Z1860 68),Z5427,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6298,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),Z3677,Z7644,(R u65 Z427 65)⟩,⟨Z1322,Z4630,Z1322,Z1322⟩,⟨(R u111 Z2021 111),Z5557,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2759 53),Z6533,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3854,(R Z7796 u64 64),(R u78 Z634 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z4949 u15 15) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2225,Z5727,Z2225,Z2225⟩,⟨(R u57 Z2927 57),(R Z6873 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3232 u47 47) u64 64),Z7196,(R u65 Z30 65)⟩,⟨Z941,Z4300,Z941,Z941⟩,⟨Z1712,Z5334,Z1712,Z1712⟩,⟨(R u112 Z2495 112),Z5998,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3495,(R Z7482 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u23 Z1150 23),(R Z4502 u124 124),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u117 Z1911 117),(R Z5461 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2689,Z6370,Z2689,Z2689⟩⟩,⟨⟨(R Z519 u15 15),Z3719,(R Z7684 u64 64),(R Z519 u15 15)⟩,⟨Z1341,Z4680,Z1341,Z1341⟩,⟨(R u112 Z2064 112),(R Z5581 u124 124),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6578,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3880,(R Z7832 u64 64),(R u78 Z691 78)⟩,⟨Z1495,(R Z4971 u15 15),Z1495,Z1495⟩,⟨(R u112 Z2275 112),Z5752,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z2944 121),Z6940,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3319,Z7278,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z4328,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1779,Z5367,Z1779,Z1779⟩,⟨Z2572,Z6074,Z2572,Z2572⟩⟩,⟨⟨(R Z333 u87 87),Z3570,Z7540,(R Z333 u87 87)⟩,⟨Z1235,Z4536,Z1235,Z1235⟩,⟨Z1947,Z5495,Z1947,Z1947⟩,⟨(R u53 Z2722 53),Z6450,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3776,Z7708,(R u4 Z555 4)⟩,⟨Z1374,Z4702,Z1374,Z1374⟩,⟨(R u121 Z2121 121),(R Z5677 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2875,(R Z6669 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z737,(R Z4058 u15 15),Z737,Z737⟩,⟨(R u78 Z1536 78),(R Z5003 u15 15),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u42 Z2354 42),(R Z5815 u124 124),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7015 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3373,Z7418,(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z4378,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z5404,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2609,(R Z6166 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z372 68),Z3619,(R Z7604 u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z4604,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1984,Z5528,Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z6493,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3803,(R Z7753 u64 64),(R u68 Z592 68)⟩,⟨Z1398,(R Z4726 u124 124),Z1398,Z1398⟩,⟨(R u42 Z2160 42),Z5700,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2905,(R Z6747 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4091 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1591,(R Z5031 u15 15),Z1591,Z1591⟩,⟨(R u112 (R u111 Z2430 111) 112),Z5837,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨(R u121 Z3040 121),Z7093,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3180 u64 64),(R Z7136 u64 64),(R u1 Z16 1)⟩,⟨Z892,Z4258,Z892,Z892⟩,⟨(R (R u32 Z1630 32) u64 64),Z5316,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u112 (R u111 Z2483 111) 112),(R Z5950 u64 64),(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩⟩,⟨⟨(R u1 Z187 1),Z3441,Z7454,(R u1 Z187 1)⟩,⟨(R u86 Z1127 86),Z4472,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1865,Z5443,Z1865,Z1865⟩,⟨Z2667,Z6309,Z2667,Z2667⟩⟩,⟨⟨Z436,Z3689,Z7654,Z436⟩,⟨Z1328,(R Z4637 u124 124),Z1328,Z1328⟩,⟨Z2036,Z5562,Z2036,Z2036⟩,⟨(R u117 Z2782 117),Z6545,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3861,Z7803,(R u78 Z679 78)⟩,⟨Z1453,(R Z4954 u15 15),Z1453,Z1453⟩,⟨(R u111 Z2234 111),Z5731,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2931 121),Z6897,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3237 u47 47),Z7233,(R u65 Z34 65)⟩,⟨(R Z966 u87 87),(R Z4304 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1735,Z5338,Z1735,Z1735⟩,⟨(R u112 Z2499 112),Z6014,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3503,Z7490,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u23 Z1154 23),Z4508,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1919,Z5475,Z1919,Z1919⟩,⟨Z2693,Z6386,Z2693,Z2693⟩⟩,⟨⟨Z531,Z3729,Z7691,Z531⟩,⟨Z1347,(R Z4684 u124 124),Z1347,Z1347⟩,⟨(R u112 Z2070 112),(R Z5585 u124 124),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u53 Z2820 53),Z6610,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3884,Z7838,(R u78 Z695 78)⟩,⟨Z1499,(R (R Z4976 u15 15) u124 124),Z1499,Z1499⟩,⟨Z2304,Z5794,Z2304,Z2304⟩,⟨(R u57 Z2948 57),(R Z6958 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3327,(R Z7342 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4346,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,Z5382,Z1789,Z1789⟩,⟨Z2579,Z6086,Z2579,Z2579⟩⟩,⟨⟨(R u4 Z340 4),Z3579,(R Z7556 u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1251 57),(R Z4542 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1961,Z5501,Z1961,Z1961⟩,⟨(R u53 Z2726 53),Z6462,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3784,Z7723,(R u4 Z563 4)⟩,⟨Z1381,Z4706,Z1381,Z1381⟩,⟨(R u121 Z2128 121),Z5682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),(R Z6685 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z742,(R Z4073 u15 15),Z742,Z742⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5008 u15 15),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u112 Z2376 112),(R Z5825 u124 124),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u57 Z3002 57),(R Z7033 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3380,Z7428,(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z4390,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z5408,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z6202,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z379 68),Z3635,(R Z7622 u64 64),(R u68 Z379 68)⟩,⟨Z1296,(R Z4610 u124 124),Z1296,Z1296⟩,⟨(R Z2001 u47 47),Z5534,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2745 117),Z6509,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z619,Z3823,(R Z7762 u64 64),Z619⟩,⟨(R u32 Z1405 32),Z4730,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨Z2909,Z6800,Z2909,Z2909⟩⟩,⟨⟨Z811,(R Z4105 u15 15),Z811,Z811⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5035 u15 15),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z5858,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3072,Z7114,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3184 u64 64),(R Z7151 u64 64),(R u65 Z22 65)⟩,⟨(R u86 Z901 86),Z4280,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u1 Z1663 1),Z5322,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z5966,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3470,(R Z7460 u64 64),(R u65 Z206 65)⟩,⟨(R u23 Z1134 23),Z4482,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u53 Z1885 53),Z5449,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2675,Z6322,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z472 78),Z3696,(R Z7659 u64 64),(R u78 Z472 78)⟩,⟨Z1333,Z4644,Z1333,Z1333⟩,⟨(R Z2051 u48 48),Z5572,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6553,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3868,Z7810,(R u78 Z683 78)⟩,⟨Z1469,(R Z4960 u15 15),Z1469,Z1469⟩,⟨(R u42 Z2244 42),(R Z5744 u124 124),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u121 Z2935 121),Z6906,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3259,Z7242,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4308,Z970,Z970⟩,⟨Z1761,Z5357,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6030,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3538,(R Z7511 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u23 Z1189 23),Z4512,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z1928,Z5479,Z1928,Z1928⟩,⟨Z2705,Z6406,Z2705,Z2705⟩⟩,⟨⟨Z541,Z3737,(R Z7696 u64 64),Z541⟩,⟨Z1363,Z4690,Z1363,Z1363⟩,⟨Z2079,Z5659,Z2079,Z2079⟩,⟨(R u117 Z2834 117),Z6634,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3930,(R Z7845 u64 64),(R u78 Z699 78)⟩,⟨Z1507,(R Z4993 u15 15),Z1507,Z1507⟩,⟨Z2320,Z5805,Z2320,Z2320⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6976,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3341,(R Z7369 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z4358 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,Z5389,Z1805,Z1805⟩,⟨Z2585,Z6102,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z347 4),Z3591,Z7573,(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),Z4551,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1971,(R Z5506 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2731 53),Z6478,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3791,Z7733,(R u68 Z577 68)⟩,⟨Z1389,Z4716,Z1389,Z1389⟩,⟨(R u42 Z2140 42),Z5686,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2891,(R Z6698 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u111 Z746 111),(R Z4078 u15 15),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1557 32),(R Z5021 u15 15),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2383 78),(R Z5829 u124 124),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z3012 57),Z7071,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3386,Z7435,(R u68 Z168 68)⟩,⟨(R u86 Z1105 86),Z4406,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u4 Z1837 4),Z5413,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z6226,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z395 1),Z3642,(R Z7632 u64 64),(R u1 Z395 1)⟩,⟨Z1305,Z4615,Z1305,Z1305⟩,⟨(R u111 Z2005 111),(R Z5539 u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2750 117),Z6515,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3829,Z7772,(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1413 32),(R Z4938 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2215 u47 47),Z5717,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2916 57),(R Z6838 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4110 u15 15) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5046 u15 15),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u111 Z2438 111),Z5862,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R Z3078 u64 64),Z7120,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3136 117) 121),(R Z7127 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R Z4115 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1614 32),(R (R Z5051 u15 15) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2444 111),Z5868,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3418,Z7442,(R u68 Z173 68)⟩,⟨(R u86 Z1117 86),Z4414,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u68 Z1854 68),Z5419,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,Z6262,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),Z3672,Z7641,(R u65 Z421 65)⟩,⟨Z1313,Z4626,Z1313,Z1313⟩,⟨(R u111 Z2012 111),Z5554,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2755 53),(R Z6529 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3839,(R Z7790 u64 64),(R u78 Z631 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z4946 u15 15),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u111 Z2222 111),Z5723,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2921 57),Z6859,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3208,Z7168,(R u65 Z27 65)⟩,⟨(R u23 Z922 23),Z4294,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u65 Z1700 65),Z5329,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2492 112),Z5986,(R u112 Z2492 112),(R u112 Z2492 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3489,(R Z7478 u64 64),(R u65 Z219 65)⟩,⟨(R u23 Z1143 23),Z4496,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R u117 Z1905 117),Z5456,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2681,(R Z6346 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z515 u15 15),Z3715,Z7678,(R Z515 u15 15)⟩,⟨Z1338,Z4673,Z1338,Z1338⟩,⟨(R Z2056 u48 48),(R Z5578 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2807 53),(R Z6568 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3877,(R Z7822 u64 64),(R u78 Z688 78)⟩,⟨Z1476,(R Z4967 u15 15),Z1476,Z1476⟩,⟨(R u42 Z2258 42),Z5749,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2941 121),Z6934,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3312 u96 96) u124 124),(R Z7264 u64 64),Z88⟩,⟨(R u4 Z982 4),Z4314,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,Z5362,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6058,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z329,Z3566,Z7533,Z329⟩,⟨(R u86 Z1221 86),Z4524,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z1939,(R Z5485 u124 124),Z1939,Z1939⟩,⟨(R Z2717 u124 124),Z6430,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3756,Z7703,(R u4 Z548 4)⟩,⟨Z1370,(R Z4698 u124 124),Z1370,Z1370⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5674,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2857 u87 87),Z6657,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u78 Z704 78),(R Z3963 u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1533,(R (R Z4999 u15 15) u124 124),Z1533,Z1533⟩,⟨Z2346,Z5812,Z2346,Z2346⟩,⟨(R u121 Z2977 121),(R Z6991 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3357,(R Z7397 u64 64),(R u4 Z157 4)⟩,⟨Z1023,Z4368,Z1023,Z1023⟩,⟨Z1816,Z5395,Z1816,Z1816⟩,⟨Z2606,Z6145,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z365 68),Z3613,Z7586,(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),Z4598,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1976,Z5524,Z1976,Z1976⟩,⟨(R u117 Z2737 117),(R Z6490 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3799,Z7743,(R u68 Z587 68)⟩,⟨Z1394,(R Z4723 u124 124),Z1394,Z1394⟩,⟨(R u42 Z2154 42),Z5697,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2902,(R Z6730 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u111 Z751 111),(R Z4088 u15 15),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1566,(R Z5027 u15 15),Z1566,Z1566⟩,⟨(R u78 Z2394 78),Z5834,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 Z3037 121),Z7080,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3158,Z7132,(R u1 Z13 1)⟩,⟨(R Z885 u22 22),(R Z4120 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u32 Z1623 32),(R (R Z5055 u15 15) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2453 111),(R Z5872 u124 124),(R u111 Z2453 111),(R u111 Z2453 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3425,Z7449,(R u1 Z180 1)⟩,⟨(R u86 Z1124 86),Z4418,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u68 Z1862 68),(R Z5428 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,Z6302,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z3682,Z7648,(R u65 Z428 65)⟩,⟨Z1325,Z4632,Z1325,Z1325⟩,⟨Z2026,Z5558,Z2026,Z2026⟩,⟨(R u53 Z2761 53),Z6537,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3858,Z7797,(R u78 Z635 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4950 u15 15),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2228 111),Z5728,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2928 57),(R Z6880 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3233 u64 64),(R Z7201 u64 64),(R u65 Z31 65)⟩,⟨Z952,(R Z4301 u124 124),Z952,Z952⟩,⟨(R u42 Z1720 42),Z5335,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u112 Z2496 112),Z6002,(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3496,Z7484,(R Z250 u14 14)⟩,⟨(R u23 Z1151 23),(R Z4503 u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u117 Z1913 117),Z5462,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,Z6377,Z2690,Z2690⟩⟩,⟨⟨Z522,Z3721,(R Z7687 u64 64),Z522⟩,⟨Z1342,(R Z4681 u124 124),Z1342,Z1342⟩,⟨Z2066,Z5582,Z2066,Z2066⟩,⟨(R u53 Z2817 53),(R Z6597 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3881,Z7833,(R u78 Z692 78)⟩,⟨Z1496,(R Z4973 u15 15),Z1496,Z1496⟩,⟨(R (R Z2292 u106 106) u124 124),Z5790,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2945 121),(R Z6945 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3321,(R Z7282 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z4336,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,(R Z5370 u124 124),Z1782,Z1782⟩,⟨Z2573,Z6077,Z2573,Z2573⟩⟩,⟨⟨Z334,Z3574,Z7550,Z334⟩,⟨(R u57 Z1239 57),Z4538,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1948,(R Z5496 u124 124),Z1948,Z1948⟩,⟨(R u53 Z2723 53),Z6453,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3778,(R Z7711 u64 64),(R u4 Z557 4)⟩,⟨Z1375,Z4703,Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z5678,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,(R Z6670 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u111 Z738 111),(R Z4060 u15 15),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5004 u15 15),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2356,Z5816,Z2356,Z2356⟩,⟨Z2999,(R Z7021 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3375,(R Z7422 u64 64),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4380,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1825 4),(R Z5405 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,Z6174,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z373 68),Z3620,(R Z7611 u64 64),(R u68 Z373 68)⟩,⟨Z1288,Z4606,Z1288,Z1288⟩,⟨Z1990,(R Z5529 u124 124),Z1990,Z1990⟩,⟨(R u117 Z2742 117),Z6494,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z595,Z3805,Z7757,Z595⟩,⟨(R u32 Z1399 32),(R Z4727 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u42 Z2161 42),Z5701,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2906,Z6787,Z2906,Z2906⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4092 u15 15),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1592,(R Z5032 u15 15),Z1592,Z1592⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z5854 u124 124),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨(R u121 Z3041 121),Z7101,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3181 u64 64),Z7141,(R u1 Z18 1)⟩,⟨(R u86 Z895 86),Z4266,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5318,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z5954,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩⟩,⟨⟨(R u1 Z192 1),Z3445,Z7455,(R u1 Z192 1)⟩,⟨(R u86 Z1128 86),Z4479,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1871,Z5445,Z1871,Z1871⟩,⟨Z2668,Z6310,Z2668,Z2668⟩⟩,⟨⟨Z440,Z3690,Z7655,Z440⟩,⟨Z1329,(R Z4638 u124 124),Z1329,Z1329⟩,⟨Z2040,(R Z5563 u124 124),Z2040,Z2040⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6546,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3862,Z7804,(R u78 Z680 78)⟩,⟨Z1455,(R Z4955 u15 15),Z1455,Z1455⟩,⟨Z2235,(R Z5740 u124 124),Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R Z6900 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u111 Z3247 111),(R Z7237 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,Z4305,Z967,Z967⟩,⟨Z1741,Z5339,Z1741,Z1741⟩,⟨(R u112 Z2500 112),Z6022,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3505,Z7495,(R u78 Z263 78)⟩,⟨(R u23 Z1155 23),Z4509,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨Z2698,Z6394,Z2698,Z2698⟩⟩,⟨⟨Z535,Z3732,Z7692,Z535⟩,⟨Z1349,Z4685,Z1349,Z1349⟩,⟨(R u112 Z2071 112),Z5586,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6614,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3885,(R Z7839 u64 64),(R u78 Z696 78)⟩,⟨Z1500,(R Z4977 u15 15),Z1500,Z1500⟩,⟨(R Z2316 u47 47),Z5795,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6964,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3331,Z7344,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z4348,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z5384,Z1799,Z1799⟩,⟨Z2581,Z6094,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z341 4),Z3585,(R Z7563 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R Z4544 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1962,(R Z5503 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2727 53),Z6470,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3786,(R Z7726 u64 64),(R u4 Z564 4)⟩,⟨Z1384,Z4707,Z1384,Z1384⟩,⟨(R Z2131 u106 106),Z5683,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2884 u64 64),(R Z6686 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z743,(R Z4075 u15 15),Z743,Z743⟩,⟨Z1553,(R (R Z5009 u15 15) u124 124),Z1553,Z1553⟩,⟨(R u112 Z2377 112),Z5826,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u57 Z3003 57),(R Z7036 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3382,Z7429,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),Z4392,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R Z5409 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6210,Z2634,Z2634⟩⟩,⟨⟨Z387,Z3637,Z7625,Z387⟩,⟨Z1299,(R Z4612 u124 124),Z1299,Z1299⟩,⟨(R Z2002 u47 47),Z5536,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2747 117),Z6510,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3826,Z7764,(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),Z4731,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2210 u47 47),(R Z5705 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2910,(R Z6805 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z814 1),(R Z4107 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5042 u15 15),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z5859,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨(R Z3073 u64 64),(R Z7117 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3197,(R Z7157 u64 64),(R u65 Z23 65)⟩,⟨(R u86 Z903 86),Z4282,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u65 Z1689 65),Z5323,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z5970,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3471,Z7464,(R u65 Z212 65)⟩,⟨(R u23 Z1135 23),Z4483,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u53 Z1888 53),Z5450,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2677,Z6326,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z478 78),Z3707,Z7663,(R u78 Z478 78)⟩,⟨Z1334,Z4645,Z1334,Z1334⟩,⟨(R Z2052 u48 48),Z5573,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2787 117),Z6561,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3873,(R Z7811 u64 64),(R u78 Z684 78)⟩,⟨Z1470,(R Z4962 u15 15),Z1470,Z1470⟩,⟨(R u42 Z2245 42),Z5745,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2936 121),Z6910,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3292,Z7243,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z4309,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u106 106),Z5358,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u23 Z291 23),Z3540,Z7516,(R u23 Z291 23)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z4520,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1935,Z5480,Z1935,Z1935⟩,⟨(R Z2713 u124 124),Z6409,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z543,Z3738,Z7698,Z543⟩,⟨Z1364,Z4692,Z1364,Z1364⟩,⟨Z2083,(R Z5660 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2835 117),Z6638,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3950,(R Z7848 u64 64),(R u78 Z700 78)⟩,⟨(R u32 Z1513 32),(R Z4994 u15 15),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2321 u47 47),Z5806,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z2953 57),Z6978,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3351,(R Z7382 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z4360 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,Z5391,Z1808,Z1808⟩,⟨Z2598,Z6110,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z351 4),Z3593,Z7574,(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z4552,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1972,(R Z5507 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2732 53),Z6479,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3792,Z7735,(R u68 Z580 68)⟩,⟨Z1390,Z4718,Z1390,Z1390⟩,⟨(R u42 Z2147 42),Z5693,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2894,(R Z6700 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u111 Z747 111),(R Z4079 u15 15),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5023 u15 15),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u78 Z2384 78),Z5830,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z3013 57),Z7075,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3412,Z7437,(R u68 Z169 68)⟩,⟨(R u86 Z1113 86),(R Z4409 u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u4 Z1838 4),Z5414,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z6234,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3647,Z7634,(R u1 Z398 1)⟩,⟨Z1309,Z4616,Z1309,Z1309⟩,⟨Z2007,Z5540,Z2007,Z2007⟩,⟨(R u117 Z2751 117),Z6517,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3830,(R Z7775 u64 64),(R u78 Z626 78)⟩,⟨Z1418,(R Z4940 u15 15),Z1418,Z1418⟩,⟨(R u111 Z2216 111),Z5719,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2917 57),Z6839,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4111 u15 15) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),(R Z5047 u15 15),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2439 111),Z5864,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7122,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41916 ok41916)
