import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25777 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1089620) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 1135030262003892320) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 90169885884436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1657386792662171728)) (node (node (lf 9597722763) (lf 139651668041804) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 1144031964773924910) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 7010510435711887654948) (lf 48934106587207) (lf 48934106587207)) (lf 136905775325369)) (node (node (lf 14161207443) (lf 125356003328046) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021045) (lf 1144037464479629390) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553499295948) (lf 12617236540) (lf 138553499295948) (lf 138553499295948)) (lf 3211553)) (node (node (lf 855771900802187414) (lf 17047486560) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5436416071) (lf 15235416144) (lf 5436416071) (lf 5436416071)) (lf 16711983305) (lf 3277151))) (node (node (node (lf 1597579) (lf 2080903) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 1008901980485435436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 114359142055956) (lf 62128917192783) (lf 62128917192783)) (lf 2007251)) (node (node (lf 79174300680324) (lf 139653278654564) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857884217955877012) (lf 8855446060660679245876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 96768163708966) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 139104127525053)) (node (node (lf 118208171532435) (lf 17047126068) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819341489) (lf 1144039664710877280) (lf 12819341489) (lf 12819341489)) (node (lf 123709890961617) (lf 120960238452816) (lf 123709890961617) (lf 123709890961617)) (lf 3473717)) (node (node (lf 15100813457) (lf 95668115193900) (lf 15100813457) (lf 15100813457)) (node (lf 5302231115) (lf 87970325725196) (lf 5302231115) (lf 5302231115)) (lf 109412288176133264657432618) (lf 3359083))) (node (node (node (lf 581639) (lf 126450682658823) (lf 581639) (lf 581639)) (node (lf 131404458745999) (lf 1135019264605519916) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 101165136543766) (lf 132506252353741) (lf 132506252353741)) (lf 8389566517)) (node (node (lf 1187857) (lf 12483543098) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 1080966172667183162) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297449857048) (lf 7010591507102250238000) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3178761)) (node (node (lf 10268893333) (lf 125358016593996) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 1022408384944848918) (lf 13356277955) (lf 13356277955)) (lf 1876069) (lf 3342661)) (node (node (lf 125906229436579) (lf 139650057617460) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132727140365) (lf 9396011020) (lf 51132727140365) (lf 51132727140365)) (lf 7584194605) (lf 3375481))) (node (node (node (lf 1646727) (lf 139649654775854) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 7896044228741662457902) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 104463939911706) (lf 1728707) (lf 1728707)) (lf 974951)) (node (node (lf 11879456909) (lf 13825065004) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559963) (lf 9298086866831360507980) (lf 105016045559963) (lf 105016045559963)) (node (lf 14765670602) (lf 7674701319752812838968) (lf 14765670602) (lf 14765670602)) (lf 3178773)) (node (node (lf 12550660251) (lf 16107044948) (lf 12550660251) (lf 12550660251)) (node (lf 1026930679425286276) (lf 1022420481854636088) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911047) (lf 3342673)) (node (node (lf 3288670247) (lf 1117005967889727566) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 103363622961166) (lf 130305886822541) (lf 130305886822541)) (lf 7584210991) (lf 1294469)))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 12550791339) (lf 139653413060710) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 8117360107336654782484) (lf 113813078204559) (lf 113813078204559)) (lf 16175194289)) (node (node (lf 10403045515) (lf 125353251864660) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740197) (lf 8855473078959908634670) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641470487) (lf 7010591500505180471332) (lf 52232641470487) (lf 52232641470487)) (lf 16711884985)) (node (node (lf 10182836929063844724740) (lf 138550143057966) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228341807) (lf 1035953265466703956) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 108864402407486) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 5903597691702104670220) (lf 5973352521) (lf 5973352521)) (lf 1117024664420122824) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 123155906617440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 927840484519739436) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 84672461881366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603)) (node (node (lf 1171471) (lf 139653412855910) (lf 1171471) (lf 1171471)) (node (lf 4228325415) (lf 1144052855897817140) (lf 4228325415) (lf 4228325415)) (node (lf 1108004270018969750) (lf 101166210285606) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 139104060407996)) (node (node (lf 963857191877664902) (lf 117660227125306) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819243169) (lf 1144040764490956900) (lf 12819243169) (lf 12819243169)) (node (lf 123709823844560) (lf 14764720220) (lf 123709823844560) (lf 123709823844560)) (lf 3277113)) (node (node (lf 11208532131) (lf 123155906297900) (lf 11208532131) (lf 11208532131)) (node (lf 1679563) (lf 6936723446222775697420) (lf 1679563) (lf 1679563)) (lf 1941675) (lf 3285391))) (node (node (node (lf 1630343) (lf 17046741036) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 126450682986540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 7674701301061115166742) (lf 132506252353681) (lf 132506252353681)) (lf 16980582645)) (node (node (lf 5435957263) (lf 14362591318) (lf 5435957263) (lf 5435957263)) (node (lf 136901614280857) (lf 1144031965579231290) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043081) (lf 104465416306736) (lf 136903762043081) (lf 136903762043081)) (lf 3293449)) (node (node (lf 10805780629) (lf 138552156323916) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 15235022880) (lf 14161600707) (lf 14161600707)) (lf 13134604253569890156580) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 1135009371282964538) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947084) (lf 7305586271203111387150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389501005) (lf 3473785))) (node (node (node (lf 1646725) (lf 1035926879268028468) (lf 1646725) (lf 1646725)) (node (lf 417811) (lf 918829987132964910) (lf 417811) (lf 417811)) (node (lf 51132995625029) (lf 91270202834976) (lf 51132995625029) (lf 51132995625029)) (lf 16712130775)) (node (node (lf 14027202705) (lf 15301640236) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221098) (lf 1035940071327039564) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14094516378) (lf 107764488110136) (lf 14094516378) (lf 14094516378)) (lf 3326229)) (node (node (lf 88521357615255) (lf 123159664394326) (lf 88521357615255) (lf 88521357615255)) (node (lf 56630687948871) (lf 1022424880169648188) (lf 56630687948871) (lf 56630687948871)) (lf 9076870067985174806694) (lf 3473749)) (node (node (lf 3825606697) (lf 125354929586260) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 114358739402766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175194343) (lf 1089580)))) (node (node (node (node (lf 1138821) (lf 15436144742) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 1135043456143425656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071971074416656526) (lf 7674692292762348781588) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 958547)) (node (node (lf 13624369291) (lf 1135024762163740677) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447573) (lf 1144052855495163950) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 7305766427282834440228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072701)) (node (node (lf 83572884127876) (lf 113261777895476) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819226783) (lf 139654083772500) (lf 12819226783) (lf 12819226783)) (node (lf 53332690018385) (lf 12751454270) (lf 53332690018385) (lf 53332690018385)) (lf 3522861)) (node (node (lf 158336117121040) (lf 138553901154406) (lf 158336117121040) (lf 158336117121040)) (node (lf 1646791) (lf 6051198665889813790732) (lf 1646791) (lf 1646791)) (lf 1117024664419893416) (lf 3424613))) (node (node (node (lf 565253) (lf 95666437472300) (lf 565253) (lf 565253)) (node (lf 91277957943849737030778894) (lf 927843783054671916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 7010501420816051503126) (lf 123709085573325) (lf 123709085573325)) (lf 1108019663920054450)) (node (node (lf 96217938927759) (lf 1135043454465704056) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437512784544570687526) (lf 8265060181606887161914) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 66526426882133) (lf 7674701309857208188966) (lf 66526426882133) (lf 66526426882133)) (lf 17114775742)) (node (node (lf 3825410071) (lf 131953878499386) (lf 3825410071) (lf 3825410071)) (node (lf 12416589985) (lf 1144052859924349040) (lf 12416589985) (lf 12416589985)) (lf 123709555343520) (lf 3440955)) (node (node (lf 12013854883) (lf 95668115505198) (lf 12013854883) (lf 12013854883)) (node (lf 13893197963) (lf 7010591487311040937996) (lf 13893197963) (lf 13893197963)) (lf 1859787) (lf 3457393))) (node (node (node (lf 335889) (lf 95666437783598) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 139653412601900) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906966672) (lf 120956346138646) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980549813)) (node (node (lf 3288604689) (lf 16107421808) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 1144039662160740410) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 118759067680816) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3244301)) (node (node (lf 14563942553) (lf 126457662455886) (lf 14563942553) (lf 14563942553)) (node (lf 46734412161093) (lf 792724802137096230) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3457357)) (node (node (lf 127005338427555) (lf 1008918477321011276) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 87970459942926) (lf 112713566560397) (lf 112713566560397)) (lf 16980517101) (lf 3391869))) (node (node (node (lf 1384601) (lf 139650057412660) (lf 1384601) (lf 1384601)) (node (lf 12550824099) (lf 927837186387722286) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076821) (lf 103364830920736) (lf 51133264076821) (lf 51133264076821)) (lf 2039929)) (node (node (lf 1812111379) (lf 16912449580) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 1144039663368699980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057741) (lf 12348801080) (lf 68725987057741) (lf 68725987057741)) (lf 3277079)) (node (node (lf 105014166282391) (lf 136353804124246) (lf 105014166282391) (lf 105014166282391)) (node (lf 127008023109831) (lf 12617277500) (lf 127008023109831) (lf 127008023109831)) (lf 16712081639) (lf 3490135)) (node (node (lf 1384615) (lf 138549069316180) (lf 1384615) (lf 1384615)) (node (lf 1695823) (lf 5903633724897170210836) (lf 1695823) (lf 1695823)) (lf 17114718439) (lf 12080685108)))) (node (node (node (node (lf 1204359) (lf 16912449541) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 918829986595848236) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 7674701299961603538964) (lf 53331750412365) (lf 53331750412365)) (lf 679987)) (node (node (lf 9887797105876965343236) (lf 1117018060839911524) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936804533563976614036) (lf 8486421107193269551156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7674728330355460833316) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050138345532)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 9298194958719975735382) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332555800609) (lf 13154107460) (lf 53332555800609) (lf 53332555800609)) (lf 3457327)) (node (node (lf 10805829777) (lf 17047617648) (lf 10805829777) (lf 10805829777)) (node (lf 14564335817) (lf 6493947545257412608012) (lf 14564335817) (lf 14564335817)) (lf 892971) (lf 3408231))) (node (node (node (lf 1613957) (lf 113254932512775) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 1135009369000722476) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573265) (lf 8117360108436166410262) (lf 123709085573265) (lf 123709085573265)) (lf 8121131093)) (node (node (lf 6420178585566483398790) (lf 139654889267324) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 8855364999165921312826) (lf 8120639541) (lf 8120639541)) (node (lf 53332287332377) (lf 114360350015526) (lf 53332287332377) (lf 53332287332377)) (lf 3416479)) (node (node (lf 5972893717) (lf 113263388508236) (lf 5972893717) (lf 5972893717)) (node (lf 104465954111648) (lf 15234875406) (lf 104465954111648) (lf 104465954111648)) (lf 1876195) (lf 3547567)) (node (node (lf 55528894308389) (lf 837768497341087796) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 104463000387596) (lf 44535388921869) (lf 44535388921869)) (lf 1941613) (lf 3424627))) (node (node (node (lf 1106053) (lf 1116988374025961518) (lf 1106053) (lf 1106053)) (node (lf 16174686383) (lf 8264952088618760306734) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 91269800181786) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 10805715087) (lf 11677319212) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550600218) (lf 927853679062138956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 7969840217733447778360) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3211535)) (node (node (lf 155032951603210) (lf 17047339086) (lf 155032951603210) (lf 155032951603210)) (node (lf 97926681115941660810297348) (lf 15235072038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13208400242012121219110) (lf 3178833)) (node (node (lf 1035923583082487942) (lf 139651668230220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960662733) (lf 8117360104038119899150) (lf 130306960662733) (lf 130306960662733)) (lf 16980484301) (lf 3506557))) (node (node (node (lf 1138699) (lf 1135009369605242938) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 1026916379263664174) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 118757993938976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466033208)) (node (node (lf 12013707411) (lf 112161863598126) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 1144052857508429900) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305037) (lf 108864268189756) (lf 15101305037) (lf 15101305037)) (lf 3195163)) (node (node (lf 105014032031887) (lf 126458870415456) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466157489772093574) (lf 13154148420) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16711999657) (lf 3277145)) (node (node (lf 12416589993) (lf 1026943870946803808) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784527) (lf 6789122476433113088020) (lf 52232238784527) (lf 52232238784527)) (lf 17114718383) (lf 12483354682))))) (node (node (node (node (node (lf 155653) (lf 14362402902) (lf 155653) (lf 155653)) (node (lf 3959791659) (lf 139653010407520) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 6936723450620822208532) (lf 114912858300559) (lf 114912858300559)) (lf 1657386792662171696)) (node (node (lf 10403029131) (lf 1135020364117164037) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 8486511175887282241582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 91270471270436) (lf 52232775721031) (lf 52232775721031)) (lf 16712114393)) (node (node (lf 12013756563) (lf 126455514972206) (lf 12013756563) (lf 12013756563)) (node (lf 16980091061) (lf 9298239990318203011150) (lf 16980091061) (lf 16980091061)) (node (lf 53332690001999) (lf 7969876249829001691198) (lf 53332690001999) (lf 53332690001999)) (lf 3244321)) (node (node (lf 855771900802187406) (lf 126459138850916) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5973286983) (lf 14496325720) (lf 5973286983) (lf 5973286983)) (lf 16711983273) (lf 3318163))) (node (node (node (lf 1335443) (lf 10604290092) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 1080959575597105196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 118757188632596) (lf 53331750395977) (lf 53331750395977)) (lf 2007219)) (node (node (lf 918813498284261508) (lf 1080990363332509798) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 1144037462734798900) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 6936804525309719674918) (lf 972895731106496662) (lf 972895731106496662)) (lf 139104597410012)) (node (node (lf 711652314142883974) (lf 112162668904506) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819341473) (lf 1144040764222521440) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961569) (lf 13959413840) (lf 123709890961569) (lf 123709890961569)) (lf 3522869)) (node (node (lf 1008894837821472912) (lf 98966650126380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214667) (lf 7010501415318493364236) (lf 5302214667) (lf 5302214667)) (lf 1958125) (lf 3391851))) (node (node (node (lf 1171591) (lf 136348368306220) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 139651667558444) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 7674692293861860409366) (lf 123709085556881) (lf 123709085556881)) (lf 7852564565)) (node (node (lf 1140973581) (lf 13691502668) (lf 1140973581) (lf 1140973581)) (node (lf 12416622745) (lf 139650459664442) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 101166881374256) (lf 123709622509769) (lf 123709622509769)) (lf 3211529)) (node (node (lf 10805780631) (lf 126457528238156) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 1022420479572934678) (lf 13624713411) (lf 13624713411)) (lf 13134604257418382426180) (lf 3162439)) (node (node (lf 125906229469349) (lf 918836589168787514) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162573) (lf 7010429358823966933006) (lf 59928820162573) (lf 59928820162573)) (lf 8389501029) (lf 3408249))) (node (node (node (lf 1187973) (lf 837768495663366196) (lf 1187973) (lf 1187973)) (node (lf 434227) (lf 8412553062806469427246) (lf 434227) (lf 434227)) (node (lf 1728659) (lf 107762474844186) (lf 1728659) (lf 1728659)) (lf 974935)) (node (node (lf 14026940557) (lf 688172) (lf 14026940557) (lf 14026940557)) (node (lf 103916399648923) (lf 1144027568740614220) (lf 103916399648923) (lf 103916399648923)) (node (lf 14765670554) (lf 8117423177522647384120) (lf 14765670554) (lf 14765670554)) (lf 3195157)) (node (node (lf 12550627475) (lf 16643981396) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 12348842040) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577781927) (lf 3375445)) (node (node (lf 3825541159) (lf 1135020366399242318) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 104463134605326) (lf 130306960629901) (lf 130306960629901)) (lf 7449927759) (lf 1294343)))) (node (node (node (node (lf 548875) (lf 15301910628) (lf 548875) (lf 548875)) (node (lf 11745452171) (lf 1117024659587399792) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416656582) (lf 96766955749396) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16175177905)) (node (node (lf 11476787339) (lf 136348368306260) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 1144040760867078190) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 7674692301558441803812) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521802424)) (node (node (lf 10182981044251920580612) (lf 17047076910) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819325103) (lf 1080989262411497556) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051161) (lf 936853182406590526) (lf 53332690051161) (lf 53332690051161)) (lf 3309861)) (node (node (lf 158331889188880) (lf 17047519332) (lf 158331889188880) (lf 158331889188880)) (node (lf 13490512069) (lf 6493893502061884063756) (lf 13490512069) (lf 13490512069)) (lf 1117024664420122792) (lf 3514795))) (node (node (node (lf 106501) (lf 125354929856612) (lf 106501) (lf 106501)) (node (lf 34637904994319) (lf 98961684070444) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901283135817486237712) (lf 6789122477532624715798) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1859795)) (node (node (lf 9961448974183116652550) (lf 139653412601863) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4228325399) (lf 7600977394952135344186) (lf 4228325399) (lf 4228325399)) (node (lf 1108003719927611542) (lf 7231970444888118886438) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1139544861982818492)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (node (lf 12685090993) (lf 1144052859119042660) (lf 12685090993) (lf 12685090993)) (lf 1013430876934635680) (lf 3309881)) (node (node (lf 11476967587) (lf 136350046027820) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 7674638245168773726220) (lf 13758980235) (lf 13758980235)) (lf 1958115) (lf 3375473))) (node (node (node (lf 204807) (lf 810743599364210734) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 17046339628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966728) (lf 8117423158830949711894) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16712114405)) (node (node (lf 2214731789) (lf 15033679968) (lf 2214731789) (lf 2214731789)) (node (lf 16711622825) (lf 8855446063959214129210) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 107763951239216) (lf 136903762043033) (lf 136903762043033)) (lf 3326217)) (node (node (lf 12416393365) (lf 17047322700) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 1022420480512458788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 107598678076771388835266596) (lf 3342663)) (node (node (lf 1026919682161262724) (lf 139650460270650) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114897932) (lf 82472901722126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389500973) (lf 3187075))) (node (node (node (lf 1253521) (lf 1116991672560844852) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 7896125293534955274286) (lf 12550840499) (lf 12550840499)) (node (lf 51132995624981) (lf 7674638256163890004000) (lf 51132995624981) (lf 51132995624981)) (lf 17114783975)) (node (node (lf 7674638256168252850316) (lf 15435874348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855787295844221082) (lf 139651667624012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 114361557975096) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 88521357615247) (lf 125358687682646) (lf 88521357615247) (lf 88521357615247)) (node (lf 98530627489893313900199942) (lf 1022425979681292348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175128805) (lf 3490133)) (node (node (lf 11342766245) (lf 126454441230420) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 118756785979406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114734831) (lf 11678031918)))) (node (node (node (node (lf 1204357) (lf 16107217008) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 139654621020280) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074416623758) (lf 103364025614356) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 958515)) (node (node (lf 7453250302387237781643) (lf 139652338728967) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 7527109350565335220276) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 7674701308757696561188) (lf 119311441748167) (lf 119311441748167)) (lf 14020088513050675347548)) (node (node (lf 810731505810817156) (lf 12080283700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325167) (lf 1144037465016500310) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 114362363281476) (lf 53332690018337) (lf 53332690018337)) (lf 3359023)) (node (node (lf 1297089471455625232) (lf 17047535718) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399365) (lf 7010429357724455305228) (lf 14027399365) (lf 14027399365)) (lf 1117024664285675688) (lf 3457381))) (node (node (node (lf 1155205) (lf 98964972404780) (lf 1155205) (lf 1155205)) (node (lf 97318524510375) (lf 102260219002924) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595533) (lf 7674593214670058078230) (lf 132505178595533) (lf 132505178595533)) (lf 2007157)) (node (node (lf 96217938911371) (lf 139654620815480) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 8855355991966666555450) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 8117423167627042734118) (lf 66526963769431) (lf 66526963769431)) (lf 17114710206)) (node (node (lf 5972893719) (lf 136351925076026) (lf 5972893719) (lf 5972893719)) (node (lf 104466222612656) (lf 1022420478901846028) (lf 104466222612656) (lf 104466222612656)) (lf 1013430876934635680) (lf 3473723)) (node (node (lf 12013887651) (lf 1008901984646594606) (lf 12013887651) (lf 12013887651)) (node (lf 1663171) (lf 7674692288364302270476) (lf 1663171) (lf 1663171)) (lf 1859755) (lf 3482023))) (node (node (node (lf 598033) (lf 963865986829303854) (lf 598033) (lf 598033)) (node (lf 11216124826914660876304) (lf 139654083772460) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906933904) (lf 10067099670) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16443547829)) (node (node (lf 5436088337) (lf 16644292728) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399003) (lf 9298239979323086733370) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 120958090969136) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260685)) (node (node (lf 14564139161) (lf 131955220676686) (lf 14564139161) (lf 14564139161)) (node (lf 55531042054213) (lf 1022420480646676518) (lf 55531042054213) (lf 55531042054213)) (lf 130307497435301) (lf 3490125)) (node (node (lf 783718705347707014) (lf 1035940075085283404) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849485) (lf 7010501416418004992014) (lf 121509793849485) (lf 121509793849485)) (lf 16175177933) (lf 3416479))) (node (node (node (lf 1646745) (lf 918836587491065914) (lf 1646745) (lf 1646745)) (node (lf 12550824083) (lf 8486430111093989425198) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 7231979448788838760480) (lf 48933972254741) (lf 48933972254741)) (lf 1693419988264583256)) (node (node (lf 1812127763) (lf 2080812) (lf 1812127763) (lf 1812127763)) (node (lf 1548349) (lf 9298194953222417596492) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 104466221613116) (lf 68725718556749) (lf 68725718556749)) (lf 3293463)) (node (node (lf 105014166282383) (lf 138552827412566) (lf 105014166282383) (lf 105014166282383)) (node (lf 7896134315035445444742) (lf 15235252284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175128777) (lf 3178841)) (node (node (lf 11879653541) (lf 17046945876) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 6789077440436839301140) (lf 52232238784583) (lf 52232238784583)) (lf 16040911055) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 16912523388) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 927837185984806956) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 855765299369590804) (lf 62127843434573) (lf 62127843434573)) (lf 111830139851395718072385586)) (node (node (lf 81000834017446539126980612) (lf 1135032458745249797) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 1144026467618357300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 107763145932836) (lf 135804250415255) (lf 135804250415255)) (lf 114852565098911132447113276)) (node (node (lf 10256777027746147745798) (lf 126455917625396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200551768223) (lf 9298239994716249522262) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332555735073) (lf 114362497499206) (lf 53332555735073) (lf 53332555735073)) (lf 3309873)) (node (node (lf 123705863954577) (lf 138555109113976) (lf 123705863954577) (lf 123705863954577)) (node (lf 1712329) (lf 84671790792716) (lf 1712329) (lf 1712329)) (lf 909411) (lf 3424615))) (node (node (node (lf 122887) (lf 5637505031) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 139650459451436) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595473) (lf 96767089967126) (lf 132505178595473) (lf 132505178595473)) (lf 8121131061)) (node (node (lf 7600770206283894702214) (lf 1294380) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 1144027567532654650) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865689) (lf 118758396592166) (lf 66526426865689) (lf 66526426865689)) (lf 3482023)) (node (node (lf 3825475609) (lf 13690896460) (lf 3825475609) (lf 3825475609)) (node (lf 103366442483872) (lf 1022407285298987028) (lf 103366442483872) (lf 103366442483872)) (lf 1892579) (lf 3195205)) (node (node (lf 55528894341157) (lf 918833290633904180) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688581) (lf 107761535320076) (lf 51132458688581) (lf 51132458688581)) (lf 7584194661) (lf 3473779))) (node (node (node (lf 1187975) (lf 1135002771930857477) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 1144013273075974190) (lf 16174686377) (lf 16174686377)) (node (lf 1761491) (lf 96767358402586) (lf 1761491) (lf 1761491)) (lf 8121147479)) (node (node (lf 11879456911) (lf 12080021548) (lf 11879456911) (lf 11879456911)) (node (lf 94905178115550791936065562) (lf 8412643151291691417676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 103366441533496) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3244303)) (node (node (lf 102815008776339) (lf 14362001492) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907840311491) (lf 855780692867924016) (lf 125907840311491) (lf 125907840311491)) (lf 13208364209366475784230) (lf 3211601)) (node (node (lf 1035923583015338118) (lf 113260301549646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 96766553096206) (lf 121510062301325) (lf 121510062301325)) (lf 1957999) (lf 3539325))) (node (node (node (lf 1006739467) (lf 139650459451397) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 8265105211006091182126) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 120957017227296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693419988130136120)) (node (node (lf 14161191059) (lf 113261375242286) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810925) (lf 963883575726997582) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980386013) (lf 114361826410556) (lf 16980386013) (lf 16980386013)) (lf 3244315)) (node (node (lf 105014031999119) (lf 131956428636256) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466157489704943750) (lf 15235317828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712081637) (lf 3342681)) (node (node (lf 1450153) (lf 1035951070201561184) (lf 1450153) (lf 1450153)) (node (lf 43435743043599) (lf 87970862596116) (lf 43435743043599) (lf 43435743043599)) (lf 16040714415) (lf 13690830853))))) (node (node (node (node (node (lf 155655) (lf 15033475168) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 1135032461027147876) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 91269397528596) (lf 131405666967751) (lf 131405666967751)) (lf 13577312605488510795824)) (node (node (lf 11476770955) (lf 139651801792519) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 1144037462332145710) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 96768029491236) (lf 52232775720983) (lf 52232775720983)) (lf 16712114361)) (node (node (lf 14161240211) (lf 131953073193006) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198964) (lf 1144052857642647630) (lf 138551150198964) (lf 138551150198964)) (node (lf 1576312652513853518) (lf 882809986878046270) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3277089)) (node (node (lf 855771900802154638) (lf 131956697071716) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5436416069) (lf 15235481688) (lf 5436416069) (lf 5436416069)) (lf 16712081609) (lf 3342687))) (node (node (node (lf 1597587) (lf 98966650789940) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 139649654046764) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 120956211920916) (lf 62127843418185) (lf 62127843418185)) (lf 2023651)) (node (node (lf 112159649513604) (lf 1117019160351539302) (lf 112159649513604) (lf 112159649513604)) (node (lf 3825623079) (lf 1144040761269731380) (lf 3825623079) (lf 3825623079)) (node (lf 1108004270019068054) (lf 7674674288259443916838) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139104597409980)) (node (node (lf 7895918115861830975622) (lf 113262180548666) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819308721) (lf 1144046261780742240) (lf 12819308721) (lf 12819308721)) (node (lf 123709890896033) (lf 120960775323736) (lf 123709890896033) (lf 123709890896033)) (lf 3424567)) (node (node (lf 2617548835) (lf 112160789856300) (lf 2617548835) (lf 2617548835)) (node (lf 13893214411) (lf 7231862344203410636812) (lf 13893214411) (lf 13893214411)) (lf 1941731) (lf 3457387))) (node (node (node (lf 1237127) (lf 138546786959365) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 113255335444524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 103364159832086) (lf 132505178579089) (lf 132505178579089)) (lf 7852564533)) (node (node (lf 2214731791) (lf 13825720398) (lf 2214731791) (lf 2214731791)) (node (lf 16711622837) (lf 8855401027962940342330) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 103365904662576) (lf 136904298930391) (lf 136904298930391)) (lf 3227913)) (node (node (lf 12416393367) (lf 131955086458956) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 1022420479841370138) (lf 14161584323) (lf 14161584323)) (lf 13134604257418382426148) (lf 3211591)) (node (node (lf 810740302977712260) (lf 102265185271866) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132458639373) (lf 81373390077966) (lf 51132458639373) (lf 51132458639373)) (lf 7315693645) (lf 3424633))) (node (node (node (lf 1253509) (lf 98961684070407) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 9297996778346138517550) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 108861986488346) (lf 48933972369477) (lf 48933972369477)) (lf 17114800375)) (node (node (lf 11879587985) (lf 14362001452) (lf 11879587985) (lf 11879587985)) (node (lf 103916399583387) (lf 963882476215369804) (lf 103916399583387) (lf 103916399583387)) (node (lf 14765605018) (lf 855785090578890808) (lf 14765605018) (lf 14765605018)) (lf 3227925)) (node (node (lf 12550627467) (lf 16912449620) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878649892996) (lf 15235219512) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15503777959) (lf 3391829)) (node (node (lf 3288670245) (lf 139651802447950) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 107761669537806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927727) (lf 1294471)))) (node (node (node (node (lf 548883) (lf 15435874309) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 1135039058096914544) (lf 12550758563) (lf 12550758563)) (node (lf 936862535504150670) (lf 6936804515414115024916) (lf 936862535504150670) (lf 936862535504150670)) (lf 16174948529)) (node (node (lf 13624270987) (lf 138546787287047) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995749) (lf 9298239972726016966702) (lf 103915996995749) (lf 103915996995749)) (node (lf 65427317907479) (lf 103365099356196) (lf 65427317907479) (lf 65427317907479)) (lf 1024123)) (node (node (lf 83418980840614172431630340) (lf 102266661453876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819325087) (lf 139653278367828) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 114361960628286) (lf 53332690051153) (lf 53332690051153)) (lf 3440941)) (node (node (lf 1297089471455625232) (lf 131956831289446) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 78074720927756) (lf 14027399367) (lf 14027399367)) (lf 1080990369708572840) (lf 3375461))) (node (node (node (lf 172037) (lf 17046945925) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 139650056749100) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298454544) (lf 87970996813846) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1859763)) (node (node (lf 9961593089371192508422) (lf 139653412872294) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825524759) (lf 918836584202731578) (lf 3825524759) (lf 3825524759)) (node (lf 1777753) (lf 103365233573926) (lf 1777753) (lf 1777753)) (lf 17114775790)) (node (node (lf 1677910037) (lf 125356808634426) (lf 1677910037) (lf 1677910037)) (node (lf 12685090977) (lf 9298240003512342544486) (lf 12685090977) (lf 12685090977)) (lf 123709823844512) (lf 3359035)) (node (node (lf 12013838499) (lf 138549069316140) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 8117360102938608271372) (lf 13893198019) (lf 13893198019)) (lf 1958091) (lf 3408241))) (node (node (node (lf 598023) (lf 837765192095219717) (lf 598023) (lf 598023)) (node (lf 8781505959233624260750) (lf 139652338729004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8265082710607389065360) (lf 104463671476246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712114357)) (node (node (lf 3288473613) (lf 15302115428) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 1144037463137452090) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 108863462883376) (lf 136904298930377) (lf 136904298930377)) (lf 3178765)) (node (node (lf 14563877013) (lf 13825114190) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1022424878559035428) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3375437)) (node (node (lf 1026919682362613892) (lf 927853684028194892) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724082885) (lf 84671925010446) (lf 114912724082885) (lf 114912724082885)) (lf 7315497005) (lf 3219847))) (node (node (node (lf 1384593) (lf 1135006070465789957) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 8486421103894734667822) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 96767761055776) (lf 46734814781461) (lf 46734814781461)) (lf 17114783959)) (node (node (lf 1204243) (lf 16107044908) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 1144031966787190860) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555767885) (lf 118759604551736) (lf 53332555767885) (lf 53332555767885)) (lf 3211543)) (node (node (lf 105014166282395) (lf 126458199326806) (lf 105014166282395) (lf 105014166282395)) (node (lf 118211393151171) (lf 1022431477239513148) (lf 118211393151171) (lf 118211393151171)) (lf 16711999717) (lf 3424599)) (node (node (lf 11879653543) (lf 131951999451220) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 120955809267726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194319) (lf 11678048302)))) (node (node (node (node (lf 1335429) (lf 16107233392) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 139654889455740) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071970524325265550) (lf 7231979442191768993812) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 974931)) (node (node (lf 1155085) (lf 139652339130454) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 1144016572013559860) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 855774095462613028) (lf 119311441748119) (lf 119311441748119)) (lf 14020088513050675347516)) (node (node (lf 98966046916740) (lf 117659824472116) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325151) (lf 8486529212276024311894) (lf 17114325151) (lf 17114325151)) (node (lf 53332689952801) (lf 118760409858116) (lf 53332689952801) (lf 53332689952801)) (lf 3408175)) (node (node (lf 1297089471455625232) (lf 136355548954736) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 81373255860236) (lf 14564270277) (lf 14564270277)) (lf 893027) (lf 3506533))) (node (node (node (lf 1220741) (lf 102263507337260) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 963872580610506796) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 8117315072439892623382) (lf 114912858316945) (lf 114912858316945)) (lf 8389599349)) (node (node (lf 113810124955787) (lf 139654889177093) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639465) (lf 1144026468021010490) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332425) (lf 104464745218086) (lf 53332287332425) (lf 53332287332425)) (lf 140204243271870)) (node (node (lf 2214797333) (lf 138550948364346) (lf 2214797333) (lf 2214797333)) (node (lf 104466222612640) (lf 9396051980) (lf 104466222612640) (lf 104466222612640)) (lf 827491) (lf 3522875)) (node (node (lf 8338730055520019054755) (lf 1116988375703683118) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663115) (lf 103363488743436) (lf 1663115) (lf 1663115)) (lf 1663147) (lf 3359091))) (node (node (node (lf 598041) (lf 1026916381478387758) (lf 598041) (lf 598041)) (node (lf 11879702697) (lf 139654889177132) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609772716176) (lf 87971265249306) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1135043461982748852)) (node (node (lf 5436219409) (lf 16912728188) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665770) (lf 1144046259230605370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 11811930160) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326221)) (node (node (lf 1269787) (lf 136353267253326) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1022425978204897318) (lf 55531042086981) (lf 55531042086981)) (lf 9003074083391570215076) (lf 3408207)) (node (node (lf 8486285992611741450374) (lf 1080976071359070284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 90169483231246) (lf 121510062301381) (lf 121510062301381)) (lf 16980484325) (lf 3441021))) (node (node (node (lf 1646761) (lf 1026922978548154426) (lf 1646761) (lf 1646761)) (node (lf 837768498751226002) (lf 1144027566727348270) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51132995510293) (lf 107762877497376) (lf 51132995510293) (lf 51132995510293)) (lf 1693419988264583224)) (node (node (lf 10134659219) (lf 98967723868206) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 1144040762880344140) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567305453124878412) (lf 7674728343549600366652) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3326231)) (node (node (lf 87421577519247) (lf 17047404630) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486430125394151096454) (lf 12617474108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175128745) (lf 3211609)) (node (node (lf 12416524453) (lf 1135024764445753430) (lf 12416524453) (lf 12416524453)) (node (lf 61028331806791) (lf 82473304375316) (lf 61028331806791) (lf 61028331806791)) (lf 16040911023) (lf 12482723845)))) (node (node (node (node (lf 1204363) (lf 16912539772) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 95663149137964) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412361) (lf 104463537258516) (lf 53331750412361) (lf 53331750412361)) (lf 2023669)) (node (node (lf 9887797121270329483268) (lf 1135032459349426276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9002857885867424759956) (lf 139650057011252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 114360215797796) (lf 118211661586583) (lf 118211661586583)) (lf 14020088509751603462204)) (node (node (lf 118207768879251) (lf 131953475846196) (lf 118207768879251) (lf 118207768879251)) (node (lf 1144019321196232862) (lf 1144046261109653590) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332287299617) (lf 13288325190) (lf 53332287299617) (lf 53332287299617)) (lf 3375413)) (node (node (lf 15100813471) (lf 17047683192) (lf 15100813471) (lf 15100813471)) (node (lf 1777865) (lf 6493974566855176880140) (lf 1777865) (lf 1777865)) (lf 811051) (lf 3457383))) (node (node (node (lf 188423) (lf 125353251864620) (lf 188423) (lf 188423)) (node (lf 105015105904783) (lf 1035940071326973996) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556937) (lf 7674674279463350894614) (lf 123709085556937) (lf 123709085556937)) (lf 8389566565)) (node (node (lf 7600842263877932630150) (lf 11678236718) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119913) (lf 963872580610719802) (lf 66524279119913) (lf 66524279119913)) (node (lf 103971162662587912732344344) (lf 120957419880486) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3514795)) (node (node (lf 5972959257) (lf 117661435084876) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 1022420479438716948) (lf 1597507) (lf 1597507)) (lf 1859779) (lf 3227973)) (node (node (lf 88253503491431971867082756) (lf 1008905283181477940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140421) (lf 114358605185036) (lf 51132727140421) (lf 51132727140421)) (lf 8389533805) (lf 3539315))) (node (node (node (lf 1253511) (lf 1135002772535476270) (lf 1253511) (lf 1253511)) (node (lf 16174686353) (lf 7527109347266800336942) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 7010591495007622332442) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 14026940559) (lf 12482723884) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124557991190806554) (lf 8486430127586663841868) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832787611) (lf 7231979461982978293816) (lf 14832787611) (lf 14832787611)) (lf 3260687)) (node (node (lf 10671579283) (lf 15033172052) (lf 10671579283) (lf 10671579283)) (node (lf 918844288368394372) (lf 11811971120) (lf 918844288368394372) (lf 918844288368394372)) (lf 13208400238163494748198) (lf 3244369)) (node (node (lf 1384489) (lf 1008919576832639054) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 7010591488410552565774) (lf 130306155323533) (lf 130306155323533)) (lf 7584211047) (lf 3383707))) (node (node (node (lf 1812045835) (lf 139650460065850) (lf 1812045835) (lf 1812045835)) (node (lf 31339638464533) (lf 8855401021365870575662) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 10738188320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130777)) (node (node (lf 10403111059) (lf 11677630510) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 1008919572671791182) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 118759872987196) (lf 16980353229) (lf 16980353229)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 136354475212896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1646665) (lf 15235334214) (lf 1646665) (lf 1646665)) (lf 16175112393) (lf 3342685)) (node (node (lf 1515689) (lf 1080987066475348064) (lf 1515689) (lf 1515689)) (node (lf 52232104501263) (lf 7231862348601457147924) (lf 52232104501263) (lf 52232104501263)) (lf 9372026984762097385646) (lf 13825531982))))) (node (node (node (node (node (lf 548871) (lf 15033171975) (lf 548871) (lf 548871)) (node (lf 11745452195) (lf 139653278842980) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 7010555462912068419604) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510795824)) (node (node (lf 13624254603) (lf 139651802259534) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447603) (lf 1144039661355434030) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106488855) (lf 6936804524210208047140) (lf 48934106488855) (lf 48934106488855)) (lf 136905641107641)) (node (node (lf 1220629) (lf 136351119769646) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 139653009899604) (lf 1564735) (lf 1564735)) (node (lf 1576312652513853518) (lf 107764890763326) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3326241)) (node (node (lf 855771350710796430) (lf 136354743648356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5973286981) (lf 14764761180) (lf 5973286981) (lf 5973286981)) (lf 16712081577) (lf 3408225))) (node (node (node (lf 1597603) (lf 102265185673274) (lf 1597603) (lf 1597603)) (node (lf 34637904994343) (lf 918833285130780716) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 9932881940) (lf 62128917192781) (lf 62128917192781)) (lf 2023635)) (node (node (lf 112159850864772) (lf 1135033558861054054) (lf 112159850864772) (lf 112159850864772)) (node (lf 3825623063) (lf 1144046258827952180) (lf 3825623063) (lf 3825623063)) (node (lf 9076770979996205891734) (lf 8117396146029278461990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104597278908)) (node (node (lf 963853893275631750) (lf 12482936890) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819308705) (lf 1144052858850607200) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 14496284760) (lf 123709622460577) (lf 123709622460577)) (lf 3227961)) (node (node (lf 3422855203) (lf 10603888684) (lf 3422855203) (lf 3422855203)) (node (lf 13758980291) (lf 90169349013516) (lf 13758980291) (lf 13758980291)) (lf 1941707) (lf 3506539))) (node (node (node (lf 1368199) (lf 138547391594540) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 123151745450028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 7231979443291280621590) (lf 132506252353737) (lf 132506252353737)) (lf 7852433461)) (node (node (lf 3288473615) (lf 1294420) (lf 3288473615) (lf 3288473615)) (node (lf 136901614280873) (lf 9298122885732774887482) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509721) (lf 7231979457584931782704) (lf 123709622509721) (lf 123709622509721)) (lf 3260681)) (node (node (lf 14563877015) (lf 136353133035596) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 1022420480244023328) (lf 13624729795) (lf 13624729795)) (lf 13134568224772871192612) (lf 3227975)) (node (node (lf 1026913085091496068) (lf 1008908581716361274) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 6124994650483552600078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693613) (lf 3449251))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 1384581) (lf 1384581)) (node (lf 483379) (lf 7600977388355065577518) (lf 483379) (lf 483379)) (node (lf 48933972369429) (lf 114359544709146) (lf 48933972369429) (lf 48933972369429)) (lf 16712130791)) (node (node (lf 14027071633) (lf 15033172012) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 1008918473160163404) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960373571738) (lf 104465953177656) (lf 120960373571738) (lf 120960373571738)) (lf 3277077)) (node (node (lf 837756402512576650) (lf 2080852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 1022421581634715708) (lf 1630279) (lf 1630279)) (lf 131407143297191) (lf 3424597)) (node (node (lf 3825541157) (lf 123155906297940) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 108861181181966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449731119) (lf 360453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436128358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 139654084149360) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 101165002326036) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1085498367919390896)) (node (node (lf 11476885643) (lf 17046741076) (lf 11476885643) (lf 11476885643)) (node (lf 99517816152213) (lf 1144046258425298990) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 7231979450987862016036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007675)) (node (node (lf 810731505810817156) (lf 112162266251316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325179) (lf 1117024657037197396) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051105) (lf 118760007204926) (lf 53332690051105) (lf 53332690051105)) (lf 3457325)) (node (node (lf 158336117121048) (lf 136354877866086) (lf 158336117121048) (lf 158336117121048)) (node (lf 14564270279) (lf 5903624713299868942348) (lf 14564270279) (lf 14564270279)) (lf 1117019166727536808) (lf 3391845))) (node (node (node (lf 303109) (lf 17046945927) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 918836583665713196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 6936714444521079078934) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1728691)) (node (node (lf 113809185431691) (lf 1135039055815114757) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228177943) (lf 7896125300132025040954) (lf 4228177943) (lf 4228177943)) (node (lf 53332287348821) (lf 7231979452087373643814) (lf 53332287348821) (lf 53332287348821)) (lf 140204243271870)) (node (node (lf 2214797335) (lf 126456320278586) (lf 2214797335) (lf 2214797335)) (node (lf 12685025441) (lf 1144052859253260390) (lf 12685025441) (lf 12685025441)) (lf 123709823778976) (lf 3391803)) (node (node (lf 11476983971) (lf 918829992099020846) (lf 11476983971) (lf 11476983971)) (node (lf 1695947) (lf 96766418878476) (lf 1695947) (lf 1695947)) (lf 1958059) (lf 3441009))) (node (node (node (lf 204817) (lf 837765197128482862) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 139653009899564) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 114359276273686) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980549861)) (node (node (lf 5435957261) (lf 15436333158) (lf 5435957261) (lf 5435957261)) (node (lf 1116994424494424216) (lf 8855464078357723643962) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 114361021104176) (lf 136904298930329) (lf 136904298930329)) (lf 3195149)) (node (node (lf 12416458905) (lf 123159127523406) (lf 12416458905) (lf 12416458905)) (node (lf 55531042021443) (lf 15235055652) (lf 55531042021443) (lf 55531042021443)) (lf 16443547845) (lf 3440973)) (node (node (lf 6912598055) (lf 112160789921868) (lf 6912598055) (lf 6912598055)) (node (lf 114912724082829) (lf 6493974567954688507918) (lf 114912724082829) (lf 114912724082829)) (lf 16175177957) (lf 3375485))) (node (node (node (lf 1646737) (lf 1135006071070359604) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 8855355985369596788782) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076869) (lf 101165807632416) (lf 51133264076869) (lf 51133264076869)) (lf 16577781975)) (node (node (lf 1543675923) (lf 16643981356) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 8412724216084984234060) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057749) (lf 120958627840056) (lf 68725987057749) (lf 68725987057749)) (lf 3227927)) (node (node (lf 88521357582479) (lf 131955757547606) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023044291) (lf 1022435875286089788) (lf 127008023044291) (lf 127008023044291)) (lf 15504023721) (lf 3473751)) (node (node (lf 12416524455) (lf 136350046027860) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898083468) (lf 9530228750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194287) (lf 12080021509)))) (node (node (node (node (lf 1138823) (lf 16644087928) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 810743593928343596) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 7305766418486741418004) (lf 1712209) (lf 1712209)) (lf 974899)) (node (node (lf 9887652990688889487364) (lf 1035953267547095140) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996881045) (lf 8265060178308352278580) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 104464611000356) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675216444)) (node (node (lf 98966248267908) (lf 123157382692916) (lf 98966248267908) (lf 98966248267908)) (node (lf 140200551866543) (lf 1144039664039788630) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800657) (lf 120959433146436) (lf 53332555800657) (lf 53332555800657)) (lf 3440943)) (node (node (lf 10805829785) (lf 138554572243056) (lf 10805829785) (lf 10805829785)) (node (lf 1646789) (lf 82472767504396) (lf 1646789) (lf 1646789)) (lf 1007725) (lf 3359079))) (node (node (node (lf 1351813) (lf 112155286667271) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 1080966172666970156) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353743) (lf 91269531746326) (lf 132506252353743) (lf 132506252353743)) (lf 8121131109)) (node (node (lf 113811198828687) (lf 139654889250940) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 8265069188806141919290) (lf 3825639449) (lf 3825639449)) (node (lf 66526963769429) (lf 108862791794726) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 3825410069) (lf 17047175226) (lf 3825410069) (lf 3825410069)) (node (lf 104466222547104) (lf 1022420479036063758) (lf 104466222547104) (lf 104466222547104)) (lf 843875) (lf 3350935)) (node (node (lf 1351717) (lf 139649654964270) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 855760901323079692) (lf 1679437) (lf 1679437)) (lf 1071986468854513834) (lf 3391859))) (node (node (node (lf 79791760605869320014184452) (lf 1080959577006932014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702673) (lf 7527082325669036064814) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 90170288537626) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 9731956877) (lf 2080926) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 1144052856300470330) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 7231970454783723536440) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162383)) (node (node (lf 1270046982567772170) (lf 138552290541646) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 97926090784102505085681668) (lf 1022435873809694758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13208400242012121219142) (lf 3440975)) (node (node (lf 1035920284480454790) (lf 1117004868378099788) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 91268994875406) (lf 114912724033677) (lf 114912724033677)) (lf 15906676941) (lf 3473789))) (node (node (node (lf 7379454317793767374980) (lf 1035930177802911802) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 1008901980485746734) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 114359947362336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13872496543863466033208)) (node (node (lf 10403094675) (lf 102266258800686) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 1144046260438564940) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489067604) (lf 107764756545596) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3162395)) (node (node (lf 105014032031895) (lf 125359358771296) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466154191170060422) (lf 15235268670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16711999689) (lf 3227993)) (node (node (lf 1384613) (lf 139652339318870) (lf 1384613) (lf 1384613)) (node (lf 44535523106831) (lf 84672327663636) (lf 44535523106831) (lf 44535523106831)) (lf 17114718415) (lf 12483338298)))) (node (node (node (node (lf 1335435) (lf 2080901) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 963865983540641836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 107762072190996) (lf 62127843434569) (lf 62127843434569)) (lf 2007267)) (node (node (lf 112709673787531) (lf 139653278638180) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002839869819446395028) (lf 8486511179185817124916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 118758262374436) (lf 135804116066455) (lf 135804116066455)) (lf 139104664395965)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819341497) (lf 1144052858179518550) (lf 12819341497) (lf 12819341497)) (node (lf 12986944728738600517712) (lf 118761215164496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424565)) (node (node (lf 15100813465) (lf 17047715964) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 7674566187574735667212) (lf 1663051) (lf 1663051)) (lf 614443) (lf 3506535))) (node (node (node (lf 319495) (lf 126452763508780) (lf 319495) (lf 319495)) (node (lf 105015105872015) (lf 1080976068271767596) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 8117396137233185439766) (lf 132505178579145) (lf 132505178579145)) (lf 8389566549)) (node (node (lf 7600842271574581174406) (lf 12080889908) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11511308765289616048152) (lf 1008908577555513402) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 11140841510) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3383707)) (node (node (lf 5973155865) (lf 123158993305676) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 9932922900) (lf 4765294659) (lf 4765294659)) (lf 1859747) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 1135006072748081204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 120955675049996) (lf 44535388872717) (lf 44535388872717)) (lf 7584194637) (lf 3252619))) (node (node (node (lf 1384583) (lf 139649654759470) (lf 1384583) (lf 1384583)) (node (lf 1080961229026295952) (lf 837765193840148526) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 103364428267546) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 10805715085) (lf 13690830892) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559987) (lf 8855365009061525962828) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832722075) (lf 7305766438277950718008) (lf 14832722075) (lf 14832722075)) (lf 3326223)) (node (node (lf 10671579275) (lf 15435874388) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 11812167728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108203214782563297027211302) (lf 3260753)) (node (node (lf 2751782949) (lf 1035941174596911182) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 101164599672846) (lf 121509793800333) (lf 121509793800333)) (lf 7584211023) (lf 8926167047))) (node (node (node (lf 1812062219) (lf 139651668025420) (lf 1812062219) (lf 1812062219)) (node (lf 33538661720085) (lf 9298122879135705120814) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 6936723459416915230756) (lf 1761367) (lf 1761367)) (lf 16712130745)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 1035941170838667342) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 120958896275516) (lf 139103322218701) (lf 139103322218701)) (lf 3178785)) (node (node (lf 720663361889681550) (lf 138553498501216) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4899528773) (lf 13959454800) (lf 4899528773) (lf 4899528773)) (lf 16175112361) (lf 3244383)) (node (node (lf 1400875) (lf 1117015863494377568) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 8117306064141126238228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974385) (lf 688133))))))
set_option maxRecDepth 524288 in
private def p25777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14dc2f28661039e0814713405980b238dc43880591c6e15ec44f881b1c76390c02c88631c6e217c3e8886687771a6c2d084eb073e0eec1f6887290cf00dc0dd8c9690c738dc4188e3b1c821f46184887c8f0f1e1c3e8484b833a0ce202cc81b1c76390c346857b060e15c402c884b10ce218c4348535040a099c64182d480b3206c71d8e430ae20c1c346857b00b2215443a88971a7238f629b8c83839e19842f287330f661e742ac4059903638ec7218e4704c60c1c34681bb00b2213c10182d50e5a1f7471e885080b3206c71d8e431c8e06ec00a85cb0c82016403381d3060e1a346418d390e5a1f7471a4c83837615c401b8c8310ed391e1838e419c763902722c1cf0ab1390e6fa886305f620d2720c6410d1a15ec4188835107a34e42e186be9c7f188424a868a9c7738ec71b881e8e2f1c5c1174e3d8c7a170c29a868d0f1a1c743e7854b050a11d434d4e3b861a1f8271cc63d0b861a5634686949c6f19947124e358a6a1e342a24c2f990e30bc1568c7e8e1f1ecc3874e33991a304c13e8cda8d2f1a3434b4d39840a34e2718c1bb191938be2f684370c1d38b60dd8c848d7f1afc39644c188e6130270fc035006e387a715c68f040a0c2416a479385021c863c987b30e41320e0e78c829c531e443e3870c9c4f15643b782d48e331c643994c15982a09f466e4d619ac2186a712c5eb0d5d388e3ee872d05a938860dd8c7e8f3717ac18a86ae8eaf1e6c3e387569c3f0b1414f4e1d8f661e4a056c03b01591b163df86c500ad386e3b0818d0e6e1c1a70cc42d1bdb37b402b4e178f221f1c3ea4e1589320612709cdf91bee1a2a708c7730dd71f2c3754e0f899e01da6fbc14f1bed1ede3e987b70c3538360c68dff9bfe1bba260c4c102161dd63ba86e38f9a1b8a705ca2d05ee28ea260c3870981065638181949c1303bc08d4e07828e048a6c8c18b0d9f364436747258f8e1c92702c6450f731f1c3dc861a8eef1efc3bb4e038dfe1b5e3e586d69c0306343bb8dff8f7e1c0a3b7cddf0e65123e32f848f0ede155a6fec75b1bf71f343674df982a237de07280769beb0be417b88329be7039c03b4df18d9e1f343764ded9bda1b126f7c7771bdb1efc3ae48a1913e228403b4deb81ba01da6f4c15300ed379e12e825b00ed0b6610182f905b10d2622d834906e5379631384e09b6717e46d94de38cd637862f886ae9b8f371c357476d8f8e1db239ac7390e69377e3d9879c8e9b13ac27043cb8a6a1e343a6854b043a0f2a6eec4510f9d376e27486270d691e1e3e9878696fb0da45be4d9f8a6e367a6ecc0db0175375e2d8862b09cd37561b485569ba717443524dd1872e01da6e7c6ff0def1f2c37b4dcd8e0a1b1e36380569b971c0c393c7bf0e4d1d563d187d30ea91cae3c1872a862f0c5c3594dc98aca163a6e3c62905d137162f7860e8f4b1e942d04dc38bd61ab26e0c4fb1b82169c3544dc189f61a9c6dfc62109c136f633686ac9b5718bc13882731b5613a26ddc4e30c5e0bc235cc6b90fa11afe35f87cf0d2936e605b84109b6f01bc03981a28f1317ac35946bd8d7a1e2226accbf055a314a268c4d100e61352254c1611a61128e2548627094536d61d883ad0051157e29b855e8d3b172431f869c9b670c5c35747a18d7e1e842d04db184b20cda6d7c3b51b5536b604881631b570ecc01443ab87560e9c0144da98a7a14fc0144da78fae1d463d987509b4b05841764da189fe1764354472f8c061c563e887d30f591c4e2e08da10c061c4c3ee87aa8d77082412443fb84a2181a118c5370e5e1ccc35c86bb0e2a1e643d282310abe0fec2d047178e2e368e3e3879a9b430804128822e9a5f34bc2d04d9f86d2157a3b7c79d0f661dba6cec20504ce0b726cdc16105e1366622d84e09b2f116c25547198f661c622fac04703a617d46b846c78f521b1a6cac34106e90a8e01b81eb0352072214cc2990c460a8a6c9c6e31b231f343804d8f88b6138a6c6c0cb031503e607d80f90c61082e13582e8814317bc05380a10ba6021c10585b69b1700d432681169b1318a431784a09afb15941c88d7c8acf14ec2b385b69b0f06a40e3434780920d1c1d283729b0b002c000847506ad35f60238d7c9b07011c0f78076821f03dc0874d8181ee052c0874d7f875216da6bec1d7004e0dda6bdc049072201da6bcc32518d935de01980a09aeb0c9c1988cc89ae7011c6b94d7183d6011c0d481d6846f08dc6b84d7383ae005403b4d71808e07b40ec47438f961d0a6b7c6651ad535b621e80769ad717e418986ae9ad3175432786a49acf0b2c16680769acb0e6c03b459d9ac61a6c3e786bf0e5a1ed416a859d0c35358e2ca85990c360b546b0c7b90f8e1cc26afc0f50229357603584d28f4f1d4c2d086bd0f4d356e22c84af091d35662fd84149aaf05740af80289aab116c69984e91aa70ecc1ba44518fba1cb2225c44b00de11426a8c2ed05d616a431186a49a9f0bc4107c5b5041a083c2c5c58b09d134de29a86450b8e34da6a6c26b0541352e257851e9a931bbc3df86da9a8f0ea42734d45858a0a726a1c6490d4d350622d8d3f875e138269ec3af09d134ee3e9872e9a73099416a4d378376152a69ac6d70f961d62699c3af1a63116c2744d2f8fa61e8a696c3150d6534ae13382da8b171184231802887ff140c1d0836907fd16262c480750b15) (q (ReplayFast.packedGroup 6 0x3a6e13586309d33170c31e86929d2f02146bb4e278752389a74ac37108153a4e17e820a9d230d141ae4e8f8cd63a362f886ac9cd30c2c7344e8b8e721d72744c4ad0ce53a1e0d681c48fb31dac3ec4e8586820dca35ec4f11c96106435e87d89d071a546ee82d68ed31714257864308b213b41aa8477078e1d443b44e8189fe397a613c473184d1d061ab874100ad39fe2ea864f0d4539f63e286731cf71d7c3e04e79811202e273bc649073a1a2a73ac6b90f8539ce07e8e71828a048a737c1fd0b1939b631b86749cd70924125820703ad39a610482e89ccf06ec3e64d9d8b8a3672732c5cb0d35398e1aa8d169bab19a403884cb1baa1a2a730c4fb0d45397e2ec86a29cbb02246ca4e5b811202ea72cc5a70d45395e21883a50815395633286ac9ca7095c12a80769ca30c4c727c5f90d6539362a184770ed61e52725c4f11c9317243494e478bb213f43514e458cda35aa1ffc41907fd390e1d784fb09c139062ec86a49c7f17dc6de4e3b81ce068a35ec6bd0a3d352e2778d4a9c4f13e42704e2383120ce2707c1fb0b19382601281229bef03f4091471b8c7212dc33942538d921c6c129445f8946128422f81229bab192c2c64d9d86aa150a6bcc5c30d35358e25986729aab07cc0e24d3983f61642697c6650fa534ae10087a4881b16b4206483f86820dda3eecd2f0f311f4e2fb86ac8fa312c433947cd8c8a38d23e5c83f0fa108c62f382308797171c1e5459d8d1a16723e3c0431c1d123e29b848e8e27094438940a1806602822cbc5971ac51f1632f8dd48f7f01246aa43ff8bc60ffa3dec6271c7d1eee3478d388f6700f470447b183f237da16cc68f05b11ea61848d9c8f2f0c9c6bc455d8a6e15722adc5370ab5150e29a8542821300b408445578a6e155a0dfc02f037d06f601781bc86af00c41ab435980620d6204dc02b0135025e0158096813300ac04c409d8056027208dc03d02350436016810c815700ec055410b805a042a3c7c68f1a550dae020836a8ecb1f4c3b2478b8fa61e3a365c7dd0d951d7e3ee87968e7f1ea439f47098f521c22369c7a90da51b763d486dc8e931ea43af47478f521d2239ec7bf0e791bbe3df86ee8dcb1efc37247398f7e1d1a391c7390e451c4639c87108ee31e2c3b8476b8f161daa3a9c78b0ea51e963d987a48f231ecc3d847858f8e1f1238fc7c70e3d1d9e3e387668f071f1c3c847378e6e1e123bec7370ef91d0639b87408ef71cdc3bd47618e6e1d823a5c7370e951c6e3c1871a8e171e0c385473b8f9a1cea37cc7cd0df1003e3e5800e8c371ef430d47b58f76186a365c7b50c35015e36580568d931b2402b46c38d86015a360c6c100ad387e2ee85598a6e156216ac68f05a90b7634782dc85af1a3c16b42db8d1e0b6a349c68d0d251a6e346869a8d331a3434c45458a6a15122a4c5350a91151e29a85468a9714d42a54d538092354a60bc043182d381e0228e069bb3193470f4d95808637621a4c04906910c5e2fc83168beb07ac2fa4d8781c235da6c0c0491b2935f60f58d869abf00d46c04ba783e235f2087c035021d1d560418d7683a7011c0e941d5808e07520ebc04703ad076e02381da86ef01241bb437b80920dea1bac04906e90dce024837286f301241bc41d9808e07620e3c037038d029601980a4836b14fc0da434b8a7a0d2a08ac0350229044601a8110817b010c05e45698a7615a235bc0351abd04960228124824f01140934129808a04a205fc043017d02e602180b88177010c05d40a38066028a053c033014d044e01a8112824701140914117806a045a0e2c0370389073601b81cc839300dc0e441cb806e072a1afc03906bd0d7601c835c86c700e41b1436180720d821b2c03906c9155629c85548807010c20145a18eaa168210dc21b042e2e9a007c6b7001d383e05c808b011a16da6b9c45d08be00a2641cc7119f6147467e44c1827200c4260440381ba100c60bc08d0175227e0218047048d21de2e381bb043d21ce02484a288030e8420c840090d319a425286210d15219e2668e0e909f051c0a2868a8e5b1334298443b978630641fb8c16877717b421d860e80b301a40338037006a018c032881b00b215c41dd872d05e6390c3cec2c505311cb602c82590bde183c2b88d6f103615ec396864d058a387c13086290c5e1a2c424889f0b96018c033806500d235cc12c85ef0d1a1e74101886705aa0b6c1838155109e0912433c63d0d7f1a3435f484f8b6a13a23cec06900ce018c03283bb04b217bc3ce824b048a0ce42da8527034605ac274479d8622209a396c0591ade206c2bd879d113e018c03380650ae201a46b982590bde0eec6b7884f048a07fc2da887d0c7a14d42e5868d10e222a413186610376151471a87910fba1f1c39687b50faa34ac30d869b02aa115c431c4eb09cd213e31e85cb1ade1a341838311104e21c410181bb04ca388c71a479d80b235bc42443bb84b217bc104830b1ae6091202cc81b0af600d401b8e3b00b219341628e1f0532098417985710f3a0c1c71b883f07760c2442f483f90620c2441a479d8d1a1f441dd820305aa1ccc3d9879d0fd620fc44b87a38a6e1e8a41fc535101e1e8e2f286611c890eee2e5868d006600e443a884f10ee14d431e8201039e179433085590f2e1e643ee87d30f1a1f3c3d183bb0a851f4641f8831106a) (ReplayFast.packedGroup 6 0x3c72025c1470932001e1c784d6800b127c0208be71f9a00145f2854f1f9d00166e48bc51f9a01045f38fc909322fac5f7847f093e00fc5eb84730fbe0014432800706b215041518bd504fa2f7c3428f4a800f0114289851117a22fa40a180e700ee360c0f58bdf04fa2f52002c47308fe001c002804b009a09dc328810d111a1b9c374873f0ef60d5c25e83b709e214242808bec9b933f340208be7093e00fc5eb86b70c9a194c0f88dc89f9f0d041b04fcd80820e445f34359800e012c02684bd06b23f2e39f8778893f00fc5eb81f1093d2ce61d78410893f3f345e88143007e2f5c0208be716723f2c0eb80230362049c24ec49d093e18c27e6c189007e2f5c0208be716723f2424e849f0c623d640d88fcb03ae076c03881ed03de048c18883389f9701045f3803f0aca2f5a0c9c1930e021b8c0844fc9807e2f5c0208ba717cd3f1e0f781d69f8b03d40a081269f8706a40e2420d84e208341744fc183ee15527dfc1230952049a7dec6370a853dde3328f769f77039c07483369f73036473c47ed808a010c0c347eb8fda1fac45e830d1a9f05846d58d4e9f6f0ea427c84e49a9f05846a74dab8c5e36aa7dac30f0f113ece2c2858700ed3ec636e86fc9f5f17ac7bb47c58a6e1f127d6c6491ba53eae3498fa99cea19ca7d3c2631f4b198c3654fa38cda1ac27d0c02303a53e7e3248e469f3b3dfc3004f9b86ce105c2054e7d8bbe14dc73e4f998ebe1f3a7cbc7d70f2218027cac30f1d8936ae27483b51b553e4e22d84a09f130dc433784a0832b1b140ca4d1982c20baa613cd19184e349a7bbc30f0d5d3da61d48d309cc33da42a24e359ed219ca6d0c6731cf6155a2a4c54911ee371c48545499cc2194447a84fb0a920bd446c45499cc2194447a82650c9e240447e8e351b4223e41aa86211eee236410181bb1f261e342a44e359cc2193c480865111ea18847bb82f30d3e0bfc7c488d911ee171c10181bb1c6a3e4e22882db02aa138a7c8c71f0f0a1ee414184670ced3dfe3c287ae9cc33dfc48285d11cc13e362f58dbc9eff3dfc27d86a69eff3a0447c85bf1efe241c7c68f7705e639842d385d50d42236448082ff11ee080c18188f504ca06ec7c8854508ae1e3422882db02aa139a7c8c68f0a6a09947c7c1bb0f6a38742a24f8d8cb2240c747890a9f171e943da4f8986060bfc47a826511ed3dfe27d8f7e9f0f150c1e38f858ea61e527bfc6a30b463dfc356890a9f0707dc0e64f81872e0d927bfc66512153df613186ca9eef3ddc480864311f93de618186a69eef3de47bb88f49ef33de448485d51ef23b3c4844f7b84060b527bcc63f11f93dde32388fc9eeb17647674f73840623627b8c3b306bd3dbe314829a9edb058c6a6829b029604427b5c78b0f593da63c587c29ecf190417b86949ecb116c3184f6389de18fc3494f619eba381a7afc58700b201da7aec0ff02023bbe341867d0c610476011801d023a3bba7adc0f91e993d6608080ff0c613d5e04080d71aed3d561b58f538e961b7a7a8c147093204927a7c5a30b5a0fa21f7c3ef0b4e0f9a1e9c3e307a616da70dc0d31c3610a27a6c14902213d2e0a281ef059d3d2601580cf0d813d1e27e83049e8b053c06c8dd09e87194c2aa44138e961bd2206c40d08253d0628e8d269e7f03a422a4f0d80fe3c3477a431b8bf20c6c3594f3d8b4616b41f54f3b80ea01b42294f3981fa381a79bceeb0222136c32680f89e0716f47814f3599aa14546674f338ca21aaa798c3cf07ba16da797c1e7005e00f409886c69e5b07f41ce86890b253cae6ef87b49e5315441b04f27820618c2792c0ef02153c8e0858ee30f653c8629084d29e3f07ac0e94f1d8932049a78dc47f09a53c6607b81109e2f1a241674edd9dba042a78ac0f102153c36786809a9e27020c0514f11868220fc2b683609e1f01ec05680991e1b37ec36c4f0b82123b8c08d4f098cda1aba783c0f302b2046c37786fa8d9b056437b86cc9e0b020406b80ba9e071cbc3494f01825e3bd407986db0dde046a6e8c0391ba13bfe2a883649dfb116c25247658eca1f0a6b0cd610f753bee33b8ef98d961f0277bce170a853bd603f80ac9de711c40854ef18b9618fc34a46979cea1a5a777cd73094920fe1c5883e9ddb06940de4eeb829a045a774c15109a601bc0d14ee781be029a772c14302513b8e37186ec8603035c05342ef8ca20c0413586a50b520bba732c63f1cc93b8617582ed0c523b7e2d786ae9d9717147654edd8da61b9a6fecdfd01353b6e07e81249db32ae420c8ab29daf16bc1784ed5837619142a24ed385ee1eea6e3c30f05fe3a946e386a49da319643dc4ecf8ca20c0c3524ecd83760a0251fc5c9147d3b2e1aa854a9d930b8c31844d589aa33c275fc4c51d7d3b1e33786309d2b10c41d285f31d293ad632085cb1d693b1633286b09d87172c349420b861e0bf435985af04153b063338eba84130c2c1044ebf8cd23aea75ec6651d771934162868a9d7316bc7494eb78282048a51fc5cb147d3ad617d869a9d6714dc33087b89a57179c695420984123a4a587c6350c7e2c3a758c6cb0f9d37366e6818a9d5f073c65a4ead8c6a392a6a2c64d1a893aae0a381289d5307bc0ec4ea780da01c40d14dc78b4616a46e34ea58c3a188c35785af05d13a8e03584549d4309ac14e4e9f8286048a74ec45908ed))) (q (q (ReplayFast.packedGroup 6 0x73c38b87a2a163199435750af88b6389a7f3c5bb1fce1e8a388c7110fb53b4e7b38ddd1da542b60ce8311066d3dee13282f51ef542ae1598332a1530ae432e86748abf14dc2af4f5f8b0a3d7a841c13521053f2e1c38fcaa08b04d48224ff1826a3fc214ac37f05290a2e0a5828a9cfb197c73e50898712422274ec63f1d3940ae079902aa0a70324829422980fe08a2853c12f03193c360618f0c823b019408e4eb781ea3ada6eac0731ba91c4e2f087129be701146f94ff3826e3fca82ac0c920a93fee0648ffaa00303248004ff582663fd2273c3b309cd3bb60ef8eec9e1f030c7874f4583fa3d12788c3971e2139b632c8e6ca14b0e5426b5097828e425a80bc151202d0a260fa82889e2f07f478b504183e24102804c52720113ef62dd8fbc8f8b178c3e250a383e6071a51fc5bd147d1ece09687b28f531a3c3d448f78fd623da847c0d7211d42860a48f18800b00ec0024fcf87163f3a7eac0d71fa92f161ca8bc49d0b0e2c74245f5835217d26c0c38b1b0135f601b8d7ca0f309bc83c477582721dd284fc6651b8542761ce84da95f70ff457d4de983f237a284dc35f0042028a84cc1fb0b25425e24d8126a12b0e2406a86c0a127038c05350918732135a847c0811e0a17ec05c508d807a04cc362508b8bf6103a77fc3971dfd3bce07881391de5422628883f90851421e09f86c4a087410c088508581c21d5273cc0db1cf134d669a8428800716bc2da84148003000400181588d9f1b3c6c6508388ea3fc2840c0e307b63c4a83fc669095541f606e80bc9acb07ec6b2408f8122023c2db507b81d207ec306825ea097038c825507984da00a283bc027038d3c7e0d48f1ea0eb0d047f6507381ba1132837c5d30b6d37ce0a18df29f973f2c1ab4e9d89e63a72836c3a1078d41ae31086270d151ef625186690f7a1282125c38d06e9090e12585af0485127e2ea849e9d073a0c4a688ca87cf0f9c1f585d71f9d3a0e4a68e8309de2352832c0d91cb53a0e4a688c689cf0084012846102ce139a6f0c0df0ea925364a6819d09d641ac83683a920ca3664270862720de18fc4b48de11301165e2cb8e829bc33fdc6f08e251d8a253c4bc897b12fa41c632f84b11cf941be0ce895ca0db2574279893ea0d706744bf494d89d6253427784ed12920ea46f284ef09d613b44a483a920ca1ac44cf494d89d62594278893b07522532834c15920cf1bdc370494da0ca1384313845b12b6259c7fb8ec51bc238944a6896312be258432d84b30c6a39f2832c16d09c93c961c2833f07e6407241fc12d1e490d1e206883f206a0d1c2f984109e4f0d7481a8343081504160828f26a0c70f04830c07b0186026282fc33f205941761f9902ca0b71434282505980620e143634d839b06026282bc38f00ed415603f8ffaa0a70f0478750518d021a1c07c504f871a101c1b9504d8e96015a825c3d701454126382818c9faf038c7eb504782a2136a822c07b00a637ec371809906a2042a821c01d1aed3f2e7e584bc9e2f054c78b50418aca075a81fc39706c140f606f83df014540ee0a98689073a135a81cc0df0145364e0848d93031540de1fb842aa06b0d041c5835ca0670e542695031819e0efc04c502f80fa0262816c38106d540ae0978e0d023540a60fe8076a04f030c1df83f91e1d3b6e0b48edaa04b01ec06180aca0470e3c1b9502181fa049a80fc1751bf94076245836aa03707dc6bd482f9a923bd2416c82f105a01da80cc5f70d65405e1cc852709b1405607b8d5ca027004400b80769b17362c088501181f20442807c38107e610a2806c3c50131402e035806f09b540261cc80e70899157e3db87990abd00260048098a00f044c6c5cd8b01f14016334866706ed0a56020833f0e810a2614481c88517044c14582950c613c5609a8f1485230a446af5003810a021c2db500187f202b2794c3971e513ffe11680aa9f8707ac7e14ffd8e06062a7fdc3f7015908a611480aa9fc300b47f04dfd828e3b6a215c38501920efc03d8dfd08553fe637e86d301311cee1bf833f06d60d5c39d87449fef17dc35a423b868a0d8a11ac235047616da7fac48702353fce078827d02111dd60858775097935760a68110837f01bc6ae41a583be06940df4f23825a03bc7914ee39dc6042a7f8c18d1b26042a6b2c0e91ac93fbe01883870d8d3fb61c983d506b93fae03f80aa9fd30a544464fe78a8a3f963c587989e030314780409d877e033c04e4fe384f604dc0844eed84fe3bb27f0c6c70dce042a7efc07d012d3f760a684da967b050407a811096773f7459e827916753f7613d827d16953f6e19f83589fb303740408fd787b6028a5a6c031005e2d327eac08101793f4e0a98fd1871e136a7e6c6f102353f263068e6e95f7120c57d4f4b8292045a78ec133090a3a2e08d8e1109790d6624183589c9b03dc08a4dc981861b1a6c1c6cf0319094e1c4825297d700740514be5825e046a129c0d104a52f7e312862b09492f5e29c853f03952f562e283551c992f1629c853d06c12e166fd809697031fc43f9807696932e145c0851d169122360a5811690cb14e429d806100be16323efc0e308991cfe0af815d1b511aae29c853b00e601c42c6468581d2114a24fc64f0d55001601e800517950d661c4851107e60dac74584288547168c2d48248821b06c413a404d828e) (ReplayFast.packedGroup 6 0x413631c85352099437632990dca2271e1431c853522cd1c4e0e78712a18b19b422d8dbd1f1a3a3c2d690c51a6245f48895117820e0a627f2c2051bb906460c888cb062a26027c5c53b1b2936fe6df86a29de311643dc4ee18f463f948c04ddd85aa377434d4e358a6a3e2a550c63906aa38d254fc5350f6d29662de868d0c721a4c75887d70faa38743c2911c832306444c08dc712fe064477089811bc63ed434682fd05e63bc43eb87d5062e377c52c82b92326445a52cca9f154245e452c50e58b7a1a4a770c19113024394770518b80d6097a7b6c26b1ed9439687281909d6314d47588e98a2ff0db41a550e582c2232a77dc14f03453bc677888e68ae718e48984191832224ac2b989810baa3b3c7d18de304ce1974347863912d225e448b8459096214dc15c8efa8ae715cc33889811bc61622826d0e521f53b1e1368daf06de355a6cac45b1d8d29ee1d484fd1b7e3902392d04d205915ce3c48980840f193c2e88ecf0bde2a0c2b9857d08c2365410390c28ae7193c2e88ecf04b217bc541860f231215f42018d9509d2081c87690c28563073c39887250561139e6df8e468143008c0b340038ba23b3c12c85e90c1e15d427385730142000c8c7918314f502862e885730bd20964307824901421132273c06b01ce0b3c19c40a18ad614ec2e883a909fa139c05051558cba368c3c29115055219d2541c5d104b217bc3078a8323120e6c05b844c94f7174453d4003816e000a735c14721392a0e03680b11cd529ee2f482590c1e15948aa844c8493116c8bf8d328323462c124892a831f063c027819084934644124868f04ce0c246f1919514f62a0c8cbc5372265465618d88caa32714dc4bc51918ce20924268868f0c7219741338b27162611642588b830f721f548ab8a4e84933e8c4c040038bf60dc46ac8003081a0e94124839b04b23cfa8c6c45b09d246346c7518f8cde116c25584a1023e42728c5c92b231625fa8c6c3a90a01462e133918511cd462612181f11cd545861029160a23b18e488e518788d238d28c2c20305f2455c6ee82d49c6b38d47de5183875213f46cc51818c7236728bfc66f06e23e248becf39095545ee0f881d8a2f3073c88a51338c72116489951778a7616228bac5bb04a23b548b9ce2910ed40e60419038a2e30acc19c516f871a11528b6c7210509028612c85ef0c1e40fc22280a107d9371612c8dc4a2d7023c0b3516984a2180a8b3d11d0f713e3e2e38f8ea2cb1744354516388a21e328b0c5e707421e828afcfd503050d6e1ad834aa16b35b485a84e0a2bb3a247c450ff8a6e43fa8adc4eb22b30ea46cc515785f23bc28aac0b10485454e2798e4886870d0c11d84e8a2a336642d68dbca29f16b4698514d82c2363a8a5c66d0c61437687790dca2930a3431851478a0235028a2c037006a0a828a1c0b7048545062588d24a27f309469284731a2d44f64468c22a27706140c08089017944e667e8cf708e6304a89bc07b0186026a89ac39509b536a625284a308ba0dd20b1c16502c636a2881c08f22050bc618c816105e143a617285b68867174c21990e886cb0e4c1b24593a13a0e742c94f7d8cba3df2899c65b22633be43b2512f872a0d923d3c7a720d944b62ea8554a1df00e401b8554a1bb4374877512b89e6252a894c67308de150a768c5371da110f61f5843d07d9449e2d886308b3b099c31f859c9b5f09b46d75125a0f218c2891c63f0d1a1164879459d88b21672890c4c50cd23bf288fc64b0389438e21890e28b3b198c2ce511d8ce611947de511b808e01242b441d580ea075288cc6f902ad445e32e82631f2144562ee86590ab1444e3368f92a22313cc491510f9c0606326c1c07d0196360a886c0f10211064e0788135032511f6016803108f9442e32c86748e0f1cdc38351098bbe180a879c53721e5045607c8114a20f0ebc2725105883641b2881c10502cd44062e385428f4b14dc2f187a4a1ff178c3d047658c721d9286ac63921a943f62ef90f4a1f70d547de447b9e860d3423d47d18bf6102a23dc639053e041c23d47658cb61f422c9c0710b2511ee3b2847aa1f33edc6b68d56a1ef16ec30050f5883618027b5c5df0b760d5420d8fbd1ed61802879c65f0f713e4631c8f90a1e30e541ae50efa1d63d0a876c021004a059a21ec43d06c143ae1cb835ca1d30e941f54d7f8ba635fa860cddf0f45376e83889908297052c78c43e1839e4302178c2f10b5e16d46ed43d187a20f842db50e7a006028a872c6cb0f19438e1d28db881c3038405350e18b4616b41f2434386860d8a86fc39506c143760e08028a1870714861835ca1b70d0c1ae50d980ae1d8421450d7933a25d486ac65b096219da869c04906de00a2868c07509ad433e2d684e8a19b1d7c3d550cb8eaa0faa864c09101060faa863c04500860612862d03507223f023b2c7650ce536ee6dd85b509c9365629c85b7075e0ea41da83b31b2a0d747e185549b2b09146ca824c9b13362470384aa9f833f042c850c3872e0712860c6590bba156473d8674a0e318e483850bf841e36ac17850bd816e060a0e2c5551f8207126dcc5fb1b71029604180a4a177325c10e8bb89edf18747b74125828a049285cc5c30c7a15126d7c62f04de36bc27450b789c6139423190b5876a00a26b6c46107661382221c4431ad942ce17c88e28e2f)) (q (ReplayFast.packedGroup 6 0x115c31386ad0bf2110c32e82670d1e2c647958a7e8887116431c865d04ce1a3c161c9911e562422150cf75133d070e2eb8e270c5e3edc1d4867105860a840cf81a10386110c86541c1903e20840e090f911ad0a86329847b02960a82103c4ff111a081c4a184590006099c3c48307230a2392446ca59111a064252cc2071286116422b84ff000618e47478e511c4e29643eb8ddf12de25b48bc88fe94b3392449e496b80e62962446c20712861164001865d0c7225bc2de8b1a840f250c22c800312e632ec27f8671000637042688191096e34944a1896b0cba13f422c863905a2245415c8ced0cee22343e18c231a7611b468a8f811ad20bcc18f8e2b1bc6081c47f4cbb8ce2000c6e084d1032212dc69289430cba13fc27e8459096e19c4268896f127a109c2df8d1f1f3a112c73d896c92d7250c22c80030cba19c46e084d1032212dc27f896b096e3a3c7288b1914fe073c8bd8cba9cf719ac3e9496b88b219441818ecf1ad2374c2ec896b12de2a8449e4dc19286116400189731286115c27f84fb09c2169c2d686a3170f18743564b7f865a464259ac2f711b52c6e8dc86929287250c00186390cba099c58d85370b2a1a4c3ea87850eca13fc0018e8f12d92c6e31c868f0f721f54761913311c9250e001867112862c6c4a1853709fe39ec4a184fb170d2c6e0c884d1096e2e0a4a1c6390cba099c34787b70f86250c38d81909287099c3479133128527d60f9833a928713fc13386390d1e19743db87c30006250c2b990a91229250e347865d04ce1edc3cc89f5062a34b418d8de30bd629fc58c9179163515ce1818dc089ff000c59a86390cba13fc5bf85731f5239244a54573933e2dfc00186710ae62e0c5c384fb09a115ce4a185d11d9e000c31c865d04ce1a3c76344ff92861974133868f050613fc31c8eb1131615cc29b856b132513fe4cf8b7f000619c427f84d109fa349227fc9430ba63b3c00186390cba099c34784ff170e3b1e3db87c321ad2dfe258828296f31764763494396f2250c0c884b70ce2000c2688b8296f31a3c13391330505250e0018943166b11644ba49438c72250c59a91af0faa1e143b28282966b250c001865d04ce1a3c7bf84b11f2214dc5c384fb16622be45978b830a422dfc20d8b05075e17cc59c840b060240d459a83bf16f13e4634782670cba000c4a191331efd3de63288f789eff2c7c58e8aed09f6413473f8b169e670554272494389f22e1c14186390cba099c3479130850725d4001c003050613ac8a8428380063e34001866d1ad60a0c31c82671b7a3e8c8d985ad060e34c48c2815511a216f434987cf08a21ea446c43e18baa43ba141c0031f1a000c3368d6b050618e44a18997123e242415c83e11cf73a3c4c849438cda35ac33891831b7a46cc74785a30b5a366427d81911286193c8624943896e19747998943084e16fc5508f9d1305250e47c8e7b12853cce482898d128a3b844c2428380063e34001866d1ad636f47d18e8f0b460c1c76789971212453c47840038006099c4cf828311e6080c17c91570f9e11448cc82da8507000c4cf82830c72197413390af1296454c3ea87cf0f0a1144479820305f2461471582db060e242c0aa8259234e45f419c4e8986aa3a22731c7d70ea23a22001c00309d60a0c2e8865d04ce1a3c6c781551d9e459473f892105e6262c15c88f30a6a080c7c89186950701ac226400391ae0a0c2e886390cba19c4168918312963b3c49082b91cc6064425b86770f921f0c70e8d3b2302262c6b482f311e638ac7bd890b060e000c5414e63929613ec6b68e7f06c6398c4c54d59816e3562763c3031e651e9e1d087a69d1310648364d958ca609b46ca4e438b76468c7bf91be85070a0c46b4a5980d6113a141c65d1c860a0c0c88999133e16f434bd1b91ec50a0e721845b0c72197413390af1042207c4cc894b133e17248a984f30fae1f5452c87510e3e1e144c58ec722aa264c744892105720bdc34b8283095a11cc7c4910512b13a263298e889d8f099c8c288f29c87197433891831c8606444cc894b0b7e109c7ce89930e361f243c891bf231e2562721d18308b6390c27d89991296256473f8f6b13153a267448ec69f3b17747ce51bf8bbe108430051bd8612296a8c3c73105b516861d085a09df318e48c38ef8a37701fc78351b99cea1c6a8dbce991f321e8a8dac3151bc539ee32e91791cf61c6a8d9c66d23630c543584f9d9f3a1c6a34bc65d05720bdc34b86769c57099c71551af8d2639242de8af69df314d477c91a29e1703bc78551ad840a0b5287bc5df084243da8cec66f2339463e8c7824886bf0d041af4a418b7e29028d5c65d0ce546a62e485c312813a2e0998e8aa34f0acc33a43ed8b5a0fb28d2c63b2151468e31b8672a34323b417a891ca31f0dc48c7519f84b2212e188884aa007400c6bb519d86e212aa8cdc5011a7d46660aa918c9cb3138c27286211cb111a62358469183d459e27c9166a32346440a9852ca32b01b403582cea31701c48c551938c1a14c2161c4f91c4e464429686210c5e0b0a8c8c52d212214ba8bec45b1b1e13a429285a71b8942563018601212a19ca795c5371e561e8a8b3c4410a5d42b612c90aca29f1c4c4c850d78c7219c449082b921ad3e2e3108e269d8f116c3378f8b1d8e1282161c2c3029a0a7288ed14f1b79) (ReplayFast.packedGroup 6 0xd54326865109623a744cf44c78c421874263811f094921f6001887c9593000c564504d80062b5a814c16b20c926ae279865313563a627d7c5c30f861ae47b9487f970e2bac326887f00062ad27d5d12b1d312e1e2f88b86955f000c5574881a2562baa43fc88110fe27627cec5e104a23c0a43fc30d10fe22061878de28be717cc1b8919d02ea105243fc88110fe353c4ec4f9989d634fc49c4f91871a14c23ecc35514ae1f6474e4f85a1f6385c52b4f7f89d63a627bac1e721713dce7b18e2703213d9e0ce83348d2f1a5c0c84f59895a14b27a2cad91d5a2bf277cd1b91421252627689489d1312dc0c84da7a2523a626a5c6210c3a1282509c65113e128462e18f628e9f3e14744464d8c9a1d3c4ce4a0b89f20f923a7c74f0886193446949d786aa171427689d693ff18747d749ef89da278622c84af08ed275e20c87a6936b295c4d5c7d71c3a250a4c4c5bb09e60d544eb8a568e9f1d3c50989890c9a18743e989e08e9f28443a78a1313121934505864d0c42389c4ff86530b8627bc2778e990fae1e4421085df0c0e18746b589b504a226aa3c3c4211ec61e1c6a5474f8e9e28464c486510c9a28426c9c61d0fa51d3e4c4864d0e9e27ba586c0e9089d275e6d39104928f1944310919a8e9f19343a784f3128d1d3e509861d0fa62c3432989890c9a364c4eb85c306aa44143a787831285364e32689e0961b26243268a0a942726243268a12961713cc4a18e170d352c262578cd094f303c4531c1351b252626326899d130f18748d846538c9a262432989869313298c3298b0d0ca6298c7a28b0b13d20c5453186531df229e44c486330c42187435a8de30b5a2c2427081cf09d639ea7a2c61d0ca6298c712831513d13be63298a63161a3b8630e8d6a95a318cc310915c959f0ea42744a63959e3a3c5314acf959e194c56886231cb13b1e30585b69a330c3468c4acf8ca6281a531ca630ca6262a1b6c36d0955298e30e86ad0ca617ac2d68a63131218cc310820b159e1d3476381cf1cf53b7e59e82989d270c3c76f8e929d970bf41754e759cea295a531c6531d962a1c329800314c63a9618782fd1d493b2e77086531d9618742fcc5f90d5d3b86329820906262b4276ac4f91a8d3b2e1048ad09d8f000c4974ec38cb216f47d54acf80062b3a73dc5bd222a3e6434949898ca2194c4c44e59861a0bf468c4de586321ac2568c00315a137062ef85e114e91da620c83a10ed136fe2058db1871e0dda6cec08902cd34561cd902899db13446934363837e0d8a28fc4210b7a147c3c3869299770c5471b4c23862a3b125c1c2630c8e1eda119c39b1cdd06be0f681af0466074a5bfc07b01552de626e863096c704a409186691eb12c6e32486a296333344605847319952c5663a8c7908e62fea54fc149021d081e2e98206953314e48bb4a7f81924222114c0c70451047602e811c94b3190c7654a578c7e454a4a1c6431b3923e62e38ed4911b010c7a247938ba23b3a144c1ad0511165e6bd8077008610320e1c2c1038516562e38ed503761e4a27fc3551b8a105c8368f851b39139e89d80db030911ee2e28e888563099c1588e2a88d713ec23586a31b7e18742d686ac88d7168c2d38de50d590b0e18a82c288d3049c00e80fd017a060a231c3091bb9110e18a8788887b0c446d8436387321132161c6b10d661874150c5a30d490a0e1028f72840f110430741c383ee0a62001c65d04ce1a3c0018207002e070c14182a105720d8c161819109da243a1b1c90f09e6247a161c207002e070c34782670cba000c14182a105722484747845909d618e473f8e510586246448d8ee10a910b0e32e82670d1e2a647958a56854312c422c86390ce210f2141c1c3040e000c141897309e624f2141c2830006081c00b81c3122a13ac31c865d1cfe0b0c6b683631d1e394472c8e4d08d20a8429a853716290b0e17a88e48387005c10384eb000618e432e867104ce1a3c0e1819109a212dc2778b830586116436587c121aa0ae448f83a909cd0b0e0e18191096e19c400184d11706081c00b86390cba099c3478915057219dc67687c30f6e11ac89e41c3802e000c31c865d0ce2099c34782c308b212c40e182b9087b43543e187b716c62e0c0a990d1059d070e16181c3002e099c3478e8f232e246a161c1c3000618e47478e511c4e115c22142a184ce1a3c3dc87311c5623fa0e1c28308b2005c00186390cba099c34782a1133e435c0e1892085430a0c22c820709d618e432e82670d1e39fc15082b921aa262c54f87c28543005c49041c38f861ae43db85951ecd070617a8a54802f081c00b81c104ce070c2798e5111f20c248c288de8387081c00b81c109d6000c31c865d04ce1a3c7bc897308b23a3c72882c2838313ac8958f79133d005e10384eb000618e432e826705a20a842778191075235b40e08fb71d1e389c0aa84570c4e118c35686b10b4617e4183844309620c540b38011002e020c21e81c305e6165a221c65d04ce1a3c4b68f2b11fd070610382a1000625d42588459103e2084277819109d62de432e867104ce1a3c1688e270c4218bc22189991df2262c2eb81c303822dfc23d44439c4e118c7db84eb22ce11042e9894d2192059a150c20709d62de400186710542064426884b71d0631e42878d2685430a8410384eb16f2000c31c8e8f1c4e)))) (q (q (ReplayFast.packedGroup 6 0x3c0ff86530ca218847228a8d136a389c537461580062b4a134c2690bd307fc007864d0ca218746b580031d4a29922dac003158d09a6329864d03fe3e142dd85b50bd206441348a108bd307fc007864d0c4218746b58e271d26000c52e45b58ca619340ff8f85001e17a4310861d0fa635ac2da45e98c9a194c0ff819114221f543c2865d0e3516d67138a668a8717c46de44c793c615744ef44bb90fe274a0ffc8c703fe003c30e879b12c1100686786b485b3364c00742698e2a46fa0ffc61d001e35ac2008653098e170c0ff85df05b209a43eb8791237e180c53b8251148d09a61d484010c9a131c32985c30c663a642758d9912ba46fc3d7878504d2256a16cc6530c9a1004263854303fe0b642e1868d001e2b9c5348b8715d246fc10286590f5a1eac87f8e430d720e7c2598e990b422b9216cc5c3097643f453b87ad0d723ab20ffc4010c9a194c26385c303fe0edc16c8afd14e23d1421385e11f2d0b66263894683ff100400786530c4207fc56c8a69170e2ba469f84eb236d07fe26382d903fe2bf22d0c4eb1b310b661d48543001e188430e8ff71a7e13a427582d883ff0ea42a184010c9a194c00786330c42187427084e909d63a643eb87d51c3a377c3c28fbd04d21cec16c8ff71bc629c40ff8afe85b3194c2008e990f9e11440aa830705b242cc7158a1c8a8710043268653098e170c1a78633157e297c2f085430c06094451945438f5e1eb43c286b904d2392c74c8abd22b62ab2263c00f0c3a370c30e800f1ad6131c8d889b0898f187400787d32362276c30e800f2362194c20085c3069e18844f689c50976389c4e744bb8a6a069c3d590fc8803003c30e91b114250e8e29a85c50b4210021b3cee1001d0d4e32d83690bc63682107c2e7041d0d3e752800e84d3196c6b1400f801e259a109c39106e907fe32c85e50aad02161d485d30c1e0fa40428d86837b17144a184ed0e9d069e3479160801f1944263864d0ca618842e189b5001e3d8c74c8191110242bc4ba8faf0ec9003e326865d0bd20d9c32985c30c661f5c70e8543069e0d4c85c802f0c9a1f543c287650f221f3c4da868d0a6a09dc89486730cea1c6c74484bb08ca3dd475881a703fe16d4781860101aa09a40078429037a1d7444986c4801f19cc25d8e890eca1a3400790af112506f621486150eba3a5445586c4801f180406a802f212a1b24007870b074606f410987a08c2b10a44428dec8b6b07fc2f487d50f0a18520ffc64d0faa1e1431986731d120d9c3b281ff0b69185632680030eca178430a861715a22b241048a808c2f24bc1048a8a8c2b177c6e08209157517a61b386530c9a1f543c2876503fe15740c885e90bba16d22f4c6330d1a194c32687d50f0a1f5c70e85c30cb244a42a1867308ca3ac47368ddf054a15622dad0af16390d9e32987d71c3a1f543c28ddf136a1a340ff864d15ee21fc57a86591c3e39b4152911283ff194c34b89b50ca61a5c2e181ff0c9a18cc43f8af50cb20d9c3c687c10f9e369a2aec6591df10d9e3af864d03fe21fc57a86590ca61a5c2e1868d0c6618842da8aed22563a643eb87d51c3a1e142a18e6d0ce612b42328d4b1d620d9c152855c8b6b1d943e287c315c61ae47bf8d3e898f131c50a41ab835608420ffc651098e2854326867b069a1e0c0c886530bd2131c31986210b8618547b187d50f9e1e14228871b0c2e0bcc2da81ff09d2055417282db139519ee32686530c6619ec0c886970b863bdc7b14697898e194450a467b8c9a194c3288633215e19ec58f87650f92295470e91008cf742bc32686530c6628222f4c6970c3e193432986510c6635fc2f485ef1f16064430a8b2f13562a4230ace890322170c7b184ef0fae1f5470e87670f0a42e438d867b036e1854159911708f128262e185431c3a1f243b289748d2f187c32886210d2e35fc2f485ef165e2a444d58e27164d26ae32686590e3643043e447838ba61e0a34bc6970c66194c2e985c305e638e43eb8e1d0a860d343c1c4410752282a34bc65305e638e43ea87850c3e131c32681910e3619646bf85e91411131e32986970b86193426381911ec618cc74487d50f0a46aa34bc6510c9a188c0018e5915ad131e32986510c42131c3e487c31c3a1ae44a18e2715f1131e32680030cba131c32886330ce619d425682b3033a151456b8531088226ac55a454585fa0c3419a44c78c9a194c32886330c42131c7b9865d00061c6c33a8ad503220acc17e830d1ecd131e26386530c423a742a287c30d721a5a2a2ce9d0ca6131c31085450faa1a5e7138faa8a8b18cc32984c70b861e0c2a281b70c9a1a5c74e8f850c42187432e86730cea12b415984a500063b7c7138ab49dbf0bf476f4e9d8ca6131c2e1864d03223a247b187d50f0a19748d146978ca6131c2e1864d0cba1a5c3268e9d0ca6131c7c28f8b15d93dce3e487c31c3a1ae44a19064898f1934328904d0ca6194459885bb1d3a2c7c26387af2111131e32985bb0c9a18cc31187830f0a15140db865d234619d474482b305fa0c3426382991e320baa74ec64d0ca6194431087651d3a1f243e187910d7241942dd8f7300062b5c844d08904122a42844c5e10c06094452a4f738c421944329864d1d3a1d943e186b915f241942dd8f7295f33eac57c506596622bdc2e18f729d3b194c4a187950ed6) (q (ReplayFast.packedGroup 6 0x18ae30f86a28b67143c8534353897a3a2425f41df81e2077a15bc0d30319077e09a81088393010c023824c8283077c5b28141055214ec29f835302820c1c0ef85ab0b6614e429d81c9048a09642c785888283050415b832116ed163e31285390a76187c43f42b7856e235c18885ab0b66072412243b18406377215bc58f1215072629d853f039105062c7872d16ce077c312862b0c5a187c15b8b4302820a7475b8177076105060a08a5b0622270215bc1df16c214ec29f82ad056d050629d853f02820ade5a981c983e2075a0a0c1df16c20adc13b85390a7e0ab45a18887110201c40a081c91675221e13b81df16c203d45eb8b3a9103048c0bb817102f62d145a38b37018a3fac430c6d70dfe062a0e0c9ab15ae0704554472d8b1e18b439689371cd2242a396c72d0c3e1694352899e8e5b0be4479458f844a14ec2c7853b0a7e0d4a2c7c1cf13250d4e0ed8b58861714ec29f8fc68467259c4cf84ef1301084e32188aa83bf14ec18581df0d1214e41098e6f073608cc19685308617077c1628bd70a7214ec1098e6f073608cc2d2861f0d4a0c2c5b985390b1d0c2e2d9862d05d20c9c3964247a37a2a52109c1df0d12169430f8213048e0c2c166825d136a2202185c6250b5616c4315853b008a010c02488ad081e129c4438b7d1129084e0ef82330d1214ec29f81fd03ae1694717821306160d4c29d8045115a21845ef81cf112a2d5c5a0848716a90d4e0ef8585046616ac2d2860f0892207c6b3430b846616ac2d281df0c1e112429d853f03fa075c2d9861f113e0914166831f110108ce44983070a7208cc590835303be0b141858aa3159a272c52748938b560d4c2d9853b0a7e07f40eb8245046614e459081df056618b42d2861f058a0cac55186a505d2293c1318645164e26ac2ca42478a7214ec123423384660d4a123c39b1f9108ce0ef86890a7614fc0fe81d70b5616cc29c85a50c3e0b341198325063e0c9c44f82470d4a2d2406e839b1ebe39ba119c53b0a7e07f40eb85ab0b6614e4122889304b208ca440c6a51ebd0d4e0ef82c517ae22040ef82c517ae14ec29f81fd03ae14e45ac8b4f039e0d4c54348818a7214ec5948aa511022942449c1df058a2f5c34485b30c5a14e42d2861f16920cb435282e916e6163e4498b4e86a7296c0dd8a2483bf14ec29c858903fa0d4c2c78073136a0b3c3c9839d07220df42ff89470a7e075c2d585b30c5a1694307826906620c945a482e903be273e4798987939e24da0efcb4d168e2dbc5b68b4b16a62dac09e80d3007e077c02b8e190ec20fdc2178b371eae261a4e7c2f9133d272e47c91631ef527268098d76936b16ac2d2832b0c1d224e4d58893155126ae70582fb05f22a524a3c5390a7607f44a3498796662da41df8b6c928f0e5c2c748ab8b862c2a449cb2b03762952442c5390a7601bc036858c842714ec29e8212910306ec5a7487f8d160e7470747d9a0161f0e1cc84528eaf1d5c4be47ab840245d21a9c39b06a51e860658783826a062a3abc191160d1d3e1cc8dea8e7706444be471b98f6348428a8d288e3331ec692851d1a411c2e6678c9d04322ef2364c2fb17011afe28d85191a3d0ffe1ff87570f891ad62e486351f2e392234bcbe907fa346a33dc6351d8519d66918d1d07ee2fba335c66909b5194e2fb83a5082919462f8866b223519363248e5e8c6735b46ab90b68c2f00dc80d4615871e013424c802506e517ce02280490955100620088d08bd318a46c444019262058420087ed1026353a200c30d12610bc60b082f10c5218bc20045e582663c1a2dac04920ad16861358eca88f713b423d455d9a6216b4784454382ee3ce2124c45b075e17cc124422f8bca08ba263c24f05e642aa25dc6630c8e3bc20ffc65f03fd124600785b1076a44921d8d12709d10ac633082b0816b0ec405a841486cf1afc16d43538a7614e42c742d98b7a1a52117c3091c56073c38c822e84d307dc0e341ff8bc6367a00bc26b1cb1003e00b800f1d1e003c31082691c4e19340ff81910a86194c328861d0fa6131a134c35305b209a21a9cb87001d09a632681ff04d212c432d800f0ca61944319861d1b860d4c55087d906cd0d4e007861d1b8619340ff826909621944319862115ba2b8456f8f991d85005e329864d03fe09a425880170c6612440c887d906a6150c3108e27097512462818490802f19340ff85430ca215742d08017139116864ff800e8abb18cc329864d03fe09a4258835307e2003c32886210c3a16840c885b51ed6389c2ae45b589623a341b345a18ca619340ff82690962196c2a186511c8628322aec65110fe2bca248c4590cb612c43468a1109de3ac43ea876d0f0a124415390d48a87261c0074367965a0d4c581434f8a6a275a134c34f04d207fc007864d0ca218747c68e931d1e1ac418383670c2a000c497871314710d9e0ff864d0006194c134834f001e18747498e8f0d5a16b449785a1236d0d3e1a7800f0c3a370a1a7c1ff0c9a0d3c2ae836704d207fc32686330a8606442778f9d000628d22a1c64d03fe194c1b38f851f162aba1b3c6510c9a07fc1a785b484d307fc007864d0c3a09a471283670a86000c1878a608a873e34007426984d207fc007864d0c3a150c53e8db30abb000c562454383fe003c32686530c3a185c0c88d6b0bd215742a18a888c2f) (ReplayFast.packedGroup 6 0x3f8a2b4c0dd0ad1215e1bf89fe802b0e3c00a48558cca3792428c45d22fd21260618b7e908f003c7504843801e3a6a14dc00f05350a76007829c8cab003c32a483d82d63ee227fc64309fd1c5e2ee87168b2b19142ca4835801e3db2419c63b1ef90a560188294906316fc882453f8a7e3652415c011073a07ec6fc4827a0021454887482581de0422411c3bf0f39207e09680ef09161c947e640358a2200d210bc2171ad224b448681bb192e07340fa881b83e60cca10bccf31ad208340e58c972176085c66490851aa1129e024804508b619a4253481780920114409c45b20fd203e2188e57081a423c79e48018af635f23fbc14d1fba1fdc33484d28fef053479b429f801e0a7a3f4ce0106a502fe0088d668117100c05f80bb08a6113404585ef20dd1f860088d148f9b122c81546c380561b0a392c6dd0e8e02b4005836a86170514185818316c515a620380ba89730edc19e835c86e3010425c84af0e4902d600885fb0cde0dc42b48d59016a07446da8d73024212aa3e5cfb706011e76065902e8edf053452741638022058c7b246138966468a2f9c99f09e226021f0c5c10402094410f4317802218a431785f322fe00a2034c1771ce5019e099811a80b3109c20d8ab6807300440fd8076806f00446b24035827212141a98e110f65005624c804d004a0dda009cee701c20cda008c6131002004400188168023207c00885ff0072150403380690d91004630983170026217c42b8aa50021004e00985711025004e01b8015006a0b1414c82f30c26203c3d1876f1c5500461f080590b4e00dc00a8035058a0a641798dd90c5e18a413086130f3a00e431e85c30f96004c0088e370f360c1c0b388631bb9184e3e587f680731f2c3fb87e90f9a00e43ce801505f2206c6ec82610c26178412886030fc21eb2309c79d05f200e41848e2b230a1cd43ed86950c26222240dc79d05f200e43f087ad100a0c2471587350fb61a5431a8613113120162f091688fc334ec7154039802a0c5c01b803910aa3d0c2d185cf10622a943ce82f9062e099c42f806700d21f843e7845105aa0c1c8588de30b211f863ce831722ae21423e6c79d002a00dc01c85b91e8620f2309c037007200547a185cf0f3a184c31a91ad132a1ccc2b68ddf0f46228a3e5ca8100291e761f0881a8067190401946c99d1e1632019c2f71fc900560198069103e019c74786c90b22207c00a80390cca208c88f46c9806601a4033858c8633190487242f186320bc22b5c5bd08db0c2476940658bee34b2031cf7b037611443e64033903e3ed401983e1060900ce236803310e219943f0403387c201642d1803300c622dc4238f7705ea21e2031c79d05f620d47bb88488067019c18b801503a615c42bd803707c200cc42e8847113a229c0e78e208067098c18b857107c201642d1868d006621247bb87ca8067019c18b801503a60f8402c85a30af601940318033006e01a42b588a1112e21547bb81cf10ea2ea463f82190fe115ae01b8e3088db00dc1f0831700ca004c00a80670d9222cc435884311620bec54381d3059e098c2368899037630bc09391b3024511b61f088b10d1a0c5c42c8035007215ac44588a50cc2073c7958cab08da300a364c06500ce2014167883307c221bc438806500c6019c03486c900ce0c5c00a81d300ca004c66d8cad05520ab46798c45062a048a402c06700ca20141678035007201a47c684d7104a0ae466b8c0d19b211cc400482587c2206c17d87e8900b21241f088b705f60c5c42f806500c6005401b806700d2074c16782b9190e328c0dd81cf114215ac45447e18f3620921f0c3e1100a207c00791450c523b3c2d186af062a1f82411c5a30d59202e6628baf043a3212402c30307c11fc6102822e896f191476643e1903e371c25b87f1060e0c54412882707c220ac4e588228fe33b1440f44b7951a0f84032803700d2136c4058817100a20043f887e9096e06ec64f4aa5862e081410188309547073c0ff4a8d88d6207a545c27d17612a2627884271a412a1e31a864110d51e7601a803705e61e746fa4a81806a00dc00782fd1a99225e2bd8571112d29c61aa84f314e129f62138d1294ef174458d4a719d6a385c69b4249849234ca537c5351c0921f62de8698862f0c5c6b7881e8f0f16f43c34317862e394443e488f8cda3bf23c3c5030f0d0c5e18b881e907b170c2e5883c90fb223c43e88b28763172c1d84877840621da532c64317a929861ba84aa94bf23e417a91728ecb39d43b243e18c9e0f8252ec33f00ae1d2c78d836a8acf037452e435f83e20e442b2858c83ab0e2c1af408d817a008400f808b011a159c0ea837494bb0e34203844e94b700ac01d8dc894a3032482c4a4f9dd6003c8084a479bfe062a39dc73b12b928ce519893694731e1415c8676946718748d888c0942719847954a11959e1402505c39d09a528260a481a293db013c02989ed023527fe19f836a93db1bc43a3836a93c73c540c7c6e30e02063a361c6c31bf640ba4efc1fd1ba1276e1c484291bde12f24ebc0f31d15274e2038d808a7b14f45bd49b5825a3c2a4d5c48b1e0d251e1c190868d370be434d48ad8b561aba455cd490f65227e0a18eda912b05440d1489381be068a29ec5390a7a40fa443c073022122060b481a290ff3ec40ac462b8b4a18aa396c3db2125))) (q (q (ReplayFast.packedGroup 6 0x26943cd89a68857272c020803f1072210441b85e30ab61e643c589431075006e3c98fad0ba229dc31b859f05fe1924354832f02a2402430785ab00362d8c32485711f5a17443c98a7705fe12c42b185730c6e167c3548189065e148c0a88ee72012183c2d5801b0346030406c8dc50cfa15047c185850b0e3c5c2ff81d9085643b426e8375095606fa215c541225e3bac338842b0f7e0de2215c42b0fd610ec3868cdd0c3232ba386c70d0e521d7e65882ad189110ee21d875f180e0864514470d99822ec410c870c8e530e140f38137057e1ca482c886f1e5e01045e447eb990232241568c308857272c2158c8f19262e8c648903717a510ae60a842b15162e4a215c70d04fa10ec60c842b17851c3666f8ce118ba2f741fb83bf1e19006e33e848f0036006413a8b790fd91aa633e85850f263c5c2cf86490672096412e86a9218e44ec42788988d5318dc3c984b10ae63c5c19c80e104b241ec71b85411f0644bc77586a9192a339460d8bb71a0a342c13e83bf121d1aa62c28a7709f61aa440b84cb11311aa62cf89e51406140c4fb459f8f263c5c2cf4619855a311a2cfc4ad0ae6158c2588a7709d63eb4179870d082e1aa42e287eb106a190c4a1835514ca1e347c386190b3d20d63c9836315391fae2b98563096229dc2758fad05e6272c3cd87a986c6292a3cdc64504ca17144a183550f1a3e1c2cfc4510b3e0b52354c6370ae6158c25887930d511d7e5c7832317251c362b987930ba23eb42f68eeb0962183c1908e37183a15047c18c9719ce09f449046a9921e272c46f463789fa29da308c025004e09d22f7c07500e2134a2b9c57b0ac612c43c9857111d2262c4c189191ade3dec71e890086c729dc27d86491c8e3eb43328e370bd63e343e9831f06421a2c1b186368ac715ec2b18fad05fe24b22b1cfad05fe1e4c2b18a951f5a0bfc3c986650f3626e22b1cfad05fe15c4497856311f21e343af89370f4635bc47b4563a13e28ea258c3071c6e3eb417f8937060e38dc2e885710612161448585ef04b237148c4804301ba297c05f8339032e235a24fc3091449123e0cb819914bd068613681c6833f06840cf8a5e8903112422380bf0c1a0ce21e3c1b30b6d0e7e22d914a85df39f4308848e85731ea40aa8d3084e70ecc24842718cb6368c3c28ed10aae1204339423b838e0b044fa415b84e6056c17542098572197433b41658e1a0cca00bc2ff02ca127c00b8dc70d4e1aa432485a70b72259c479898b133a06ec15c865d0ac612c46cc897482cb371c4b381651b8e0bfc6b4898a82cb0bfc0b286231b8e346446b416589fa371c4a583550b8a13ec4c08541002e191c27582ff1ba6266421388f31a6e1e343ca875f0ea61dac23d83c713c225641cf89751a6609240b28993041239a43d187ea841318a4138827304760c5a00bcdc704120bbc00b8793141d0bbe10482ff1b8e2a9c6e986231a322702104cdc7041226042b98920841329bc17f8d69116a371c0a084ed131624841aa864304123de417788350fd613740db8fe7108629644c987950cde1dac4f0897494df371c4b348b59b8e22d454d801713b122d617f8a7a906b0bfc41a82ee915f01cc751489b83ee07f414f4033861200ca448c26514dd0d161a28360910701f40ab487b853609b40e9486d81de3f8a42dc3d706b9213601580cd0d8d211609984bf1c22019a40cc0cf205d203607981588fff14e432586308ff7053481947f581e6121408d47ef8186443c42447e7866607cc14d4711871a101c839425784ae02fc386c6490d1620ac19a423b83aa08ec89784a08cf3446436c46378ba2183a2ccc39b08a9158e31b8e610cf1151e2b18d7088fb06640cb8076850b00ac0178031005a2ffc5c883df17f9088e1878eb91eed07fe40687f505e600bc016854705fa0a1443688450446098c0ff889b08fa19148b641ff908a15ec457802f116a35bc1878f7710b617dc1f081cf11061c346d181ff1f462242111c2f30b32170411188ae850b0a142e587e6850b1a643ea87ef0ffe190414245478fea0bcc3888818844700ac01780310af6226c2e385471c52088a388c7e70e22080c100884d1ade21ea388c5cb005600bc38886988feb0bcc18182ff1f3e1ffc3fa802b005e1fbc32382850e1a1fec3f385cd0406088a540c0e3089d0a16017802d05091c463888222928f093c425454b898a152a38fc30d128d152e3348f9288fb00bc01886450a950a163b3871f08fa1864142474f9dda09fc38486e710490046008874e94bf00447d94491802212422dac0110b69294600890be8c670044319420f8022083a2cbc0110b2d293e0088d5693ff004485a49498022434a4a3c0111a9d22de0088dae916700446f948b1802241e2454c0111bd11cfe008873e914f00446d548a5802235ca451c0111ca5219e008886691430044709489d802237e23d8c0110f6122660088de6912f00446da488b802236b21d5c0110755162e008858a911300446bd4029802200a203bc01100ed22065da8219191921e631e8d788f83469441987c090eb131433491211f2605dc0b88f910f7d02162d78084806b0e2401a403384ca00ca2d9c0cb0b6521c602089468bd318bc2f4486f80762942435c20314bd218e0a188808d37172c34d485f89de252242ec6351cf50ac618482b0904b04b4412485981e2) (ReplayFast.packedGroup 6 0x253a087c2c50c921a942d28d690d4e006c05b8165053a043c760826903ee1634011888682cb09b4134410f816e35743b7814d004619a40e3823b00ea148c26940b7858a3dbc14c876f1d75004e32486a50b4a158c00982c51ede0a643b7868a80b312dc3908d368027192435384fb016e0b4402c86490d4a168c18390b11ad2390400d81fb00263cfc2c686672236095c45081651e5a091c64183fa802702dc1688059049e158c18386491c82004c35285a3216235a400d807306fa02cc1ce839b07220e5c112842b039219a433f83351b6e043c66d8c8d19f62ed467b8cf919fa079c06783bf00820cfc09f86c506c61d041ac86db06e212bc42483f50745043e05b86490d4a169c0de810f02d6422c0e88c211a26346c68f8d2317d211cc57d41d18036468432486a50b460c1c85881d1084e106c58041d1803646841688059049e1924720825306c60bd4210891083930c1c02c839707360e7403080b70c921a942d286a702ca0cc412281d10c5e2de40dec2d30ac60c1c3248e41002607245cd8c6318ce08741df81bc83a30e741cd839700b2018418381650662091432486a50b4a01cc803801b01660e442bb81fb016e158c72080130b4642c42d4863112ce074458a801f004606c410c824c848b02dc1688059049e0c1c3248e410026320c67d8bb519ee0efc1b142198c921a942d183072162016412780b712ce0b442d3801b234213a40b381750816129461384b106c62c042ad841b1a3507462bb82d104ea075c07680ff0206072410c82d303a22e6a10cc39707360e743388c8319ee33f42608c1283a30b4c10e8c5917ee1d3c61441c9991a0b4c62b40b78c921a942d183072162005c49b40b380de01d412f40598c920c1c72086a700360cdc02c8fbb0a4a166202cc0b3060e0cdc2b186491c82004c35285a32162169c00d80b7039206740b5843b02c228ec02c870a8393192435283070b4642c446b40b781660c1c2b186491c821a942d4801b05da02dc2d4830705da004c2d190b114760c1c19b819d0b520bb419985a30b4e1c2c02c843b0332010c05f83910815016602c8ed91595016602c8ab108422aaa05bc8c10167192435384fb060e0ccc19b85630c92390400986a50b4642c42d485a70036127c0e482450546036477d80b7016605ac69884e90b1611840e8837b04320b4c8d08c5b05a6006c22583430ab631921a1cc67084e086c1294219860e1924352849f05460ccc19b80d91df602dc2d185a9048a072405985a702d6162c0e88d3109d211841bd8d691c820d0c00d844b017e0df40b78f4b0ac6004c6628cf9008215cc10c8c8b176630446218cf504a623a40f280cd01de04b41aa8fe08ae7158c18386491c82004c5da8cf711020efc129449f860e192435285a32162091c66283070c92390400985630d4a168c858849f048e220210ccc8b04322eca21dc411082a3eec8b7424785a210ec1234563860e35a42b181cd0596206a2b1cd69060e0b14199833503e6071c01181ad1e9a0a721d1c68f162e2bb452682030745156e5918b0106d22c4a27fcc751742409c5e844dd97d221245de44b18a2a144c68f44a78a2a313a0e4c5a90b46072221dc2f5093d10ae018802f00562e921fdcacd06122a121b1cd690c9239041298a97156221ac577425384a606f618481bc84a7005c51741b9837234bc4a54217835a15520ffc5c71ccd06e649f801b089606e413b81ff05ea080c7bd8451042e2b7c2e08ae31ade299c733825115b615b41178adc842f06e413b801b089607fc00d821715ee19948d889d4842f094c4a584210bbe35bc8d98217135d094e2e08f7b0e621db4228825315da198c1fd836315e90fee28183691ab62baa1b1ce670ada2bc2129c4210bbe3dec398876d1ade085c535866304a629b46f18315135d094e28183691ab629a210bc5c11ef61ccc3c883fa83ff006c0ff801715662ad421089c3062a34320ffcaab05fe085c18689cc837b290c6b78a188373290c33291b11349006e3248fad0f2612c42b185730c6e006c0dc81bd03fe272c52141ff953606f63328e37063e1a2a0dcc01b1f5a19240dc81ff063e1a2c33281bc83ff06e471b81bd8f2624820dcc01b0ae614d42b1868f096229dc2758fad05e6174432482650c8a272c0de81b903fe0c7c345865712861e6c3c6841708a21b2c6e287bb08b2287a0ffc573037a0d5425886370a823e0468341b98ae606f41aa853d14ee3eb431b82f30962158c00d89cb0a8215c427581ff0ba217fc3248669094e3d943458f8105120cb418f832b06c631cc6818c8f0f3610ac663813d0372094a1b1c58506560eec05f41bd8962158c2b989cb0f51006e2b987930ae2167c2b1801b037a10ec31b879306c62a6a21dc91112360e842e382030d1e43fc3c68943122506f62e8879314ee15cc31b859f0a6a158c2758a2714521714515894309fe1e340d38a16803706f42b984b10ac6006c31b8a7709d63eb417985d1087506f60de873309ba1e642b884b10ac615cc31b859f1396156c51e87a31431156e70e868f0b8a250c5228a1d14920e8410287a4837b15cc25885631396006c2cf863714ee13ac7d682f30ba21eec27d843b1432286c51081bd143913762b984b10ac6272c00d863714ee13ac7d682f30ba234ec3c587bb087628644a18a1c8877272c6e28311082e)) (q (ReplayFast.packedGroup 6 0x1704181899f05e618bc34c87d70f220b44713894a85a3177c2e090f4859b467c14390ac83ff13340ff42c389d627fa158c8d705020a2418382a38c5217e2144c30911790a0613588c084a714b4294824d829e039c3f0423b801e4522008c043002106e61ca86810d0e0a241a28630836f0ef41c280cf08521d743ad873d1bf6361480641a7870240720bec0f30712275c7448844824b0f5c84941158aa235f2087c0fd0249018e0778be480b30544269401b8c92006c08782f305fe0c0c08a805900c635bc3328e7702fa1a3c0dc830704a60a0429c85d50ada391c23587d3034e18c422b8e910aaa06dc141824d04760a8c323826505aa1ccc398870f0562263447583e112050ac63478eb28547246c48a83ff122d08ee488895111f6191c11d42818c92006c08a80630cca01643458e770d9201c423584d284a7018c72a806303720c54087817d1ade0bcc2f889b11c561ccc6ef87a313d506e6762806282fb043c17f8303121a018c0878d6f05fe0bcc00d82530c92391c08782ff00b215b449780630cca160c324868b1cee35bc08a801b02fa06fc26987d304be054419c8307037224ac49283ff125105f623580638502043c17f811500b205f44b382a3056224dc323864911e625d44c585c108b20b0c4c986670d1639dc03184d3060e0544435824f06710b0e29a82650d1e197c7c742818546043c17f811502fa259c158893704ca1a3c32382f30c92175473f856d09d623cc4ba89811326080c22c84af0a6e177432f90f30f6e186c36587310f321c8c3b182d508ee0d342aa81b705020aa42ac42b1821e0bfc49b88f309f60a8c132868f0c923a044b38647022a39fc4a5897513160d5422c85351a6e3e943c642a3821e0c0c49041ff899e228c425417d8036266202cc10f00360c7c02c8ec513310166151810f063e0acc179805911e635bc6f188eb0562236202cc2a30586043c02c86a1065a0cac18f82cd022a0c0c179830b03fe248415982d104ce080c34786490c8e0d0c4c589751042264c48584590cc614dc75986cb0e621c7416d828111ae05540db817c8687099c2ca41ff8ada25d41a184590cc607fc29a898a8687190c323891883ff099c34786cb03fe24820bec17d0aaa02c44ef430b821e0c7c76242d184ce1a3c1288309056238ac5ad891b12da12ec39842c38546043c18f82b305e6259c6b78de311fa0ac44af42a3821e0bfc493810f06560c7c08a830305fe006c1518d6f2162378c75485db0bee24bc48686471252237449888f7124a116432f825104c6073c1b48b510abd0a8e08782ff126d0166087831f05660c0c17f82f30c921a8c73f85a30bb242c44a5896700b224da13fc1b103ad0166133898b11e624841aa805884af26f44e389a9139627e20dcc10f06060bfc0dc8a9284a723dc49888dd0f5624b2126c10f060606e4487424781b601da10bc5511f05045610b91b3022a259a10bc115118d06ee06c80db0671045608783031f3e04540dd8a9b236626ea0ddc24d0036043c1818f9f022a091c7c081bb042e38fc490421786aa14242258a7d123906ee08a810f0606246208ac24d0a123e7c08a810f05e6006c10b82471f02094c12b82a3084e0b0c225827f03760d5464c42c384ca080c71f8d3302aa0b6c22881ff83fe262a151c24704ae094c10b8265022a080c1268f9f021e0bcc00d8941037607fc22882db02aa34cc284844b1272108464e427f848e262c8d988cc84af043c1818f8284a7043c179824d1f3e006c10b8115048e09941018945130a06ec0ff8a5908a21e5416d875302aa11ec6998952842f09347cf81150cd2043c18182ff0c92248c12982171259094e0dd8a590f2a1d4c23d89251c7e24da126c10f05fe09344958669021e1924129424d8cd2043c324824d04a71314345832d09f614b2126c10f0606245c08a8f9f0cd2043c18182ff05e6006c324845b04a617541264253927e099410189771f0206ec0ff835508a20b6c0aa8d331f06112c0b28c98849b16040d387fe842f14e42ea8581042d086602381f100ed05f6121830b02f90456334810f0c920454262868b063e3e8c4794115821e239c17f88dd0d1e091c47481150c92391c10c88f31ade38fc6de828311c2176c1a742478cd2043c18182ff0c9214e42ea85811c8e085a11dc2631425086612981b8842f3d940d3c61121860d7410b4115821e0c0c51691b31345043e08781a711b635a40d388e90a6a192435384fb0432043c35285a509d63904322823b11c60d5408a88e5048e11644f08fa70ec504563348f651f02045460f8cf704f609fc67482891935091e32486a709f6069c10c8d6911d21a3c00b8a3514761da433287d3146108ee0d386490d4e13ec47341a78c921a9c27d80130476005c0d38247139624aa123c23b034e004c32486a50b72018c009823b002e069c32486a709f639040dc81bb0c8a1a942d1824706aa296449b87951b7a1dac4f78928848f005c56182c31389069e324810f1c82243c00b823b0a6a192435384fb021e1a942dc84eb1ad239041238913121a245c3218355084e09341e589211ade199447a87d3034e2442126ccf706ca33ea123c10f00362472122c2d1080108ee6b4898b0586233210cc10f0026192472081b9144d07462f085df0bba29ca0e4cf411a4506f6213841912a505964bd893f0836) (ReplayFast.packedGroup 6 0x13660a890170e52135a1bbc09306360ddc18a90190b8e44ea234c02106c10dde049834b833a13420fdc09306961f4c31385ff06ee07ec69f43779d1e024c1408e5106961f4c31285f706ee171c30743e18a5e19721a5ce8f0502024c2fc4283819a033c66741ad835a1ac2140c093063613442e383152032067489d814708d1088e1bb81fb8732148426c41ad8d6618a476b40938d920b1472a85a30d92003c11186a51d8a16b42d78d2f1d1e35bc2d483070bfe0a7414c862f035a09bc0fb839d0b1a15441f0834b0b020c543a9833b049e462c0fd825f00b600a4049815504c2074405a828305ba1ccc6ef8791119e0a0430287c5083624f23a9ce550d92088c1ce829d0c5e16b43a98058834f0fcc0d342238d923b1418a822305e63a3c6b7822e87db006c18243e18b5a168c1f683e90a421d7a1c8c39107c11d7e0df87c289ff31dc27f8c7c8d933b146b78315061e006c364475b8bfe112c39046578cae31423a9c52309c11d3e2d684e48e9b313c3a0ccb9055a33aa207c1d51ee2103a394c39507dd1c8639082c31276217c49f472381060b8c0b3472182ca348238ecc6f185a0ab4634470d91a6231c00188c087d70fbc2ec8e7f07d60e9c1b0470b8dfe1c0436b8dfb1dea1e745c6422f918222f445d88cf050608ba364c8bf118223542b588bc872303441c846af843622ea354c12f027631021f6c5a307d91a6665a8ca9055630da340cc4d186e0aa4620467f858a0a6a1ffcc7718ce313c5f483ff025e19f6079807f0c7a062a12fc31304bd197646a88c31512232a26cc8af09b1195e0978bbf06862fb2324c1e91b9919166698c0b08ea332a321c39908a918f66e781588c6f006c280461b977a0d0c5f44619979a0d0c5cd4613917a230446a8033117d0a361468e868c1f1f1c05c85a7004236fa117c251045d17e646788c9118e231483888d28be705dc6fe429f8bba177c4a8427f9ae209fc14f45d58b4a16c41f241a1853a068414c458791620a7221dc43b0b0e106c4ee45d1872a436a2dcc0750b7109b6136829e8b8f01bc03584d68b8b0e742c885b980e2135a0ebc02703ad12de46088bf05ee2352144c289118107ee0fd824688570c540c041bd885612da0b2c5ff02ca06f421089388b530e3c1bc459f81d6404a2cdd0210309166609a8dcc8b2b051c81045818b7a170452042d98b7a3e5c32082d88ab30e742ac445188a2160225bc4b717e204c45fc458788762742228c0d108a1160622880d5019a2e7a1bbc40d071e0dda2bbc5770ebe33822bbc577187a0aa4619457785560abc652457385560abc653456381a600f409790592091156e24580f313d9130601e84c08ab316442c481f722590dde2fb8411081a0eb41bb442b826a10aa29cc0f11fe10d0e03d8d8d06861c041288b84898300fc01d8bc68977011c0f680768963409477a8b98839312c40e443ff81a60ffa25bc137026a04b461542478086091a257cc5b175e208c665449f808e01da23dcdcb057d11ae5ed8f0f175d118637086e70dae1b4c812841b20c1115e5ed90551999114622880cb01a62eaa228cb9d019e31aa1f0c3e1179e030c5ce443b884e10844e6442b827604bc5f944018086035c03b43ff818a2fa21fac1f303f20a7a1f0c0cb018a2e2a1e5c51b199d0ef671c863d1ded0eae024838b00ed0e8e0798f1c872f00740934391818e03345c44145828a40821bdc86101590dc603f815886cb0edc81743638dd6134c23f87b285830b043f3435987ee41547a98856869f033c36086c50dae1b44812841901310a3e007828f0c610d1665481e119850d0e0c58e0301550c7e11c830b83da074a168c3fd103d0b361c083f3103d0b0e16182cd177e0ef45dd42cd877e0f0468b42c39a262ef41e28d2085632f6c1fb8ccc854719d41fc83f317cd0a860f381e91909086e405821b11010a064a887a311f502d61358937016a0c5414040b5854623dc135801304da02d42f8892f03b63aba05ac6290d5d004e136826f04d618bc18380130ff202d449882b111ee24dc150893513fe3b146f184eb126624bc0e7885c854318a4311830305421aba158c01304d618a46b58936816b09ac00983070c52389449b40138c52004c18386b080270b3405a801311e60c0c4cf85cb050e0bcc161830912161a3c183899f104218a4130862306721a2c1278259073a266445184cb0466259c4ba86990c7e198c22c87cf1e06166c36540b590420ac40cb8199016a266452f82cc816b004c1438303133e0ac40cb819905a20cbc47985cb05e60b0c4c0830912160c1c31486230d2a1f5c3ea87910616262c05a899d0d160e748df82192286256205ac7851042197487b861322aa256405a897486170ac40cb819910420b6c16642ff8726115216dc5810b0601da009c8f3059a0bfc4cc85c104060b0c410826b04c2004c4cf89870616252c2f986990f9e114416d8155116d0c2e17f89990026267c13589870b82080c410826d04de18bc13083ab0e9a1a643e7845105b6055441088b6816b02d44c942ff8612242c1838259059a0b1419942d18c7e259a161c2b1060e067416182cd058a0cd2166c99d0006259a161c2b10612242c0ce830704c20bcc18188f3133e080c1618959217a438c0aa894b05b61cd43ed8a5712cd0b0e410826d04de18bc16188f305620c2448582cd1332))))) (q (q (q (ReplayFast.packedGroup 6 0x124249863111620fb204fc7070a090026161828d011e1a0c334839d0bfe002404f85010896116c0ae815f09be3d9435084ab07f6062a04fc08f051a06f41db901508fe027c2dd41bd8d120faa0c5c405078e0c5a04fc3b70d120a3480a808f08fe06f419c81790722027c0c542e3851a1a241f5808e80130b0c146808f0c6e0edc344901508fe00246368bfb174230b419c860f02f22f42004c451037a11fc1718c3b199e2ebc66a8009053d0b8e22881bd08fe0ce40bc809f068616bc14fc51503190a3616182859ed218da075c1f7051902be0658652813f1bfc38086eb1bf6027c83080091795027e5ca87b3172d02462288091083e062c37f87010dd637ec04f8bf500122e5204fc7b3185220645cb408f811e18dc161409188a2313c63b865318cd023e3418669073a0b0c2ff809f01220f64057858d050a059c047856101d50a1616184fd231902be16186690d0602441ec85ff1e7602bc0b3808f080a03ae79c8812815f02442ff8d331e75024634184cb0cd20e7404880af0d06132c5b18091073a132c0758401050903ae33486c901d5024634186750cd21a0c048829f0106059a14fc0911eae0a16699829e81230b0c33486830d921a2427581f7050a07c42bc81dd013e0edc1ce843505c6059c248802101223d3c20882d885c706f417144358cd21a0c36480eb0112059a075c3b70d1211fc69980ea883f2fec5d08c550baa30b2171c4c108a21d3438e841f08d502be0b3808305c5027e3348683015e160c1ce84cb1392027c0b3837484773d9411d8e8686eb006c8c6429f9196231421083fe815f1a0c33a84350bae1a0c16183d50aaa105c2b680af0cd20a7a16cc3751b2d0a7e179829f08b6391c11d88d505b222fa21ac0af086a0edc344847f01d510d633486c885c7059c044859e82cf04140b382e31ec903ae0de8451119623142108c7718422ef43b68c4e815f160c265839d015e10d43f28076815f160c6998683099619a41ce8597020a016c07580af02ce0b8c0b145bb98da2fec5d08c2d0c1e2f421a1c39119aa2f041a18bee8b4734cc3ec446b872211ac2dd85a28f1b018c3c5c6eb0dfe1e82051cf1301451db600487a08d2f1ecc39286f08cbf132c06c81a302d63da2051c0a3010e34c2004c6ff0e021bac6fd80090235194e09780f30c57291c08d45d58f6637c4817453d81e62f9216fce1508190b0e2ff82c30cbe221429e834d0baa18ac6eb8d411e261c82161c2df05860e7482343e1a0161d52161c2df0586194c2ff85931cfe45641f0465d81be2252329c2df0bfe35043ec45f388b6351a16fc2df0d06132c1618b6285bf0b7c34483390036197c2658669058611fc74181a301be03643b7865d076e194c5df8cd30be62fb2329cc250f66314216fc3230036197c33482c308b61a0c7b08eef05be1db434b81051b3a194a3b6cd470cb91dae4be819113cd1da6062818c8ebf034c41343bd8b860ef23adc0cb20551d4e09e87f48e9f170440247298b7a46fa111c0df04451c8e0a48892874f0e4c42d435b874e0d6a385c6270edd0eb61d688508d9305346c546c381961b0a35ac5dd0d691ace17083388ca71a9432946a9924e24ac27789348d4b235446584ef118d1a5e31881050e4519d62658b6285870b0c0a9909d0d120b0a329c3910ca5197e2ff8d4122b2112a30cc17b0671107e20f8dcc89ff006c26d42c38586363a248d0df1f9e117425543fb9d2240d425542c3858605ac1f5c17906710d7e21083f907f62f8a161d1b30bfe116c6a08d9922b235b42d382c31e2640e4037900b0cd22c6c19c817709560dd42b6823306be197a161cd4122b236642e885a708b60fac3ad86a3058618740b481511fa212aa1f5cd990b4e35b48a6845b102e19a458d849106090b0e32b83910bfe1f641f583ef202a11fc161861909fe05942d7465f99de31441568cbc8caf05dc19c465398f6195c66946198c32335461d8baf181631b40318dff0b6518be6648c3b0556330a30dc0dd0f8518665d68c3917b230248308df10f65183e2f987b28bf31ecc37586ff0f0517ce37686f11bf61b7489b82511091171e03f880c8b8b0aac1548c348b771864385818a8b5f1aa430d45a397a23c3c5d042b78a360ada2d0d107182e13922c4cc5319e20aac68843eb9cfe0e541f5912e8b030f7480143778b761704474411382b6168408941cd83420732140ce9705d9088e5f58f4c802b005414041d1873a3f042c440159caa16ac332876f0029024e162833a802b3a3c2ff81d106ee024c69790191d5600540bd86530445024e0e88eab012607442c081d101260ddc0a3804501be227c29181a302e2049c3598023003a16b42c54581862a393c755859522bd0dde0e881470b0242440e88377062a3aaa1bbc3770b0207440a386b3214a43821bbc1d1028e1604848858106ee074404980df028e2fac093458183a23b1472a85f30e9d157e1ce8d3886ef14bc26841d183a20a062ff837683a335bc7478d2f03a23b14140801b061e233c46488c7118a22f446a88c10cbe0da422c863f0d1a099c0e7855e89b3027c458830486ef3a3c2e242a385461a5c33a428181260a0418a831b20323f540c2434b862a0ce2140cc23069507ee06480d517b5024e04982811d55024e1bb81fb012613e4268437783f60ddc04984d109b23a3c29784310bf1) (q (ReplayFast.packedGroup 6 0xf442e9808707c9106633182670f71105639a87db10f9060e2cd818288231fb4528440b9422138a202cc4d19ce0ab465a43ff8b4e16b41d490e687f7078c0f48ca0875b01fc06483ad0b8e10647fc43c780e601ac22941c987f607241e343fb839231e21f5c57f0afa01da1f4c3931d210f8e1c990da87c301f403f8b8c87b315a4010904e878f31f42888c76821304e408443b581e241a488643ad81860e462e38fb11de90dee17c89a886ef120c1c184be86eb03bc745436f80361cea1afce031de90d6e320826506cd0cae13d8a6281c7038c195429d80260a721a1c27b14f10cae2c09092862f121c34b42fb926a247c17a88f085c724c44cb82f911d90b8631f8a9c85bf03141bd42db9d7618a46a242d98c1a0cea164c2f905f62432146c68f112107460e88718837b06f414640e185920382163c445087e01da161c07315050a3663d8d250a2634a212ac85f12ca13c449d41d18d7e31e428b8c76837b06f463e85191a4d06f6285850f18f106ee4ce818b92ce059e00189368117037404540eb8bda1052074c5b10e7e34c201cc0e90072132c26480eb02ce20a444c416781d603a400489fc81d703a401c84cb0992002407583211d8a2c92074c0e90072132c2648817113103a600d80e902ce00244684167a29a05840de4163a35a0b5410189a081d303a401c83211f4503a60b180e90072132c264825d04b620b20b1c0e90072132c26480eb865e0c84863889881d3006c0048b110072205c26584c900120bcc4518b3109de18fc56a8a8f14a608142e5826708c503861638076807300e4070801b0a024542070c03901c246cc71f866909923da47d18e8f21da150c16c40e1861e3e8a01cc0390036038417e899f01d215ec4b388f31242252c538898a81d303841d484a911ad038600d82330072132c17980e10ae2259c41088f3132603a452f8e65129611143eb85d31b8a377c3d1890a8143007c05040e98af6084c4c540e18072006c1798ad707da29541018a1500360b142b88b2f1172123c19c8267060e0c4416a8e3d152100e64cc8009801200e42ff832b0b1e17fc54c4039807203a4004832f003603840b1873a81c3059c00485ff0072006c0708255073a42742af9099028e19bc075416780721a7c72340918556303a01cc091228e002404880e90072062c195832103760e946998e79011209542fd82350816175c24b85b502ce132c32a418b807202440748d411c7e13ac59c85db0316002201cc091074a0024190832f065603a42ff82df218e36e40dd803901c302cc8c584da80731324265803881230024074809101c20742124cb3d1e3206020e8c5010e4217446cc409180120c8407480911f4609242648009051a0024195832f064206ec7b4817503a244ea124c00901220924146ce5d2319092600480e906560cbc19080911f4606ec0218f6902ea44ec45184cb03a308e43ab8577084225620b1c71b02c631dc2878d2282c7143428d8c7c81230e740048321065e03a423f8fa302c606148c69159202a421427581d1044a024412484cb102e228a124c76b084227920e8c009065e0c847d181851b82062e12782f3142a16f4397887c82c7002419080e9049e011424a849b028e1264451918d1bee4564275918d1f46370402282f302be0584182800f0c6222c41ad83770546180c3d686b910fa2c12074c009073203a403884cb0bfe1a14124859081d30e6426d80090732058c07486691b2e012401c416380120e640748147008a00e2004c5ff00122f1430f85a50a760744355839d110a219403b86250c5a006c0c590151136058c182418b8bfe00245e2861f0b4a14ec1ba81d08177169c6984091984213744558c4e80130b0c0048151213a02ec33486830d921a241ce847f00360c8c28086b1076e197c7b281050316224c0b3801f16c617a482082430c5e024434c8227136d062e334801b08b63b2408288171eca14041d483230d6217fc23f81690332057c255821905b601dc7e78243031616243a6869906be1d541db8f4f167218bc048822714e908ee61d81c5855633220c5c3d903163cea0decf690a0102ee004815106ea4272048cc1d17c631343078bb88013002404883e1058600241ce85ff213a164c03881470b2219bc05d850101d70fec11d40bb8122002484e815306720b842ff839d00e2164433781470b26175c05d845b0752092425587d90ac20fa42a7910281770b0c004839d012217fc84e80710b22054c19c859305c2051c3378d9702ba057c4a4853f1e8d024604880092016029c2ff82c3012200242c9900b07be0f8c8c6869f060635dc00f81c4812300241ce909d028e402c07581bd051a02441ae8d33004202ec21d83fe81230e740048fdd037a42740a3847f076e04ac048428d837a002484e85ff073a01c42c8866f0b260b0c14685010477116c34f86a104761552146c5d707520fa20dec0090bfe168a051cf69014503ae004909d02a60ce4188900b01d605fc6988d33076a02f2075c0091cd5023e03f875e8013023c00486890cae0a32041c3811b9900261468009014a0b0c004828d011e1a0c265839d0bfe0b8c0c282e101060f8c1ef8669003646cc1888d971eca205c0758555037a01dc2c6836f09b106f603685790bfa400a041c28d011e0b8c0c282e10586002484083df01061a0c33483ad081a) (ReplayFast.packedGroup 6 0x23bc16cc00311c50b2615282c900363944117830905b2000c389896085b30c24101899504a21c5a152cdc7125e371c164893111ba006c49982a51ca208ba164cdc70036110c3864249931e000c4af422f921608bc61188bc833f067c45e422f845e241a0cfc19f049223fa0cfc47f0a92067448583151d8a110c6f18907120a067c00a843a849346cc48542479e3e21ea122c5cb0d29084e3348ebb0996297a104c2c905f507fe06483f70e49070609980ef0f6611c477140db81621c7c01980db098a005446b40db84120914058c03309d6036c74782d9098a133c0e08307030602c44858309126d02c626681ff016202fa06dc033099e1334262869109d6084c16c8c2303820c1c0c180db048e02fc21a801304920fd20e0c691139e070216cc2090066131427588d71d8a0054183869105c624c44b7859d12c1084e27c820900661a4426284eb147e0b64170830704260c4c697801507c611ac1338ddd0c7e2582109c69105c20b6410942e1866e114419c42d985e6024c16442138066131427582d8841300cc84f84cf099a22642bd868906720cec1798209061a13e43488212841300cc26784cd11321a2419d84eb098a427c104833885b30c1c0e0424b88be0e341258e091b5109c683d833a80e746cc298831b00ca25ac18a8183035a41f41cb842a806713ec0198073088614c4019807306360c548d891b31a5a406431385ad088906b6044907c80e700cc2988073035a110421b8f8d1d1e394446a88cf1182232446288c3117a1a3429b85e3040a17241d087dd154506b603981ac845f23f400188f6833f242448288ff04e2240a039c073033e00ca039c03300e608bc84f870c851b25c44ad8003125108be03981ad80661c347288e8f1d7a12dc11788d080e714c401984eb035a0c3c76284f900e506b674784371a5e38fc46a88cf11a2234c13888c8833f0c3c0d640739ca2082c7da8073089e2c348ca843c80e702cc039843c806700cc4cf4117a1da0082019c531022e112422388d7033e1104275871f03760c64019419f833e235c38f81ba833f235c08b8531088e112427580bf0e3e067c16c8209860e0bcc0e0c97512ce167449b411789f2070429884eb051a0ebc08b8a3f07661f3c3ea87850fae1d44346841705c2252c4b3895912422674836820908e6119459f8832875f116c20b8507037619bc2c442e188b6105c7c48506851b070429884eb1d7e105c1468a3f1332256417085df1f2d0a3675f854b071a448422d8439075e3e2469e80bf01fa0a346ea8fbf10ea10d2146c0fd1bee39c46ea42878cd2003c34582870b25070627c8531082e13ac46b8967133225d44a58a3f0e3e10fc49b84590c7e1a3413386630b5624840e0869d0faa0a3475985b1931616be2b689928b570b1476089930bba3acc50987af1216251c30245a781ba396a21ec6b3067500ce4a585c9126e2484019890b060a10f2283c94b1332267435a89928283050428345a5828243a2043c141010d0a3e0a0828e8b4705048b5439f82820e7a0dcc141037102de0a080b681170504045459f82821c2a2cdc1410fed165e0a0876e8b2705047b2458f82822d8a2c6c1411afd16260a08842846b050411a410582820412145c1410515160e0a09050893b050424e458182823d6a2bec1411eb915e60a08f3081f3050407c4481828216da231c1410c610c66334846285c3439418c82e087671a4c2408b0e8043008401383b30b1515de1d787d08ae70bf442342c985922cd446e42718c6a43943ea87850d1a1774138885c8aaf17742ab456580e23c621f1cac5146e24bc55c83e315811206872863f0c6a258a21fc99d133e25d44a5876512cd0f9631183e48427276410989f287c710fc7324213940e084c50a435b93d221e44f842f785ee0d6a0cfc19f09010f361e683e28ac300c452e434f80760d3a2acc13d0fd1044e18681128a2f193c2ac41418b561894356814087630be41d84039898a00e200cc0190a2d157e06f90428a2f0174088426d9e3e09b40e9448f8c6a123a283c6091d8d0fee34082ab0a0d08460118110835706ac1368210868b0fec1a242cf99fe33f428b8cfa80e701cc03a82ce8013002400a455581be3bea1b6c66d115a452a08bc6b71c9a3bac08b807306d9141e1578ca88983141c26087808a9f31c4680851519f514fe667853b999a2f6c665835918b5146e2888cd083b715940ed450d8dde019a1ffc5730b8a30fa1b6c45b0946129433787be81d334c407483fe805300a4452836c89fb187431084a483b30fe477a40bd81ba13f200fc1db03b2007c03680bc89fb101c26c44f19e3e17d435d44e98996132403b44dd8ac217f226cc38d08a5131e0a984d289831b74812449389a212cc2818d2689231424676448fa1ca1c5439442098c7608221e8c30d07a111ae10182051445118e00780e10d15099622c868f04ca191c6b04451858a0c12222c4f909d2057c83e818512d6408221fc7d71bbe1f1221dc4eb0a5910d61828334883f260403289810886260418a836f083e25a44c0897b12f2253c611897f0b7a177c4be86350f8a1e646d18ddf0d721ebc3e486950c06131c885441fa36a2602152d179219a1d3a138d10b054a09c2208d0cd0c010f96314868a87a7032469a8ef487a3058420840e399fa31142428d00810f029c6bb80e307a6))) (q (q (ReplayFast.packedGroup 6 0x1bac6fd86f90dba0a446058b1902ae2ebc81e83df010240d422b415781e6333c01e828300fa3d247ef8157136a0bd415e8cc5065a330a148c21f0a46334466a8485031e316c07980670de21b74284800d199e052400c8291175e0a0c14b80d903b307645ed4297871204cc01e848500ce1bac7a481dd0de21d2414b83bf1ba2332a14bc1dd201e222466642918292157a10fccd3031e316c079800d199e335410f8baf05223d5c62d8bdb03f60e42148cccf07f209c20e0d0351995063e0c781b7a142302a0c7c1b719a60034667818f17b60a4409680ef0381063e006883d205215dc7ab90290812063c665838b001a06dc1f390348523063c665800d2142302c0db8cd308e233441ca829102d63d5c41e90290bf63c9c1d283e7101d0a468508c0b19aa00346678bdb03f60b34666818f1996428460581b719a611c46688395001a0d04148847f068e408a148d0a1181633545ed800d199e0fe428487b30dea097e39b8504836f4284605818f1996003466785090a4633546688485071206dc5ed81fb05a21ecc66686f1206a1d241db8a7e836f33548508c0b199e3d5c41e9029175e0fc414181b7076e40d42bb41b78712121407784290a1a1d720c7c34d2142063c58c85230c89063e8508c0b025a0034667818f0a120a4414b8f57175e0a0c0db8cd30a46335412f8cd0852f00346678291031e0e142848bdb03f610a43ae87590e7a1b5c1ab800b01590a461f8902904832f6c11ec3f919a907060e08de1175d070676e9062831f0edc1df81c0801b1424293852519aa33446698133090a063c665846f070e0e8c62d8e8b001a3f2c1db83c5038340e45d7418f99aa149c66884850a4a334c0c781c11815063e0c780e702920eac11e89d30ade3f3a11eccd50a4e3344242813317b642848dd8c5a831f33542938cd10a4a334c2848ccd0706063c60590a10a4a0f34272418f890a063a08bcc6d0a5a14bc0348c5b01e631b46698cd5022e2ebc2d9807d0c79045e7db811682ff06040bf8fd5047a09042bc41178a1231b462d839919aa0a4421b82970f9a045a14bcc6d018a0c045ed429195020fc414887cd072233342038bda852303cc09780c517b6159c666848b1356002c4f6421f850601f41e086cd0131072e03e85e4831f11c41ba414580d2316a087c3630dfd01a6669806901c3143c66a40698142087c05081cb021e063c0a2806918760ac445f8cd3104a1b8c38082b7199e038466a4145856222fc0a98cc9054e0a446058297028a30ec41282af0dc6328438081ef044206320c7c0a1031e087a153c189066d063e0c480a10396043c153852f19aa03840c78c3b00d205147d18920831f072c0c7882481c304d408783990142054c0e58297028a30ec4da882509161b8c666870100920634060822101c216e214bc00f08fe0a5a153c917083e003c23f814b18160a5e4da8c3b00d2125424d8cc90026118a087c0a119a633440878c3b19aa12140e0821f8296302a087ccd319a214640e580a1031201a40878cc908fe087c0078013093a33341c1824f0a5a232a127ccd319a214640c481750a5a2f6c0628558843f14b448b41cb8142334c0c482771abe302c10f8cd10a3211c40e5422181a60314667801117b5087e05082771e2d072e296895c821f043c296841e8143388c0508cc302ee30ec10f827706220ab46508f1f190a09f47268c0a8143062421e8189043e0cec13b80a1060a09dc73f81cb119a38b445d421f9c460c1c661813b02aa334c0c4843d0676087c0bc834b06222f6c66a822f049e1c0438186e30e4e24840bb8c3b104a302c1798303052e0a8415f82a7133e23cc10086350b960d9c49b421f85e604ec45f88c10606099c16b88bb11aa1ccc2e5820306ce1c3c31a8221043e36340f3847a862f2cf461d430f876e0efc77f8cca856304bc09a8c3b1d6e302a138cf5717b5099666682b1062d045e08b8ccc84bf12144ed425783fa2222127c50f0ed1092e2f0841122f108de33280b11c49081e33285eb1c4a02c4103416388e212f208bc34909c502ce03f80ef0dfe1c0436b86eb0dee1b8c7f587b302ae209441f866304c900ee03d803b019600ac1a78194816310e40598397064a0c8418a8313061e0ca408b80b1006610d2058c01b099e005426688990162283208bc0b307c60e5c1928321062a0c4c1878329060e058c2f781bf022e097a0b1c01b0cca09c43458ebd0c9612dc6418256822f006c133824f04ba096c2bd83f5096e058c39987350e1e1f6c352835b022e281411b88e8822f21e44d68877137d02ce7c68117049202ca11bc63f076102ce71f831301661a148c583e3064a0c8418a830f0652093c7478dbd046e092c21d84b7001e163c21f837b140110fe38e84d5094e14543a0443b8a9e10ea125c76b09b6092a21dc9b30fe227ea058c0b1075e14bc2678036849738fc33685f10bd6092c0e441179d1e0e5c18a830f0cda38fc08b911c88730c541e3c30f0e19045e22d8329075e130c2a1811714c1092e1e3824a87eb15ec1fa443584e214ca215c4c500290fd675e81a1029a297a1f1c315061e23021d7c0330a59091e0f68246872f0c543f24319808a21ca17dc00f073d0b8e8d9841e85c319a42c942c988b609cc69842a5806614aa124c249236a371c00d870c84930b24152801b04910b26152801b0592) (ReplayFast.packedGroup 6 0xa540388075000e417c86c8561161107660fe8cc283330adc6694193967a302a0a2c48519a904a62cd8c0a80ab003461d807100ea039c022c21900430ab4650400d800e01140a1800d1816008466780e710c638ec62d816f02e233540788bdb022e01dc02a812919a604ae2f7828509b504a60a1800d0042333c073800710c638ec0b8816f17b633546058c5b01e2045c02a84ff1299015666a8c0b18b603c408b807f199233440948cd31de6419c02a412999a2316c03f8c0b01e2001c3968baf018604a458c83d5089a0fa469e41298272042c37086d71ffe0864650411798160df41cc8393071a33446658b19199a04e419f83fd09060dac3a286e3021501560ac8c5a804300841968cc30646332404e8143008a001c02a81a302de335408b81f10552328208bc0771ba222241ce853b199a120c6684055801a302c010832d198604dc04e8c5b082e00b4003806f01b2037c0cc824117b60f845d78f0f119623141db83bf084e108c66588d1069e0eec2f682a10aa6103a010c045001a00840b88143181606243cb8cc3198a048c012801d0b0e09ec45f4021801a302c04e8c5b198a03c466482d3004205bc5ed81fb19aa01fc1fc86791de90086662809d18b6050c00381231dca03fc08082eb0042118c1b6849b1406146c66a402199920b4c519400d81ea3d32003c0070042334409e800d18d9001e010800718760034636813b026a330c60580f5031e00840068c6d000e30ec09a8c0b01ea04ac093400d833a003402a8d8f004204ac003812918750156010812b000e30ec02a811718d901560a2847f000e30ec07e802100aa003409d81350562093c6618c0b031f126c24a828a828b001c61d800d113e00fe0348c6c8043003401f8c6d028a064c0c78509007e31b40068021034a2f6c0aa819a834b03141af8768804300340108cd1031e33540aa803f18da001c61d85090326066c5ed807f0ed20ff437f8ccd0dee3d440768158833703742d04193801a05546c78007187600340108cd1028e011409380230c65063e006852f007f00340038c3b007e063c0b48d8e831f008466880071876063c79c8c5a831f00fc00680ad82aa363a01fc02119a233542938ccf000e30ec44f8c5b007e302c078818f02de2f6c0fd807f07f2029643f80ac807f001c7e28c3a80430084605803f000e30ec0ce8eb6811f0e6c10c4021804200342568007187601141294021801a334c0108ef318b600fc003809d187500fe0068f58804312b4006852d1986023c5d786e70e12001c61d814301be0294010839b116608640ee81f71942321401f827d034a3fbc2a08ccb07ae426a052ccc3011e2ebc0038c3b001a334c23885090dd21dec3be86e10dee014c0b1847f113e316c078800d19a6142427a83b706020dc45ed408f801a334c23885090dd21dec37187010efa1b9c38486d3000e30ec010808f00a6032c061816318da2f6c23f816f07b233542418ccc811f0e6c0068cd3000e30ec284818d18da050c07388b3013a08640fb8c5b1942321427a8fdf09ee09f40d283c5043a0ef2010c4ad0a520036047800d19a2148c636800718762cf460581350a42333c0698cd50a12063437f87050e861d2401084c3093233341f9905f20ba403c25c8cca811f11fc010c00d19a2148c2908ccf000e30ec59e8c0b011e2f6c80f850918da034c09a818d0e0237ec2908ccf0a4631b40038c3b008a00843e584f921e212ba047cc6d19aa001c61d8147011e408462d408f826a023a006c0071876011425680330a4a3354006847f090633347e280071876227c62d8ccf071233542848c0b0272064c5d780df1eae2f6c1fc80a4832700b40038c3b113e316c66a8ccf02860a0c0c7819b02de00145ed83f91dea409c36d8ccb0d8a07741d5418f800e3b9461d400d800e30ec02284ad0066050c006811782d237da006c0071876011425680330a4a045c0068c5b175e001c61d81430a12333c66a8389181604e40788775095a2c640c78bdb01b205bc03e828300561f8c0c986fb02b1064e1c480071876011436281dd1ba1063e1fc84c0822f316c0038c3b008a12b40198525199e33542848f5717b607ec1fc807f015a097c36f40a587a60edc053409d81fa05a474f400d862e001e0068117000e333c2908cd119aa121401980198632200a003c007013a003408b80190065001e0528bdb013a00346369015029a335462d83f91e0211fc2458ccd1aba165c1c78007004a4012052cf57175e010c04e800d18da034c20b812f0a1206343808dfb014a40c404c8ccb076e40d46668cd50a621f340abd01518b50296006811700fa316c80a8032813b003463680d3022e13ac097850916be2d7460580ef014a2ebc0c68ff10dfe1c0438286d70dd637ec371874917ca209422c866304c62e0c32386cb0f6a1eb43b1815717b6010c01984ad08ee0e141df809d1c3610bc2e0910882af4184424902500f60ee41e18d2b012d029660580ef001a31b4069811709d614245af8b5d02ae334466a80a5214e064c37f902b0f9a3fc436b8489091a33341318647071e1b2c3b184770ac6077415a8cc302a610040ec40a598b6003408b84f90149055e605800d18da034c08b84ad07123d5c0198bdb00920992006c509001a333c0c78c5b01e6087c2918cd519a2121409983891d16019c42286ed0de2)) (q (ReplayFast.packedGroup 6 0x33341ca848b19963c943a586f505561ecc6618c0b055e3d347f48ca10046160c07c8fc70cde1342005c00519a2003461d8007001611fc2458ccd071e0162005c0a900160014668801900770e641ca838f0a7d0066000847d0016003405481871876316c0798049199a0ff400c86f101d20c9c66140198dba1d1c812905510ae2ebc66781251995002e0db816b17b6002c66781fb000a33440068c3b00020b346668049071e11f2005c16d199200146688151001a30ec00080e70732127c1578ca0800b003461d848502660004003800518b603cc03386ed0dea1be43bd8197007e333c0738019064e002c6648187065a142c6628cd305a6220c7ec8bae8033330c003800d1876001462d803f199e039c242819701e6019c3788747095a000401d833302e62f6c00c8393071a332c66683fd10ad006600c8076807f1214288817c8077003461d8323038900d60d49040800b087c661814f21420012005c4ad083e0d4c18c837d00ed00160b68cc902d62f6c0068c3b090a12b40008007181603bc01a8ccf01ce045c03b849f06323284121822d10a500060ec82b300020014006862e800b00048b881d88003002c60581d90002334409f800518b605b40bb817918da30ec66a8bdb090a144c06280319c1a018a005c0050aca316a000c001000a090462d400180e201d400384db000a316c0ec8c6d202a302c0008c3b01de08ec0bc8bdb018a002c01c832b1989002e636800518b633540008c3b03b20acc0509015181604ec0388075000e107c28a8ccf21022ebc0878d8c8003001462d800101fa0132002c00b03b2001c01d800518da003461d813101e600c420f847f02361bd43bd803f19a205f41a98ccf070e05fa01fc00518da003461d80f303b204c40038031083e11fc08d86ed0dc600ec0aa8045000100c60028c6d001a30ec07981d9026200ec0058155000200c423f811b0dda1b8c66a803f19a2011624b80450646331442c8597181501167ab8186806300ec005803119a2335401fc50b0a22334c1ed8cce8063001c2f740058076002c02283db19a6038401d800b008a0f5c6658031007e2f6c062800503b204ec00081dd000e107c0ca847f070e40ac66884991875011679a800b02aa001c7b4841e807f3d5c01dc00b076e07645d7803b18da04ec367879c807700ec0ec800d049d00ee0ec803b18da003461d807100da01d4022403b97b600145d7800b076e055400081d903ba01b403a800702763c3c6c186c307e2107466784d90aea3da41bc400b800207640ee806d00ea001c01f800517b60154636813b018a00ec22680a707e22ebc8128cd50056069436d86d90a1e144c3628cd319a2166c005403b98da04ec0ee806d199e04a40538c6d00762eba02ac03f17b600140aa80551dce2eba02ac1d9012a015466740958186025401581d9001a30ec098800103ba04a436086d7047a12c2094c385038100fe0ec82b3007e31b40068218807f00040038711199e07640ee807100da017c0fe83010276001c3888baf050600ac6678d83100e0efc0ca8ccb084a07541f5897a801741d46058ccb01e24112000c06d001600040538bae800300fc62d802b03b233340008c6d001a30ec07980e90de21d1c098800b00da01d4003812900a60a0c22683f119aa122c1b58857067a0d746654129808207740368075000e1b1c1c1837f070233446658ccf225e15fc22a40e9801a30ec098811b0107122c66a4001999a01040ec81dd027600045d7802b019603a40418cce81d301d402f806d00e207740ec8ccd001600fc62d8001175e0104003845519aa07dc1f58c8501d20e0c1bf8cd1225e332a074c0cb005604ec00381950d8e144c3738cd11fe604a2000c001007e01b402f80070e5a03a4667841f0a3a094a000ccd303b204ec01f8c5b0016333402081dd00ea001c88387df199e0f2c1c080d30332065437f86f7000100fe01f800b199a01b478981f1048231b20f8cbaf19aa032c0158c3b03b2077424581f102f22f6c1fe90250db61bbc438806319a2405460541f18476076201fc00d03b20acc0bb8e2318d9002e66681d9056607c4005800d007e195c62d417f87ae332a01fc00d18da076409d8cd3076e0acc0ee803f01c200346368d83031a2ebc382874902fe332c0928ccf201e33520bfc04100620dfc0ca403f801a31b4062861917b5002e0f88cd3076e33340ec8c3b02620874636803f18b603cc66a850f091626ac6c187cd00162ebc06989ed199e0fc40bf42538bde334210ec1d90566094c10e8c5a84a707c46698155000e3a0c2ec86a30c42351a127c2b3043305cc31741f1999a01040ec81dd03e22ebc015821918da003461d8131049e333c14183810d82090436b8c5b20aa094a127c1d9043231b40068c3b026207c45d7802b199a0f54665824118b603cc12780c304a72f6c0b981c4849f0dfc02081dd000e1b1c3788ff50236334423f85ee8483076410fc00d056608760b6862e843307c45d7802b076e333402081d903ba01c409d80cb0432333c1ea8ccb06fe1b0c62d8f190b32302a10cc0cb005633340208381043243640fec51519a907c61db8ccd03b20f6c1ef8ccf19960874636813b01a607f40f8421d999a0cfc0ec800d187604c410c81f103f605ac66a855b18b5086666681fd87e633520f8c041070a00c40ee86c10e86) (ReplayFast.packedGroup 6 0x40028c6d02a2003461d81a31b6e15546ba8327065a036466286af09b60abc162801b194213c425b4005800a333c0008007004100160088c5b000a334400080311e7230ea018c03b000a33440088c5b202a302c1cc8031175e032c000800702321e0c380810f1bf601ac0a990610132330c3178bdb00f20ab405c823f194100ee0028cd10022316c80a8c0b00622ebc0658001056200ec5ed80890ad233546668055187603bc245862a807700c45d7801118b600146688001056201ec01d8c3b01fa3d4466a8ccd07fa0b7a01dc031175e0edc0028cd10022316c80a8c0b01960004158800701de00ec23f862a807701ec1cc84d305860fc416f40318022316c034801118b600040039081199e00860fe88ca802305540028cd100020ac400380110042054c0188c3b01e6010c26884db226a3f4c23f83991996333401d811b199e0cfc78286f107e21d1c8164043804200143448cd0806300146688001008a0122010c00519a200040188c3b1d6e0124605802100723aaa018c00519a20e740188cc3055600440028cd1000e2d742cd8c0b00420bcc7ab8bdb01661e0a010ccc300620d0c6624011800a33440008007175e00440a68eb71876013401084d28023010c5d7803102aa001466880010562015461d801100c60e646678d91095d018e0028cd1000e008426340119986302c5d78001056200c40158055187600440218ccb1b2240bc1a88ffd007a1b9436282b503bd01560028cd10312000400381470092011402684d300720cea026c005073a3342024c00519a2051c003873b09b60e6479a4045828e1a1c2c74043975e010c0aa800519a206240008007072a011461d8147226a134c24a803906761abc5088d69037101160028cd100020ac4003804909a211fc0224049800a33441ca803100020ac400380210bde131c66182ad1942364481783b7225e0d742b681d6808b01f4783402181e60004158847f0042046a021c01102aa00146688001000e334c46584ed09de230c46a85f30c9a1342018c1550002034c06580c5199e2ebc5ed84031fb21392010c6eb0dfe3632008c001118d002e7aa8ef4800b3354289800711960006003800518da002c5ed8043187600046688011175e032c0188ccf0042316c0348cd50a261214022871107aa332c1c38558808b0004668804318763354242800518da144c0088baf0196001c66683830ab100860058bdb0062333c0028c6d00222ebc06580211bf600046688043187604bc00380f30f3a0edc3888ccd148e3fd2018c00119a20e240028c6d0a3a00445d780cb008630ec0038cd5090a1562010c0431876001463686ed004200c43d9853d1816052c62d4031808630ec000814519a100863768021008618ba010c00119a2010c61d800b17b60014636817918b61d4c66a40018062001463680011e69006603e81588023002c13840018062010c61d800b17b60004008814d02a6330c0e28c0b00162f6c0028c6d000e05e462d8cd50a1e334c0108711076e0f6c5d780cb0f3a37ec00c4021808630ec666848b136a09dc13e8c851f860082018c0431876002c5ed8001000e00c46678011029a054c6058cc3008a0aac66482ad194208fc02487b301063332024c0dd0e2202f420385d301190116605800b17b603740028c6d0dda1bac37186ff008a032c5d78081024a1d5462d8f151fae1912022c043187600148538c6c806300146368043187604bc0698045181600c40218c3b008a302c0028c6d01a6002c5ed804902f233241558cc302a633540978007091633340c6838f021d012666a80431876001463680d3000e316c3e6902b199a11fc1c784c719860ab45d38ca0808b33540ab814d000a31b40218c3b025e001c0228baf0eb6360c23f83bf0ff6332a022c0431876002c5ed800518da000406b84010b6a0e546668ccb09163c94209853c8087064c66a800518da001c083804301a6032c6678baf024a01146688b190a262572022c00518da00040a382208087010c002878318d9010e0028c6d026a041c0058bdb19aa05d462d80070e021c0c37187771e2a010c6688b190a263bcc7448cd306ee333481a83b707be360c5d7404380162f6c0ba8c5b000a31b43718f1519aa05ec0008007028e00446678515032225f420f8039066d002e002800b18b601240218c3b02ee0cda021ccd500920014636800b18b6010c80a8c0b018a001c077804502a6013434484da809b0df41c782d119990126024847f000a31b40058c5b0086405460580c519aa01342fc8c3a809b010c024803908fe002c62d800518da405460580c5000e051c24c9135199a332c1fe837f0e4a1c143c1404999aa001c20f800b18b6010c0028c6d00d240546058515199e42045d7804907e20ff42818ccd12ea3a3c2d4404980f604d416f4045998a001463680c50656330a021ccd5000a31b4668813d000e144c3b487030eee01141c48042808b00146368cd1027a144c3b487030eee1c046fd86ff0dae002c62d806909d603140038b5f16ba333c8408baf00f6026404b87ef204a173410085e70f4e0e1c021c35308fe107a005c00518da002c61d812f018a19f2005cb3d001500663808782801700146368c0b018a1e0c60580f100fe18f2002ccd5001a30ec0008007000a33440a8800b17b6010c06c801102e616d403b8ccf1992)))) (q (q (ReplayFast.packedGroup 6 0x336c0f38077191900ce019817c83af323414786b683ab0f548978d690a01071606281c19eae2f8208ac2ab19e501de66d81e3022a32b203ac1ef195a01d403b80011d4e0c9c6798227045e090c7ab831b043623ca0dccc131c6626d20dbc1f503d6011a07bc3f107ee40a45f040f584de0a6a05fc54d04d102e605c80bf0662336a05cc0b919fa03940f9814901ea03dc30b8037188a317c7d08cf919f608e4243835917c102fe159801d004a02fc7e141a983ee154483b8f2880f707cc03d419f8732149c02c41998cce19bc26b40a387be037c29190390a02006c05184d0832719ac269418f81a60a7a0c4c3991e4105fe0f6807a80170ff4005417d93020b8c4654179895204920a9c73b213e2602039d1b3002a054a021c04300e604941e881ba80e7010c00b816500e6259c4cf84f30d1a0e842ef85bf14ae26243eb898b0ea21e441e4860711e608543d285ae82cf0674098c05d0231016e0ce81188087005c02183b70a0204c40924043802e01cc1db85ff0086259402d844b02ce217c690405b82f2005c021805b1335010e0b28073076e05f42798a570fae1d44418834d0bfe3484021915112d6005478c913e82fb05f40bc896300b710ac72a8ec50b5a14b402d84e082fb01cc1db85ff089605f4544895c82fb13cc690417980e616fc0bc8e511d1e08bc125895e82f3059400b817900e605f435a91511d1e00548a0896c82fb45444b98015228105e627991511d1e376c4b940178492006c00b81ba82cb25640b2895500e616fc7288e8f045e092c4a8416592b2045e611812480e717fc1db81650836256408b801500e6049208bc41b076e045c1db805d02c9045e0b28959223a105c4478117028637dc0b481710ab905b60ce812482cf0dbc4bf4107820e172c479410792ce11643488509046618d4259865b0d261f543b3878508f219dc08382b302da24842b9816682db1a442848233096618d434987d50cb628e20abc15712de25d40b5c5eb1a5a04920abc28d02ae25cc2de8975002a24a40b5822f1d7a11b448a416b9ade25d20abc24912e9054e0ce81310a59052e1868124828b18d425985030d7901ce0ce8072827f14840194131833a46cc00a803280bb0174097c3d10249017602e8e8f025d017602e8f8d025f13140dd405d80ba1314024899c80bb04bc02e80031261017609784c50262000c31c84ad146624d449786591d02237449186730b822a843e4892d1bbe1e4428b90fd0e9e1744492822f0bf60172098c12f095a04c4497867b215e4442098c003025f259c024d1b3009104a612e80b2824b235c024c04911923a3c46788c708b2092446a863f0d1a39441178a1304c6099c45f820b11810126722822f024a38fc462866d0492235402488d10b7a1a347ca8e8f0d5a230414488cf0b5a081433081cf04620ae2092c66d078e1ac2024c5eb009236f44644049824a232c46384590492235431f8663009217ac12488d50d1a34bc7bb8d6f0af6081c46288c1033e23348d488c30742179c13382051c69049623f85eb118e092446a850909de01247bb90b11ade15ec4608307016223342ce85c305e6184c0498ee91d7901267da870c80130024024411980120eba08bc0090549043e00482c881fb00241094033801200ca06dc00901b503e6004824c81d300242744029801200a2070c00908f9035e00482c6817f00242c340b9801220aa059c00914bd02a60048272814f002452840a18012083a04bc00921b902560048a4e811b00244544037801200da044c009114d020e0048dd081030024433407b8012227203bc0090f6101c6004889880d7002444b40698012222a031c0090b150186004807680bf002405f405d8bba155c7cd860080b70c9c8354047995a0ab466d4009801220741248820801320841cb80090f122052004c0090ca2017c2ff80610b2100262ff86511022016c023806100c620246b7822f039e00243fc8f770bee1ff422984211971002632888111ade08bc0e7806300ba016c02383090ad632d43f9831501623af40d180090125018e03187f90856199402e805b00be01846b78ebb045e15ac5c0406390aa1f9202ac5c91cc63d8a026c8470355012600788b108c5011610182f9082a0b52021c4e509c616b431386ac807717ac2c6403187be088a010c039050d004617e826b0cfd003620f88ca800f03d40c78126800b107c3914001800a31b4006800100623312000c2f3000e00040028c6d0076302c3918baf141203645ed807b002233440a48e3b199e0e24015800d187604cc46586af069e010c14983450352008436c8dfb061e4182021c00518da001c0008a0901b22f6c0a48e3b199e1c8c5d7800d18762a7c1d68c5a80770014636800700020044668800d187600ec662804311961abc022827704f6330c6ba82af1f863282022c107117e26d416d84b311a5010e000800518da001c2aa8cc30076331413d810700860a6445f40438002001463680070aaa330c0068c3b00760ab465083331e3e0c4c46b403b800a31b40068031865a0c8c317402180f63fec4248ccd044a076a008c00518da00040038db70b36302c000800518da001c6db815109b6004401c8ee880230014636800d1876054400080071b6e136c0d180df175e03645ed8e3b199e00446618cc50d5e21b41568461194220044684011800e) (q (ReplayFast.packedGroup 6 0x1dfc82d402588fe002c0038c45007e0e548508c5f01e6012c67f80250a12149c67d8d0100ba125c67c83f320b61dfc3c087390dde1d2482e811b067a013c87883b7201d01762cb803e804b002c01f839502920092025c1490a46009201fc00b000e311467e8d0109460d0402e804b1fda428467d803f18bd012e02e800719fa11fc0058c4519fe01e40258bb480f313f4353894d0e45017600384a30682002c02e8bb500620e9c294405d800e33f423f800b188a012e85081cb18bd011e850800a8083428462f400b98e2340400585090a2a144c67d8cfd0732166a012c1930b2d002e0be800b000e31146388057004a11fc80a902b18bd00966388057001634040a68007188a31c408890150b2e009462f80410f9a33e2020c38f033236c2017c007188a40ec5d38046801704640be4007800e002c08c8041005e0032003c041000e00bc0058c711f8a165460989e318bd01060058c711a02144c67e851519f60e6401785090145001e017800b18e2340400385150a1e144c67d8cff19fa051c0c44007805e022c67e81471416022c67e80070096051c017857d024d001e0058c7100ae022c67e8147005e017467c804100f233ec1c08fc50b2a049c0038c1318be009470d802d034a0edc0ca8be121e2077467b83bf176a0e742004079801631c402b808b19fa1484003808b19fa00bc0058c71031a1bfc37b8fc50b2a01e202bc0d300ae33ea045c00b095a04640058c71027a12b4017805d1a02064439d8fc5182644e42388cff1e2233e41c1848306ee1dcc3bc87430e920dac19e8fed011633ea017cd01001631c40178cfd0a26027c0be408b81a610a41db90ea805f126467c84950936051c04f800b18e234040178007011614542878cfb19fe0e6426d808d01560dfc0ea8cf6815701040a3800b18e21a2401b8cdb0c920002046c0cb038a2ed2045c09f12ba06444be84c900ba002c63880ab19f6232c0568c5f034a2f8406e817b01160344662808d066902b604f88cb001631c40ba8be1018a022a055c47f093202b467c402f805a00bc0eb8c12813f002c63880ab182604d404f8531093233e467d850908fe02b61c0805d001631c4680818f1c361bfc1db874320be40b467b833d21e102ae04f800b0a62126c2cb409f801604640058c7100ae1424045c47f0116001e0a3800b18e204ec09a8cdb000e304a02bc0cb018a015c5da8be108620c02045c05d001631c4680809f031901760058c711a020fc459e8c13026a022c28480ad0156015c07584990a42031c67c805d07fa06345f086ff02ea1bdc03c40eb8016046404540c7815602b404583f11a0212642908cf907fa2f842d3819a815b0494045800b07e23404056817517c20fe41fe8cfb19f20e341b981190a4235b2056c08b0a12002c6388b3d182604d41f88c5f01e202ac02b818d1fe21bfc37b813f00f3304c62f80f119fe11d467b815900f201f48258bb48157002c04583f11a0233ec29883f303b5022e0458125083e022c0058c711a0214542898cfb19fa0e64051c14709a5022e0058c711a02028c0458cfd0a26232a045c0a307e2340424c8cf907e60ff467d8be10732022a051c3f1001631c4680811f01461454287851319f633fc67e8399092a077c26d8be102ea186c7d68a108147047c59e83f11a0225740c8897d014612640ef8cf917c20fcc67d80dd0166186a051c66918260fc467e913908e233fc0518fcf0ada3602051cd0119f212841f9845d1fda33ea02ecb3d18260fc40058c711a0212640ef8cf917c20fcc0ba8cfb18be14e402bc0d1019603146628bb517c20c047ea83cf07ba08d2005c16d001633f402b8cfb1a0214440be405780ae002c67e80e7014602b462f80c700ba05bc0908be11e9a01fc60980a5027203c4055405d81460172063c0ad1b1e015a056c0a301ce218a051c1d90a4a02b402bc0571dc901760a18e3a80af227c62f800b19fa34040b78be100fe3f1402e8057014633ec07380a5182603c467e813900fe02ae834810a814b44e41e6839307aa0bfc226903501d5028e288841e80af33f462f8be100fe0174292805680bb317c60980f119fe41a477940578a12317c60980f119fa04e45f08cfb071203241fc8ef507a61b6c36f83b70dca1d84216810b02ca44e481a840c8017002c0ce8eab00ba002e0a180a50016015c0908e3a80af002c1cc88b3013a317c0a1812302de05c467980571e9a304a02bcbe100fe039c1cc8057000208ac06380ab0db61b9407c81f719b63fcc646405783f212ec66d82a91959002e04e8c5f014a126467c847f1a0233ec1c083f300ae05bc5f080c920aa0d6400581ff0db233dc19e87811bf6416c67f80a3176a0d9487840579a02029424c8cf919f60fcc1c08041092a126c23f81431c0e3adc01280ff182600b40768329000203540808cf710ae1d2c1938cdb017204dc02b4101872a437c3ff84da81db340467c8cfb07e63e8c4f280ed081902960a18127014a3aaa076c0d91129029644f8c5f02022ed403e80ed1a0205bc0b8815b17c2030c05241df9a020fc41fe81db8c2a33e2052c17d02ae140c0524101820203b400e889f18be340432e816f02e2056c5f0807f02b21bf436e84e31fae05f40ab8cfb0a06032477a40b999b6078c0f481e700ee32b46628c8d017233da0ecc09d18bd00ce0198cfe80ef) (ReplayFast.packedGroup 6 0x32cc1ff8c4b055a338a003c019000a02346384005803200945f080c3176a032467d8053001633f40038c45000a304c077812d1a02038c03386f50ef600ac3968cfe8057142c0b140259eae00645da80cd198a001c622833119b60ca408a4019801633f400c8025009e33ea012c025003214240058cfd000e31140028c131a02038c289850b18e233fc07380a51e4500960058cfd003234042888cfb01ba144c638800701c631140028c1301de04b4016803d00ce1bb437886e300561b1c0129139021500961c980248057002c67e8007188a001460980ef025a12d4085402583ba01dc0a780608033002c67e8007188a001460980ef025a2dd45b880250056119c00c8cf9070600bc372877702121f0425f402f800a304c0038c45025a1c0c3ae802f031a31c2017c00b19fa00146098025005611c467f802f19f614940be402f806200bc62f4031801633f400c8cf907060014012802b2272001c6228c1301de04b4016803d007e2f8403386f10d8e223403b402f882e002c67e801919f20e0c07b8429085a010c2068577107900660058cfd000a304c012802b08e233fc89c8007188a40d41db83d507be33ec5da8389005e00c462f80190da21d74830842917c20fc48144019801633f40038c45000a304c096802d0eee423400c84be806303bc8178df100cd00be002800b005633f46098471006500ae0038c45000a3c8c60940258016001c07140198576336c198802a8017001c6228005182604b40058509003231c402b8025031a1bfc38086eb0dc61ecc412847f056a40ec66d402b800207840f28cad006a3232012c00b003231c402b8509000e31140028c1301de04b4016803d031a065437f80250dd633ec3d9852108fe340467f848b210633e467b903508623a12012c00b003231c402b8509000e31140028c13025a0e0467c818d0dfe1bac3d9847f005d00660b6800b873a002c67d8007188a001460980ef025a00640a8805909b611fc338811b0de61bc4395868919b600941568cad02fe00040f482be804b09dc0038c45000a304c096803d19b638cc03d800101aa07a482c821719ed00660058cfb18e205f428a8d00801700641cc800b004a31c40a880e702560182012c00b011a317c0038c4500321cb45da807d000a304c09680af08fe06fc2688d9101320edc2808fad0c85006667f801918e205f42878d00803300641cc815119fe136c6a186a4803305441cc800b18be001c6228005182604b426d801919e605cc5f091bb08fe067a00cc39901ce017c0038c450556336a005c00b08fe00641cc80e702a201840038c45000a06dc03a81b88033002c23f80051826001c6228c711e4600640128bb521020f5c67f847519ed00960038c45000a1e346094019801611fc0038c45000a304c077812d02361bac37f8c71073200643d08bb4803342046a087de8017067c0059081176a340400c802f19f100666388007188a001460980ef09161e2c5f2400b9a0233fc0cf8c710a1e0032002c00b0082001c62280f30016001467d80250032067c0038c4500a233f200cc6ed00562f8437c80191eae2ed200cc007188a03cc00c402b8de2002c0028cfb029200ac01b8cc480571b74005800519f6039c0a48229011e32b2002c025008e317c00280c10016039400080d917c2037c5da802b006233f41c4804b07e201bc1fb8cf906e6009c036805d1fd608a411281d319590176005800501be2ed4012804718be0304072800101b22f84015803119fa0e2402583f107ee33e47428cf707c21b646fd90308097001c62280f31dea1b6c377908d1fea078467c8ba7195900fe67e8007188a03cc68080e307f220bc03340318016001406f8bb501b22f840378d0107f2414c0258cfe800b011c012800b000a00c47a6852301f6134400d8a108063011c002859f09c5001667e8389000e311401e803f026600145da8f490dd6011c62f80f300a1001601f800b000a33f40038c450266011c62f80f3006233dc7ab8be110de1bc4028c0e300cd00fe0028cfd001605240ee8051007e2ed40188cf700ba0edc4448cf91fb6340202ec223001500fe0ee800b029200fc1df808319ed00fe67e803f009f1444680403f80a233f40038c45008e317c079800b0292340407180670de23d343a480b904ae403c67c4005800a33f41c48bb5019e33fc1e08417059e011c62f902f0daa1d8421483f1000e311436886ef01e600947fa8cf91d0a33dc1f7846f1275001620b82cf008e0094005800504463d3407d8ed4804b002c850802519ee00fc67e8387000e3114099847f0016317c0798d0100ce1bc437a87490ef6013c1d1835308de33fc2928cfb00ba088c1db8a7f03810176005803f19fa11fc0038c4518be03cc68080670dea1dec099802519ee0e1c0278353074611bc67f852519f63d2c7a686ed1bf61bac01e8bb500fa0efc7a480cf0172026c14983310435013e23f803f19fa001c6228c5f01e6340403386f10946009467b83870266002c0a4803d0a12142c2888cff19f638ec1c680e10e5a07745da884d14b633145f08071017900fe0128cf708fe002c0038c45214200fc1c78399098633e467d8d011e4a0fcc39c877f20b633fc7a68eeb01f6284405d8ece807f165c005804b19fe009467b847f0292001c62284970326340467c8527067e33ec0d383f30e72))) (q (q (ReplayFast.packedGroup 6 0x5400680010055003600e801b0002001417c800d04890076000802b0c7e00044b3401b800223ca00ac01702f900460008005040600ac092819d01b6259c018802500221cc43c783a91e6500060928c23062a110c032847f003a05f400089950926254a000c015003a05f40328001003e2552000c0150b7a00740be80650c6a196c25980011f521a5200ac065006a0c5400e8de3006e110c611802f06d2178c0be8503007a12cc17740098012006c0ab857b00160b1475d802101fa132c0368015016d006e84f857b1316001400d804b1c71006e84f800d80621f52004d09f0055001649b8125000a05f418a801c800b24dc0278125001224cc4928039001a24c44938787000a055a006c009126632ec49b4009924a24dc01c80091246010c0a289311f1a055a004c925126e142451983a90012140c092815700820e7c05a801b001a00ea00dc039091e24c2004c00902ae12cc338849080130ea401c8635126e1424519866d073e36647b4801b016a13ac4938e890a3e24c42f585d300763c24004800d8366009a000c00102fa00cc006800f00a602d4492839f00a2055a000c053126e00740008313045e094446e405385f20b62019c277006501463c38926809f019409240238bfe0eca00fc78712c5000600080b1003b393c7d181250d621e246f19019009e067408c801d0a4216a4117898d039e254c151801f197e32dc1f98cb8803b0464297801d0046060a00ec1ad20fa060400e9096809f01cc092404d85e20492012c02b0c7e0094018c26712ce1164015863f0062448c29a85b0802f00ac083899c8017005c0054011802e0042025c017139d011e00b840a8083005c354403f802e08ca01ec017133500e600b8934806f005c4c84035802e255a017c017132d00ae00b899e8053005c28040279a6212a43088094804b1f5434d4023828e061200dc023003a0414031401982ce049200ac1c704220732004c5a305ce137c240400782c20492002c00702ce006c002918c800f19a408780210011001600d91b3133e46cc0028155001a0f4449b89990b7a0bdc10188f2800b116c0028006802344ac4cf400d92420494006806512210036024816b123a0054006805b02f9003618d822f009224542818663236a246c1b48aa30f3e1dc46ad8912800b00e433484a502d204640bb811f000a0ce416580390036054c0e481bd01ae1402003c01b000e05841798209001346cc334815f02ba116c00480a91d760b140138d5d0992070c00c829901c205dc1888093095600a40268025017e1374240400b860a00aa002c23704b2006c0178005025e002c18e83050031002e097800500360c1400640058022002c002825d04b600d431b4011805e00442b9803c802300bc01b8025000a097412d803500160964008907b007d004600d87fb20d615ec2c281a914220d8400890ec807f0ea40428140806f001412e825b006a00dc01f85850b3500fe005800504ba096c0178035003614042a2803d87520964306857b0b0a05040428469035500de002825d04b600d4012841f0c1a0722018c68f083100b6279805480330ccc0028334801b00bc0028335061a0062005c00b04b60034017802d029a00c4775402d8016001401783350296096c017800b003215ec0d0400b801a002c0a38128801700b4190825d04b600140178035004a006c092841f006e09540054037806e0c8412d802f04b2006c18581af04da06c46cd8304805b00b4190800d000a09642198129028e139c092402d84ba18240164037801a0534094400d800a18340e8825d04b600d4012800c806b02048c9402f84ba00ba012c25d004a00be2c2805e804b096c12e80e90af603f412c80050ae218243058025005e0cd48bd83e51f0600d417285a5036a01a201ac3ed066900be00d8005004a0cd412e80fd060a029c012c25d04b603a4059857104b245ec2c283e50cd215ec07e8f8310d21ef408e811f063a02840a081b500d6354a00cc01b0055001600281491e320cbc0b680e5000a05240d18113005e0064012402f801e00140a4832f06620ca40888b3d0b0203d42a3802e803300140a4832f06620ca46b48f4b0222006413782c0806315ec00c402f87f61012002c329066200bc01883fb013a0cbc002808905d50016198832f005e0a74019800480630cbc0028329035e00c41748331005e0a74019c017041100c6198832f024a00bc14e81af065206c418f8da5036209d40198103030d00be1978005024a065c01780e506620ca4673827b006e07b40188169189a34444da84850916343c2da8d08806300dc018802f065e0014198832919ce09ec0928c61006a00fc0c38239007900fe0f683310652378c124827f041100d6198832919ce0cbc002827b026e05bc01a403d848e248201bc02f065e0014198832919ce09ec09b8125080a02740b78c61006b2f8c03f83b4806300bc197800506620ca4673827b024a03942b9820d0062101404e82811aaa42ec46d4031865e0ca40d78da4805f00bc01883310552303a017cc05065230741978331053a3f0c017403381fe0432017c32f000a00bc04e8bf705a60cc46078329035e0bb414c8c0104f22432018c329183900be1948c1d17ea0cc4048400b87fe002a012c209004900b674b8086805708240034025865e001a00cc1a10222008c85180f48017) (ReplayFast.packedGroup 3 0x5746b68003012e002a006d159000f003c092830d002100160098005009200aa002c005000e003400540078032116c0038046800b16f4722804d1f46454488e822f0016001418384eb05f60554102826105ba1cd43ed81170045004e00981248013006c0924001801e19a400480008037110c00040038b9e00064b080011332049418a8ec5132a000c1788fa3158900060008998802b04941e8819d0262003a009c3d1001d00060268000802305846dd400f8002055a006c00102ae062c4ce800f05c20014133800102ae062c4ce8ebf0056004c479803f0089000600680150002012c00888f2802b00040dd400d8002)) (q (ReplayFast.packedGroup 1 0x4bc0004003802a05f4001801712e9000e001801500520ea40bc81ba8007001400380191a8205f44ac8967001a252c0168355024a262c8a68d8f02be) (ReplayFast.packedGroup 0 0x180010055000e0028008800300140048003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25777 : (runProg 6 (evenMask 217) (s25777,get4 s25777 0) p25777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h63 h64 h78 h86 h91 h96 h106 h109 h111 h116 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s25777 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1027 53),(R Z5040 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2001,(R (R Z7094 u64 64) u128 128),Z2001,Z2001⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z202 65),(R Z4512 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1310,(R Z5284 u63 63),Z1310,Z1310⟩,⟨Z2191,Z7492,Z2191,Z2191⟩,Z3088⟩,⟨⟨(R u65 Z428 65),(R (R Z4778 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1533,(R Z5737 u63 63),Z1533,Z1533⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z7767 u64 64) u111 111) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3470⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4888 u14 14) u63 63) u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1825 4),(R (R Z6670 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u116 Z2706 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4048 u14 14) u63 63) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R Z5066 u86 86),Z1100,Z1100⟩,⟨Z2038,(R (R Z7162 u64 64) u128 128),Z2038,Z2038⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4692 u63 63),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1339,Z5399,Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R (R Z7577 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3204⟩,⟨⟨Z532,(R (R (R Z4798 u14 14) u63 63) u78 78),Z532,Z532⟩,⟨(R u96 Z1634 96),(R Z5842 u63 63),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2491,(R (R Z7839 u64 64) u128 128),Z2491,Z2491⟩,Z3568⟩,⟨⟨(R u96 Z804 96),(R (R Z4904 u15 15) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1874 53),(R (R Z6792 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2736 53),Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4171 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1175,(R Z5136 u86 86),Z1175,Z1175⟩,⟨Z2070,(R (R Z7247 u64 64) u128 128),Z2070,Z2070⟩,(R u57 Z2953 57)⟩,⟨⟨Z334,(R (R (R Z4737 u14 14) u15 15) u78 78),Z334,Z334⟩,⟨(R u96 Z1431 96),(R Z5547 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2268,Z7634,Z2268,Z2268⟩,Z3351⟩,⟨⟨(R u68 Z574 68),(R (R Z4843 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),Z6182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2560,Z3641⟩,⟨⟨Z899,(R (R Z4951 u15 15) u63 63),Z899,Z899⟩,⟨Z1939,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1939,Z1939⟩,(R u53 Z2757 53),Z3858⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4252 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,Z5226,Z1235,Z1235⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7369 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1476,Z5661,Z1476,Z1476⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7699,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3412⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1762 u106 106),Z6494,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u116 Z2645 116),Z3696⟩,⟨⟨(R u4 Z976 4),(R Z5009 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,(R (R Z7000 u64 64) u128 128),Z1969,Z1969⟩,(R u53 Z2810 53),(R (R (R Z3974 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4024 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1064 117),(R (R Z5050 u15 15) u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,Z7114,Z2016,Z2016⟩,(R u116 Z2892 116)⟩,⟨⟨(R u65 Z212 65),(R Z4566 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1316,Z5303,Z1316,Z1316⟩,⟨Z2202,Z7513,Z2202,Z2202⟩,(R u116 Z3098 116)⟩,⟨⟨(R Z461 u14 14),(R (R Z4782 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u27 Z1564 27),(R Z5774 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2454,(R (R Z7781 u64 64) u128 128),Z2454,Z2454⟩,Z3493⟩,⟨⟨Z758,(R (R Z4892 u14 14) u78 78),Z758,Z758⟩,⟨(R u4 Z1836 4),Z6716,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u116 Z2713 116),Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4096 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R Z5077 u86 86),Z1135,Z1135⟩,⟨Z2052,(R (R Z7187 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2938 121)⟩,⟨⟨Z281,(R Z4706 u63 63),Z281,Z281⟩,⟨(R u27 Z1346 27),(R Z5417 u63 63),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2240 u111 111),(R (R Z7587 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z544 u91 91),(R (R Z4817 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1640 96),(R Z5856 u63 63),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R (R Z7850 u64 64) u111 111) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3585⟩,⟨⟨(R u65 Z840 65),(R (R Z4914 u15 15) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6808,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2741 117),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4186 u63 63) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,(R (R Z5152 u86 86) u106 106),Z1179,Z1179⟩,⟨Z2076,Z7259,Z2076,Z2076⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4742 u14 14) u15 15) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1436,(R Z5558 u63 63),Z1436,Z1436⟩,⟨Z2276,(R (R Z7659 u64 64) u128 128),Z2276,Z2276⟩,Z3357⟩,⟨⟨(R u68 Z583 68),(R (R Z4847 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),(R (R Z6346 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2584 u52 52),Z3647⟩,⟨⟨Z914,(R Z4977 u15 15),Z914,Z914⟩,⟨Z1948,Z6910,Z1948,Z1948⟩,(R u53 Z2761 53),Z3862⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4294,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5248 u106 106),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2141,(R (R Z7422 u64 64) u128 128),Z2141,Z2141⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1495 u125 125),(R Z5667 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z7711 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3420⟩,⟨⟨Z732,(R (R Z4869 u14 14) u78 78),Z732,Z732⟩,⟨Z1782,Z6538,Z1782,Z1782⟩,Z2665,Z3712⟩,⟨⟨(R u4 Z987 4),(R (R Z5015 u15 15) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,(R (R Z7026 u64 64) u128 128),Z1973,Z1973⟩,(R u117 Z2833 117),(R (R (R Z3978 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4032 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),(R Z5054 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u111 111),Z7131,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z219 65),Z4613,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1326,(R Z5312 u63 63),Z1326,Z1326⟩,⟨Z2212,Z7532,Z2212,Z2212⟩,Z3158⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4788 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1587 96),(R (R Z5785 u63 63) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2459,(R (R (R Z7795 u64 64) u111 111) u128 128),Z2459,Z2459⟩,Z3534⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4896 u14 14) u78 78),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6734,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u116 Z2717 116),Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4122 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,(R Z5104 u86 86),Z1155,Z1155⟩,⟨Z2058,Z7206,Z2058,Z2058⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z315,Z4722,Z315,Z315⟩,⟨(R u27 Z1363 27),Z5525,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2245,Z7599,Z2245,Z2245⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z4822 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1649 96),(R Z5871 u63 63),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2505 u111 111) u128 128),Z3593⟩,⟨⟨(R u65 Z851 65),(R (R Z4927 u15 15) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),Z6830,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2747 117),Z3829⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4214 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,(R (R Z5186 u63 63) u86 86),Z1186,Z1186⟩,⟨Z2080,(R (R Z7289 u64 64) u128 128),Z2080,Z2080⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4747 u14 14) u15 15) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,(R Z5576 u63 63),Z1447,Z1447⟩,⟨(R Z2289 u106 106),(R (R Z7681 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3375⟩,⟨⟨(R u68 Z590 68),(R (R Z4854 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1723,Z6403,Z1723,Z1723⟩,(R u116 Z2602 116),Z3675⟩,⟨⟨Z956,(R Z4995 u15 15),Z956,Z956⟩,⟨Z1957,(R (R Z6945 u64 64) u128 128),Z1957,Z1957⟩,(R u117 Z2781 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4310 u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),(R Z5258 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2149,(R (R Z7452 u64 64) u128 128),Z2149,Z2149⟩,Z3052⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4766 u14 14) u78 78) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),(R Z5697 u63 63),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2362,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2362,Z2362⟩,Z3427⟩,⟨⟨Z737,(R (R Z4873 u14 14) u78 78),Z737,Z737⟩,⟨Z1808,(R (R Z6565 u64 64) u128 128),Z1808,Z1808⟩,(R u116 Z2697 116),Z3722⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5019 u15 15) u106 106),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1977,Z7038,Z1977,Z1977⟩,(R u117 Z2843 117),(R (R Z3986 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4041 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5061 u86 86),Z1088,Z1088⟩,⟨Z2032,Z7139,Z2032,Z2032⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z250 u14 14),Z4682,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1335,Z5358,Z1335,Z1335⟩,⟨Z2224,Z7540,Z2224,Z2224⟩,(R Z3182 u64 64)⟩,⟨⟨Z493,(R (R Z4793 u14 14) u78 78),Z493,Z493⟩,⟨Z1595,Z5809,Z1595,Z1595⟩,⟨Z2467,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2467,Z2467⟩,Z3540⟩,⟨⟨(R u96 Z792 96),(R (R (R Z4900 u14 14) u63 63) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1862 68),Z6767,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2725 53),Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4147 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,(R Z5113 u86 86),Z1161,Z1161⟩,⟨Z2065,Z7234,Z2065,Z2065⟩,(R u57 Z2949 57)⟩,⟨⟨Z328,(R Z4732 u63 63),Z328,Z328⟩,⟨(R u27 Z1398 27),Z5538,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2255,(R (R Z7622 u64 64) u128 128),Z2255,Z2255⟩,Z3331⟩,⟨⟨(R u4 Z561 4),(R (R Z4838 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6098 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u121 (R u117 Z2538 117) 121),Z3620⟩,⟨⟨Z879,(R Z4938 u15 15),Z879,Z879⟩,⟨Z1928,(R (R Z6855 u64 64) u128 128),Z1928,Z1928⟩,Z2753,Z3837⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4242,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1217 96),Z5201,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2086 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1471,(R Z5653 u106 106),Z1471,Z1471⟩,⟨Z2293,Z7692,Z2293,Z2293⟩,Z3384⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z4858 u14 14) u63 63) u78 78),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1736,(R (R Z6446 u64 64) u128 128),Z1736,Z1736⟩,(R Z2635 u52 52),Z3689⟩,⟨⟨(R Z968 u91 91),(R (R Z5001 u15 15) u63 63),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1964,Z6978,Z1964,Z1964⟩,(R u117 Z2787 117),Z3878⟩⟩,⟨⟨⟨Z175,Z4414,Z175,Z175⟩,⟨Z1299,(R Z5271 u106 106),Z1299,Z1299⟩,⟨Z2159,(R (R Z7482 u64 64) u128 128),Z2159,Z2159⟩,(R Z3076 u52 52)⟩,⟨⟨(R u65 Z421 65),(R (R Z4772 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1509,(R Z5707 u63 63),Z1509,Z1509⟩,⟨(R u109 Z2376 109),(R (R Z7753 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3443⟩,⟨⟨Z745,(R (R Z4884 u14 14) u78 78),Z745,Z745⟩,⟨Z1816,(R (R Z6625 u64 64) u128 128),Z1816,Z1816⟩,(R u116 Z2701 116),Z3729⟩,⟨⟨(R u68 Z1013 68),(R Z5036 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1986,Z7071,Z1986,Z1986⟩,(R u117 Z2847 117),(R (R Z3996 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4016 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1032 53),(R (R Z5041 u15 15) u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,Z7097,Z2007,Z2007⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z206 65),Z4545,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1311,Z5293,Z1311,Z1311⟩,⟨Z2194,(R (R Z7500 u64 64) u128 128),Z2194,Z2194⟩,(R u116 Z3092 116)⟩,⟨⟨(R u65 Z430 65),(R (R Z4779 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1539 96),Z5748,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2406,Z7771,Z2406,Z2406⟩,Z3471⟩,⟨⟨(R Z755 u111 111),(R (R Z4889 u14 14) u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1827 4),(R (R Z6685 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u116 Z2707 116),Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4050 u15 15) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,(R Z5069 u86 86),Z1101,Z1101⟩,⟨Z2041,(R (R Z7166 u64 64) u128 128),Z2041,Z2041⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z277 u86 86),Z4694,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1340,(R Z5402 u63 63),Z1340,Z1340⟩,⟨(R Z2237 u111 111),Z7578,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z540 u91 91),(R (R Z4814 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1635 96),(R Z5846 u63 63),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2493,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2493,Z2493⟩,Z3570⟩,⟨⟨(R Z806 u78 78),(R (R Z4905 u15 15) u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u53 Z1887 53),Z6797,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2737 117),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4178 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,(R (R Z5137 u63 63) u86 86),Z1176,Z1176⟩,⟨Z2071,Z7251,Z2071,Z2071⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4739 u14 14) u15 15) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1432 96),(R (R Z5550 u63 63) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,(R (R Z7642 u64 64) u128 128),Z2273,Z2273⟩,Z3352⟩,⟨⟨(R u68 Z577 68),(R (R Z4844 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1692 65),Z6194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2581 u52 52),Z3642⟩,⟨⟨Z905,(R Z4967 u15 15),Z905,Z905⟩,⟨Z1940,Z6892,Z1940,Z1940⟩,(R u53 Z2758 53),Z3859⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4258,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5229,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7376 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1479,(R Z5662 u63 63),Z1479,Z1479⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7701,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3413⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1763 u106 106),(R (R Z6529 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u116 Z2648 116),Z3707⟩,⟨⟨(R u4 Z978 4),(R Z5010 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,(R (R Z7008 u64 64) u128 128),Z1970,Z1970⟩,(R u53 Z2818 53),(R (R (R Z3975 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4026 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),(R Z5051 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2024 u111 111),(R (R Z7117 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u65 Z213 65),(R Z4578 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1317,(R Z5306 u63 63),Z1317,Z1317⟩,⟨Z2207,Z7525,Z2207,Z2207⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4783 u14 14) u63 63) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1581 96),(R Z5775 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2455,(R Z7784 u111 111),Z2455,Z2455⟩,Z3495⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4893 u14 14) u63 63) u78 78),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z6719,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u116 Z2714 116),Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4098 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,(R (R Z5078 u86 86) u106 106),Z1137,Z1137⟩,⟨Z2053,Z7191,Z2053,Z2053⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z302 u15 15),(R Z4707 u63 63),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u27 Z1347 27),Z5521,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2241 u111 111),Z7589,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3209 u125 125)⟩,⟨⟨Z546,(R (R Z4819 u14 14) u78 78),Z546,Z546⟩,⟨(R u96 Z1643 96),(R Z5862 u63 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2502 u111 111),Z3586⟩,⟨⟨(R u65 Z843 65),(R (R Z4918 u15 15) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),Z6823,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2742 117),Z3826⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4190,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1180,Z1180⟩,⟨Z2077,Z7261,Z2077,Z2077⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4744 u14 14) u15 15) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1438 96),Z5568,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,(R (R Z7666 u64 64) u128 128),Z2278,Z2278⟩,Z3359⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4848 u14 14) u63 63) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,Z6362,Z1706,Z1706⟩,Z2585,Z3651⟩,⟨⟨(R Z915 u86 86),(R (R Z4978 u15 15) u63 63),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1950,(R (R Z6916 u64 64) u128 128),Z1950,Z1950⟩,(R u53 Z2762 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4302,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),Z5249,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2143,Z7428,Z2143,Z2143⟩,(R u121 Z3036 121)⟩,⟨⟨Z384,(R (R (R Z4763 u14 14) u78 78) u86 86),Z384,Z384⟩,⟨(R Z1496 u125 125),(R (R Z5671 u63 63) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2348,(R (R Z7722 u64 64) u128 128),Z2348,Z2348⟩,Z3422⟩,⟨⟨Z733,(R (R Z4870 u14 14) u78 78),Z733,Z733⟩,⟨Z1787,Z6542,Z1787,Z1787⟩,(R u116 Z2693 116),Z3713⟩,⟨⟨(R u68 Z999 68),(R (R Z5016 u15 15) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,(R (R Z7030 u64 64) u128 128),Z1974,Z1974⟩,(R u117 Z2834 117),(R (R Z3982 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z5055 u15 15) u63 63),Z1077,Z1077⟩,⟨(R Z2028 u111 111),(R (R Z7136 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2918 57)⟩,⟨⟨Z225,(R Z4619 u63 63),Z225,Z225⟩,⟨Z1328,Z5328,Z1328,Z1328⟩,⟨Z2217,Z7533,Z2217,Z2217⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4789 u14 14) u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1588 96),(R Z5801 u63 63),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2461,(R (R Z7807 u64 64) u128 128),Z2461,Z2461⟩,Z3536⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4897 u14 14) u63 63) u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),Z6739,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u116 Z2718 116),Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4126 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1156,(R (R Z5105 u86 86) u106 106),Z1156,Z1156⟩,⟨Z2059,Z7221,Z2059,Z2059⟩,Z2946⟩,⟨⟨Z321,(R Z4726 u63 63),Z321,Z321⟩,⟨Z1394,Z5528,Z1394,Z1394⟩,⟨Z2248,Z7601,Z2248,Z2248⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z4823 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5990,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R Z2506 u128 128),Z3594⟩,⟨⟨(R u65 Z854 65),(R Z4930 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6842,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2748 117),Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4220,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1208 u32 32),(R (R Z5189 u63 63) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2081,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2081,Z2081⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4748 u14 14) u15 15) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1450,Z5582,Z1450,Z1450⟩,⟨(R Z2290 u106 106),(R (R Z7684 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3376⟩,⟨⟨(R u68 Z592 68),(R (R Z4855 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1726,Z6410,Z1726,Z1726⟩,Z2605,Z3677⟩,⟨⟨(R Z964 u91 91),(R Z4997 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1959,Z6950,Z1959,Z1959⟩,(R u117 Z2782 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4374,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1280 121),Z5263,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z7453,Z2151,Z2151⟩,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4767 u14 14) u63 63) u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1500,Z5700,Z1500,Z1500⟩,⟨Z2365,(R (R Z7740 u64 64) u128 128),Z2365,Z2365⟩,Z3428⟩,⟨⟨Z739,(R (R Z4874 u14 14) u78 78),Z739,Z739⟩,⟨Z1813,(R (R Z6566 u64 64) u128 128),Z1813,Z1813⟩,(R u116 Z2698 116),Z3725⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5020 u15 15) u63 63) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,Z7042,Z1982,Z1982⟩,(R u117 Z2844 117),(R (R Z3988 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4042 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,(R Z5062 u86 86),Z1090,Z1090⟩,⟨Z2033,(R Z7142 u111 111),Z2033,Z2033⟩,(R u57 Z2929 57)⟩,⟨⟨Z251,Z4685,Z251,Z251⟩,⟨Z1336,(R Z5362 u63 63),Z1336,Z1336⟩,⟨Z2225,(R (R Z7545 u64 64) u128 128),Z2225,Z2225⟩,Z3183⟩,⟨⟨(R Z515 u15 15),(R (R Z4794 u14 14) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1599,Z5812,Z1599,Z1599⟩,⟨Z2469,(R (R Z7822 u64 64) u128 128),Z2469,Z2469⟩,Z3550⟩,⟨⟨Z793,(R (R Z4901 u14 14) u78 78),Z793,Z793⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z6778 u64 64) u128 128),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u53 Z2726 53),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4151 u86 86) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,(R (R Z5114 u63 63) u86 86),Z1165,Z1165⟩,⟨Z2066,(R (R Z7237 u64 64) u128 128),Z2066,Z2066⟩,(R u57 Z2950 57)⟩,⟨⟨Z329,(R (R (R (R Z4733 u14 14) u15 15) u78 78) u86 86),Z329,Z329⟩,⟨(R u27 Z1403 27),(R Z5541 u63 63),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2258,(R (R Z7626 u64 64) u128 128),Z2258,Z2258⟩,Z3335⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6114,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨Z882,(R Z4940 u15 15),Z882,Z882⟩,⟨Z1929,(R (R Z6862 u64 64) u128 128),Z1929,Z1929⟩,(R u53 Z2754 53),Z3839⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4245,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1226 96),(R Z5207 u63 63),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1472,Z5657,Z1472,Z1472⟩,⟨(R Z2294 u106 106),(R (R Z7696 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3385⟩,⟨⟨Z637,(R (R (R Z4859 u14 14) u78 78) u106 106),Z637,Z637⟩,⟨Z1744,Z6457,Z1744,Z1744⟩,(R Z2636 u52 52),Z3690⟩,⟨⟨(R Z969 u91 91),(R (R Z5002 u15 15) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1965,(R (R Z6981 u64 64) u128 128),Z1965,Z1965⟩,Z2806,Z3879⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4417 u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1300,Z5278,Z1300,Z1300⟩,⟨Z2160,(R (R Z7485 u64 64) u128 128),Z2160,Z2160⟩,(R (R Z3078 u52 52) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4773 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1518,(R Z5708 u106 106),Z1518,Z1518⟩,⟨(R u109 Z2377 109),(R (R Z7758 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3445⟩,⟨⟨Z748,(R (R Z4885 u14 14) u78 78),Z748,Z748⟩,⟨Z1817,(R (R Z6626 u64 64) u128 128),Z1817,Z1817⟩,(R u116 Z2703 116),Z3732⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R Z5037 u15 15),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1990,(R (R Z7081 u64 64) u128 128),Z1990,Z1990⟩,(R u117 Z2848 117),(R (R Z4001 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4022 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R Z5045 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,(R (R Z7106 u64 64) u128 128),Z2009,Z2009⟩,(R Z2882 u52 52)⟩,⟨⟨(R u65 Z207 65),(R Z4551 u63 63),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1313,(R Z5297 u63 63),Z1313,Z1313⟩,⟨Z2196,(R (R Z7511 u64 64) u128 128),Z2196,Z2196⟩,(R u116 Z3093 116)⟩,⟨⟨(R u65 Z431 65),(R (R Z4780 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5752 u63 63),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z7773 u111 111),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3472⟩,⟨⟨(R Z756 u111 111),(R (R Z4890 u14 14) u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1831 4),(R (R Z6686 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u116 Z2709 116),Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5072 u63 63) u86 86),Z1129,Z1129⟩,⟨Z2042,(R (R Z7169 u64 64) u128 128),Z2042,Z2042⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4698,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u27 Z1343 27),(R Z5411 u63 63),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R Z2238 u111 111),Z7582,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z541,(R (R Z4815 u14 14) u78 78),Z541,Z541⟩,⟨(R u96 Z1637 96),(R Z5849 u63 63),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2495,(R (R Z7845 u64 64) u128 128),Z2495,Z2495⟩,Z3575⟩,⟨⟨(R u1 Z814 1),(R (R Z4909 u15 15) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),Z6798,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2738 117),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4181 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,(R (R Z5138 u86 86) u106 106),Z1177,Z1177⟩,⟨Z2072,(R (R Z7256 u64 64) u128 128),Z2072,Z2072⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4740 u14 14) u15 15) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1433 96),Z5555,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,(R (R Z7651 u64 64) u128 128),Z2274,Z2274⟩,Z3353⟩,⟨⟨(R u68 Z580 68),(R (R Z4845 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1694 65),Z6254,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2582 u52 52),Z3644⟩,⟨⟨(R Z911 u86 86),(R (R Z4969 u15 15) u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1942,(R (R Z6900 u64 64) u128 128),Z1942,Z1942⟩,(R u53 Z2759 53),Z3860⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4275 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),Z5233,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R (R Z7382 u64 64) u128 128),Z2138,Z2138⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1481,(R Z5663 u106 106),Z1481,Z1481⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7702 u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3415⟩,⟨⟨(R u109 Z645 109),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1764 u106 106),(R (R Z6530 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u116 Z2649 116),Z3708⟩,⟨⟨(R u4 Z982 4),(R (R Z5011 u15 15) u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,(R (R Z7015 u64 64) u128 128),Z1971,Z1971⟩,(R u53 Z2819 53),(R (R (R Z3976 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4029 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R Z5052 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2025 u111 111),Z7118,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u65 Z214 65),(R Z4583 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1319,Z5308,Z1319,Z1319⟩,⟨Z2208,(R (R Z7530 u64 64) u128 128),Z2208,Z2208⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z464,(R (R Z4785 u14 14) u78 78),Z464,Z464⟩,⟨(R u96 Z1582 96),(R (R Z5778 u63 63) u106 106),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2456,(R (R Z7786 u64 64) u128 128),Z2456,Z2456⟩,Z3530⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4894 u14 14) u78 78),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1851 68),(R (R Z6730 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u116 Z2715 116),Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4118 u15 15) u63 63),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,(R (R Z5087 u63 63) u86 86),Z1146,Z1146⟩,⟨Z2055,(R (R Z7201 u64 64) u128 128),Z2055,Z2055⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z303 u15 15),(R Z4708 u63 63),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u27 Z1349 27),(R Z5522 u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2242,(R (R Z7596 u64 64) u128 128),Z2242,Z2242⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z4820 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1644 96),Z5864,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2503 u111 111) u128 128),Z3589⟩,⟨⟨(R u65 Z845 65),(R (R Z4919 u15 15) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z6825,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2744 117),Z3827⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4197,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1181,(R (R Z5164 u63 63) u86 86),Z1181,Z1181⟩,⟨Z2078,(R (R Z7264 u64 64) u128 128),Z2078,Z2078⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4745 u14 14) u15 15) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1439 96),(R Z5571 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,(R (R Z7672 u64 64) u128 128),Z2285,Z2285⟩,Z3372⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,(R u116 Z2599 116),Z3671⟩,⟨⟨(R Z916 u86 86),(R Z4991 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1951,(R (R Z6931 u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2763 53),Z3868⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4305,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z5253,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R (R Z7433 u64 64) u128 128),Z2145,Z2145⟩,(R u121 Z3037 121)⟩,⟨⟨Z387,(R (R (R Z4764 u14 14) u78 78) u86 86),Z387,Z387⟩,⟨(R Z1497 u125 125),(R Z5679 u63 63),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2359,(R (R Z7726 u64 64) u128 128),Z2359,Z2359⟩,Z3424⟩,⟨⟨Z734,(R (R Z4871 u14 14) u78 78),Z734,Z734⟩,⟨Z1802,Z6546,Z1802,Z1802⟩,(R u116 Z2694 116),Z3719⟩,⟨⟨(R u68 Z1002 68),(R (R Z5017 u15 15) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,(R (R Z7033 u64 64) u128 128),Z1975,Z1975⟩,(R u117 Z2835 117),(R (R Z3984 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4036 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5056 u15 15) u63 63),Z1079,Z1079⟩,⟨(R Z2029 u111 111),Z7137,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2921 57)⟩,⟨⟨Z228,(R Z4620 u63 63),Z228,Z228⟩,⟨Z1330,(R Z5339 u63 63),Z1330,Z1330⟩,⟨Z2219,(R Z7536 u111 111),Z2219,Z2219⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4790 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1589 96),Z5802,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2463,(R (R Z7811 u64 64) u128 128),Z2463,Z2463⟩,Z3538⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4898 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1859 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2722 53),Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,(R Z5106 u86 86),Z1158,Z1158⟩,⟨Z2060,Z7223,Z2060,Z2060⟩,(R u57 Z2947 57)⟩,⟨⟨Z322,(R Z4729 u63 63),Z322,Z322⟩,⟨(R u27 Z1396 27),(R Z5531 u63 63),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2253,(R (R Z7604 u64 64) u128 128),Z2253,Z2253⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u4 Z557 4),(R (R Z4824 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z6025 u64 64) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u57 (R u53 Z2512 53) 57),Z3596⟩,⟨⟨Z859,(R Z4934 u15 15),Z859,Z859⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6847 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2751 117),Z3833⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4230,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1213 96),(R (R Z5192 u63 63) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2082,(R (R Z7306 u64 64) u128 128),Z2082,Z2082⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4749 u14 14) u15 15) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1469,(R Z5583 u63 63),Z1469,Z1469⟩,⟨(R Z2291 u106 106),(R (R (R Z7686 u64 64) u111 111) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3380⟩,⟨⟨Z599,(R (R Z4856 u14 14) u78 78),Z599,Z599⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,Z2611,Z3682⟩,⟨⟨Z966,(R Z4998 u15 15),Z966,Z966⟩,⟨Z1961,(R (R Z6958 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2784 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4398,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1282 u91 91),(R Z5267 u63 63),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2154,(R (R Z7467 u64 64) u128 128),Z2154,Z2154⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4768 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1505,(R Z5701 u63 63),Z1505,Z1505⟩,⟨(R (R Z2370 u14 14) u45 45),Z7742,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3430⟩,⟨⟨Z742,(R (R (R Z4875 u14 14) u63 63) u78 78),Z742,Z742⟩,⟨Z1814,(R (R Z6567 u64 64) u128 128),Z1814,Z1814⟩,(R u116 Z2699 116),Z3726⟩,⟨⟨(R u68 Z1010 68),(R Z5027 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1983,(R (R Z7052 u64 64) u128 128),Z1983,Z1983⟩,(R u117 Z2845 117),(R (R Z3993 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4044 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R (R Z5063 u86 86) u106 106),Z1093,Z1093⟩,⟨Z2035,(R (R Z7144 u64 64) u128 128),Z2035,Z2035⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z254 u14 14),Z4686,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1337,(R (R Z5381 u63 63) u106 106),Z1337,Z1337⟩,⟨Z2230,(R (R Z7556 u64 64) u128 128),Z2230,Z2230⟩,(R Z3184 u64 64)⟩,⟨⟨Z523,(R (R Z4795 u14 14) u78 78),Z523,Z523⟩,⟨(R Z1605 u91 91),(R Z5813 u63 63),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2472,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2472,Z2472⟩,Z3563⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4902 u14 14) u63 63) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6781,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u53 Z2732 53),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1169,(R Z5133 u86 86),Z1169,Z1169⟩,⟨Z2067,Z7242,Z2067,Z2067⟩,(R u57 Z2951 57)⟩,⟨⟨Z330,(R (R (R Z4734 u14 14) u15 15) u78 78),Z330,Z330⟩,⟨Z1409,(R Z5542 u106 106),Z1409,Z1409⟩,⟨Z2264,(R (R Z7629 u64 64) u128 128),Z2264,Z2264⟩,Z3337⟩,⟨⟨(R u4 Z564 4),(R (R Z4840 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,Z6130,Z1659,Z1659⟩,(R u121 (R u117 Z2550 117) 121),Z3635⟩,⟨⟨Z885,(R Z4945 u15 15),Z885,Z885⟩,⟨Z1935,(R (R Z6873 u64 64) u128 128),Z1935,Z1935⟩,(R u53 Z2755 53),Z3841⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4246,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1228 96),Z5223,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),Z7344,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1473,Z5658,Z1473,Z1473⟩,⟨(R u109 Z2328 109),Z7697,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3386⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1760 u106 106),(R (R Z6489 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2637 u52 52),Z3691⟩,⟨⟨Z970,(R Z5005 u15 15),Z970,Z970⟩,⟨Z1966,Z6983,Z1966,Z1966⟩,(R u53 Z2807 53),Z3881⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4418 u63 63),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1302,Z5281,Z1302,Z1302⟩,⟨Z2161,(R (R (R Z7487 u64 64) u111 111) u128 128),Z2161,Z2161⟩,(R u116 Z3086 116)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1527 96),(R Z5710 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u109 Z2382 109),(R (R Z7762 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3446⟩,⟨⟨Z752,(R (R Z4886 u14 14) u78 78),Z752,Z752⟩,⟨Z1818,(R (R Z6650 u64 64) u128 128),Z1818,Z1818⟩,(R u116 Z2704 116),Z3749⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R Z5038 u15 15),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1995,Z7087,Z1995,Z1995⟩,Z2857,(R (R Z4008 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4023 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1062 117),(R (R Z5046 u15 15) u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,Z7109,Z2010,Z2010⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z208 65),(R Z4552 u63 63),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1315,(R Z5302 u63 63),Z1315,Z1315⟩,⟨Z2198,Z7512,Z2198,Z2198⟩,Z3094⟩,⟨⟨Z440,(R (R Z4781 u14 14) u78 78),Z440,Z440⟩,⟨Z1553,(R (R Z5773 u63 63) u106 106),Z1553,Z1553⟩,⟨(R (R Z2426 u15 15) u63 63),(R (R Z7775 u64 64) u128 128),(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3475⟩,⟨⟨(R Z757 u111 111),(R (R Z4891 u14 14) u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1833 4),(R (R Z6697 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u116 Z2710 116),Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4066 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,(R Z5076 u86 86),Z1134,Z1134⟩,⟨Z2044,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2044,Z2044⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4702,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u27 Z1344 27),(R Z5414 u63 63),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2239,Z7584,Z2239,Z2239⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4816 u14 14) u78 78) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1638 96),(R Z5852 u63 63),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2498,Z2498⟩,Z3583⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 Z1903 117),(R (R Z6805 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2740 117),Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4182 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,(R (R Z5150 u86 86) u106 106),Z1178,Z1178⟩,⟨Z2073,Z7257,Z2073,Z2073⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1435,Z5557,Z1435,Z1435⟩,⟨Z2275,Z7652,Z2275,Z2275⟩,Z3355⟩,⟨⟨(R u68 Z581 68),(R (R Z4846 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),Z6310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2583 u52 52),Z3645⟩,⟨⟨(R Z913 u86 86),(R Z4972 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1945,Z6904,Z1945,Z1945⟩,(R u53 Z2760 53),Z3861⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5247,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2140,(R (R Z7387 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1487,(R Z5665 u106 106),Z1487,Z1487⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7704 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3417⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z4867 u14 14) u63 63) u78 78) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1765,Z6534,Z1765,Z1765⟩,Z2658,Z3710⟩,⟨⟨(R u4 Z984 4),(R (R Z5014 u15 15) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R (R Z7021 u64 64) u128 128),Z1972,Z1972⟩,(R u53 Z2822 53),(R (R (R Z3977 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4030 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R Z5053 u15 15) u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,(R (R Z7127 u64 64) u128 128),Z2026,Z2026⟩,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z218 65),(R (R Z4586 u63 63) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1322,(R Z5309 u63 63),Z1322,Z1322⟩,⟨Z2210,Z7531,Z2210,Z2210⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4787 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1583 96),(R Z5783 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2458,(R (R Z7790 u64 64) u128 128),Z2458,Z2458⟩,Z3531⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4895 u14 14) u78 78),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1853 68),Z6733,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u116 Z2716 116),Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4120 u15 15) u63 63),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,(R Z5103 u86 86),Z1151,Z1151⟩,⟨Z2056,Z7205,Z2056,Z2056⟩,(R u121 Z2944 121)⟩,⟨⟨Z311,Z4713,Z311,Z311⟩,⟨(R u27 Z1358 27),Z5523,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2243,Z7597,Z2243,Z2243⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R Z4821 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1646 96),(R Z5868 u63 63),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2504 u111 111) u128 128),Z3591⟩,⟨⟨(R u65 Z849 65),(R Z4925 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z6828 u64 64) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2745 117),Z3828⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4198,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,(R (R Z5177 u63 63) u86 86),Z1182,Z1182⟩,⟨Z2079,(R (R Z7282 u64 64) u128 128),Z2079,Z2079⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4746 u14 14) u15 15) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1444 u91 91),Z5573,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,(R (R Z7677 u64 64) u128 128),Z2287,Z2287⟩,Z3373⟩,⟨⟨(R u68 Z589 68),(R (R Z4852 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1720,(R (R Z6398 u64 64) u128 128),Z1720,Z1720⟩,(R u116 Z2600 116),Z3674⟩,⟨⟨(R u27 Z935 27),(R (R Z4992 u15 15) u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1954,Z6934,Z1954,Z1954⟩,(R u117 Z2780 117),Z3873⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4306,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),Z5254,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2147,(R (R Z7443 u64 64) u128 128),Z2147,Z2147⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4765 u14 14) u78 78) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),Z5687,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2360,(R (R Z7729 u64 64) u128 128),Z2360,Z2360⟩,Z3425⟩,⟨⟨Z736,(R (R Z4872 u14 14) u78 78),Z736,Z736⟩,⟨Z1805,Z6550,Z1805,Z1805⟩,(R u116 Z2696 116),Z3721⟩,⟨⟨(R u68 Z1004 68),(R (R Z5018 u15 15) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1976,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1976,Z1976⟩,(R u117 Z2836 117),(R (R Z3985 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4038 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,(R Z5057 u86 86),Z1087,Z1087⟩,⟨Z2030,Z7138,Z2030,Z2030⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z249 u14 14),Z4674,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1331,Z5356,Z1331,Z1331⟩,⟨Z2223,(R (R Z7538 u64 64) u128 128),Z2223,Z2223⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4792 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1594,(R Z5806 u63 63),Z1594,Z1594⟩,⟨Z2465,(R (R Z7814 u64 64) u128 128),Z2465,Z2465⟩,Z3539⟩,⟨⟨(R u96 Z790 96),(R (R Z4899 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z6763 u64 64) u128 128),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u53 Z2723 53),Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4143 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,(R Z5111 u86 86),Z1160,Z1160⟩,⟨Z2064,(R (R Z7226 u64 64) u128 128),Z2064,Z2064⟩,(R u57 Z2948 57)⟩,⟨⟨Z327,(R Z4730 u63 63),Z327,Z327⟩,⟨(R u27 Z1397 27),Z5535,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2254,(R (R Z7617 u64 64) u128 128),Z2254,Z2254⟩,Z3317⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4825 u14 14) u63 63) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6062,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u57 (R u53 Z2518 53) 57),Z3613⟩,⟨⟨Z864,(R (R Z4936 u15 15) u63 63),Z864,Z864⟩,⟨Z1924,(R Z6853 u111 111),Z1924,Z1924⟩,(R (R u117 Z2752 117) u125 125),Z3835⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4238,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1216 96),Z5196,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,(R (R Z7319 u64 64) u128 128),Z2083,Z2083⟩,Z2999⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z4750 u14 14) u15 15) u63 63) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1470,(R Z5586 u63 63),Z1470,Z1470⟩,⟨(R Z2292 u106 106),Z7689,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3382⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4857 u14 14) u78 78),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,(R Z2634 u52 52),Z3683⟩,⟨⟨(R Z967 u91 91),(R Z4999 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,(R (R Z6970 u64 64) u128 128),Z1963,Z1963⟩,(R u117 Z2785 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4402,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,(R Z5270 u106 106),Z1288,Z1288⟩,⟨Z2157,(R (R Z7478 u64 64) u128 128),Z2157,Z2157⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4770 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1507,(R Z5704 u63 63),Z1507,Z1507⟩,⟨(R (R Z2371 u14 14) u45 45),(R (R Z7747 u64 64) u128 128),(R (R Z2371 u14 14) u45 45),(R (R Z2371 u14 14) u45 45)⟩,Z3441⟩,⟨⟨Z743,(R (R Z4883 u14 14) u78 78),Z743,Z743⟩,⟨Z1815,(R (R Z6598 u64 64) u128 128),Z1815,Z1815⟩,(R u116 Z2700 116),Z3727⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5028 u15 15) u63 63),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1984,(R (R Z7067 u64 64) u128 128),Z1984,Z1984⟩,(R u117 Z2846 117),(R (R Z3994 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4046 u14 14) u63 63) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,(R Z5064 u86 86),Z1098,Z1098⟩,⟨Z2036,(R (R Z7151 u64 64) u128 128),Z2036,Z2036⟩,(R u121 Z2932 121)⟩,⟨⟨Z258,(R Z4690 u63 63),Z258,Z258⟩,⟨Z1338,Z5398,Z1338,Z1338⟩,⟨Z2235,(R (R Z7560 u64 64) u128 128),Z2235,Z2235⟩,Z3203⟩,⟨⟨Z526,(R (R Z4797 u14 14) u78 78),Z526,Z526⟩,⟨(R u96 Z1633 96),(R Z5816 u63 63),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2475 u64 64),(R (R Z7836 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3566⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4903 u14 14) u63 63) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1871,Z6787,Z1871,Z1871⟩,(R u53 Z2735 53),Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4170 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,(R Z5134 u86 86),Z1172,Z1172⟩,⟨Z2068,Z7244,Z2068,Z2068⟩,(R u57 Z2952 57)⟩,⟨⟨Z332,(R (R (R Z4735 u14 14) u15 15) u78 78),Z332,Z332⟩,⟨(R Z1420 u32 32),(R Z5544 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2267,Z2267⟩,Z3341⟩,⟨⟨(R u4 Z566 4),(R (R Z4842 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R (R Z6165 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3637⟩,⟨⟨Z888,(R Z4950 u15 15),Z888,Z888⟩,⟨Z1937,(R (R Z6880 u64 64) u128 128),Z1937,Z1937⟩,(R u53 Z2756 53),Z3854⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4250 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1231 u86 86),(R Z5225 u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2125 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1474,Z5659,Z1474,Z1474⟩,⟨(R u109 Z2330 109),Z7698,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3390⟩,⟨⟨(R u109 Z640 109),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1761,(R (R Z6491 u64 64) u128 128),Z1761,Z1761⟩,Z2639,Z3692⟩,⟨⟨(R u4 Z973 4),(R Z5007 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R (R Z6991 u64 64) u128 128),Z1968,Z1968⟩,(R u53 Z2809 53),(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4510 u63 63),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1305,Z5283,Z1305,Z1305⟩,⟨Z2189,Z7491,Z2189,Z2189⟩,(R u116 Z3087 116)⟩,⟨⟨(R u65 Z427 65),(R (R Z4775 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1530 96),(R Z5712 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2388,(R (R Z7765 u64 64) u128 128),Z2388,Z2388⟩,Z3469⟩,⟨⟨(R Z753 u111 111),(R (R Z4887 u14 14) u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1822 4),(R (R Z6669 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u116 Z2705 116),Z3753⟩,⟨⟨Z1023,(R Z5039 u15 15),Z1023,Z1023⟩,⟨Z1998,Z7091,Z1998,Z1998⟩,Z2859,(R (R (R Z4009 u14 14) u78 78) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25777 ok25777)
