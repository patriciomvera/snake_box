import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 882802290162434096) (lf 90117)) (node (lf 88859811120685952419553286) (lf 14362001454) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 8855419052257054507084) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 666610816350584846) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 3473791) (lf 999907982081310788) (lf 1646745)) (node (lf 3691405347) (lf 119861129461846) (lf 3691405347) (lf 3691405347)) (node (lf 679955) (lf 9298240002412830916708) (lf 679955) (lf 679955)) (node (lf 2007251) (lf 999917874062229518) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 123154362794030) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1026940568519524398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 1022405086678351898) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050138345532) (lf 936853186164686870) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10805797013) (lf 1135019265344110668) (lf 10805797013) (lf 10805797013)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 124806918537272) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211559) (lf 972881983854805024) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3514795) (lf 936853188446388280) (lf 1138823)) (node (lf 3825541157) (lf 125356405981236) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114897932) (lf 981902372551442510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177957) (lf 999883789201260558) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 12214919222) (lf 122059750080592) (lf 1155085)) (node (lf 33538661834789) (lf 126458870415456) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711205956) (lf 1022431474018287628) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389566565) (lf 738671708923527188) (lf 8389566565) (lf 8389566565))) (node (node (lf 3691175955) (lf 963869285364187188) (lf 3691175955) (lf 3691175955)) (node (lf 101717040758936) (lf 8855256909476329340980) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321741) (lf 124807321747488) (lf 6510321741) (lf 6510321741)) (node (lf 17114587327) (lf 7305631313796454940698) (lf 17114587327) (lf 17114587327))) (node (node (lf 2214813711) (lf 1008923973335646294) (lf 2214813711) (lf 2214813711)) (node (lf 8412634141899923931268) (lf 918836583800078394) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1022431477776384068) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 122056528855072) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155205) (lf 3285391) (lf 122058139467832) (lf 1155205)) (node (lf 3154468899) (lf 138550679928886) (lf 3154468899) (lf 3154468899)) (node (lf 12322920481182758518798) (lf 139646433427534) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449731119) (lf 999890386271125518) (lf 7449731119) (lf 7449731119))) (node (node (lf 9664848006) (lf 15033171975) (lf 9664848006) (lf 9664848006)) (node (lf 103915996881045) (lf 139654083887216) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 936826794463068174) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 999902481301864468) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 1026920779659116598) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 1008905279020580916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555800609) (lf 1022435873675477028) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 999917874867535898) (lf 3178761) (lf 3178761))) (node (node (lf 3422855203) (lf 1026943869269082208) (lf 3422855203) (lf 3422855203)) (node (lf 1035937878814244998) (lf 8855401027962940342330) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642313) (lf 138003205554264) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 122056797290532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598033) (lf 3473785) (lf 972880879779774524) (lf 598033)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 9371972930014716657754) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145137) (lf 999902480899211278) (lf 16175145137) (lf 16175145137))) (node (node (lf 14026940559) (lf 16912449543) (lf 14026940559) (lf 14026940559)) (node (lf 101717107957911) (lf 963872580610506798) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288921) (lf 1022424877485293588) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466033208) (lf 7674566193072293806102) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 102263642062906) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044470) (lf 8855446060660679245876) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101206689) (lf 1022424879364341808) (lf 15101206689) (lf 15101206689)) (node (lf 3293461) (lf 999895885037305888) (lf 3293461) (lf 3293461))) (node (node (lf 125905424130211) (lf 1135033558995271782) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027399367) (lf 1135009369001230394) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 855780695619272716) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 7969822198936891752496) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3473755) (lf 999913478297354288) (lf 155655)) (node (lf 127005875298467) (lf 15435874350) (lf 127005875298467) (lf 127005875298467)) (node (lf 981896882577490058) (lf 8855446073854818779212) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 9060335621) (lf 7969930297422576746566) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 131955757547606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14430134419) (lf 1135033558257041510) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 855766402504769556) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 9060679726) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 1135026961187029038) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 1022420479841370138) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980484285) (lf 7674728322658879438870) (lf 16980484285) (lf 16980484285))) (node (node (lf 12684845205) (lf 119855827861582) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 8412697182392592056374) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 138001461510204) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 7969876233336327274528) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3424613) (lf 1044939579503476792) (lf 1204363)) (node (lf 7046897705) (lf 138550545711156) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 1035947767908483150) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 7305631307199385174030) (lf 15906676941) (lf 15906676941))) (node (node (lf 1207006482650996740) (lf 12483354682) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538661720085) (lf 139653010145376) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1022398488803180558) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6936768486617095995412) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834835) (lf 1080962875676033076) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104750433446281258) (lf 837768491972378676) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12839492374438441861196) (lf 1022431475360464928) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17114734817) (lf 792718202986954778) (lf 17114734817) (lf 17114734817))) (node (node (lf 157232310468622) (lf 1080981567373705302) (lf 157232310468622) (lf 157232310468622)) (node (lf 1630279) (lf 8412634134196832010298) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1044959921273897028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 6936768495413189017636) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3457393) (lf 891817192441036860) (lf 1105927)) (node (lf 12550758563) (lf 117660227125306) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 8486529212276024311894) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 792711605917188110) (lf 1974385) (lf 1974385))) (node (node (lf 2214731791) (lf 15301927012) (lf 2214731791) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 819754091852234798) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 137998239498254) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 122058542579732) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 100064618807350) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 1144013269854961716) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401323098144) (lf 1022418281623388198) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293449) (lf 855774099891585056) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 123154228772960) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 127558583386204) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195205) (lf 6936804525309719674918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 3219847) (lf 107764890959940) (lf 1187975)) (node (lf 7583703081) (lf 13691191372) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353737) (lf 9298239996915272777818) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 104463134851086) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 98964972404782) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 112158239719470) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 124804502618132) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 7674593214670058078230) (lf 1040507) (lf 1040507))) (node (node (lf 6107127827) (lf 112159246368844) (lf 6107127827) (lf 6107127827)) (node (lf 4094107681) (lf 9298194940028278063156) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 124806381666352) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 7674674284960909033504) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 131950456012912) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 112158239735884) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 6936804511016068513804) (lf 909411) (lf 909411)) (node (lf 3293521) (lf 855787295105056816) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3244381) (lf 1044931877553274928) (lf 286739)) (node (lf 1035927981128999046) (lf 17046683694) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132727140421) (lf 8855464088253328293964) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023323630321834) (lf 675618015605342222) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403029131) (lf 1105966) (lf 972886377337913414) (lf 10403029131)) (node (lf 12148170899) (lf 123159932829786) (lf 12148170899) (lf 12148170899)) (node (lf 6241853523) (lf 1022399588180606988) (lf 6241853523) (lf 6241853523)) (node (lf 1859763) (lf 7231844334202947633172) (lf 1859763) (lf 1859763))) (node (node (lf 3556974613) (lf 139647037456430) (lf 3556974613) (lf 3556974613)) (node (lf 8120639513) (lf 1135033558256893998) (lf 8120639513) (lf 8120639513)) (node (lf 1126020317460381850) (lf 1022435873004388378) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1720444884832141422) (lf 999907978994302998) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894349) (lf 131950321729614) (lf 12684894349) (lf 12684894349)) (node (lf 5167980613) (lf 9371927874227233570870) (lf 5167980613) (lf 5167980613)) (node (lf 1892455) (lf 124809469460540) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 891800693324169248) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3424615) (lf 8560172056890246201400) (lf 1597587)) (node (lf 15637749927) (lf 12214452278) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 1026943867054456910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 999887087736193038) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 14362001413) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 138553766936676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788950) (lf 1022407284896333838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 7231952420594004721684) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559979) (lf 8855274923874838855732) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699612375) (lf 124809469231136) (lf 140202699612375) (lf 140202699612375)) (node (lf 17047617760) (lf 999900282681229338) (lf 17047617760) (lf 17047617760))) (node (node (lf 270361) (lf 1008926172358901850) (lf 270361) (lf 270361)) (node (lf 56630687883331) (lf 9371864826031473524794) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 124809469542470) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 828752497564123172) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3391859) (lf 122058542907452) (lf 581639)) (node (lf 61026184060943) (lf 126456320278586) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 8412724223781565628506) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 7231952417295469838350) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 16107044871) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796967) (lf 1026919677798285358) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 1022401787740766228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 6493947550754970746902) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 918836587491065914) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 9298122882434240004148) (lf 12685107381) (lf 12685107381)) (node (lf 15101321433) (lf 1022431475763118118) (lf 15101321433) (lf 15101321433)) (node (lf 3260685) (lf 7674593220167616217120) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 1080989263820882020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 8486511182484352008250) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 7674485122781442850828) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162439) (lf 855787294433968166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187973) (lf 3441021) (lf 972891881472720976) (lf 1187973)) (node (lf 16107577512) (lf 14630469710) (lf 16107577512) (lf 16107577512)) (node (lf 1080978823225868432) (lf 8486529217773582450784) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 999906878945787918) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 112159112134702) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 126450682937390) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311374549144) (lf 1022420479572934678) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 855785094336938006) (lf 2089211) (lf 2089211))) (node (node (lf 12550627475) (lf 981896878013235276) (lf 12550627475) (lf 12550627475)) (node (lf 175925887434784) (lf 8264979114614571089974) (lf 175925887434784) (lf 175925887434784)) (node (lf 1859779) (lf 104465953480760) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 8560118000500578123808) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 138547525812344) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 8412679180088710447180) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 8560117989505461846028) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 882809992380973104) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 846777891189915704) (lf 1138821)) (node (lf 3288670247) (lf 12080234548) (lf 3288670247) (lf 3288670247)) (node (lf 59929625468997) (lf 9298194953222417596492) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194637) (lf 7305604285601620901902) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 12080701492) (lf 1044943972181180486) (lf 11476787339)) (node (lf 12550824099) (lf 14630715482) (lf 12550824099) (lf 12550824099)) (node (lf 6241853509) (lf 1022418279878557708) (lf 6241853509) (lf 6241853509)) (node (lf 8389599349) (lf 720657310414012436) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 837768495797583924) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 833265998702641304) (lf 7896026217641687826484) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057755) (lf 1022408385615937568) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783967) (lf 122055857766422) (lf 17114783967) (lf 17114783967))) (node (node (lf 103364831690892) (lf 138547525812302) (lf 103364831690892) (lf 103364831690892)) (node (lf 112713432342723) (lf 1035927977907241014) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563297027211302) (lf 12751495260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309875) (lf 999913477223612448) (lf 3309875) (lf 3309875)))) (node (node (node (lf 106501) (lf 3359083) (lf 936849883737489464) (lf 106501)) (node (lf 12416589993) (lf 125356540198966) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139655) (lf 1135033558256894030) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927759) (lf 7231871352502177021966) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 14630821978) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1022418280012775438) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 855787293226008596) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 100064618463286) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 8265060178308352278580) (lf 102816351084699) (lf 102816351084699)) (node (lf 139653010940118) (lf 1022418281489170468) (lf 139653010940118) (lf 139653010940118)) (node (lf 3416479) (lf 104463940157466) (lf 3416479) (lf 3416479))) (node (node (lf 15100813457) (lf 119854821228551) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 102262635085882) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 124809469624400) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 999902482375606308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3375481) (lf 999907981544439868) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 139650460008506) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901283135817486237712) (lf 9298167939321234718810) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177937) (lf 8560117990604973473806) (lf 16175177937) (lf 16175177937))) (node (node (lf 5436219409) (lf 983047) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968695318) (lf 981884780365135918) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8120901719) (lf 1022413882368851988) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295481) (lf 693636812161368086) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416393365) (lf 963872583899070522) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198964) (lf 8855419039062914973748) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101321377) (lf 1022418282294476848) (lf 15101321377) (lf 15101321377)) (node (lf 3178773) (lf 855780696961450016) (lf 3178773) (lf 3178773))) (node (node (lf 10773348921001831055364) (lf 1080990363332509798) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 855771899526119436) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457357) (lf 999917875672842278) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253521) (lf 3359103) (lf 122060287754328) (lf 1253521)) (node (lf 1466419) (lf 16107044942) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1135030259722158176) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 7969930266636251168782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422773267) (lf 9060335662) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 117655797940270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 1022435872735952918) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 855787293360226326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 112158239719429) (lf 14698373275) (lf 14698373275)) (node (lf 5033730115) (lf 8043699250522946633782) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 972878681226281016) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 846764697050382368) (lf 3260709) (lf 3260709))) (node (node (lf 56628540203047) (lf 12214255662) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 9298122895628379537484) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 122055186677772) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 104465416552496) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 999907980739133488) (lf 155653)) (node (lf 88859811120685952352403462) (lf 14630469678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 981896877006602316) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 999880490666328078) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 3506559) (lf 999913479639531588) (lf 1646761)) (node (lf 3691405331) (lf 123159664394326) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 1135032458745413732) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 122055320895502) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 125353251864622) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1035947767908483118) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 1022407285701640218) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 114852565098911132447113276) (lf 972881983183716374) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805797005) (lf 1144026464464650316) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 963870383869182006) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 138001058070584) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 104464342810656) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3539297) (lf 972881985465417784) (lf 1204359)) (node (lf 7046766629) (lf 126455917625396) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 1080981565829988430) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517101) (lf 6493974567954688507918) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206973497100812292) (lf 12482723845) (lf 1044957173300133968) (lf 1206973497100812292)) (node (lf 33538930286629) (lf 131956428636256) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262711205908) (lf 1022435872064864268) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1024117) (lf 999889287162134548) (lf 1024117) (lf 1024117))) (node (node (lf 5838659603) (lf 981883683873701940) (lf 5838659603) (lf 5838659603)) (node (lf 101716906541208) (lf 819754096281436212) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389402717) (lf 138001461280800) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 720660608948895770) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214780943) (lf 1026938371710943318) (lf 2214780943) (lf 2214780943)) (node (lf 1026930679425286276) (lf 7896125300132025040954) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 1022435875822960708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 1044923081460252704) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1220741) (lf 3375473) (lf 1044936275599786040) (lf 1220741)) (node (lf 3959808043) (lf 139650191573046) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 8855419057754612645974) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194343) (lf 6936768483318561112078) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597698182) (lf 15033491552) (lf 9597698182) (lf 9597698182)) (node (lf 6936804533563976614036) (lf 16912449656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1022431474152505358) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 882809990501924884) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 1080963975053443126) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 1080962874132250676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555735073) (lf 124805576359972) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 122056126201882) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 963872582892437562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 124809469689944) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 6789194543922755797030) (lf 3506497) (lf 3506497)))) (node (node (node (lf 598041) (lf 3506553) (lf 999917877149237308) (lf 598041)) (node (lf 3288719401) (lf 125358016593996) (lf 3288719401) (lf 3288719401)) (node (lf 132506252353741) (lf 1035947769116541018) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 891817189354029070) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 1135009369000722478) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901657) (lf 1022425976996937748) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543862660726840) (lf 720658409925640214) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576596) (lf 1135009369000722437) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17047216314) (lf 8486529193584326639668) (lf 17047216314) (lf 17047216314)) (node (lf 1013431976446263456) (lf 1022425978875985968) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162391) (lf 855785095008026656) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436579) (lf 1144040758115811430) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 1026932871938031692) (lf 14564270279) (lf 14564270279)) (node (lf 1007725) (lf 7231916387398939181068) (lf 1007725) (lf 1007725)) (node (lf 3211601) (lf 828759094633889840) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 972874282710007856) (lf 155659)) (node (lf 819747502366670982) (lf 16107044910) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1679437) (lf 1008918474770874444) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 855766402102116366) (lf 2056395) (lf 2056395))) (node (node (lf 1812045835) (lf 131950455947269) (lf 936857580318883910) (lf 1812045835)) (node (lf 12282405043) (lf 14362280022) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1135039055815180400) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 7674521155976508391444) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 138546786975749) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 1026943867054456878) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331868874) (lf 124807321698330) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1139548161054703804) (lf 882787996511272982) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12684845197) (lf 123154362794062) (lf 12684845197) (lf 12684845197)) (node (lf 5167947843) (lf 8486484158687564480566) (lf 5167947843) (lf 5167947843)) (node (lf 8707908163813707907236) (lf 1022424880169648188) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 882793494069411872) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7969876246530466807864) (lf 1335435)) (node (lf 11342766245) (lf 139650057355316) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 1080983764853276750) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 7674566188674247294990) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 13691297868) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 126459138850916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 1022399588314824718) (lf 48934106587159) (lf 48934106587159)) (node (lf 958517) (lf 855780696156143636) (lf 958517) (lf 958517))) (node (node (lf 118209782161559) (lf 98964972961844) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104750433446281242) (lf 8043618184630142189620) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025195735) (lf 1022435873407041568) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980517089) (lf 999895884634652698) (lf 16980517089) (lf 16980517089))) (node (node (lf 157232310435854) (lf 117656804851798) (lf 157232310435854) (lf 157232310435854)) (node (lf 47834058006599) (lf 8855355991966666555450) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 1022431477910601798) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 855780697229885476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 122887) (lf 3482023) (lf 936853188714823740) (lf 122887)) (node (lf 12550758539) (lf 119859250413626) (lf 12550758539) (lf 12550758539)) (node (lf 44535523155985) (lf 1026938370838528086) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 999895883829346318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 15435874309) (lf 3288473615) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 963869282075574318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 124809469083662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 999907978860085268) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 1135007169977434117) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 8265105214304626065460) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401323032608) (lf 124807321796646) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326217) (lf 738678305993293856) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 1135030260460388448) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 981886981401952314) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 138004279394396) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 7969822193439333613606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253511) (lf 3375485) (lf 122058945577028) (lf 1253511)) (node (lf 7583703057) (lf 138552156323916) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 1135026961187274842) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 122058542530574) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 100064484048942) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 1135019264605519918) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 1044959918052671508) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007707) (lf 855780696290361366) (lf 1007707) (lf 1007707))) (node (node (lf 3959644171) (lf 963882479369502796) (lf 3959644171) (lf 3959644171)) (node (lf 4094042145) (lf 1135006070466347060) (lf 4094042145) (lf 4094042145)) (node (lf 811075) (lf 122057602654256) (lf 811075) (lf 811075)) (node (lf 3359007) (lf 7969822190140798730272) (lf 3359007) (lf 3359007))) (node (node (lf 8412526037914533249156) (lf 1135039056419192944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 1135019264605536332) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 855785093665849356) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 7674692308155511570480) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3342685) (lf 1044957171152650288) (lf 548883)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1026932873280389196) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 999881590177972238) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 12080021509) (lf 999917877820325958) (lf 11476770955)) (node (lf 12550856883) (lf 125358956118106) (lf 12550856883) (lf 12550856883)) (node (lf 5973368901) (lf 1022405085738827788) (lf 5973368901) (lf 5973368901)) (node (lf 1728691) (lf 7305631310497920057364) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 819754097153851444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94300641405253634983526424) (lf 1135039055815114798) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956382669815962) (lf 124804905271322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 210015244730486) (lf 936831192039817238) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12684796045) (lf 131950455947342) (lf 12684796045) (lf 12684796045)) (node (lf 6778593349) (lf 8412724203990356328502) (lf 6778593349) (lf 6778593349)) (node (lf 57731273252903) (lf 124807724646468) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 999907979665391648) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3457383) (lf 7674737348549831868472) (lf 1597603)) (node (lf 11879653541) (lf 117659958689846) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 123153356161102) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211023) (lf 738668410388643854) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 14362001415) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593222676) (lf 139653278580836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419007622332438) (lf 1022408384407977998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 138554908639412) (lf 7969822183543728963604) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7896026202252887867526) (lf 837769595174993974) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105016045559963) (lf 9297996781644673400884) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160269373654) (lf 1044959918857977888) (lf 123160269373654) (lf 123160269373654)) (node (lf 16913400032) (lf 846761398515499034) (lf 16913400032) (lf 16913400032))) (node (node (lf 270353) (lf 1080983766396960858) (lf 270353) (lf 270353)) (node (lf 56630687948871) (lf 963872580610670650) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 1044959921408114758) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506491) (lf 8560118002699601379364) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171591) (lf 3424627) (lf 1044939579771912252) (lf 1171591)) (node (lf 25841409253391) (lf 131953878499386) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 8486511200076538052698) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194321) (lf 7305739393590442262542) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957261) (lf 16107233392) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 98964099989550) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1022405086275698708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 855768601662275606) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 918836587625283642) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 8265123228703135580212) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179297) (lf 1022435873809694758) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293453) (lf 7969741125347505913888) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 1080989263955099748) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 8855446063959214129210) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461640) (lf 639588119074684940) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260743) (lf 104464745463846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 3473789) (lf 114361960726608) (lf 1253509)) (node (lf 16107577488) (lf 15033172046) (lf 16107577488) (lf 16107577488)) (node (lf 1080987069898653840) (lf 8855464099248444571744) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 7674737325460087685134) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 112159246352430) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 8053702702) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 1022424877619511318) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 7305739397988488773654) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 1008918475777507404) (lf 14698111123) (lf 14698111123)) (node (lf 175925887369248) (lf 8412553067204515938358) (lf 175925887369248) (lf 175925887369248)) (node (lf 1859747) (lf 882806688678707256) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 855787294031314976) (lf 3178789) (lf 3178789))) (node (node (lf 56628003282983) (lf 139647037456504) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 8486466156383682871372) (lf 1663051) (lf 1663051)) (node (lf 1007659) (lf 855787292689137676) (lf 1007659) (lf 1007659)) (node (lf 3473749) (lf 891817191635730480) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 999902483717783608) (lf 1204357)) (node (lf 3825541159) (lf 117659824472116) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 1080976068808933452) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 7674539167076483022862) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 12214255621) (lf 1044957172629045318) (lf 13624270987)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (node (lf 6241853461) (lf 1022420478901846028) (lf 6241853461) (lf 6241853461)) (node (lf 8121131109) (lf 999887088138846228) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 918833288956182580) (lf 1237015) (lf 1237015)) (node (lf 101717040857256) (lf 8043600170231632674868) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241869901) (lf 1022413883174158368) (lf 6241869901) (lf 6241869901)) (node (lf 17114783935) (lf 1044957169407819798) (lf 17114783935) (lf 17114783935))) (node (node (lf 103364428988556) (lf 139647037456462) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907840311491) (lf 9298194941127789690934) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 15235268700) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424565) (lf 972865486616985632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3391851) (lf 999913478834225208) (lf 172037)) (node (lf 15637815465) (lf 126456051843126) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139599) (lf 131949449314382) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 7674593210272011567118) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 14630469639) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653084887) (lf 1022420479036063758) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 7231970434992514236436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 981884783251111990) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 8855355988668131672116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943790294) (lf 1022420480512458788) (lf 139652943790294) (lf 139652943790294)) (node (lf 3514795) (lf 122058542628890) (lf 3514795) (lf 3514795))) (node (node (lf 123156108083344) (lf 119855828107354) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023060679) (lf 1135009369000886330) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 1044959922079203408) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375425) (lf 104464611246116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598023) (lf 3408249) (lf 7969930291925018607676) (lf 598023)) (node (lf 11142328842871013457934) (lf 13690847308) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 101553901350691461298454544) (lf 8486529214475047567450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177905) (lf 855787292823355406) (lf 16175177905) (lf 16175177905))) (node (node (lf 9731956877) (lf 1106040) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245968597014) (lf 1008906378532012078) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 66526963769431) (lf 1022418280415428628) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 999883789738131478) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877013) (lf 1008908580172857402) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866551) (lf 981883682867068980) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272273) (lf 1022420481317765168) (lf 15101272273) (lf 15101272273)) (node (lf 3195157) (lf 7674638256163890004000) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414891845003001860) (lf 1080990363466727526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 9298194943326812946490) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110232232) (lf 7674566187574735667212) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359055) (lf 6936804530807277813808) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384593) (lf 3383707) (lf 14899724380) (lf 1384593)) (node (lf 3691421747) (lf 983118) (lf 3691421747) (lf 3691421747)) (node (lf 712787) (lf 1035953266674679908) (lf 712787) (lf 712787)) (node (lf 2023669) (lf 936826793993306126) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 117656670355502) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1135024762163740718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374922) (lf 124804636835862) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14020088513050675347548) (lf 7674692293861860409366) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120409073868947) (lf 112159112495180) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 9298077847537477845046) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1022435875017654328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 999902482107170848) (lf 3309861) (lf 3309861))) (node (node (lf 88858040197222780681601030) (lf 12482723886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 8265123241897275113548) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 5903624714399380570126) (lf 1941731) (lf 1941731)) (node (lf 3473751) (lf 122058542809136) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 7969930285327948841008) (lf 548869)) (node (lf 127004935774371) (lf 15033172014) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698504387) (lf 9298140910026889052236) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 5903633721598635327502) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 3539327) (lf 999917877686108228) (lf 7379454317793767374980)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 1144039658134372452) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 1044913185855602702) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 126452763508782) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1080983764853276718) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 1022413882771505178) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088509751603462204) (lf 104463671722006) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12684894363) (lf 1144026464598868044) (lf 12684894363) (lf 12684894363)) (node (lf 14161633475) (lf 9298122883533751631926) (lf 14161633475) (lf 14161633475)) (node (lf 134705543946405) (lf 1044959920468590648) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309863) (lf 122058542678048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3375461) (lf 104465953423416) (lf 1335431)) (node (lf 3825606697) (lf 131953475846196) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 117655797940302) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 6789122473134578204686) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797105876965343236) (lf 12483338298) (lf 122060286951512) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 15033368672) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063285182484) (lf 124803965747212) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8389566517) (lf 747678908178284564) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838921751) (lf 1008905281637974068) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9297978767246163886132) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 1022424878290599968) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114833137) (lf 999887088541499418) (lf 17114833137) (lf 17114833137))) (node (node (lf 1812127759) (lf 1026938371845161046) (lf 1812127759) (lf 1812127759)) (node (lf 1026932878448541828) (lf 8043699252721969889338) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 124807723843652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 1044957170078908448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1351813) (lf 3408241) (lf 1044957171689521208) (lf 1351813)) (node (lf 3154468875) (lf 112162668904506) (lf 3154468875) (lf 3154468875)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 855780695753490446) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 15301640197) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 17046683768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1022435872199081998) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 972881983049498644) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1080963975187660854) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 98964100202548) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 1044959919126413348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 1044919782925369370) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 1035951068658057312) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575462789254) (lf 9298122885732774887482) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807456308923179341512744) (lf 1044959922616074328) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522881) (lf 855780697364103206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598057) (lf 3539321) (lf 122058407903292) (lf 598057)) (node (lf 3288719377) (lf 126457528238156) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556881) (lf 9298194960918998990938) (lf 123709085556881) (lf 123709085556881)) (node (lf 16174948529) (lf 936853185627815950) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879456909) (lf 17046741118) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 112155421147182) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297584074776) (lf 1022431474555158548) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496542763149099064) (lf 999887088273063958) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269787) (lf 1135009369000722439) (lf 1269787) (lf 1269787)) (node (lf 17047216310) (lf 1026919679140855860) (lf 17047216310) (lf 17047216310)) (node (lf 1859683) (lf 1022431476434206768) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 7231952427191074488352) (lf 3211543) (lf 3211543))) (node (node (lf 125906229469349) (lf 1144040758250029158) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 1035940071326990412) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 7674638245168773726220) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 999900284157624368) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 999917876343930928) (lf 286731)) (node (lf 1035920284480454790) (lf 983086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 9298167931624653324364) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056363) (lf 7305586271203111387150) (lf 2056363) (lf 2056363))) (node (node (lf 1812062219) (lf 138547525812229) (lf 999913479773749318) (lf 1812062219)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1022395190134030348) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 7674539170375017906196) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 138547525812270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 123153356161070) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967331868826) (lf 1022424877887946778) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2089087) (lf 7674737329858134196246) (lf 2089087) (lf 2089087))) (node (node (lf 10805747853) (lf 125353386082382) (lf 10805747853) (lf 10805747853)) (node (lf 55530505150531) (lf 981884782378696758) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003056068993060733092) (lf 1022435875286089788) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522863) (lf 999906880153747488) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3506533) (lf 882806688208945208) (lf 1597579)) (node (lf 11879653543) (lf 102266795671606) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697860) (lf 119854821228622) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 7969714093854136991758) (lf 1957999) (lf 1957999))) (node (node (lf 13758505101) (lf 13691314252) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 131956697071716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1022401787338113038) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 792714904452071444) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782145171) (lf 1135006071204577332) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104750433446215706) (lf 8264979113515059462196) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140202833862875) (lf 124805307924512) (lf 140202833862875) (lf 140202833862875)) (node (lf 17047716080) (lf 855785094605373466) (lf 17047716080) (lf 17047716080))) (node (node (lf 157231907782670) (lf 1135024762902249558) (lf 157231907782670) (lf 157231907782670)) (node (lf 56630687899719) (lf 918836586618650682) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 1022435875957178438) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391803) (lf 792723700545093668) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3506545) (lf 972881985733853244) (lf 188423)) (node (lf 102266058326154) (lf 123157785346106) (lf 102266058326154) (lf 102266058326154)) (node (lf 53331750412361) (lf 9298194958719975735382) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 6936804512115580141582) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 15436144742) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 981883680853491758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1044959917650018318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 999913476418306068) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1135007170716205110) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 8855401024664405458996) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401054597152) (lf 1022424878693253158) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 6789149504627947126816) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1144037459715145824) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 9298140900131284402234) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 127558584352872) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260741) (lf 828753597075750950) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384583) (lf 3391869) (lf 108864402587718) (lf 1384583)) (node (lf 11216124826914795094032) (lf 139651667968076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898653896) (lf 1144034160576233562) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958515) (lf 7674728318260832927758) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 100064618266670) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 117653516173358) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 1022401787874983958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 792716003963699222) (lf 1007675) (lf 1007675))) (node (node (lf 6107127819) (lf 963882479503720524) (lf 6107127819) (lf 6107127819)) (node (lf 3825606689) (lf 1144013269855305780) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 1044959919931719728) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 828750298540867616) (lf 3408159) (lf 3408159))) (node (node (lf 1026919682161262724) (lf 1135039056553410672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564335817) (lf 1144026463994495052) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 7231952416195958210572) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 7969840213335401267248) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 855787295641927736) (lf 548899)) (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (node (lf 59929625501773) (lf 8855473095452583051340) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584194661) (lf 6493947546356924235790) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 12080685108) (lf 8560262136579375169606) (lf 13624254603)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 5973368853) (lf 1022407284762116108) (lf 5973368853) (lf 5973368853)) (node (lf 9224480056518695862450) (lf 7674566191972782178324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 819754097288069172) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974313) (lf 138546787581998) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321755) (lf 1044959918455324698) (lf 6510321755) (lf 6510321755)) (node (lf 210015244730478) (lf 999913476552523798) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 87971266199692) (lf 8926462030) (lf 87971266199692) (lf 87971266199692)) (node (lf 6778626117) (lf 8855446061760190873654) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798918) (lf 124808529952848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162419) (lf 7969930276531855818784) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 891813887463702584) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 119858981978166) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 1080989262411497550) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 6789149494732342476814) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 14362402902) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740197) (lf 131956831289446) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 1130494775464869902) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 828743701471100948) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017198214) (lf 918834388467810358) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916399583387) (lf 918833285265195060) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621479638) (lf 1022408385884373028) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162371) (lf 936853186433122330) (lf 3162371) (lf 3162371))) (node (node (lf 794657) (lf 119854821228549) (lf 794657) (lf 794657)) (node (lf 98530627489893313900199942) (lf 981886979388588090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 1022435876628267088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522875) (lf 855787294299750436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3539315) (lf 7969876248729490063420) (lf 1237127)) (node (lf 11142049619144025096206) (lf 12483231802) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 62128917192781) (lf 8855446081551400173658) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 828740402936217614) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288604689) (lf 983045) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 1135006070465789998) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1022407285298987028) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7305604289999667413014) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877015) (lf 102263507501114) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 8412697181293080428596) (lf 16980091067) (lf 16980091067)) (node (lf 15101321425) (lf 124805710577702) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 999890387479085088) (lf 3326221) (lf 3326221))) (node (node (lf 55528894308389) (lf 1135032459483644004) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 1008908579166224442) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461608) (lf 6051198665889813790732) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293511) (lf 7969930279830390702118) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384581) (lf 3506557) (lf 122059750883408) (lf 1384581)) (node (lf 131953274978448) (lf 15301640270) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080987069898621072) (lf 8855473106447699329120) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 891790797719519246) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 5234868229) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322647) (lf 138546787237934) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866572952) (lf 1022425977131155478) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056379) (lf 7674674279463350894614) (lf 2056379) (lf 2056379))) (node (node (lf 12550627467) (lf 1035940073541779532) (lf 12550627467) (lf 12550627467)) (node (lf 175925618933792) (lf 9297996782744185028662) (lf 175925618933792) (lf 175925618933792)) (node (lf 1876069) (lf 1022424879901212728) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 7674692299359418548256) (lf 3195173) (lf 3195173))) (node (node (lf 30239724199971) (lf 1144052852877934716) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302231115) (lf 8855401037858544992332) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 999906878811570188) (lf 614443) (lf 614443)) (node (lf 3490133) (lf 936853187909517360) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 882809992917844024) (lf 1335429)) (node (lf 7046766631) (lf 119858847760436) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 1144026463994839116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 7969687072256372719630) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 12214902838) (lf 999917878491414608) (lf 11476885643)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (node (lf 5973254165) (lf 124807321583628) (lf 5973254165) (lf 5973254165)) (node (lf 991349) (lf 6493992585651732906004) (lf 991349) (lf 991349))) (node (node (lf 3691192343) (lf 918833289090400308) (lf 3691192343) (lf 3691192343)) (node (lf 101717040857240) (lf 8264961099116549947444) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369947) (lf 1022418281220735008) (lf 8389369947) (lf 8389369947)) (node (lf 17114718431) (lf 6493974574551758274586) (lf 17114718431) (lf 17114718431))) (node (node (lf 103364831641740) (lf 981902375571374166) (lf 103364831641740) (lf 103364831641740)) (node (lf 125907840344261) (lf 9298239977124063477814) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 127558584090728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473717) (lf 999917875270189088) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3457387) (lf 972878680756518968) (lf 303109)) (node (lf 15637881001) (lf 131953610063926) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1135039055815114830) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 7969741115451901263886) (lf 8523735119) (lf 8523735119))) (node (node (lf 79174434898054) (lf 14630838362) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 16107110512) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 1022424877082640398) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 7969840197942238478356) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 1008906381149601846) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 918833288083767348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1022424878559035428) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 999913476820959258) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1135026961925505114) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8043744288718243676218) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 118753900331096) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 122058542710820) (lf 3408193) (lf 3408193)))) (node (node (node (lf 204817) (lf 3424633) (lf 936852082760745020) (lf 204817)) (node (lf 11142328842871013425166) (lf 117661435084876) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 101553901350691461164236816) (lf 1026940569861783642) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 7674692289463813898254) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715087) (lf 16912449541) (lf 10805715087) (lf 10805715087)) (node (lf 11437512780695877238806) (lf 1135007169977434158) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 1022420479438716948) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 855771900197208086) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458905) (lf 1026922978548154426) (lf 12416458905) (lf 12416458905)) (node (lf 12819316918) (lf 9298140896832749518900) (lf 12819316918) (lf 12819316918)) (node (lf 123709622460577) (lf 104465416609840) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227925) (lf 7969786161343779700768) (lf 3227925) (lf 3227925))) (node (node (lf 10773348927599102173188) (lf 126452897874022) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7047159881) (lf 1080966173204283450) (lf 7047159881) (lf 7047159881)) (node (lf 1080992018976014504) (lf 999887087601975308) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408207) (lf 855785096081768496) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646737) (lf 3408255) (lf 127556100358236) (lf 1646737)) (node (lf 3959857203) (lf 16912449614) (lf 3959857203) (lf 3959857203)) (node (lf 745555) (lf 9298194966416557129828) (lf 745555) (lf 745555)) (node (lf 2056437) (lf 999913476015652878) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 119855827861550) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1144031961552699438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388745191374874) (lf 124809469149206) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14020088513050675347516) (lf 846759199492243478) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120409073868939) (lf 112158239719431) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624713411) (lf 1135007169977630774) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 972878682836893752) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326245) (lf 891817190561988640) (lf 3326245) (lf 3326245))) (node (node (lf 88859811084653856798556166) (lf 13690830894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 8412697194487219961932) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 855765302590472206) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 1044939578966605872) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 936845485690978352) (lf 90119)) (node (lf 127005875314855) (lf 15301640238) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 9371927886321861476428) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 6124994650483552600078) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 1089543) (lf 122058944774212) (lf 1138699)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 9298240003512342544486) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 1044957168870948878) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 8926461998) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 119854821228590) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 1022418280818081818) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549821) (lf 122058542596118) (lf 16980549821) (lf 16980549821))) (node (node (lf 10403094669) (lf 117656804573262) (lf 10403094669) (lf 10403094669)) (node (lf 8338874188302428700867) (lf 8265123229802647207990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 124807321976892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326247) (lf 7674728328156437577760) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3391845) (lf 122058542874680) (lf 1597575)) (node (lf 7046832169) (lf 12080578612) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1135024762163740750) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 855771899660337166) (lf 16980484325) (lf 16980484325))) (node (node (lf 1207006482449645572) (lf 12482723847) (lf 1044953867785830488) (lf 1207006482449645572)) (node (lf 31339638464533) (lf 138553498501216) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262308438036) (lf 124809469067276) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 958565) (lf 6789194534027151147028) (lf 958565) (lf 958565))) (node (node (lf 84023517546404981246148614) (lf 1026919680013271092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 32439015923739) (lf 9371765743541136310324) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369933) (lf 1022425977802244128) (lf 8389369933) (lf 8389369933)) (node (lf 17114833121) (lf 855780696558796826) (lf 17114833121) (lf 17114833121))) (node (node (lf 157232310468630) (lf 1035945571099918422) (lf 157232310468630) (lf 157232310468630)) (node (lf 1026932878649892996) (lf 8265060181606887161914) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 124809469526084) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 6789194542823244169252) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3441009) (lf 882809993186279484) (lf 1613957)) (node (lf 3959775267) (lf 12482887738) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412365) (lf 8855446079352376918102) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 7674638246268285353998) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 15301910628) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 139654889193596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 124804099964942) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 104463537504276) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 100064484589622) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 1135006070466002996) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323098192) (lf 1022413883576811558) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260681) (lf 6789140497428692369440) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1080987064931844192) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 8265123232001670463546) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205353373736) (lf 15235530844) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 972885284402954308) (lf 79791760605869320014184452)) (node (lf 7583703087) (lf 131955086458956) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579089) (lf 1080983765390327898) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 972881982646845454) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (node (lf 135802505339063) (lf 981896874993221678) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 1022435872601735188) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 6789149499130388987926) (lf 1024123) (lf 1024123))) (node (node (lf 3959644179) (lf 1135009369739460666) (lf 3959644179) (lf 3959644179)) (node (lf 4094107697) (lf 9371972909123995729972) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 7305739403486046912544) (lf 3277079) (lf 3277079))) (node (node (lf 810740302977712260) (lf 131950321795184) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 1080976068271784012) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 792710506405560332) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 8560118009296671146032) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3195229) (lf 122057602596912) (lf 548875)) (node (lf 8486322021408760414342) (lf 16912449582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140427) (lf 8486529206778466173004) (lf 51132727140427) (lf 51132727140427)) (node (lf 1663147) (lf 7674521152677973508110) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 1089582) (lf 8560226107782356140102) (lf 9597722763)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 1022398488668962828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 855771900062990356) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 139646903238702) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1135030259721961518) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331803290) (lf 1022431474957811738) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1720444884832141422) (lf 891795195766030358) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894357) (lf 126452897726542) (lf 12684894357) (lf 12684894357)) (node (lf 6778560579) (lf 9298140897932261146678) (lf 6778560579) (lf 6778560579)) (node (lf 9003074083391570215076) (lf 124807186972732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 7969885240535582031904) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3359079) (lf 999906881764360248) (lf 1335443)) (node (lf 12416524455) (lf 112162400469046) (lf 12416524455) (lf 12416524455)) (node (lf 936861435992506508) (lf 1135026961187029070) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 720654011879129102) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 1105998) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 15301804132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788998) (lf 1022405085873045518) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549813) (lf 855785094202720276) (lf 16980549813) (lf 16980549813))) (node (node (lf 819738705199775878) (lf 1144013269854748677) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104749883086422042) (lf 8486340042399976734772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862871) (lf 137999447457824) (lf 140202833862871) (lf 140202833862871)) (node (lf 17047716064) (lf 828747000005984282) (lf 17047716064) (lf 17047716064))) (node (node (lf 1318945) (lf 1144031962157006934) (lf 1318945) (lf 1318945)) (node (lf 56630151012419) (lf 9298077849736501100602) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642343) (lf 124807858061382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 855785095276462116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3359091) (lf 104466221858876) (lf 319495)) (node (lf 26941189316623) (lf 125356808634426) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 1135024762164019286) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 855785093800067086) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 16107217008) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1008905279020367918) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1022399588717477908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 122055723548692) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893333) (lf 1144014369970962486) (lf 10268893333) (lf 10268893333)) (node (lf 1423205656064114740) (lf 963869284357554228) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123710025179345) (lf 1022425978204897318) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244301) (lf 855775199403229216) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 1035953267681312868) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 8412724206189379584058) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 5903597691702104670220) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 8560118003799113007142) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 3416479) (lf 122059079794758) (lf 1646727)) (node (lf 11879645328) (lf 14362001486) (lf 11879645328) (lf 11879645328)) (node (lf 1008921229187940496) (lf 9372081016405773746266) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 882783598464761870) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 102263507337262) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 123151745400878) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866687640) (lf 1022405086409916438) (lf 123159866687640) (lf 123159866687640)) (node (lf 2072827) (lf 999895884366217238) (lf 2072827) (lf 2072827))) (node (node (lf 6107389979) (lf 981896877879017548) (lf 6107389979) (lf 6107389979)) (node (lf 175925887434800) (lf 9372080995515052818484) (lf 175925887434800) (lf 175925887434800)) (node (lf 1892579) (lf 1022420481854636088) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 999900283083882528) (lf 3490079) (lf 3490079))) (node (node (lf 1026919682362613892) (lf 1144046255808168048) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638077641) (lf 8043744298613848326220) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 999900281741705228) (lf 811083) (lf 811083)) (node (lf 3391829) (lf 999902483180912688) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 7674692312553558081592) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 112162266251316) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 1035940072535146572) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 855768601125404686) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 12080021511) (lf 122059078991942) (lf 10403045515)) (node (lf 12282388627) (lf 131956025983066) (lf 12282388627) (lf 12282388627)) (node (lf 6241804357) (lf 1022413881831981068) (lf 6241804357) (lf 6241804357)) (node (lf 2007157) (lf 7969714097152671875092) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 837768495663366196) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 139646433427502) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555817037) (lf 1022407286104293408) (lf 53332555817037) (lf 53332555817037)) (node (lf 1720444884832141422) (lf 999917874599100438) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 103364831690900) (lf 9060679758) (lf 103364831690900) (lf 103364831690900)) (node (lf 97926681079912863791333380) (lf 8486529194683838267446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 118760007295064) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277107) (lf 936836689597956128) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3309929) (lf 999907981276004408) (lf 1089541)) (node (lf 15637749925) (lf 123157516910646) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 1135032458745249870) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735143) (lf 855775198195269646) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154239499) (lf 14630469637) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740181) (lf 15436021862) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 1022413881966198798) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 8560117993903508357140) (lf 8523817079) (lf 8523817079))) (node (node (lf 963870385950048390) (lf 918834388602028086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 8043699249423435006004) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010940122) (lf 1022413883442593828) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260675) (lf 972881983452151834) (lf 3260675) (lf 3260675))) (node (node (lf 15100813465) (lf 119855693889626) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 1026922976333381690) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 124808529150032) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277117) (lf 846766896073637924) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1368199) (lf 3252619) (lf 882808887232200764) (lf 1368199)) (node (lf 11142328842871013457958) (lf 138550948364346) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 101553310987325458780586000) (lf 1008926171352268890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507191877809) (lf 999900281875922958) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 1089656) (lf 5436088337) (lf 5436088337)) (node (lf 11437512781245968695334) (lf 1144013269854748718) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510288983) (lf 1022408384810631188) (lf 6510288983) (lf 6510288983)) (node (lf 66528440295513) (lf 7674539171474529533974) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805780629) (lf 102263641718842) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 8486484157588052852788) (lf 16980091061) (lf 16980091061)) (node (lf 123710025113761) (lf 1044959919260631078) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 6789194540624220913696) (lf 3244303) (lf 3244303))) (node (node (lf 10773132748219717271556) (lf 1144039658738401380) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028805) (lf 8486529196882861523002) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 999880490532110348) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 999913477626265638) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646725) (lf 3539325) (lf 118760007237720) (lf 1646725)) (node (lf 131953274978448) (lf 15435874382) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855446076609772716176) (lf 9298194964217533874272) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 999907978457432078) (lf 679987) (lf 679987))) (node (node (lf 3422740499) (lf 8926117934) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1008923970718318638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1022431474689376278) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 999900282412793878) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1080976069815566412) (lf 14698111115) (lf 14698111115)) (node (lf 4765294659) (lf 7896125297933001785398) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 7969840204539308245024) (lf 3227941) (lf 3227941))) (node (node (lf 56628003266595) (lf 12080021550) (lf 56628003266595) (lf 56628003266595)) (node (lf 5167996995) (lf 963882478497087564) (lf 5167996995) (lf 5167996995)) (node (lf 109412288176133264657432618) (lf 999913475881435148) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359063) (lf 972881984928546864) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 891817192172601400) (lf 1597573)) (node (lf 3288670245) (lf 123157382692916) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 9372081008709192351820) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 693632414114856974) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 12214255623) (lf 8560262142076933308496) (lf 13624369291)) (node (lf 31339638579221) (lf 125359358771296) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241689621) (lf 1022424876948422668) (lf 6241689621) (lf 6241689621)) (node (lf 8121131061) (lf 855774099086278676) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 98965106835508) (lf 5838675991) (lf 5838675991)) (node (lf 833265998702641304) (lf 8412535051706494795828) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725718605901) (lf 1022420480244023328) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114718399) (lf 855771900465643546) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214813719) (lf 1008923973201428566) (lf 2214813719) (lf 2214813719)) (node (lf 918844288368394372) (lf 1135007169977974838) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 8560262115688654241824) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3539307) (lf 999917876880801848) (lf 565253)) (node (lf 1400875) (lf 12214796342) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 138546787582030) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735087) (lf 747675609643401230) (lf 8523735087) (lf 8523735087))) (node (node (lf 79174434898054) (lf 15033171973) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025301) (lf 138554572243056) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1022425976594284558) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 846758099980615700) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 1026920779524898870) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 963869282075787316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 1022431475628900388) (lf 53332555800657) (lf 53332555800657)) (node (lf 3383707) (lf 972862188082102298) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 1144034161180262490) (lf 2617548835) (lf 2617548835)) (node (lf 963880284776317062) (lf 8265105217603160948794) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738601) (lf 124809066020952) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 999913477492047908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 335889) (lf 3449251) (lf 999913479102660668) (lf 335889)) (node (lf 11142328842320922066958) (lf 119860458373196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 123709085556937) (lf 9298185953719744233562) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145169) (lf 846754801445732366) (lf 16175145169) (lf 16175145169))) (node (node (lf 11879456911) (lf 16912523388) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091763) (lf 918836583665713198) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 104463537561620) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164280) (lf 7305631311597431685142) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563942553) (lf 102263507845178) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044470) (lf 8412724202890844700724) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101272225) (lf 138001461411888) (lf 15101272225) (lf 15101272225)) (node (lf 3277077) (lf 792721501521838112) (lf 3277077) (lf 3277077))) (node (node (lf 99517145063587) (lf 1135033558256893959) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512069) (lf 9298239979323086733370) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 999889286625263628) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 7674674293757002055728) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384601) (lf 3441023) (lf 127558248546408) (lf 1384601)) (node (lf 3959873587) (lf 17046683726) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 9371981942711529554020) (lf 680003) (lf 680003)) (node (lf 2007267) (lf 972855591012335630) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 123154228576302) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1008926169741606958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191309338) (lf 1044959918186889238) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020088513050675216444) (lf 999902481436082198) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 981886983751221386) (lf 112159246712908) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 8043744286519220420662) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 101161714286648) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 936853186835775520) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 639022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 8486484170782192386124) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 7674512145478718750734) (lf 1941675) (lf 1941675)) (node (lf 3227993) (lf 7674728336952530599984) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p30560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1842637c6eb0dd231ba8ebc05909953a4e1fa8447087d37ee74a8dfb087a3a4a7bececd1c0610f47654f239efa389c21e8f7e9dc7015402b8300904b3c8c77181a51c5d1b1e85b88248c7715a431d86c723b145ee12191d690db45ec43651d983f2165a8ebc63f0e231b9c38851d58a4e25428e9c6a10c361bf637386fca3a30d2445251cf8082011c2318436a39b0fec85e51cb8aa606ea85cd0b906e11bfe37386fea193090c864512583e2098412b47118dfa449438847df90961f7a8e4c1b506e1471e43b87c506dd12de25b8694a38b09f4156482b9056212c3ce51c384f60c1416b50f3a1e619e28e0c2171aad316662c80669ee3019c62c80a89ecb190c2cf4f47808a011c7a38f710aee3d928dfd0ef0f7546f629090dea377212c41551b98c6e16523a2c8570e8a019a8cfd19f00cd468e03391a303ad46de414885f10e146d60a980848ec7219c3b1485190de214433c475b90d21d6a8d9c067014631663a6874297f7149c5fd4c0d98b2145428d8c0c98b331642908c04a36311ac04251af85b221fc3d2c85f0f4946b6354885390be214c33c47ff90ae1ffa3fdc6c5095e1fec2ca51ab8fc61d36434874ca3530d2c44a51a7871212828d2c06703b2468e3ba8742a343019c22e919f8e8a215c3f2477790ae1dda8ced0b906dd466e0b08084827f04fc0a684b0a33342f435185e50df54636196918d0a05465e2428383077d465618082f90206054c0985193843e075a898c6f30a1e14343019130a32303ac0dd808108e9463e14d8299228d46363da87c71019462e376881ea1d7152c401d0eb1005462612381d6a30f42a48c2c0e903751fe642f87f890f320843f048338f8e1ed23d5c84b10651c4643c87ab0dd21c443398328a30720642a45181a1de21aa898c6870e4543f63769130a1771bb40b790bb065617d487e517f8dda05bc27f517d810609da39fc803036a1cfc40b854aa2f721bc40c47db90d621ec3ed51798c0e1a3c2885177876616528bac0df017d45ce854917184720c8a859c6f521620d0485982990536452a3a3c74700cd42c637a860f0492092c858483d907a17da8b7c6e70d821c4a8a4c6f50d260a6414d91490a2545ae37a916b0a1945b637a81790a1e1434307916b8d260d0a39cc73910d945a62248650a2cf1bdc3965159a2b21fe28b2c87b10051c563748714a2c718f438a50dd8dea43728b0c37310da21bc3de515f817239aa8aec1251e0d207e361871289df1b9c43c887d0e7e1ce4435880509dd1cee39d881e89df13fc27e85e50cd61bea275c103026d134626b84b084e713ac04084ee84e309cc03d82708997134434384caa2b718fc87d515990be21fa8abc6e90df61e348aac6e90d7e18dc38845998ad216628a9c61f0e0b1a8c3825151846208ac2c4514f8ade15cc10648398e7e20e42fb480b8e76202a8a6c86f1009452e2039149880a00d28a3c40307fe00d2239c473100920c6418887ea28b15c42b98034a2871b04387514190e61f6642587d8a27f193c436886f108944f685b8842a27711f428d84faa27318c438751378c52184289ac56d0d5a189c2c4478da24a21e239ec73d0f1920c642f8830863b0c742fb47fb9066212c3fd51338bee2024425883ca26309fc194512f848609fc197512d82aa04ba895c47b095d1c3e374870ea253058419151279006449643d886a8f17212c3c551238dd2090c12f871722431e2c4258880a23f030c060802900f204c288ec0fb0231082e02b820a8e8f21043a3511b86f60f02166c2e506310b0e161868305994466242850c81ff040407f8694a22f0a3419d5115825e1b54098511385160bea25dc149029a38b225ac4b509761a52888c04302b20212887c1c703d2079c35882c6a21b071c0f4510b866e073412643c5a15a0f141ef83e1085944262008610a20f01641f28084a20b1c847d251038e423d82880c181030a0b2a3bac8690ee9001e1158006801f05740dd400780ae071c1074001801e001c0008067076a1d043e8c8670fa1117e22f80848f671b9c3d587b30e7e1cec435880b09fa13fc33585e50e0543fe05c81a8a1fb19dc28050fb8dd21b0c38b50f9a1ea1c0c87bc86b0e7e1eac42783290be219e287ac5e10bce19e419490f390a6217c3d750f180f213b2877c87b0f5543b6374827f0d860cbc8678710a1d721ec40b44738e7221f2236c46d00fa11ca857d0af0a2543a68238df30826412a873c4470a954396374863f04861c54867832ca1c70c141b850e1851a0b2a86fc4d70a8d161e2b68586a1bb0cf419f86830bfe1c2a86dc6d50d29436637984010a21435e377862b08021c2c34085108f8b1cf43e250d582de0cba869d0b7102d1c0638085e7065143461cd8034a1971ba486847ad8dd2432c39f886b218a1eb439c887d21a31c4c38a86690bbe1bf2862c32b0cda4312867c87d219b21bc3d650cb8dd21eac43c832b0ce61c4a864c27d0651431e2238546a18b0cb42f386fc90771ba440188050e7e1ce4435887d0df6177c387431d90de20ea18dc31d00fe0c6a861c6990c3e1bf2860c4db0d7642fe34f830d0dc142f6375847d0a3a13ea85dc6eb02de0cb285cc7bb216f21ec43c50b58e76220a859c5110d260d02858c511215f122c2468034a15b0e041e350ab8d9e1c8a854c07900fe09da2eac2431419174e2e980830ba9) (ReplayFast.packedGroup 6 0xa7c370526387b608a48cfd19f08b120ee35b86991075498643e87390df5497e30d86a10df5497604c80c2a4b71adc928d251105d490623e9240a4b3100428552578d461b0426b924b0a9149561bf839ea4a71bec3c6870ea4a3202c4418712a49f1aac42952418d46147441dc85f107613ec43e9240a49b136c2a45159a2b212c2925c819102e492639c90b7248f1bec922c5df0e1d490e85b84fb248317ac38747f3872a1874353847b09421fcc3f691bb0fee15e4257923f8b4e0ea42ce52358b3a168c2fc9151a2a248d4105523d8f1a1bf291dc6fb247321ac85b8714a46f072c0f347f58fea21d291ac1c70b1148ce1bd83bea46314948fc844723e221d2917c19f096148b643a922b8e7646e2914c6470d9616942ce82310bb9489e0819114a44b1a8c8fc47cf8f9e019a911c4d9095d488642786dd1043208442c521f8b4e1b7290ec629073a161a90dc3030589480e3139202a31b0e548c652198e72216a90bc153025d48560b084f4a4271a6c2d586dea423146426b918390be460a907c351068148363da91e6a417025c0614f9f9ea6164c7cf52098b56443e30e910ea31b146c8c6882e90bf453439c885ea40f0d541ae5205824e1d8c39b52038d5a161a900c09722e947fe04b80bea3fb145c8f651fb90061522416c57909421fd441651f98a4a47be30f86fa8a3f1a6430f851f23de47de89386faa3eb038406051eb87f647ac85e51f389be14542a351f18e76151a86fc52321bd47be241851f23db0fe427d51eb90121f7c21f51e9a32a47668b28817237306d42a451998476175a8cac47d23270fec27d518d89421fc44035189820604ba8bbc69d09be1b7289dc3f909fd448e295911f890a142a887c3950af143e626d86dca1eb090c19750d581be0302091c11f0246432639a8736a18b136436e482f87f220ba857c6f523b13dc601c8f7090f71bb48c6486f846a0c7a434c6e721f11c063738700817b014c05e47fb8ad21fea433cee32329217e373919890bb1bcc8574857808a443a2f1c5e321e9215637390c4909f1b148bb484b8c7e448a1e2c0590789212637690d48fc315a43f048418dda432241fc569237120f601e9188906f00f48c942cd82a60b3241ac055223d207e374881e905f1bac89d432d8dda0cb22bcc5670af1044e01d81128b2b15a42ca41d9807a07620edc03d03b5075e01e81d6872f00fc1cb40a78072029a051c0390145029601c80a4815300e40544127809a049a05dc04b017507f602781fc83ff013c0ff41fb809e07ea101c04f0405077601e81dc8403013c10043b780a20eda1dcc05107710ed602883b48e271ba438945978ad2165a3f7c86f0fdd209e43788268f2b21ec3ca482190f620ba3fbc87b0fed1e8643d87a08ed721ec3b540179082005a3e6c8410f991e0e42087828ef321043bc475190821d423f3c84110691f4e42087e68f9721043e947c790ae1f2a3aec8570eb91e7e3e3879e8ee31f1c3b847fd90421ff23fac8210fe91dbe410876e9053212c41e481590962122409c85f10b91e6e42f879a8fe3217c3f8480f90be20a23dcc7b910251f3e3dc87ce8fd71ee43f547d78f721f5a3a4c8150e911f2640a88368f2720543c94785902a1e123bdc8150ef51e66434880e8f2f21a43e4474b90ce1d2a39ac8670e691dfe433877e8cf3215433c4795909e19e22fbc83f0bed0a263cb82888e971e5414447498f320a22033c74b00cd1d0e3a480668e831d0c03347378e82019a00bc737002d1ed63da87c7110a1c3a8f3c16f065619dc374832d0bea19cc2f6870f100b21f443788050a05458e374916286531bb4194432f8dda0cba195c6ed06551bee37386fa8e071b9c38150c38dce430a27fc6eb09fd140e375850289f71bac27d44fd8dd613f2280c6eb0a0115ee2b3857a8afb159c2be457f8ace15fa1c0c059070144b602a912ca2eb014c8ba4f658ade3d928e7c625239d465e02c9196a22b015488a51e58456082a8a8c56d22a14476021911ca237016488d44eb80aa13aa8a1c63d228544663799118a22f1bd488b510d84564432885c09d2215083602b820c841f015c107421380ae084a1e1c05907850f1e02c83c6878301641e043bf80b20efa856c05921591c8e3788722a1571bc4855421180ae08420f4c04503d1143e379850e8a1b1bcc28643438dea0d0a289c6f30a25142e379850a8a231bcc28841d18ae607421c3c571070d030e02980c28b4b15bc2d2413180aa04c2099c055026504de02a8136826b015409a40c180a6030205fc053017d02be02080ae8233010c08c412f80aa04ba2c4c56d0b1116362b6858c8b4715bc2d145a18ade16822cfc56f0b3d16762b7859c83cf01140f341ef808a07ba0f5c04503d507b602281ec8743011c1d0439f808e0e7a1d2c04707490e8e02383a2874f011c1d3433b8dea0cea19ec6f506790cfe37a833e86831bd41a0458b8ada162a2c7c56d0b1d1c2e377870aa3b7014c8ed4c6f8dce31ba8bcc6f322f1453e02b914e8e6b1cd400b40bd817a026404d8610a3c7019c089875b0e85478655f8267141d0e0e1e1857107061a528efc6090496092434a91dd890e122401a50b5833a065c04880ae8fc318dc2cb47178dd218f421f8717216a1f828edc0e123b50e061c083c0a3b7026c05f51218c7e02e487d912104bd47662008513066e)) (q (ReplayFast.packedGroup 6 0x15c41e084cea80f503469694071a555036a0685450a8636faa06cdb70a8236d2416c61d072a20b2a05c56d0ae20e8aa04c2d319dd501e29f8d28a7ff010c9ff54059b0a0db46b654039a5a36041b68d688eff1dfc39b41eb846a07aaa00c6a90aee0ab267ecdb11b8612b467e43f7845a08321c6c61d071a0fdc20f53ff81fa02448a253fd8d5a1c2a9fdc17702e600d29fcc63127ef1adc38753f586f60e8a9f9c15509820f8c27853f18eb6044a9f7c22f041d44760a7911ca7db071c0f3533d89064cf2568c6a50d422b429f5c29904920cea9f4c58f046e161a9f3c455089e2b929c7c69b271d4f9606e91fe8ec31f243b053e38802143a8a4c69322914f863078249049621729efc4830a054a5640f8309252a21fa9eec35b21554f6e0928f18a7b308d40f753d78da24af28c1c51909be460a9eac8590dc14f4e281880b1106450a9e8d23d0e1d213e2b4884ea79f054409853cd8d2614148588342a7971bec8939192a793200c8f941d9844607629e3c5310e454f160928ee4a44318cc2b485af24414f0e0a98134a293144c2039148a783121426453bf8a0a42ca9dec5b70db94eee43f88130db94ee62959118a76f08cc13753b58a5649623c7c22701a2028c136874d0f1d4ece9c686dca7631b744108594a75f1c3c2f68328892b1e6c4098853055e125437053ad8dbe4eae4098846a38b0c348e253a985260cea9d3c5b70c9d0c9e2f8832710a14e9636d84a0a7474c3c3875287a69609ec94353a1a4aa0e7c1bd84c8a73f46ec404539d87d60e9a9cdc27b0f294e660b792f2a72f46fc1b753958de21b3c9c9c28b0d294e4611e8320a27b18c435b85b7227a1c3a90dc1d324354e169c28880904f209c422533fa67e21fa9c7c5b70af14e36413885aa717057c9c4c0eb03754e1e1488115058d4e1640a864ea707046c88953818d4a0d2c37e537f82f2121486c52bd8dea4af289ed13d0c994df629186a30df54dee9bd85150a462a6a9bdca910a3a2a9a21bc107020a1a52217c4370bfa10ba9bcc29904920d023ebc7d70f0d4dde2ff860f08654dd6358858e8ed31f5c3b447938c8e1c8a2d8c7430f2609b20ecc04f007a06fc2d881fd0efe1dcc39b85b903b14c460419310a6db057c0dd528182be4a049b653738bf2180c219537189be135c545536f810206ea9b6c15f09e5469687787bb06e116c601e85b10b5246929b5c08300f611d289fc617227d4da630b86a5069a1bf29b3c3db0c96095c12e8241048a0334864442b902a1f02212c6af0e150bfe212842b0c210bde17f868905ed4d160a380f1095a049a06dc0db26894d960848694a6c7038405f475380c6018403281d70ef61d843a9800b8226002c05153618ef61d4a9afc58307454d763bd8760a6b7023c06d80bea6b31a4434282fca6af19bc33a93558e1e4d4e8678328a6a308cc0f5513fa27e1bea9a7c2c705964d3611a81e8a69709ec18282aca6931a8c29186fe80271d1c03387670fae049c00983b4a68f0d1c52b5345811e02ba629c5230a3a314a9a1c48509994d063f7885aa67f204c36f47fd8ffa218a99ec6bb09b612ba99dc34915194ce63ca8858a66f19cc194533585ce0b8c7b25333819603247ad533182b20aec1914e2381ae0334711420184320802997c3d91b751fa63e487e8a65b0564165532b9b5a354c2c98dc4a6531dec3a1532785ca04d2992c7430f92171a991c07b00f20c8a990cac3263f0d2452a531d9ebe402c2a29006a6371a743558b6ca633477426653178d121a4c26653158486096a989c08f017d4c460408320a61f204c43f530d837e075a985c3a308594c261a4834d142910c6023804108614c1e0da871521a6152a982c6f50526436a981c15102694c0606e80c0a5ff069471352e985260bea268c4d725d2134297ec6990dfd4bee23d92a6a5f30a4c1ad833ca5ef135c2a452f58226028c3a8875ea5e709f41a3832aa5e309841ba52ef8d6e1c4a972c1250d924b92976c1f104b94bae0818130a5d315243fb8816a5cf19c42f584faa5cb0c14971c27b05b14b863868536a5bf220c43a87150e26177c33486faa5bb18141a148558692215296bc80d101620cc44192d6a5b709ec42952d982de4b1a96bc7150e2617b4339832ea5ab0d2c42052d38c7e1c52968c6a30dfd4b3e3588694a59b0ecc22152cb8c3e299a964c61b15594b1e23e84fca58b0e542bf52c386ca4afa960c351222d2cee59d844716854afe1a8929ca57b0a348ef9116a1c70d3487152bb87f6190422152b986121b8239ec73d0bed4ade37d92b58f1a1c4a959d1df06814ac63688694a55f18a4956c6b10b0d4aae0478034a55318f487d52a7824a4a9626c84b0a547136425052a1829e04ba94fc6d10b3d4a76146833ca537092c19f52998b4e167a8bfc27f02de0cbc2fa917ea52f0984949529590261b82949c0b90c82096a948c08300fe13d2947c0b90c823a4a946c1250d92134623d84d0a5171a648fc528984fe0caa3d9c7b306554a1e3cf8678842308bc10852858b4e1622941c15f09ea4a0603e81baa4ff0574190527d895a425a93dc28d058d49e678b81a31d0149de0a8812ea44711ec91152758bca1bea939c3530e1549c60bc90b2a4df05e486c526d88f61282935c71321a61522934c28d0d29499e35184d724cb1bfc4368548853f1fc440988530946) (ReplayFast.packedGroup 6 0x11f44285523861a2c92a90d3ab0db9547e19082c8a4431a74910551da7c245241a150d183c643423d3c58f27d2079a12bc2d704ae1e2c3d351258c86199c8928f64aa37054c09855198b4e0c0c36f551784ce4e12a8ad20b018602641a05513a64e04d40a782c6aa231a84a8793ab2a11543e2db85f2aa1b1b0c85b90ef0e1e17b487e550b8c361a842bd55098b6e53328a5c6930522452c28952458d6e1a643de87bb0e7242dc92286fc8be718d42f95507aa024fec286850f091a54162038034aa0708240e855018916101428554cd8d7a5332a7fc04500ea010c0398321058553f699682c4a9f71a3c30854f9835e158aa7bc11708bf119422f54eba9d61bf2a7ad3850d6e0d9ca79473d87f61cf494954f38b6e4cfe99f93f8a9e3068c12d54efa83653b611e85dca70b18c430a93f90b6e4e12a75d18121f918ee2d5863aa9d30d2437e886b21de1b0c87e85ed27a121ee0b787150e2617b42f5867110f5539e37e878d103d53963c692d2a9c71aa42db94a2a91b18fc05c948d0e1d4ed624293b4a9af0a4c1a053ada75a193a8d8c46923614b569c0918125a9528e18386bd0dbd048e0268122a5671bd4959460b8c16535a930c61724c148f630b923c80070f3c00140a7842e029aa23c21d288d02560ac8094a52b1adc94a52678a46499a953c6c9254d477e37a91de870701641c147b58d861ed2936c6a324d917ce30b94a2864f17cc19353578bd24d5a97dc6c925f54636353918c90af08ac42b54e18c6243eaa24c14528914b3e2b692cea867085ca19485f8a3a217a909c6b92425537e1f484f0a97f0394a5f44c382aa130a212c3570849526e1a9949aa9bb053c17354518a9e5142a27c3eb289d4c3610b930ca71f18549c7484f8c72213aa6dc23303d14cce06693329c470364711532782a64c9a965c61725954b2630b92c88fc31afc3f0483f8d7e20fa897c6ed225d4fd61ef93f4a9b30fa4a0547938d961e4a8f2c1c723c9446e1ef911aa21b011488647b58f6a43f2a6bc10b013e05faa65c34704ce532aa6ac1a31cad534e1a68267238e4da2a68c35b2751498693090faa95f0a44a5754cfa28e463c0b88340a47b48f487d54cd86121b7a8e2c69f2389532e9cb9360a99320cc43b86fea43b173c90e54c78bbe179c9aa54c58da61692a61c0b90c821c3c440878b0fbe097c2fa8442a9830fc427a519b8472466aa5fc23304ed52f611981e68987130c09954bb90a21e8c16b54b9873e51ec1d140138c561c2a002c6d10b45000e02884ad002600140018767024d52de02681410e894ab60f392ad03d152d602b8035041204baa59c0e123fd52c604f809d0c2152be1478034a95b00cc0f454ab8c4a1842a54c17b006949a637a9268a94f05d40b89144a4db149c93654a587ea1072a51c2670c9d52861f083c0a93f18d412d549d8ad218bc41c53fd8c4e4ff2a4dd1170d5e52662ff870aa92f221438a54958a1e144424285389cef3a042568e76a92721cc8dd857ea91b52340d45491a88a4bac288548f890a14c4285548d8ede220a910c6c509b24882a45ce81213a10f484954898c8616723fdc3b30b561fea88ad115288a1a52a43c4c7026152160a982e5025d20063a3880109c9520e3108588a6cb00c41df410b82164d92a40c41728fb0224a3e547f80fe01ec0dd547d818e0292a3dc6290b1151e60df81faa8ef0f8c04254758aae06eaa39c3e708520e7aa38c40b014951be01480be8ed3049c3b483b8a8db0584190546b87d60e8aa34c0dd017d519e0b083f109e151961f283bea59f0a2c967546386f60f7c1cf546181a6104c052545f81160292a2ec22f0631516e21b8130a8b30bc417a869485cf03ec09842df85ce0b7c34a54578036008c042545580320084042400b8e9a002aa29c07900fa13d215fc23d0bb1025608c82b7057e1a52049c093012a1842a28c3ed02aa12f4276544f8b060e829afc3eb26bd4fb611593eca89b0554975544b87da156c23b5361868e2102606c6990df92fee9b08c0d0a462fea9b0c51d1819029e05393612619512607982a70225511e02783d10b261d0c0ffc78503fd51162628107026144b6081912ca1e301f487841db842e06fc0ed47cb847a08d42c440058f961d1c00283b4a88711d423794418c4a10d2919c3df2465335e66b859319c535be2568cfe9ab335646ad836d1add35661b4836b1ab150fe04b91449a7734ec69c8d6f0552336aa1ec0c9198550ee85b8712a873192c69443b78eb21f441db543780de01ac27a543582c2508e1f684f4983715bca1183951836305e2d48c16a84716dc2d583951829470608691449a8b508c6d483d31b7534d669a91c11a8950ce154930ca86319842e9542f8296050c673542d85d2083aa15c0cf2853022c05153518ada15cc9a8542782b613d269dcd3b19ba0a8c66a4d3b854a0a9c69d532d86364cb41904d358446087469a5329a6520772a12c03f007a34f2a11c3db07ae3682a10c1bf2345507e06780d7194135b63a287410e9e002e3ad800a83d70af40f54d57a756193a6a3cd471ada08646ab4d47844e08746a3541d99c612b4667541b8102020c191513d8c2a44f2a0cc3091639505e2b6856f047a1764040832283d715b42b981eaa82b505463885b718e950562d585af18e5504e6838d03054e3342a08c5771a49503e342868f0ade))) (q (q (ReplayFast.packedGroup 6 0x18541ca8449271e209c32647c181621f0452c528781b60652088c7af022243f26abc6150b6e355ca7151e18486099c9cb8328a26715a435c95248cdf11f431a82430dda186481691330cde19d4a90440d8c8e1b2c2cf40b18f8202c43938ac30e4e4a1c206834723c24d8450751e1861a1ca439390ef0f7647841b752878e4e28a28e2c0fd02310c9e1a394f706de09aca65827d0d3a4712088c34729ee0dbc135955d0d7a532c13e86ed0d3a17c41938679250e1e8c42d879f02215576a65834704fa1a74a7b928906de1ebc13591c58f361e9440991c502230abc08881d8aa431bb4403880d10a620cc2f8832ea9ef1af41a3827d061a1bb43df87bd092a43342f890fc892b1a7424a41d98d7a53340ec91c2a93f0fa41cf502d8a3644ea058c72904e202c2815c52d2a0d3ace8158eb32059519e1fd8500a267146c1fc9132a26314b489853a7a6b60662952c69d072a5424868d38d271d3ca60bf80fd033935ae2b386ed04fe5582058c7c101621ca439391e1081a35ac3f78f29161205bc79387211e553ca63f787290e4e47841218727153605bcac14d6b8e4e283c20687290e4e47846b5852d0a1e101c0618a7d0172392a6b5c7290e4e478454d872702de3ca428d8a6a8fdf14b49f1440d8e4e295a1f5d37507d61622058c7c10e4e2b0c39387292b0a02c4507852d081a2afa207c5a721a1103692c8479276a47840b28a570486103c206832d0f621ebc877878b0ff21eeca4f8373151a068c2fbc6bb2549103631492590d261a049da950102ee05cc1a2840d11c6237c3e593fb21a2078ca339101059653dc2b1440f84864784207832d0f6220549d3440fa3c21a7499d8ab1274e1aec26c85b72a4102c6394872723c2561450787290e4e55a455f852d2a02059431a8a570dda090c0588303081a0cb43d88833102a29ac30c900f1ad617dc2078650881b1ac40bb834511c6237c9fd94af2ab902c6121816501624e5c19640b184861bb431a86b10ada05dc0b9869d02ca0d1453580b10c32238c46f832f225e4feca5786770cea19cc52081e3272a0b2c242810f151a1364370886110b6205441487ef0ca2103c20684a6aad31ca43938abf0c6a29acabe8ab087d70fac1cf40b184ce1ec4877878b0f76527c1ba80b12ad23feaac2c7270e522a6c8f0816514ae283c12195838f1229f29d3cabf141e2ac431a8615274d00c6018817eab031c847fc557f86d63e0aabec3952a8555eeaa78beaa213189488452db8d7a4b6a776c6d11ec939267af8e4903463bb2abcc07f00f209baabbc0e5015d44ce899913a8f831f04394872b158d1e26949954f229a1e22a77c23904dd1f063e094eeaaeb0dac730557382065212815d02d0936127c8154ef19c9e068c7784e619dfe068c730556d9fe63dba759ceb109323acaa6ac1f123853fcea6a8ef68f831c9c8f087c102f205c47f9835b2ad955beab98fe52ad2548c8ff556daade1c9cab6557386d23fbaab7c7270e4209c40b28fe52a4647fcab483750f7a453453e8a9b2a9f11f41fd8502a2d318cc8b44ff384e21f04aa782931ff61c9c2a885550a5e3fe47fb8ff52416126c24c8e451d563fc40c4818724660cec6f08ff326ee105c21e8beaaa9f09c4aa78ffaaa5f07e4a97554faa9e14bc90584eb2ad739140d18eeaaa4701ec03c83208f831c9cab5872106b6548c37a956f051a0d0411f85ff0c1255b439387212ade1c7c1388fe52ae60dd43e0878b14fa4a4c5075573835e065c08a8117064201ec05e9568aae316bc327552384e20d4418d95231fc955bea91831b04e23f92a91d52316d60c145cf55238612548aab6cac306122902ab5c2711e4e3fec2ac852f1eb206840cf8e45106a3baaab4cfe51c9652140d18eeeaacf143428786930c1e0d02ab2c6b121a132066458c810b56321aab1c5b719113b1624f8ec49fbb40547ee836b1ec5558635e93392a11550e30a85b72a864e3a9cfc51b273d550e413864ea9df53bc396437d86fa0e92a77d54304e253baa9dc23906414e7e35386150b6e11f41ca83f9273e15e2a77d56102ca0d540bc8ab315822b1454e847d29de1abc0098a6d072a146c1fc938f273f4e7c28054ef958a2b0455985b70c2a1a9c515830d2a76284431a864f108e203c409938f0dca126480894ef1fc555861aa956306aa4c6c55988e711ca2b0451590b3153a55841498341142208fca9d86350dd618542b3873d14fd55865598567158a290cab086bd04f6549aab1c28d0d5e5266a4c8340aac32acc5608ac52a12290aaafc6350c9d550eaa193fd0e5955760f182c4aab7067407290b49dfb397c7bc81a31df94346314858721a21622aacc1e30069555e3d39533073d55561be839eaaa70d9419e554f9eb20604aa7555180ce1fac22b437b8b1216341ef837b0c520e7aaa7cff91d563d6424d855f1fed553635d84d90dc1552e2d381d30b1154eea9d8ac0aa93056c08c554780b20ef401a5545845e0832aa1c3550e595506222842eaa7f055409854fba9f6142a816d03d1d6a12748165341a6821b72a9ec0ed04ed0e161c2848ea2d745ac307850eaa77099c508553986aa4ff2a9bc5db0b1154d69f485db0b0d54ce3d3808307d6079c2c45531a7521814855552f8d7218bc2d7859710421b7aa96c52d22d954ae2178433008e451aa94d3ab2999549e42d95258dd6) (ReplayFast.packedGroup 6 0x6b60d687210ab21544297852d0c2e2a0426c91331f02216c39c8c0d04e20dac7fb41ad835a07f212cc2bb181907f630b86a3057607f437e41d99606191c9ee8ad8835b06b4297852d15024bec3fe9132835b1af430b86a3035a096443888770f361e9440987c50dc2138c210834506de09ac0ec83fd06a2287212ccc0d068a10820d6c2cf2a2254bc12c94d30b4e06b41fec17927c506b654a8a93143a191c365859f0c521ac48a84121802a02c409081ad0c2e091443988150c2e567452241ad8c2e0ff439085550a5e14b420f885b0e7206b220fd13317de3084293844920e50ff630b86a304a607f6438887710261f14ac982bb06de099c4fc835b0f2607f215dc3452b2a28d444e88a124e1094e35186fb0a4e094a090c01502420aec39085510aaa14bc2968bb5177a2e9422484d920e10aee35e80b10c2e1a8c12288710f4a204c8999593299a1b842d384d51496292452886cd090a191c2cf84cd03e2046c16d42458d461bec2938a4483b309ec0ec82ac824300540588617024214bc29681ad10e2204c8998a80835b1a8c37d852714bd048600a81ad0d7a02c430b86a3083e1bec43888132266564ca8494cd0dc217042e184e307fa185c37d88770f8a21c43d288730fb204820fed16d1529048630b8421068a0dc41b782cf04d6192c12281fd009a067c3a387430ebe1dec09086d906360ae414e82bb03ba044c75146d9a04e0ccc79841fd85b20b6c140804f0efe07f2210c891111e49c4501441f8c2e149c1298871102644cc1feca5f14ba0de60bc93b885ab05e4ab34283a14215847d04245807e00e421041ad8162099c13881ad0e421544297852d1ff23fdc29384d917dd06b635182590b86170413386bd0c2e0a0c37d887110ee204c3e286e106de138c1a2824504ce1a8c30b86fb10ee1f141b7834506ea18d443988150ca221c43d287f10f161f6443594d3035a08fc7fd83372b323caa141c6bd0c2e1a8c293825310e253e440984d50dc1094e6068345048b22ac456927114bd06b606b86350c2e06b433b848108fe124c16c82d7009a07d4a7885f5048a107c01c90c8835b1dac35186e704a6097412d85f10f2a09e416a834102ca06b2129c6a30f9a1b9c02580b703461d1c39b82d905b61d7c33a82810506094c089873510720de42534259aa5217ca00ac0b10a7a2b94ac883fd0e9227ec188830f061a1a8c28e847d0c2e1bec43887f10f9a102c435916510e620543c586e72a1e17cc133863504b2169c2e085af0db61b6432885010942128c1c480f3002a2f5c9578b2e8e930ff44fd80b10a3a1a8c30b86fb10d645941fe8871102644cc5d9827125d90ff6ac88ae501621a8c30b851d0df621ac8b2847d0a7a4d9c1fe87492b021c842ac855109f617acacd913f0db641daacdc36d1f0556060b2958087fb1a8c28e86170df6102c4359165217a096631a847d0a3a17d42f783fd07f609629b3c0b10d46185c28e86fb10d64594438881308fa44cc9b384fd02ca5604297919515d9560696e89f8a6cf02c428e826704e25604976c2670162147480747498d46185c28e86fb10d64594963456b8e961dca00ac6cb0b4e191c2cf81f10c6a1e5c02580cd26ce1d0c2b580150e921e523e6c03b007e129a3e3c7e50f8e0e5a3cbc6470d964bb42cf4259861a1a8c30b86fb10e21fc443988150f1621ac373950f0be6099c2e086db0db2194425084a30f2a0e5c07a87970f9a0a243f181c508ae033412c559783660dd2ac9c5af0d721b7aac8c0b10d46185c28e86fb10e2204c23e83090d7a44cc37084d52b22565cac986170df653e44fd55978d46185c28e86fb10d64594297919514dd564e35186170a3a1bec438881306121af437084d522665424167847d0dce566ca7c831b1afe4b6c4fb4bb38a5e46545d955918c2e1bec435916509f953e643b87c510e6205413386350ca253e41ba458da8c61ac42c654f9888a53e2572c0b12b2e02c435186170a3a1bec43591652b22465459a959315c95646ac880b0a5bb0a4c1ad92dd27b9567e186836eab2f565cad0959f02ca0d4497c9591145d568635186170a3a1bec4388813059e0c24a8491332b36567e52286a30c2e147437d8873102a56764fd82670c6a19442248a46ab37059435186170a3a1bec1a8828d257e0d04a7f871b047e56641468891140e280435892b2ab3321dc3e288730f16099c31a825b03420dd2acbc6a30c2e147437d886b22ca11f4816850107f6296aacac35b2a61564e18694d2ab231a8c30b851d2b1f1bec4359165105d56360b7954e8f831124a5240b181621f04562558b84860cb29a0c6b12681562624e8f9aaabb067c16c47c181621f04aae8ac18e562b02ac3c69d0f36204c24a82af0dc2126c6bf485790ae0b0aac2c4850d29560e0b2832c89d304ac2748162aabb02c456347a780660e6c3d34297852e00d2862c69d21891f06aae87c1016228ac18694cb142155360d08372a5471b4c2d151338d3a5532868c47b25451e7e34e91328f3b1a743ce82af0936127c86886e48f3b1a743ce879f237621949c784990dc955f61ca938eaad30e8c217555d81621924396955d2ac318ac212555d8162192439683572ab94d0634e85890592169c0879340aabb4ff45368ab3104e29fa862c6bb218953de1388fe2a72f01fc2ee5341a6821292413c6330b6e)) (q (ReplayFast.packedGroup 6 0xa0e51e82538692094c36c85e71819094e1a486a306121af413f90fd0db21ebc60688130bc61244370424786921a8c28e80bb81761bfa000c0b1002a0004129852d048e163458342478d460d2430b86fd10ee1f1443590ef048e21ca129c58d0d460d2430b86fd10ee1f1443590ef10e6091c4838909160e541c015859515d2149c1298af30186112474181a1050516569f1843982ca094e2ea832c848f1e2c3bf41fda7722fda05dc0bb10d5059e1a486d8800302c400a86a30692185c37e886b017621cc3c590ef10ee1f143bf816703fa00042968a0280031b3c3c9800082cf07f400a80b10e421c7c36783490d46185c37e8871102621ac87788770f8a21cc3c5877f017600040018167111e280c4fe93b52056280410492992189059e36780030d460d2430b86fd10d602ec439878b21de21dc3e2877f10e2204c8dd86f12afa059c123859f0b4e43144479507052a15bc5038a01090a448c34a860f0b02540a123c209111e40aa0b3c3490c2e1bf4439878b10d643bc43b87c50efe280a000c6a30692185c37e886b10e61e2c87788770f8a1dfc29e88710f4a17cc3b588150f561b9c00085270f2e2822000c6a30692185c37e886b10e61e2c87788770f8a1dfc43887a50be6000450440bba1de45941a482528007015c02c85a480030d2435186170dfa21cc3c5886b21de21dc3e2877f0ed621c440988150f561b9c31785af0d72564c2078595227e193486286dd061e0c44027826b06da000421c843d293a06a40d5824702ce049c0fd87830ecd00061e78003000206ac05d875711ea1d123cbc8130ad218bc2d786b92b26103c2ca864f0c9a1b74181830f03e20f3c135836d0922214c13c828505fa07ec08d87870fd6115c21e81aa8eff099c31a958b2a9a4c520fec01501621dfc0fe45c18c5e55c20fec3490d46185c37e88710f4a21ac87788770f8a17cc2c681fd0a5a28d20fec3490d46185c37e88710f4a21ac87788770f8a17cc43988150f2617040fe8b8a8b831e4c1a486a30c2e1bf443887a5102621ac87788770f8a17cc43987ab22620594ac585c114751dfe00a8749864a0d7236cc8770f8a21ac87788710f4a17ce18486bd04fe4a24aae83708b1b1a8c1a4861705ab1bf443590ef22ca094e28e90ba802b005455e801514a6005405882532a5a0b52280c30d06122c8216ac25305aa14042c645c382ca13f22cbc30d22651636173887110262a5c2c6830d1449163628e9133151214bc83d450185ce21ac8b292bf02ca2a5c20fc51d258d0b9e35186ff0a3a2a5a16ac6a3068a16349f588cf11a62a5c96092bf0a3a17fc307824b02ca05c4138803505aa1bec435916505cd0b5696492cb073610b47fc85612afd094e390835b05aa13dc51e830902f214343f795672772143c24692cb068a0d44203813704a60c6c06188770f8a3fcc1b842d586b628f435e83090d461b9c16a841f10e221ac43b87a522ca1f142c68371152e147423e8a2504f64b6c16c85ef033e14022c6c34d1449107e3518a25152e0d3428e86fe85ab0d6c51e86bd06121c7c38d87210de21a8c1a894ff05aa21cc438886b0f561e944099165299a44cc37085a709aa0d4414686bd11a6282c54b8a89083e092412591df26321ac408d8aad05b618ec0f8859f1569107e1a0816505cf553c53c42d5851a0d44a7f82710d46234c54b851d0dfe1bec30992c9259615b4358926905ce477c959848905aa0dacab742e7947a2a24a8993da85ab1ac42b68351051a0d0430894cf03c644047d0424588fa519a0ecc51d02431a8c30f958e802b02c400a8a55024214b48b68121048a0d6c51f86170a5a0764439830505aa241c484842115a50b5640a861704ce18d432881790a5a0b54ab3844906a22d1216ac52d02f21fbcab38351167909668d58456848b04842968617141a235c46d826703b221dc3e2836f068a49c20ecc6a30dfa0d1416a412195321a8c30b851d0df621ac8b2919514f500560588617002a0484181830903b2091412c8873181a0d14525852d276a496434086930d0e28b498491d111520b141639507022e0b9c15dc1c705f909663d58a4b0a5a49649f186930d0e1a3c51682590f260be40f8840f14a1096620086f10e3e27ec40a950f0be6169c12c859f221644dc52742598be616bc52842458612185c1228873181a09641b487210ab21544297852d1f021364540424583b2091440a830d0612107c15d440f8c5e16bc35c8596857720540fe82bb0f262d5c5c583512a61091629683fc83b3185c0ec824510e627ec40a85f30b5e205413386350be6169c3c58a510f2e02e452341d986120c3430b825310e60764296840f0b1a45b22e0c62f0b5e1ae42ca86dd218a0ea426a81ad140116361ad88ed159223ac210c35124e1103e0ec852d102a0c2418683032a1e17cc2d784210f2628ec367829305f64f7496e8603224651342074421902a17cc2d3871b0e3e0d6c51d859f0b3a28e450991e50b19076640a830903b2107e39085511406103e13385f304e21b6c7fb41d9902a185c0fe81d9102a099c31a865105761e4c5ff844918510aee1ad8a3483fb16bc2f98a02835b1b349e04121802a02c409081ad14964ed40fe8871102644cc52441fd8a5a4964246868127c64ed430b8c0d261247444548a49226605dc430881513f6543c2f9840f149d) (q (ReplayFast.packedGroup 6 0x2a3c32388590b3e1e84a6a45e38002178c3378847181242ec6004ae78dda09fc35e9339151d211e2f1873314c242ec4238ae7166f0d5c9fe48478bc61ccc53090bb17fa43dc5bc884715cf2cdc18694cb15cd211e5fe86150b6e137c34e86af06ae0a2c88588472185442e40788130af6486c37250f78c2a16dc26f869d151e218440a90c397de2b9a85dc4df1e5540b628a9194a0570a2c08b8317058d3fce323859c9b2f1bb413f86bd151e365c99c4f2b8a2a46e440c914d25b13bc626f91b89cc72fbc915884c97df099caaf466f800219bc5518bef152d2d5e1a3830d234a4d82337c66f17de148426f84550c322d5c501466f80022a4400085e30d3a28140b7866e96af2d5c5dec2671cc50c9e18694ca82230d1c19381108bc72ef42f18a449857137c34e8c298d7a0c2461445e3977a178c5254b57a3e221322f1cc2b09be2ef42f18b56985729345dec73306aa2ef497c81651856298452f84df1d4714548ec92c6985705941aa8c2b27fa137c7518a970a422d5a751c52109be11542a3881d103246ec8a6957d205a2a4a731c6350ca130ae0b2835527fa30aa70ec047008a163a615caa315224e7c54f4bbd977a30ac5304d57836a0dd2615ca5f18560c245174c2b945e145426f869d0d7a30a63708c21a456218a1f5d55907d52ef63998355177a4ff45f78a97146a4a945494bef8a42137c5ab4bd78d3a1b8435e8a3c97a71b342644bbd8e660d549fe8aa3176728dc9528a9e96e71b9437085b70d7a2dca5c5c8650f8a47225abd1b91007200c4174afd861a5062572cae5103646e2572c69d0fe2204c37286e10b4e19c48d38586951f1af495c47978f2e2f4a3fbc47d23191e5e5b892a5179d1d5ea0d92148bc7178c290851b178d178e5d3851517490946ab6872102433bc47b140b184ce18d46ab4001800202c43948ac481630484000872901621d5c12884630c4a1004219842d239e02ac9da8325151e11ec26c86bb0bc621c443587f9102643bc89983030fee4364349868709620d8c08d82fb0f2d1fde1a4816516ad178e35d84d908f60e241a486a3181a474c4738a1115660e6c2f1827904fa28ac3fb83032682078c9fd803511eb123486c47f78d76136423d913310b6216443290cd0fee1f14ac5922f06e10946000872914da02c400087290eae04845d993b906922b94438886b21de204c47a87970c3e149c3fc83250dce1bdc1b18b8b209e0d645de83f3080e030c734825115fa06942fbc47b0bed094643590ef0cea21dc3e28873048620a4128954c977b0a2c18191790de6143c28885590d021a1c246959b22263fe4abc911497670594058875700021ca45c5c34915ca21ac8778b57ab1628425a2c463167b1894597c40108652c0e2d390c48f132c0c43847578242000439480b10f12118c3ab478980021ca43c48a109607204c89947898162000439481210d461e243128401276a473c2198a5911ce2a3c581817924e211ec26c86bb061a4f8c9ad81910dc2154453f885901721fdc716922f1c391e2605880010e5204843abc75715ca21c44098b2f14b205e49dc878911e92cbe000872902420a745814b0582f20d440cc4b0394b22394473828324e12b968618a6c8eaf0d1452c88e50ead0486000872902422a72123c6dd093215e2090c0b1048e0482569d10f072a4e92504c4d9218a203631784a08ebb005c3af4121824200043948a9c82430484000872914b104863ae81208ecf1b548ef475d81620004394875d0ece1dc6351851d0dfe21ac8b287708f1328ac1868ac48ee3465453f475d88fa02c428e80010c4a118c20586490d4614f414e83510ee21bfc82e88710fe21e243c18f330c1e092c9bb842d015a0e2405f84a1094e397c1ec814701e6033422e81130eba1f923c4c86b22ca107e0b2841e8ee31bd4058851d0002189423187290ee21e0c508823f0c0a18249bb80ad017a29fc32091cd01722024741878b0ab2096c1b58e2e8ee305945088a7f048b1474351824501722034405877110ea06a437d836b0bce1e22484c15322e123d68998a8e824300043948a6d00021ca454e80b100021ca409088ed8a4e147460346c986921b9c13f86c90bc643dc37e47fd8ffa22b6303869481770d2405d47fd851e452a3f7d4af0d2919d62f8867506511e5e1a486a30dce290c547827f21fa11ec36485f110a51e4e0208043032913fe28e84fe8f070a349074767869a28aa3abc8e724e118be2d383890b0d16561b292c085070d44515400181621bdc000872c802b09742fa8241288e110a000c0b1002a000455e82830e4215642a8852f0a5a18bc28e859516091b6613e93388c5f0d2435186ff20ee21ac26c916521de42ec62145958a3a30ac62180b909b2399c7c0883524161636781819f1e6d0a0e1418a0a85cf069474142838692090c35182830dfe21ac87783290cea562c0b28873048e1b9c54b87ef2596143c1f988290c8229e2141c24705060d242c687932156180c173886b21de562c0b29131152d0b9e1738ab514f2540428791230172482c54483c70766398a2c6c527048e0d2438f858d10d643bcac58165152e1fbc533458d86921bc460686130b1a1ebc40982e725924b2c46788d30ada10049da92592a0e1844544868103924a14862458d8692562c0b282e70fde4b2a141c3490d460a0c37f81671479) (ReplayFast.packedGroup 6 0x17c62f8867910a620cc5cac87f275d2e4e8aa879f10f91256186827d068e2e2424a85f18be24d5a5c4c87f25dd2e1eab08b2a96e705bc5afd2d72b192bbe31e8aee969753244204b2b81762a9c554899f1521097e12f8aa696530fa427a4b03899a132c24383c095ef08b4137499f8d6e4902433c349154d02ee43380bb16be2bdc5b9873304e62bf418d8b290d3a267c23d84d91afa35e43378ae786aa05e486b466f965a19bc5b8417d8dda2bf418d869d08f6136435d91331af2216c573885104fa2c720bdc17d02f6451257bc8671652100405d8b2b0e66523c139899f09b22d2c1ad8a4c933f2efc4cf89a116f1219e594840116be2cac05d8733291e2bdc26c832504e618ac3788b4b0e421c7c285850f2a0253ec340816502ee1c2c0c58345086a10cc433824d07ce1ebc0e494b910262c0a5a5cad904e23fda57bcb4b064e2bda5bcc35524e12dce5aa8b2896bf02ecab0873296b305e495f4b558802523a5a1c07d22f92cc628586870e452cae05d8aa296531c3405d80b0964314748fb91cc9187169c7b24867ab164bcc56746d9a4ba4422122c47b0d76091233ac67510a102ee39280bb154d10c62e4866681771894433840101762934218817921b24f8c4618721279902ee4338401291e1b9c05d8349164230342f0869d1506287c58f847b0d761b62590c86701761004a47887110262c7e54185978b2e287a433c0bb0d3a219c12f872526f61bfa433ca910a3a21ac8b287b1a32a29ca12fc34d143d094e5df8597165902ee05d8b21163e094c526825f0d3a0d2437f8167146d094e05d8b21149a097c1298a3684bf0d2405d8401291e09cc3228a0504862ca40b2920b2b161ec4419878b10ee474c60685df04be1c8454184d914e602e4740425f85161b3c37890ab10ce14140f892cf04be02e46184b298c4a1004a4782730c8a1bc49f191790e4218445418a7309b202e492e8e66964305e495f872127c5091640987f909b20912218c077008e01040389443086102ee392937b017509161229132817702ec548441f90261fc434e84a30dc20c44089424586064e0c25840bb963e1a74590824501762932122ca0506a2107c97c880b02ca21d437f824514e52c8658f86250c8a1a745028a3714e6473405c86411012201c40591eb0f16204c43a8445299a1bec2d385e7252e199a58fc725154d2c2e5858a90883f0d4420f92f896171c9455381d914c12c067348f0503463e0a2f1c11b0bc52bfe1f383a695cb150c8024ad984ce28122f1c3032225140628a91fb2059095e28a91fb258d04465d98a608163000439985e30c56109405881110d5a4ff41aa8aa304ae2a5c18684df15b104460888aa309be140454b8f2b14a52b2655685ab1569095e26f82568a03137c1aa92f902ca3a8c54b425796b23cac59841118c561094088825709be18ac212850117ae216c34e8a3d152e2ab435e827b0ace549212bc4df0d3a2d645908a8f10b645348168b428223140434e8c5516c231cc5ca86eb08fa159c35e827b0cde302426c8859188e533490986cd0b4e31d4323859f03e252ea058c7330c56109405886ad27fa0d54564811104ae0c34a6584df1e56280a088c111061a137c5258ad98a2a2b92564c7330c56109450f830d15921ccc05893fd06aa2932566c10b296205fa337d0c3151d095e85d8a1c82232cac3ce8b2881631ccc315842501620444337825721762d5418694cb16011e7622793c92059095e39980b1022219bc26f862b084a16dc85d8acd061a0d1c13e879d04ad2b363158425143919be566866f0a2a2a4a337c271149e19bc5034acd89be18ac212869d0b6e1854566830d0dca095c4308515102a2fbc5014acd8c561094566851514392b36315842504e228544fb866f86b6099c7fc41118e6618ac212811118a219bc5a941118e6602c4088873d061a2b26a658a0484af095ca0d875729da429a39ec62b084a287a36bd58d16810446315842502222a7c337c69d0b6e0c3433788610dca18ac2128a050b6e099c31a9543093253dca0d94ed22e64042337c615102a2fbc50241118dd62cb45af835529a2159c30a8acf047e099c31a873d168102c6399862b084a0c6c058811109be42ec3378b89163616dc1a3827d061a1e7412b466f95261a74547886123760c242db8d6b271e125c12bc66f2079044657e8a37022211f454841118d3a35ac0888b5e81631ccc34e825709be1b5c315842501622e2456c8b1b0b6e185418686e5108f4eac5f740b186122a3c4308865102a1f1442380b11602099c6ab40b18162280a423cb55159a16dc42346d78e6618ac212831b15fe145426f8ac9061a40f436b8a389593145426f8b1f159216dc30a8e6295ff145461546d78b6e19be82194c107e24e5a12bc62b084a095c6288b53170e02c457f42578c56109434e86eb08fa19bc36b83550e1619ec12b46d78d3a2cb45e78b7129c609ec2b386bd2a4d095e12b8a37299a218442c881516f23004604425795fa169c2db85af0dae2e4c5858b5f18e209ec13386350c8e167c0f894bb0be2095a337cafd16e60d54385867b0cdd2dce5968bcf16e22dcc2b390c398122162337cafd0cde1b944308859102a2de46008c091726211c56d4c098d7a4e6a600c5670bc22fbc5854b79959e2d7c423c61517dd19be2d385b70b5e2e4c5af8c710d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc12193548c5f18bc8624b1d890a4c12577c63f16392b6e0c1843284a7094c43448398c820fd441c46d98de636fc36c8e7e8b0f18842c34ad38d260a5c2028512940b5404a82850a918305dc2038512917f16ac3f045998c6e166227fd14d0e7249d427f47898e6a21c23aec5b718e11cd635d84d908f61fe440984af247e431233ac34b169519be0f395332a6d04460888b38894f149c8f74297852a0a5a20fc87f103d094e301948e82fb4e741d383e70ccd04465b08449168102ee36686948017002c08880bb06ae0d54595400b80162aa205dc00b02220d1405d869d14c22a9c30f8aa90d6e2bbc9e8400b8016094c0bc811106aa0d440be80bb0d3a29845538b1f0a4e48648f743eb808e010c759417d848a094a0b3c0b91ccd002e08882530d3a002c0b3831b15fa0fac139817d177e11ec26c8d7d1af219ba0bec00b02ce094c088817d07d70d64a478603240e21a20b3c00b02220d5c0b3438d9c3a0faa005c111068a1a74005838d149a2a0c50f847b0d7609f433a885b163d0e36005811101761a741ab8a61154e2a0c29391ef08f6136443887f1102612848628389072a169c54f86b10b0e1884399432d8eba1c8a005c6cf0222094c37984850a62002c1ac850b0c06181c43487070d2a0a5417884cd09a601641f1950700e613d2005c253090a1b3c08883450de602ec34e829d06ae4b3c5268a61154e230445f8a05153e090c293861f23de0e54439887110d621dc8dd87d90fe243bc3e292c5221e0cb41948ad306de0dc410f85bd02d619dc06a81b10e6a129c3a0800b0719091629891188223094c0888245083e2b6c341873c883f0914088825302f243743909566848b09140888253083e097c1468179067a0d941298111083e05e412f87830c1e2c3c12280bb0d3a1e22587c4850a62144a20fc72f048a02ec34e841f0f1329845538a371506149c8f783090f11107e088825302f2091424285310a26183c3c1831b15fa406a122c24502220a4c129841f15b72a84340873c954305e41a087978c1e1442122c0bb0d3a29845538a050a4e47bc43590b7048a2aa41c5c6b71811091634e80bb14c22a9c29391ef10e2204c088825306b61b3c1c58a83048a2c7a20fc17925f10e2e1ad841e82232934088849507161c345968a1e8b2f011402182ca82230e2c2cb8aa90f2e293405d8347143e1abc9fe870b0222188c551479781762a845d3872527fa1e5a550c725140a28dc551830904fe4782461c70b0bfa523a0bec27302fa2a0a2cbc38b155202ec5308597149a0d1c5028a1f0d5e4ff43858a9f0c460e54551863515b2550a2cbca4d04a6165c1398a8309b21c9413888c31545165e50284850e4a09c4551832715b2287c6ad859691872b647f645978d5e4e521c5c38b02cf230c526859702ce2a9c121869d0a4e47bc43590ef21fa28da0b3c69d161e2b6c293816723dd21a636693c68ebb1914399441f8a621ccc32290aa8717230c34e872f07162a9c29391ef10d643bc5268a1f26c228121c5c597178e2a84526829d0d3a2a9c46088bf150628148f7847b09b21aec438886b10d21fc48778287050a1284ac5841f071605ac3ae4aa18d9e2ecc5e385970e66293436782530de612149678531154e1a748f7887310e221ac8dd87f1102643bc5698a9f221e484c2d38aa1266a406a569d1bb0d3a2a7c5028ad3048619dc1944bb38b2e094c39986450e4614c41398bb320992f1e2938aa6972b046c266425384a62a4435b925111852dc6ab58f5896a71c349614b2d8d5e1cf258ec70f161721f48a6882e8e6b0a1c14287350ee6075a39ec7310c461c2a27ec16f25ae13f2129caa90e7a094a461c0bb14c1219e405882e8e7b1c9405845f195b22a8a129c2530e5d165e4338a4c84a71ccc58580bb979e02ec573873c817702ec3988253118602ec2cb8bcf146e09ec55483450c561c2c9fe867b15222e4c54f85f11541230e5eb8a1e8e7b02ec554873d092a293239ec0bb17ae2f3c554873d165917c62b388c284a7094c5e783550b2e2f5c57e831b01760d9480a42538b2e2f5c57e831b01761a745ca86b7163a17c424a827b178e094c5c98bd10da209ec35b86e90e62230cac385e910fe1c3a2f8cb2d16a609fc23e85f0963b2f5c2cb8b1d092a2dc262ac63d0e1d230e23e83090d6e1ba434e95252976216c0f888c3299917c637485f098a355843974c4784fe0d24618d4c729d1094e35b8253185750ec42c46758dda433433a4c098c7e1c3a600c86b216e4fe236bc6d31ec9165e36b8bd70b2e2e525ebd561179d165e54186b70e2621fc4098596979f02ec3974bb389b22a0a5c3c40129292bbe31f8aee959f16dc9c784990db91b5e05d86d7090a2aa486c8acf0dae121405d8aa921b255840bc8b2b949a125450f4acf82f205945538a4d0f630d243d646d7972a2cac35b8b870dae0d54315870b0cfe02ec39886811522287c389887d229a1ec435b830d0d3a0d549fe8a910e2621fc40986df0b4e1b8423e86e90daa126c24c8acf153e484c5508643266a167429b93f5205d2b3e1aa93fd0dde43749f58acf02e207b404a8e9f19be3ae415088528e7b125439e46d7970e2e5436b8a4c959f40946b8849b10a63abc13c911d05f51b5e35b849516a62b3c31f870f10fa453436b4b9581762aa224ac6b70dd2125233cc7af1729) (ReplayFast.packedGroup 6 0x2e40f8884a8db31b643588ab297531a045d44bb780a2013c2cc4ba9a4de298a36cc70d23ce000400586d9036a1c34000918300151b6638680010016137c8f38523240e1c34000800b09be479c29186af0e6619148f886b10d2e482490a921b0a622edc13980b924621b645d4521b8016479c358868124b22ea425388730fbe4a3c5db521596b21c84907c6830d020d440bc83410c1e144a904c6b11525481e1a4922d269147ae8f590d8a3f7148c8a59170a3ef12f413951f18d62281a5c5cb8b1039178e34b867b0ff2204c25885e30dc147ae0b28854a3cf1abc3588ab0959f220443f91bb10262b3a3dbc6b7267d1de63bc87b6a3c31c3400051d98b5e16a46415085872a4212567c6b7159d47460da926aa39b40b48b28817237b14548dc50e7836a439a8d5c2671091469e85c92eea34b03a413b518d861a1a7c36f518b89b642fa8bfc447237945a63609138a21f09ec3558850a2171c54884c85f10f907360e682fca1bb18c438a50c988022c3a7f9c22d1de307341054e1d842e50826dec3e9008e014c06f919a837f06fca234c078d3e1e6c409934b2a9644c25f6c6250cce118c397498393062ec6000872e930700044c1800b22e2218c39d85211de1260e4c18ae78002002a4c1c11d22e2216c8a68ae71762260c4c28b79180e40b45f64ae7a2e2218c39d84df023a46e428a8a9d15ce29626ccc1650f05316662c942a87ff0d241ff4d978d322a3c42d83ffa19a1ce487e85e70df90e661ff839895430d5455047a78c521e9a6abc6f3221110c6310843098e31bcc63845998d7e1662253c6a3094d337e353910e97eb0a54a81429f8d3e0a7a5ebcafb16220ecc57a4b8b8fbe4a3a5a6c6870a152d261f6846e95af1b2c7f9452d8a5a4962497cc450a362fe21bdd1e506f520ae3f888131055230e1c0948e85bb0b7492f48658c4e3872410c6af06ae230a326c3950c9920369fa859c8f4301e423747498b562d049c6917685bb16ac16e464d888e529224bc615090316dc89793ab0c66113c326447f9f02068c73342dda43245da16cc82122ed07d6ab081e682d720348bb411d823a09fc35e816b19be002c8b88b8b06920c245eb411d823a125c16781f50c8a1d2443441f599be002c5c58349169a2a6c0b5c11d0e4a125a08eccdf0e5e125c311830904fe1af466f800b22e221643d082d705b20b7443287c510c61cec3b58b8b068e0d1426f869d0be61bb49fe842516ce24bc2b38795090211fc5a481b51aae047456b854d21fe099413181f5089a05ac8644497892e337c3994bf184860ca25ebc8590f42442a424c61922d1209e0da854c892f337c0058b8b068a4ff42f991711b320d1c5fa885b09be1a7435e827f0dda125c254847b04e621446cb85671b7a1c842908bd714c5125e66f800b17160d149fe85f3061245c44308d99068e2fd413f86bd10b21e8416b81f105b2046c8dd84df0d3a0b3c41387210a6209cc83b90231b2e148424b831b10924e3cab08bf0904f4ff45eb90dd14de2a24542882714b94376a8084850d9a094c26684d30e3e0f8c1e084f5272e167a6ccc345068e02c45facbf50e79337e2f9800097eb1abc5154b8b86122e2c8b84b4da2e2216c866914d0a2a45fa424cbf52ac22d322f9d18b10fe1e9413f86bd06120b5c0f888491026437434e8495299a169c9fe85f30cf61abc5108cdf0b563d9451145f39092437443f881322e2002c9fe869d10fa1af413f8325059e004c39585f31b32159ca849525152d366634e870d14c62a4ca92851b06c236622f9c84910fe204c8b8800b21ba1c2c2fe872b27fa0c24899869d10fa433444287c50f4a448c2f98a8529ea2a2266fca252a122882618c52b090a337c38542ad868e0ab2424c849069230c2889c5a71dd9212688986bd0d3a2122889d11310fe1e9435e827f0612442e88582d8a2272a6c8be887d219a002c9dc8165222545f6386853d0e5d45c626f869d151d457e2228666a2a3148453544318c8610c28a5c85b2492216216ec04f009a0b7230ec5670c3a1bb431f8243105144c634f94a2a25f1a6c9de4be3889e11545f14b3588aa2cd2889d12f141d442e0928a8ca19f0f743a2487ba3ce433c43d50f786120b62618c6bd0d3230c2879c5af109d43761a2950d04fe1af418486790f4a0b643dd8371033e4a24419888525dd435e26f800aa18703643a0502f8c7e40ba618c27f1861429e20f8a8ca05f18f457a5011857a0672802c0fd2a91172e32185a08777172c3688643077616727f6d20b22bd398e055840308650e6e3149147073600d26bec6d1099920fe2d7883e8267053c099439b873610b2415c69d105535ae05c92ba9ab70c1c971438d8c421ac41c645e988fa17a2638c56f18e1337e33d84cc959f1a745674b61820a04da2f4c51d16c217842f49252974f1a741ca8ba6883f4bec3fc841e98eb18c491e48f5826e13ac47a4c738c861cd21ccc461073210b2638c48525612f5e200801317a31a042854bcf87c211ba5e3c437026d2efe9ad94b308652ece3189260835b14c40d64ba78b6e4ecc9c74b418d3a4822424c27f0dda11f40b78b410a0617d42f790f310912d86373885110a621f45a5c871248d2d0613f816f2a4128263578353257920ae23d8a08856320ac1584b398c862cae36987348c5f136423d869d0fe2204c31784a4963f)) (q (ReplayFast.packedGroup 6 0x1d040d981a69073190c776859d03e220e256fc6810f2e07f436c861b0c3a1f6400586b70e1a1a5c1b18b07256e1c4c293887f15be2ba49da8ae0960f1c341b181fd0db2186c30e87d900161adc34b8c09256e21fc2938ae913722e8c5d0852b1fda4ee24dcd3b5149120365d593b517811e5e0bc87970f0518760fe86b70db22c1c4dc8b0703fa17cc19287d900161c3436c86b10d5e19ec5c4880f102618741b0887b171e20345c284d9218a25f42d58a3d18e62e6a406d3b50a562dec1ca8cdf16821cb483585a71736190c406461d8e1a0c941b181fd0d6e2c345c48ae903fa1a0435786d90fb2002c583861d21ca283a30ec6b7241a1c3c4408165153643649dc851117f2187457d4b0d8d5e40ba30ec3f30c392c1e1a486970d5e1b640fe8b070fb2002c33d86b725de220443f91bb10262c342d385ab1572190c7b2859d03e2283c1d494c314f92c3666f90c514d62a349da8a9b16e629f2583d4f5157d2ba60fe84d908f6178a4f4c34913734ad48e949b583fa1adc36c86970c364ada4bec6b727f24c3c89749798e1a1cba41cc3a929851f66357917c8c9b1adc5288bdf0c86167c2ce81f107522b8ca618bba85ab4bbc0fed14105aa07f436c861b141a53949be44398c364df216ac6d922820b5421c887d0e72114628e925e88730df40fe441d8a3a42f440592de86fb458c4f442d5953207f416a837d22821b645dc916310fa1ce498f91d286fb45040fe837d083a129c4358b0d216e4b4a20ed1410a4e1b648a0925f10d642dc21c920e86fb49944bd897f084107f60fe8ac485ab07f436c91410c361a5c1a4841d06fa0b54636444d8e2a1c4c2f6933686fb45041a486d923a6113443590b70a3a0df2226d1410db20d248e9886b21de42dc30d8697069211342f68714889b1c44194863d0cee13f461644398a5645bc8b18c24883b45041a481fd0db2474c43590b7083a2c5c8b18af2883b450436c834923a621ac87781fd0c361b9c2b386970d02090c8bd958b02ca436460e8839188107f636c914118762ba40fe834923a621ac58690ef15d230ec0fe86d92282319c62b83490c361b9c2b386810486562c0b290d9181620e461941fda2821b64574834923a621cc3ec8c670c36148c20e81fd1806193461641fda2821b645748c67083a26d44dc81fd0c8a0a7434b8625185a0d248e988770f8a06d41b88373044a098429188750e7621ac87788732376152c8f38445089a114427086670e821d1c2d387750f52542c189883d21f91076574914106921b648e9886b21de07f414e8697160e10e41a491d310ee1f140da837106e60894130852310ea1cec43987d92376191430d90c9161e17f420e897912fa2fa42a591e7088a113422884e10cce1d043a385a70eea1ea4a85883d29d60c4a20ec3f30bfa186c1ca8703083a169c8af4b0795d245041a486d923a606d443a873b0a464bdc43987d910d6186c3408b0702ca43645fb864d18492c1e877958b15f12ba653d8c3b154a319c36c91410c36148c92f887310ea1f6439d864d15d22f2c5d68681036a4bdc9294ae98db2450430d852324be21cc3ec864d10ea1cec435876b18ce2ba45838523036a4bdc05c81a902ca2a648648a8a960f1a0433d8c03036a4bdc05c854917ee06ac26a853117292ba657481fd0c4a450436c852324be21d439d8c670c8a06d497b8b070d0219fc57c8531215e21a2633ca7b228230ec36c861b0d2e48fc5524c3b8e5207f20b3c16726023e025eec07d26dd279e23d89e697ab220496949e789ae1282421c8430f8342dc8b141fd8d5e1f040fe8c7913ce491c36c8c3f089e18548b18881102a2ef458a4bc389ae313a3e0c7c103fa1b644f386150d022f0c9be84a723a6302c86c817906922f525e1d24713ce2d7e31892388f8307f44f386d90c2a2d7c3578c6b18ae4df443590b70f8107f65af81fd15311f065af924706fb4b4c58341fda48e279c36c9141187607f48e9886b216e1b6435892d306f907f636c8bdd0f8230ec34081fd02f20d245e147c18c2a149c1ca87c1094d0df657c93b50a56448c574837d0a4e0e548434bc397864ed45d641fda1b207f261dcbdd0c621b6430a86970d82450c9e8887d0e72129c61d897b12fe10841a48bac98771a0436c86970c2a18c436093d124de4c7a5eec9e910fa1ce436c86af187e265c4ca91d308420d245dc49e9a5a62bca4f3cc3b13ce21ac85b926a93cf2d7c63389e913ce1abc64586d923a610841a48bdca4d7458c9234d998d8249025afd2470db21abc34b8d9924d605bc5af8c3e9b33491c36c86af0d2e36649358be09b331ba42b3926b191630fc30a863322c60fec440887d1052453411f8d992a9d49ae30d8b2110be30ec43e90dca4a7494c5e152658d0249ba929c53124b14926227937d10da437a8a0c6af15851f068a087c0a48f1abc91747038a4e337c8db8702a47f11f428a93ca8db31ac436c8aaea47b1b0c920522f80021cca8c0c3492b164604606522b87fe0d243de91c8a4370f9411b85dca4131474549520786921bfa8f8c61726f947ae43a873b09be148c8dc51e7836a0d249324ba98a62483a404c8090fbe4aea36ccba923ce1b6435b91f1181221f439c84a7219a1ac43409241149e2a4c8f58a629753479c36c86b723e2302443e8739094e1ac45d49241152513fe28e84fe9097) (ReplayFast.packedGroup 6 0x47323e9c1fd09be47345c481fd0db20a7434b8b7308b3145426f847d0fe212841c984a310261fdc30d84512306217c4358143103221148b291f3258e13ec06b80f30bd6044c3af87d308b216dc327836d0dc92dce0fe84df0d5e2dcc7514b898a2a1b64357880710e240b4963843916e705940b792bf17752d4e1a48d96962f099c31a93ac8edb06d43b6477d8952136c1398e810efa20d49058f17033e3d023b6c16f07f643fc3b6914d219a18e6281867721e9187635d83b30c721872586c0d90b612c1e7c188618e423e82404c6bb21f10b4605c880923290a261f283c0802f005c168828885bb1ae429182dc905b337c8dd886109be14848bb867110592bd60e4824c95d3435c8e64ae18c362c824f5c62508c626d24f4d0d7237926d6200842c925f1894216456b8ad6337a051c751014523b6307842c917f10e490c917090af07f40da800a90a71aec911480d81ee1abc5d847fb81ee29b40b3c0f703fa2b9c0b387f58a4607f426f86d90fb348b421c416781ee07f435780010016435c0b381b50e422bac5f580b90f731df4a299283018238c23becf9d26023a020b3c1fd0d5e03dc3be8baf0002002c86b81671e5630120b3c6af03fa03dc00090d70016191c4348beb04e606d40b38aea8efb03dc00086af03fa1df407b8c1f0fb21fd486b800b180a1a5c3fd81b50f72095a3fdc35b18522dea3fac6af0efa03dc90a8c1e8fb31a043cb80f70d5e1df43fa8c1e8efb03dc35786810efa1f6456f87f5a3c22fea3ecc79711d91df636c80f703fa497c43a873b00021df23dcc165257d1df60058773a1ae46e23a5c7971741069e0d391548d8f1364326c395094e1fd4936461d8b564ec22bed57d0ad746dc25344e386922ed2248cb9b18e62e1216dd16524850b56816847318a9069e3638b4081f31adc4f440f781f2069c16a887d229a465407b82478d5e29f20d3c247034e0b52123c2d505b603dc357824716110b6e56f864901ee18740fe86b70db21abc33d8bcd0c9a2ebc2718712848f21fc07b81fd0fb2002c35b86d90d5e19ec54d82470b4e16ac55c8c73151a20e453e424790fe204c44091bb19be431453593b51519069e35786d903fa1f6400580f7034e1874a8b82da834f21fc409888123762c4c58485b72afa431457593b515f503e607b86d903fa0a043578abf01ee07f435b80f9161a1c3a07cc7fb034e0b3c07b861d0fb207f435b86d90d5e0a7434b86810cf6220443f887d23761eac8a68797092203e4205851b19be2c2463285a718e624bc41c8c2e81f303dc3fd86810f2e1abc54d847d0d2e0a7436c81fd0fb2187407b81a7059e21fc44091bb0f5621f48a684910ff61e2c00586b70d5e19ec07c85a7048e140c0b2878314d62ae4507823f0bfe118c31f9124848f1abc1fd8a7c81f321f42b3952508fa453443f8813110246ec36e86df048e12642f2857d0a0608840e081d701f215aa248c8130d6e1ba42b385ab117e2d0436e8247092212642f288530afa071498687730efa1d2c3dc80f90a0614a23fdc6af01ee187452b464d81ee187435781fd0fb2002c35b86d90cf64ed45dd8bc50c7a315426c847b0ff621fc6398bda89c722048dd8b4119be169c32641a78db207f414080f70c3a1adc357867b034e146c16d84e316ea207c20f8bbb11022f148dd8b4119be2f6c2d3883915c5138e35781fd0c3a03dc36c8281034e146c16d80f703fa1adc36c86af0d0219ec3cb8b8f103e107c4408c4523762d0466f8c650b4e30bc41c8b0885b72f7c4f589ed084231a20d3c6d903fa0a0407b86af157e069c07b861d0d5e0b6c5d78b7b103e21f48a68b5302ca55ea16dc1a708fa07f407b86b70e1a1abc16d880d16fa31541fd887d229a138a406c6d903fa1a5c35787d9001603dc231881f110221fc40994cd0b56169c3c586250cf620342fa85eb07f62bd48928c38901b0b6c40f887d229a11f438684e38a06059496142db83fa03dc30e86af0d2e2dd440f887f1026533407b861d0d5e207c43e914d10fe1e9444087df03fa1adc36c867b0b4e16ac5ed86431eca16740f88bbb07520c2416d863d2a9e0fec0d2844285032b3c9fc41a781ee07f43ec800b0d5e2a6c5358a41276a429a07bc61d03fa1f6400586b70e1a1ba436c8567053a1a5c340861b248203dc0d389b50a4e1c4c440887f110a2b3c8dd88130f8a091c2d385bd0b7e215c94a830909c61364248849910a615fc140803d03ae1dd44068ae115d21e5c3578a951176190c3a08bed03664bc2574c797152d2b8652f8adf8d021e5a406c6b10cf6292c5288361101a190c4dc859d17464fd4295906a90af28b434087971469069e30d86b715bd03de30e868101ee069c42b81fd0db2186c35b869715bf16ac8aa888110fe46ec4098247256d215e3cb8a50834f03dc0fe86b724821b6430d8697256e1c4c440887f2376204c12385ab152903de34b86d903fa1adc30d92b70a4e2b7c9208a5f0d2e1b640fe86b70c364adc3898881237621fc40982470b4e21f439c91d3068a2b3c56f82cf24821f6400586830cf603dc3708303152e190c3128463239e3d9439a859d1502398c1048857022a551a07bc1fd0db21a5c35b861b256e1c4c44091bb10fe204c12385bf0b7a220c3b7861d0dd2159c14e84e309221264429857f007a07040eb87730eea1d2c00480f701f2))) (q (q (ReplayFast.packedGroup 6 0x33c0a18c588e07186c0a180cf0e063dc2590c103287d2c5e15282a71f6d2c4ea2983ed08e92c461f7864c961f03dc2cb92bc95d70fb48d884f495cf002c5524ae3a24e4d22570c03304120f0256fc6b70a2a1a7486b82db27a92b7686b86e0852f0a5c86d4adba1423a0c21e909695af42347eb85930bb6428a55fc6cd090a201a4c8c06f00d613b2485c52312b522fe31e93f6915b191c365800290c701ac03784f090af068c7c88847887a3e5a415c43d1c2107f613381fd1779203636191c28e931ae43a4480780aa016426947fd9326264401a47fb8daa0a5434a47f581f64a823f9c05928ed1fbe0a992ea8fb3415c75f849d20c11f4e369824684bb06d4871425584ba17b412a45e38c7e178a3dccbf50b02167a3cbc0bf23fe4a6a3bec1a11cd51d2e8aa88310fc119e63cd86788e230f841e146d981ee1bcc30384070fdd144e37988ad0a251ac607b86f3090a14c436687fd161d1abe23e924e8cfb02ac21a464d8ade15b42ec461d81ee0d5c39e45e38e22178c33693528bc71c3c33487108afb185c37e452d81ee4794105822f0589134614c82490685128672d8f7303463be224bc22f265910ae07b82cb058e08d493f43b7812200d21c7c6f32b090dee07b804500860b22196c0f7051a165c9eb42dd81ee4e1c08a934d21c10b6607b8075008a010c039951e85a3078c123d10d0b4a486c2cf41fd88560dca0b3c5c9246a0dec2cf411f8c4220aa07bcb21053a1a5c36c81fd05a203dc40687290016059c28a84d908f61aec8dc81b51036095c26887f10ff2204c0b4811f0942128c99e86dd071e0e4c08985ab076d059e28a84d923d103de07b832d048e07f416884d90d761b64357869702ce125c30d864d17ca16ac16e86dd0016216c16c873906921bf224bcc3917d616ac9d98b4082cf07f416884d90d76203436c86af0cf6191c0b38ba70c9a30f4394800b0a421fca123c1fd101a1a04296800b05a2136436c87d9048d0b660fe82d109b21aec40686d90d5e1a5c3948497174e193416c44978d021d2a196ca7101ef1b640fe82d101ee0cb43fa44598692292a196c4d90fb103de0fe82d10d5e03dc22c800b065a125a248cebd093e4152196c2d103fa002c34b86d909b2187435786810cf615f4248881b22fe0cb420088570bc6142a248c47b09521fe495384908bc720340fe800b05a212a4139872109b219f47c0457d83fa002c0da857d05a207f400584a904e61a5c36c84d90c3a11ec35d880d0d621a043be87210bc6206c8bf854d065a111431284010a2210b45df93f51c5a10f47c7477d8afa203416881fd0016136423d86bb0cfa206c39085e28cfb0b4434b86d903fa136430e868122fe153419684450c4a100456d90d88afb0b440fe800b0d2e1b6426c861d0d5e1a0433d877d01722c44639881b22fe49641964497895214cc58480b90ef91166406872901ef07f407b8ae70db207f416884d90d761abc24b8abe865b1abc3fd8c1885b3321c30e8c3c85a31b640fe87d30016242c0fe82d1023a0c943e990d7001615f422c880d0d5e19ec1ae81b506590b4622c82d10d5e20342be87d316ea07f486b800b036a0b6433e920f171d19f6357845903fa1f4c00590d705a206d42808b7c865b0cb416ccb7d0a6214045c742d18db207f443187d300160b6486b857d08b22034357879705a22e7433e863b239a2f3231dc64506ba21a216cc6bd0b560b6431d42d1848e07f43e990d7001615f4431880d0d5e1a5c3dc8ba90d7a2a6c28a919505a2201c1d48813243e2b5a3dcc0b9036a1ee4280853118c91e5e0fe86bd0fa6435c43186d90c2a16dc423912e8cfb1abc5dd463586122b7a2bec1fd0c6a20342be867d0db21ca445f463588b228ca2bec45903fa18d42be8add170118d63cb857d8db207f433e857d10c618d42db8459101a1a5c340951104ce2ddc89f851d0a462e245bf47978cfa1b6434b86810f2e308c5708c4295bf18542db8b1695bb04745e0486381ee000443148bf917e002a431caeb16e6116440681fd0d5e1a5c56e8b13023a1ca4571800b21ae2a3c431873b15be46f45844b85972a2e125cecb9d023a2f7a5cac11d17892e26296800a96e71924590c0f7248d2bae0fe86d90016242e86b87d88fef013c70e445983fa11643fac00b0fa703dc000467d8d5e2a3222cc1fd0d5e14f426f84590fa619f413987f515f606d46138f8101724c043fb47d98a461f6233ec53d0d5e1ccc48587f5101a07f426f853d0db21abc33f867d0c8a21a45848c2f18ca06d405c86b90fee1d2492e80c3180a026ca55490b8fea20340fe84df0a7a1abc3238869161230bc05c81b50fee030406e94531f011fde73392831c4d1f4e36c81fd0fa647ac21c47d388b21f4c29e86af0e66203439081fd09be1b643588681036a1ee405c8afb16121fdc9419259035a2bac9fa90848fef1abc05c890b016a012c0da8649101a1c840fe84df0a7a1b647ce87f70cbe19941f69105220613d42de85bf027216c23fbc1b501721abc3408f99088e496457547d388b2203439087d30d5e1a04617925917d51f4e29e86af101a1c8438f81b503fa1b6435886970d0219ec1ca882d0b4e16ac61c8c2715ae167c9fa82f3099a4a0c7c64459901a07f436c86af053a1a5c3e987f70c361144590845910e11fde1ad84df0fee3cac5dd47f789be) (ReplayFast.packedGroup 6 0x19fc1638b410eb52db65a081831a492d060508d7516470db46b087758cca09c22ebc56d0ade085411482251b52358433183ef0bad02863ba80a11b4a126ca1a8da28eeb02842ad8c2c8eb7061469243ad81a250a21c1d35b0ee9028601d83831a9a013c3c0875b1ac208640508d2502862c8c1278cbd26b62db405083831a9a1d6c6b08219009e0eb401d8b4096db1d6c6b083831a9a00ec02787810432028469281431646093c9058cbc9647368460e83ad0b611dd60d08cbc8403105c05440a184021e043a686070bf6028464f8183174636942169179093632145fd40a18142321c054475b84021dd41c18d4d0eb62c8c6928b8118d234f2591cc7f197a364c5b681a119e655cc686475b98fe32f43ad818b1a1a06440d08d248eb715cc2b694db1a7a08043ad8d8b0552323c0488d0d01e6044c0a18b22991f181c2fd842d2aed321e5f58da498ff037ca774c798ada15cc0f44c6998d250cc6c54c69993e08043c0874d030a34346d28beb28bd1e066348da0875b0f243c0420184020e0e117914e84030e0c64f80411a9a0804679813b075a00ec0278c790e82043c347869116da358406a80cb1a4a32f4029808f0306470263cc56f0ae20f243c08b111b520f441e08d9e98cf0f2434286910d1615bc33f8c671b450e0e6a6820119e604ec1d6804f00761a14348868b0ade19fc63c8383010205840ae8da31a4a033c3a08c67879e503c6334c7980fa03143a0878101c203ac66b47818ada15bc63f43839a9a0804679813b075a013c01d83831ac231e46d3438384022db4679420184021e046b042018402031406880cb18e508066a682191b2608046a6804f007615b42b78c870e820f241c14c878c12051c6d1912d06ba1e0c18d4c7f857e351260ec56d0ade192432585d31b511e060a9953b040308041728d928ecb131c1e343ad843208746b08c7f1b510e0e60e82bf1b5108061678d4d009e1e043b2803b0d0a1a44345856f0cfe33cc09d80f1024e12a45b68d610432369c65d8c7900fa031464783830e8232f46cf824f075a080263ccc8718f2335e65e81a31a4932ee09d80f1024e12a434286910d1615bc33f808102c20e0c6d193451b3d323e34286910d1615bc33f807d018a03841c18c8f0e81321e63c8d25033e47fc6864c798376154c2ab8da31b420f648614b6d96da435465e4b6d83462c8e6928da702ba03a42ac81ba847703a411d82cf05a633cc6c9815103760d943948270847708ec63f8c871b521b6c5b68da2847728fc0f88b8104762c8c6d4942501d2086c181804f0d0a1a4417e81bb183a15846d08c7906261ea46348746964734f418186910cfe055c0a88ce105924d641538b22847703a411d866104e9323e6d083cd1b3d30761e48c1d07a22f065e08d9e991703c48f14c79853a4d4469e82a718f1321e63f8da90db632162af8da298ff15b42b7943098f30a8c670818f1b1531ce65e9313193d31a60698c9f18d2033465e4c698c0e17ec21680da98cf0e0c6cf4c618d521a945584c598192035465b4c3b8b5616a455e40fd81fa2ec60cf81a11955159666d836d19b10a0e2b28283148508b62b78573045a083a5b6c15f2309253e4a78d1c9577260c5b640fd99de06946574097808615cc2b8809701fa00d23d9c16f0a321eca141c2831421278e2b785730462083a4a7d4091a310a0e2b2856f0ae6084c141835f1a9607e455d4283850607e42b78aba85071a44304894f068215bc2b9856504262ec46a483050505253e2b785730aca084c61d85650ade253c0fc89e3294d315e66b8cea9887310c6d54c419882349a622cc4507ba0f6c6da4c45a65e3712621cdbb0b263542620cd190b2634ca61ec40b074930ee1b28d4a9867186c350949324bd30be6178ce7093e36fa617c49d093233a2616cda30936369260ec3d707ba368a0edcd3d03b635325d8cc1d176130a62b7857327dd308e2b78571078130762b285fb084a0c6a605cd41093a33525fccc9f194612746474bed8e5e2f662fd867f0e152efe2ad84f4929f253c4f281f912212eae5d38d32974318243488baa8acb2e845d8872b177e2f642b28b6787e2530403f864c8acb2efc5ec8ba10cbe2ec42b6857128d62e845b3872b15ce2efc30385fb0cfe1c2c212842d281a0d5498d941717da06148bc8bf90aca36925fccbf91b4212646da4bf9a63614fc2b28da297db500c5fc8d2897b32e845d8872b15ce23944738dc9173a145454e4b67977e2ec45d086070ada17ec39586610cca2b9c5628ab30d3620b426f8a6d1b8a536421646b987e22fb22b2c565072a29b22b2c5650ada15bc63f8c8518c22f645b386b90dd611f413e933922ed2fe634286910a7e34ac69883f10c9a01fc11884f3097a0bf2588c23d16212fb611d864c97d7327c20b8da096ef2ddca054bdf87e219325edc22d229d2f2e6578cb906d232ea5e2c55d27152f062b7857109820f0a5dfcbbf0ada2aca5dfc56f158a16ac55d4bb587ce502a5d6d1c723a52eaea538340975315bc2b983f726b12e9ea088d168cfb181c2fd867c973b15cc2b88b9c974717ec33f81910e150a262b7857105112e860008730973b4fec8bc4b95a80a34ca5c4cd591a3e34741b38d1a970315b42b994da96ff34cca1c8d1a96fb350c2bb8da496ef181c2b685fb0ae20f9c5b9c43307492d066928c9f1a1a)) (q (ReplayFast.packedGroup 6 0x34b4a6c8d2b0ada15c429f8c3d08b9022e694808b01a6324c04791748117138c5ed80df028e025c04593131925022e68c804f1a0234cc69483db1a2e088c01e856d0ae2022c05387410e9a51c41d240a79a02022c68c94d91a560504677852f0816447414e80a6828f34cc69483db19a64d6c64980d30b5a1d6c0a281471a3a36f4695475b89c6345c5ed8d19009e34cc111803d0ada15c43a0874d2402340461e945e8b5b34a49ad8c9301a6334c69983db09c6345c111803d00a6011c30085fb16fe199c46885ad164233bc09d856d0ae230f47b845ad91a2324c6698d0128521d3c3a2814729b234aa2d4cd1d1a661b6c2d444e39a66138c68e8bb529b234ac36d8b810b5318042fd8b7f0cce2af2271c56d0ae64d321dbc23d22210e0e9ad8b76811b00242b7808d22360edca0583e7070615642ec8008876f15bc88d8d27087a1d6a046c0090ada02341db93f51a4d0ede0048bb5001215b42b8946b0f321e04303868f0ada15bc1d68db319c6138c297840b0306144453a8a7700760f6c066804b0b5216b48cf813b028e33d46d68db10aa60eda3c0c56d27ea36aa046c009011a1d6c5da87810f3306342714781976a3394a6c8db5093636da3b2c1510375198e2b6856f0cc51d6e5da8d288cc7198c8cc40a585d230a2046c08d1a5a023405280088eab36fc2568cfa814b111405284e28bb32f74a0540a58d2215b42b9867f032206346c78ce9269e15b42b981ed0bb2350a046c3a9088a0f34004808d014a138c0c1818d19a2175ca0545d9855228622ebc3e909363442271c6070ada17ec2b88b72814b340427180cd088a181c2b685fb0ae210cc64983a10112105c05283e90eaa34ac3f5853f08ad138e02385fb0ae615c433f81db03161c2c271899927f634c469086850d1e1c8429b853b0aa2133a271c5730ae2175c9fd851d09c5175e2b6856f00de01b402b898f0bb23102271c18b1a3e2624a5384e2811b1a3c30381650a2229c428a808c8a5f15b42b883a489cb1c8429b43b7897a14ca046c56d0ae230f40b283cd019a182434885fb0cfe115c3f18799011a0d141a0870b076e0d2452343b78a5205bc5dd408d819a023422b87e30e9a02940d28165088a182434894d9076e0d0468f8d91193633c46c38d8d06c6038c0a881bb093614bca6e8cdc876f181c2b685fb0ae22dcc0c88d2b0936064c66943ad8ada4fd21c1cdb9087a36c2141c15125d5076e02a8103076d002600485d70aa2369a004c0090bae15546d340099b461d6c6928da50bae14f40048ce10ade15c46d0856307b2035c0ed8d0d012e061c65e8c9f17d651f43aa87eb08ae10f41d68d9f0eca33ca0edc75b1a4a0e0c0b285d70eb6158c6928da101ae368c1ec814b1b4a14f40048ce1193e06645f5808b014a0eb43a7875519e6364c3bb87ff0fd6053c07d911d29ba04bc179872108ba0a7416084a903b60a0c86e8acf09c91d6e2eb85591b4d1c46602816f175d175e0048ce10bae03ec0a787110f02278c0218da5173a1d6a4f1c6850d1e015402c84ce8f031c446d384bd0baf33cc2eb8da500123384303868f03021444079476394d6148c53040f38c0e17ec33f80f28eb7010c2fd9145023219f42128bfa8eb3314c63b851518c908ee11d8aa48e23002467094dd19e61c448bc81810bad1c460048ce11b4a181c2fd867f0e223494079c18d031e03ca388c00919c253741d68cf28baf0eb469240f3886a03ca1e1c05325550eb60048ce1033e068c6868097197908ee2b6856f2829088607d9144824f197c2e940f38e162fea04bc053012d02862b785710e21002600480a11aea08941108d61170234f2004c23b014235d40a2800919e603c409381130f0203ca093c0a11aea15b42b9829d168103ce078804d1b4202846ba8145007615bc2b887590ebe1d8c3a383c91a8a0f346cf83c30952049c16782d313c63532004c23b1b4202846ba8145007601541d685d70ebe1d6c0048cbd00961d043a680f31a7a0a9ca2481131a1a03bc59183b78ae615c402083b681e708ec6d0875b00760eb40508d75028a002465e804b0e821d342eb875f00aa15cc2b88045185a0a7408980ef01e600d468680911647327c643947c8013175c3af8055014235d40a2856d0ae6002469e8045164234340798113053a07b2004c5d70ebe08ec6d0875b075a02846ba814500760a9c08980090022468a3adc0c5019a034c63945d784761e0411d8da1075a02846ba814500761d1c0278d4d0bae020c8a745d7807608ec6d083ad014235d40a2874700a2308c6cf43ad87920f641e68bc11b4508ee0508d75028a043c01d86910cfe175c3ad8d0d01e608ec14e82c902262e043af8d61075a32f402580cb0e8e0db469280eb0ac206ec0af815118cd0eb6050810f0d2219fc11d82c9170235846ba856d0ae603841b68d250ac206ec03f81e8847702846ba823b1646349211dc0a11aea051407583ad047635341168ba902a22db62b081ba875b1d6c68680f3014235d40a28b6d02261d7c3a88d61183a0eb464f4c1d9ac202846ba8191183930b62b6857303d930761b38d8a96db02846ba856d0ae62d0615381ed1a791d6e0508d75168234943ad82a5030a362a3adc0a1021e181c34885fb0ae615c433f8b6d0eb60b2444c889527f6369421a8a1d0a36285a3adc56d0ae607b40508691021e) (q (ReplayFast.packedGroup 6 0x1a440c3860903260d0468f85fb0cfe1c2c2b78bdb00be0eb4620811514a22d8c1a58c7c811f01740308187011606340c9868f0c0e144469680091a36036469484991a5617ec33f870b1a5a154c9bd406180ba022c00480610306334c24f8d2c80c30174045868f0d22043402f80610d1e1a4408680a100ba01040628607174614440ff80cd0196023c2ae83ed045a0b341da83c3034a344a1e1c009071215bc3ac8bfb0cfa451402c8c57093e0022116c1a51a0907fe004805f1952127c66340a1985e0022047c1a51a1d018607e8d0080bf01042b985710785017604780d107be01746b38009093235a202ec52f07be115c05084e30116031400483890ada15bc16685d900ba0b3c116800f19de34ac6998c411a4e12b46248b81174d01765ed85d90a5e0b341ef84570142138c045805d00c2017c06280090cc6003c6958d191882349c1bb84ad07721da43ea801103fd198e2ec84e3011603140078cee8bb314bc16683df08ae0284271808b175208b433185d90eb634722eccba9045a0b3433f8457014217ec5c085d9014e063c385475b8ade34ac6998c410db62e62331cba9045a253c331918488af1a143478457099d198e5d4822d059a02040ab940f170202842ec8663001233e424e8cce8cc7198c004856d1816127486b8ceb283a15dc62546639af60b4c6a945d9801215b42b78c0b0cc64cac2ec8dc48cc7002424e90d7283a2e0a297c3df09c6023c069808b018a00246948db50376055c24e8ce487bf14bc04780d3011634a40af84e307bd17662bb8b968a5f0314271936d07da138c04780d10116031468d866508e9138e047808b09c614bc2ae85538a9e34c2297c0d30116157c69444e3811e034c04586850d1e138c26784cd075a156469444e3811e0344045800909c614bc2ec86630aa6126467d4663801215bc6958d670aae0b345ed8cfd1b7e4cac20d8bf28bb300241c485d78c0e17ec21a455381a2022c004856d0ade158468d8d27059a2f6c2568c4117e60e54624452f811e034c6da8009093236da271c56f0ae20f1a22bc3e1281d023e04780090116324c1c48ca709c6115c2a98bf889c700241c4815f17f1115e0458c9307bf03140dd408f994e022c6498157018a002465284992396328a045c08b019e032464691f5283d022e0458799018a4c4a045c573011615bc1fb80c9011e0f7c1d68cbf0012022c1668ccd0ae615b4a6d8cb10aee0314659859308ae08e4332827488af3314666856d0ade32e436d8c7a87bf032404783ad197e002404582cd199a15cc2b694db196215dc02080c50ade0fb41ef8cab076a32cc2c989cf23362ea465c82d3172d0f7e064808f28a2332a1dac057045a466c5d4408f811e45d404543ad8ade15c4a5042cd87de198a110c3770769022e62c935b0115049e2b6856f024d019e32f847480130024a6c806683b715b42b98d4729b634d2077c56d0ade16dc2d789ce811b01541104067801215b42b8946b00122ed4033408b81aa033c64b406781160024a068c4501de31e43ad879911a202346628cb1075a052c01e822300ce1fac66180ef0ada15c4a05807d07be0e94205845d08ae192413b87fe811b022c00480470ada17ec2b98571011a052ca17813d19f203ec02a80351cc60e92046c8d1011606bc3d48563001203bc63c875b0f32023462280470d0a1a3c29781db1a6a088c1138057185234dc5ce940b05d201f41ef8277099e138a0edc00901de31e42eb804b011606bc2b187410e9a068c0ed8d0b19da1c8416682e525860d820edc5d903b655cc64e8d952902366a2ecc00901de31e4348867f19ee33eca408c910316061c165941b2815175e01e85d90bae061c68148d181161d6c0468ccd0a5e34540d18cff2ae636723ffc64b196e10f46b147a981165034573478180a2013c6a747558eaa36ba3adc0090c0e15b42fd8571074a4d6c2194383a3c21cb2046c00901de31e41c1808c81df020ca05408d81de022c3cc8781188a50340d78009011a33346628cb9196208a436d803d075a1d6c5e5818919590eb602883ad197d1d6e40084a929ba2ec2046c0ef01161e643c08c450012181c2b685fb0ae214bc04687a90eb6340c1518d0903262dca3adc0ef0012181c2b685fb0ae21d6a3d4c04b1aee36046c28d071a72088c0c3803d0e8232643a694808f03052c0a48d7a811b03bc0458799188a0024303856d0bf615c4297808d0eb7061c5b945d7807a00e464a452f8342022a189c215229e34d2046c04b1a2a341c0468d03045200f43a387a906260b3c0d187f519d903be0458c450012181c2b685fb0ae614bca17843328164fd4037808303d21ffc02581a111a203bc68985d719a103be2ec86910cfe0b242fd80090a5e398c023914501de181c219808b0f32062c3c093f10eb5234669d818b28251ffe6628cc7093632a23ccc0d728791e062b785730e8234d41fb8d588eb732a46718ce5087a28622ecc03b007a33521c1c383001116a66e28d6f1b65138e394853a828f35941b68d76811700241c1808a814f15843328732811b344468a86db1a0d022e045808d001217642ac8cca81170234004856d0ae232bca358bb51a66138c68b8223007a15bc2b98d2907b6051ca6c8d2b0116346c5bf85a901b2029c3bb94b719de1d6c117942c8eb7346498685ad853a4472053c0d90fca) (ReplayFast.packedGroup 6 0x1c60ad94de80c3056c59440478d6e1afc6314045a0da39a421e90728087185435d84db090101061278fd2806f03dc14882ca803f0dac726824f1f9100767128f4d049e3d5a00dcf691c4a10f47b34019801601548da400b806e002c481801f120d002e01b8907035a1a8401b800b11d601d400e820b003623bc03b83ff10b65332005c1ad003600dc477834910ca002c145837b120e0c0c00f890323a621dc3e2837100321ca40da88fe803306b400d803711de0d24005828b06f60c0c483801f120600645d6401f835a006c01b88ef0692002c022804726ea184c3108019113a007c6064037806e006c452403791ae01044438036808306b40058045008e184c9ba83b4806f06b434c83490486002c14e8043008200dc0228c0d230221c44358877003e204c87787c504ca098c19482790ce60a14143837b06060dc436f86e107ba052c3a387430e821d7c3bd874d0226075ca158dd4803f002c435887721de1f14194836f04f20c0c1bd401b8faa002a00cc0fd119d002e005801f00c248ba005c89510ca01d40398323035a235c1a686a5061a002c30d91d310e621c48dd879b102600642d386df0af21b94339849d055d0066394830d00160d348e9887110261e6c352807300e2010c0208019008a011c05f81bb1e8e006c7d98df120623adc72c86e503aa012c1ea870280370c340218041006e011c2df85bd00363ac46f68e510286033c02580892365006e18694010ce6435c85f400b808a011c00587ff061a0d3439489c1120601cc038801b003202fc0dd81b51ec60dc439087bd2ada4334097936106b62572005c72900160c342d3834d0d4a435c12c9348835b007c46f407780c2243c2d385ab081a241200fc01f10ca07fc37b807300e201d403b87250e7e177413a832311ae244c4478895119e0c3413385b71fcd007e1ab801e8017002c4e440fd84ce223a00fc01f07d60d541a2886501fa01cc03b84f505b20bbc19588c303590cae432807500e60c8c00e820d0f521c9436780fd03fe006c09882f705fa1c8413c86930a1a059419587af1026182448188ff0bb2241a304c0fd03fe235c00585d9124e0c9c4e845d98d361824416876c85df01c41aa80fd00e6006c00c81bb0bb1007e1f5835510ca07fc00f80770e4a1c1c91483bf00ee219403a81ff0e4a177420686470cc631c417788688cc72194392866300c202c23b6c80912d5198e07e890712be2a944ca876d136d0fae03a8073064603f403b84f50cc60faa44ec243111d219603088e480bf017c73846098b6e16ac4ec40fd8002018603080fd119d018646b806103fe223ca8b88c680c3018446f45e3882e3ffa228c27d163d03f607e8061111e237c39f889511ae1adc604887f102642fc39590d681fb018407e88de85b301d403983230086011c4af8457122d03f646b888f06ae22541a286b7181221f4866884106aa2292030c88f05b21144030835101f90186030889525a6178c43e445185b21a8c0308617111e22ac22888a485b30184447889d04ce0b6403086170c620104023915b11022054aa0865085b322e416c86a300c2185c318897b0d6e4fe49e8887d068a219430448b980c22d7c25342d980c20b6449a89471802129a16cc6a305b201843188043008231d493083450a4e14744b781790335219603085e38e724da216cc2d911e20184253886b216e178a16cc06110ca0b648ea89330d462eca16cc0610c2e0b62432c0610c2e219416cc34905b121964328061094e21cc40a826710922552455c0610c2e18c407e834505b2257c35186b727a12196030861712a20b6496a83450c1303f448d45e3a7f2241a2b5c4d5217d11468d4917a85b3090c2f14061919e018435182d911d6251c35b8c0910fe21f440987390c12129c228893510ca24ea16cc2d901fa0d142b5886b216e235c35b8c0922c623da16cc2d9115621ac85b8c090d6e458c4ca48ab8ad60d3444a456b894e4d2457391cf11550b6603a80730646241c47486b7061a23dc8b1887f102642fc26a83ea80c3233c45c8075003a0b3c10586c30d46011402382d9120e24ac18491fb15ce27ac47885270c3e01848ab914b0b4e2414899858b1dda268c363856b222623ea495c6250c4223c448186c70ad623ec2d385ab1dda241216cc6a311a224ac167889505b22292495d15b0d860b3c0398075053a0c7c46b887f10261a8c0218047060e1b8426a8eb2917348f445c476984f61da2226d0ef216e1132489c8df03fe231a468c6c3188d21960208047080251023ffc6210b1518260228047127e250c310858b26ea169c30486de8fab0d4439f47a98c560104023840108691e66026920485b30a3416c4793a18e434c45f47698ace46b23adc1a51dc91cfe07e94fe8cc718244958305128d1826184830d122517660bf87928b2f3c7c97f8edc8abb06d479145538e7e40b2297c6172491138e7c595891d31115e1868eb287bf1b349a143c3876644aa1dac61b118d096690c86e4845b1b5407b828b071d07fe356886481fb03dc14585968143015c02a86930d0e0c02047d47d087a096202fd083087a420202ec08b0012017402f8cef031a33ec24f8cce80c31adc351914b0dbd017e02e808b018a01840c6805f1a5203349898cae80bf022c02e8061031a023c0c38d0101fa15cc2b694db00120e240c682cd1756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456487d457f81fe5522158c03d0076224c46288a30d5209f4158803d007e1aa42bf408da5161f6c947400b80160232479c00b294d23c60058ba091df002c5ce48eb80162baa358c00b0d611b6600586d88fe7002c3f9429780160a5a474c00b16f10e6e005839a91cb002c50248df80162b4a46bc00b14111d9e00587668843002c21048d380165592467c00b2ab5117e005845e918f002ca8348b9801646c2455c00b299d229600594b4913b002ca574895801649c2447c00b27c1221e00593fa90f3002c9e6487380164522432c00b277d217600592b290b7002c8ee48578016477a426c00b2169211e005918e9063002c858482d801642ca415c00b228d209e00591449013002c42e47ff8016441a01ac00b0069021600580848bc71ffc2f19007082640022f1c41b0bc51ffe6f38de50822378a204c09f081102ee37880ba8ff720c48a147f7a1e2512a346c68f0d0e1a343408bc68bdb179c2f6923a8fbb18f4360870f21a645fa3ebc1c729b64ab431094be8dd714f456f41678c86059a058c70d01611abe37586ae81fb057407e47d5851a2c3a0abc15723091ebe01e87f685bb00bc16e41ff8d7a43da04ec09d03fd080606982008f5315cc3fd478d8d3a434227fc6a309fd17d634d85f48edb03dc880456b827615aa110c3cb0441085e10b947887bf14c41ef43998c4a0e623a3c0f720551d0607b927a8e7f03dc934471781ee4e1a381c0f727290b1607b82c4859703dc16542c781ee0b1a359c0f70d651a862988abe8bd31a8c2f442ad84fa0ab233ac6a50ce9198e34f92da8c17566c7fc46098d3653d22fac6b729e51766303860a8b7b306c00445798a46495a2b5c0f102250e86174921686571ce4866827d2702179c194431f86020be4083951a863b002c0bc93cd2a3905ee005817b22f10b5e0d08e10850f145429189bc8407080c4cd89cd00d6014c03789f3050e27d427a852321ae15ac2ec831f1cfd0a1e101899b139a0b5c4f7844f0ad60a1c2908984850f0a1c20085790c560c7216bc203050e188c16b8985080215e418ecb2f292a062c9fe42d78406266c4e684470a4215aa101cae706560b5c143802700de0c742278203080215e4a4a85bd0bea18241d083a3085a148c31289ec8743014c1d0460995ce0cac18e828705ae113c10185790802009c037854322c621f439c86090c4a4c2a304c9ed24be274a2fac5d90a8610622dec183165e1894469441980b2014c02a8e05087a3b7a101cae706560c7410184190b7a176602c805300aa20ac78745bd889e16f44bb441984062b9c195831d089e25dc20c85bd8a8616f429189808b7b01ac034805900a601b4311842503760c8c48e897f061a006a20cc06b00d2014c18f81bb036a38ba1d0c31f1c5d0c761d0832b063a080c05c88f287430c74195856b05ae0a1c013805500de1004a4a83a1093e0e8c2178f090306068c7c343a1850e1004a4a802700de55a402c805300aa061c0c18e8b034637ea18ec2d7004e014c037831d074639b218ec28700a60cac73e8539090a15ac1c4831d21b210bc0c3849f1bfd0c760298ae7065639f429c82030c7a0a1c8b1888111061f7c39d843f0bea0fcca4a831d02ca43b40bc8952863b01642428055126e1b5426784d5104d080e573832b0c7a0b5c374805900ae009c029806f0816111c1fa83a10ad616f47498e7d1ce638ec6608e6d0fba1f7c29c841906ee0f2c18e88810952070c95492d322aa0ee43eb82028b7b111c02a85bd06f606d477045bd888e15ac205806b00d2068c2df85bd083606ec7c345bf80d2008405745bd80d601a40dd8dda8ad7014c02a856a86570b5c573802700de263419589990af225a41d0852100d601a42df81bb0b7916fe1ca898c8b7b014c02a8f8b1cde068c7854579850e009c03784010c564c2a195c32b10fa1ce421c456b9e2639ec18fc06b00d201640dd885685af22bc57382d70a4601ac03481bb00b2014c0da8f91108e38ba142c06b00d20a1216bc56d15ce0a1c02982d701ee2cdc4cc831f051a15ac4c0844707ea243405c8e7d0e2e14e435a838e8ad70a1c200817929290c7e57382d7166e15b4143899900d601a402c8053037606d416c8f230a7208b41b042d791b62b9c143805900aa0b5c4cc891f286e0c7c26d8987090a133c34486d512722a842f98956863f1adc18f90b706574b4c47c431f90b242fa16bcae7117e21fc40987a50d6e0a1c035805900aa01b4195892d0d3e15e4242856b099e1b54368894d063e2784183913104f61b8416b8593206614fc81a457980d60164029806f0a7226b427984db29150cae2bc8ae6850b0a1419581bb05b115e645f887f10261adc2bc85a722ed15e63568025004e01b4037920303ce52e2240c1e72269112e0a581490dc10dbe1fa844b016a10fa143c05300aa14dc143836f1362262c1bd82d922c621f48a683eb1c26067caa743eb80b201540d183b59e2210f478a437b80d601a40dd432b80a60154195436f80d601a40dd837b06de26221bdc1b50a2a3e821b7c05300aa0a1416c832b8a860bbe73e81a31e290b6602c805305933e64718843d1f250abe29f8f98850f14dc4e689bf13361454142c05900a62b6a12cd1f10f1a45a20ffc00b049252a20eac2f10d2906b607b82c881fb4c8c0dd407781ee0b9418d407581ba003a039c8791099) (ReplayFast.packedGroup 6 0x111c53c42a188aa0a8227fc4ff0bd217bc1538ecd082e3b3a2f7d041082e40ea2f4cfbf082e3f0227fcdd71bde0a9c6ef42f780aa015c17b4493902e15221a9c6310c7e282a0e5c1cb03d90a862248a72853f3b6c0d18e20848741ac83f85771f7907f62bb83d7264905ee0bd8a9303fa0a7c559417b8486293c0bc817a853f2abc35b871310fa45340bd8165054105ee14f8a9f0486293c0fe8ab30dd205ec5498493156213fc51c86c308fa0d4c557831b14421cac34e830904f62ab43db8b9329c2169c555887f0f4a204c33191c3151e44cc6bf81f1150a126400293f51ae50d4e07b828d06a6526227fc243149e281c149849315620a7c54f8355068213fc395823f11022ab43c58267252629d227dc5e50cd61be427d449382f6124a27fc1fd120a2aca0bdc243149e23242f48243149e23240bd8345105905ee1218a4f119220c4351829f153e090c52781fd156623241bc8a8514ea05ec360916f0c7a4f4444085e50c3e4b243ef8a631aae281c32180b9259a2aaa14fc1fd156613fc549886714c6145423e837d101613ec2f5910b156217bc3749561144223ec557887f0d6e137c14f44ff8486293c0fe8ab309fe298c9bf890e89ff090c52788c909fe17a64748ab089ff07f4559922510d642dc48244a38d6e4632121c1fd064a0d8c12142a1aa9e29d212bcfb5202a0a9c75c424384ae2ac446482a1149e090c149845109272a4c0fe8ab322122412228c17910620d0a150c257156207f45598451155e1adc150445184ae2ac490481fd1566095c558834908a2090c3d6816527722a1453a86c122de21f41958a210516149c53190d90d0e0c7c4258a0688a3095c0fe872e85431c0431f8a0684af07f455982a1068a0d541ab8a4f1442095c54286c108a2281a12bc1fd15660a841a28355149e095c43d8a930dde090c464852b090a231c38387a884af07f455982a106aa293c1ab8a21153e0d140da844d0f76095a150c24303fa2acc464849314c655840098a210cf61a0c34b8aaf05422a7c86b84a3152623a424a8a4e89471adc23e851505b61bac3f6830309460be48868b16854307f4559849314c62abc35b95611442090c39584ff155a2a4c24a8a4f27d6281c13881ed0e26099c43f8d5d1fd23eac15086ae892707f45598aaf0d6e124c54981fd24a22aca249c493048613fe46488e9149e2f6455781fd15661cac556849527f2288443f828b084a08b440985f9150a44cc86283030b5e0b143e98aaa89272abc0fe8ab3153e435c290879314e90c7614781e88487090c55881fd156628e427f8a2118c22344527834d04f61b0c18e85e915250c760fe8ab3119205e418e90d929ce187c5314243947207f4559849304862ab451c84ff144207f455988c911d22a4c449872b153d13fe0fe8ab30d86241c5ac92bf15260594503871310fa2bbc27f8a632ac22ac2249ca4f0be62aba121caaf048619240fe872c848707f45598a390d8644e443f88130be6293c34e94cd0b4e2a3c184824315561e9443e86e9119244cc54286d111ae288418d880d04f635c40f88851000a124c9fa901c848707f4559913910fe204c34e959283fb07f48f08a9e83fb090c55781fd149e232447487731525090e5588243152606d48c18aae84af0dc41868aae848707f452788c904ae0d6c51c82430842288212bc25703fa293c464831d24dd1fde24280ba84af298c55887f703fa293c12b8b5914420d3453a89131032439a3fbc1fd149e14f41ad8a39155e1af4184928b10e20c9e409890284af095c2918ab084af07f452788c90a2a23a45494243956206d41a690e312261ef20fec1fd155e281c2918ab10e4a2ab41938a212ac2148453141fd955e14f40da81fd04ae2a4a0fec7f7036a2abc4648a07048620740fe8ab10d321bfc33a886b144243bcac186b083fb281c3928b55155a07f4531481d868e0d24510882115611fde0da8917155e14f454286bb09b6493440e881b1032208c3c58813219a1ce43e2918b144203dc4938ab10e4a2ab448d83450026298c22a90a50fee428248dc77f140d245e557891b036a24745498531150a29d4926891710322ab439c87251562249e34c9206923b42ec557425782de095a48dcaaf0a462ac43928aad0a2a2a4c53a8917889e06d438c871d0a622a1426d854d103a206c3d590f30e6a2aaa483c907149d243e4878a8492271ce49a4490f836a243c2bc8ab0921f244c48783571441244e29e870d121e2cb4510490f8d821c4c43f881323162aba36cc4050db121b62a5886d0e09241e08e8aae83fb186422a81fc8ee711f428a8773232629d23b9c53d22ca205c3b94905a5a6281a481c69d15b9203e34d880f102615ec36f81d306060b1212bd0d704ad200e40191f28d573b041538fb88b0f0c1c35e86e0800f44342c380068007000c4ee45878b92161a353c6a70d562d9247fc37f07450cae1a5832a8dbb035c37086dd0896498a0e3c057038e231a433c86706f923ee1be87130e2a202c97348f785160b12462c2330589224e361837d10161ba428a847d09f617ac2f7884f8e1e443c43e437d91064bbc1be4841821e0c0c163416b89be05aa3fdc1170359173604980ae840f081c2e686d68b370dcc8df88408853166c00340ab885202ac1cd470186921c3c43e90cd0e721bfc33687008fb71fec42746a9824a)) (q (ReplayFast.packedGroup 6 0x3d84489882d00ee4c8c05e829f02e2025424d8e9a855f0abc5754aef912a14e256fcadf15dd1e4e29084df0f252b7656e906496273e1483c854120f514e629c836312252c3e1b48c2b0dc12bf61b1905095df41847bc854520b92bae5758fa088c3119c23080848f4302043d04adf95be15042a1905a83fb088c0fe4aeba14215148524ae59fba0d9c7ac42af95ca0abc7ce4ae58a82150c84e45cd81ce1732571c3fb100a315256fcf770a7e3dd256ecf7b0a82418a4a8c65312a1077e14781de95af42e46044ad38012106c2088ca0954314542908c0285cf3c641738f4292a3196430848ed91da00c4081895093930fc41f6866692e700241eb83cb1b6525ae19587bd21c5257e4e1839512e5250e4199496922706d47c248df836a3e82436ce8303423d0a3e9c61f0a4a111c43647b3836a1eca20ec85f083a21f42f587148f67148c2a4873b25bd1c1628c87b30cda479a27dc70509f61bfa3d4cbff072a316a3bed3730ccd1d76571902c8e3f0b6c40b47098c3605ea348c77d1e75072e0e586490d1742a45a184f48c8f3e8478c81a31d0517664a18e4487731f441dc457f8afe38a476f81a51e4115fe2bf8e1903463b522bfc1a1033e383214fc6eb053e1f4a0eac8c111bd072e0ea868f0ada1a1432489130cfe1a2c0e5875728a64db400483890ade174c4b5875d1729075632481d50de6121439886a104a614c488c88c715a605e43d4835c83ab4a0c324873103aa1b34378891315ae2b4c399857f06aa1c24348818b021623b401885d9159a191c219871d293e555c55089c920e91a4632487330e12244c39886f115a615fc0ca8add26b6165c0aa94c112bd075632487310d9a1bc448987210e3e2b4c39987570afe0d543848acd032a07549ad869083ab1b34378815503a92b76a2986f123ee1c7405e859695af192458941d5886e075218fc693063d023e1e6808e842739847bd42118422084a375c1650dd503a607493b685bb0d4416e49d98d9e2762065c0d5019520e60a891848d631a8435846d18b222b5a069c6d11071007e1b6801e811f034c04748ab8c1e22aa56cc051009639d24d8cfe3054e3eb2143c287139614744d843e387c60f02569c7070e652b3e72a82a71c652aae56790a11bf2104c843482d905a3dba371c6e315552b3e5678df5082237da567c4170836420a55fd3ed246e0be2559d4d706c9084e8f2821315630a3c1624aaf9d7e3ad41518ea0955b050c75a46158c2a05ea555cc1718252a861f895350ba52a7e5dd8347168d2a4e8ff8194951f30e41fd8c64949f39740d18efa93bb293c4ee4a85913a0b2a53bc37f091d293e5278ea705463a724aec359032d24ee49d895c921f29dc0d0890e94ef386c0cf8e0e940f3cd473281a51e01281628b8a9a904b4d6c0ca466b940a065216bca070cd60b5c412404180823fe253ac33306b9241e8f082728d5f3e944838e868d231abc3e94091812202ba0e6c35d049a0a540e6431d8bf6181c21642c3858e0c74161410d8d221a3c0864a63913a0b1a099c0fb0265293e4ee82a9054a3e9a51ccf5f1ef20d9c7b643e987d25552504c0831411288614781ac941301fc2784a078cd63b62305c60b204928169ad85968083010473446e5a6461c0ca9146e38b6e16bc60746698dc619a4372409b8136030a4f7c1c903d927b6a2b945502fd27767d48fdb054e3aa24ecc35b25d1274613389f6903b207455244b184ce12c24e4c8011ffa25be4b78ad893833dfc7fa836d204126de8ec956318f923b601588ec8ebb06d43ae49a3834639924cac6490222113c59a497b9ffa0db48144031805a00c24b7c26727cd25ae5d5817a92bf3fec83f864b20e924fe49f8f6092a72bf455248ed805e05fa413c5ff11d904360868826928f01344a3494f929e405c1b58fde9277035449d46af92a61aba4aec0cb127525560cf8f3a92a70db4ab6493f927e3bba065c0d901952546a5880348397072c0f685730d29253e1b4836d1fd5251e027804b1c0d250e79381a51dd524de22a844f12d1200632489370ebb1d7455245978b2e2002063c943018e034c0668dce818f376c0638e2a9287033c06b80c91ba1077e0ef81ac927f068c72546af8dd61aba49dd3331c46391a3aec5af0eb924de40e85b717c524d649a8ae5201524d62a28541200d24164828dfc925706dc0dc80848c8f22b4323892b006924ce1338a029257024ca588194924f099c506491d84ce27f248dce951d1a06846ff40cb819638aa2edc5db115a021248bc3cd2129244e1ab8732921f068c76b490783463c6a482c1a31d11235e133889091a315cc2fd8691255a06b2464c7210e5d07560ea812e91270bcc097484b9ede3d84416c3671ef5086e10d882d044e08647e7482d84363f0c10e8fe68437086c11482251f8d208615282a91f5d1d9e14987668d531b04354481d957a11542278be890033b4c78f81a31c2d165e2cb81a1033e382a0eac4b903a91bae3e986eb033e384a3e9cf250dd638c23ddc3dd04521b6c40047738392079a3adc03b1ad90fbe02c83e5076d019e1f780668e0310dc9e746f981ee49ca0b5c69d02d5166e0b283a9068218142ce44b1868e166a09fc13f06e204f40a584b08dd706843ad46af9c2a3c740d18ed08d2f3eec81282a71d8d19ae08d8825033e068c70f45ef9c563d441278f5a8bd3) (ReplayFast.packedGroup 6 0x2960048389063a016402a89e312da1d54052809780b22e344f1896d00ae15bc4bf897509b24caa043c009071215b42fd856f0cfe021c385872b0ba6025c2aa855b1b8e37345d781bf176a051a0dfcbaf0012126420d819319450526212911c812f021c33f872b0bf61c2c04b8551037e05240048389063a051c2088ad3093e064c67241498ade15b42e98dcc812f0024043856f0ada19fc39585d30bf61c2c04b8bd900120e2418e8147014b1264052409780120e2418e856f0ada174c6db8dc91796051c20981931949021e043855b012d021e04b856f0ae20f8c04b80870aa234c20a3c56f0ada1b8c6088c3b1829021e0a383830012021c2088db8810f17ec30080870c0e1a3c0a3850b070600241c4831d1b9a0ffc333856d0ade05245c08d3f17b615dc6218c0e842b1ea42d58bfc829300241c4831d0706021c0a38dcd0bf61804303868f0a160ffc3338bb10c92022c6a2853d007e2fa43f28b81062606c43a241478aa2025a043c0970aa234c4144809707e21934118821500fe15bc2b685d30d72154415f8649070614f43c083cb0d1e2eb4004868509e2134c5c4849f0aca064c0058ad3010e051c004803f08ba1f943f187450e9a0524a308c988707025c0dfc5511b8d025e04b81bf0aaa002424c8dc2837f025c1c180090c0217ec2b181bf18460f943338baf07aa260400484990f8d0f56611808107a91f1e67c81a3033e33149008d108f5f33fc0d18ccc837f002404b8981070606fc2fd86010a7a192404b87af0cce00245c0808b093236d46e28dad1a8210441bb85770f8d2fa6208845c8f5f00242b6856f28621ebc4c0c4991a551ebe00484991ace0dac1b68d8d130235ea0dfcbaf012d02962088db4812f025c2aa8dc6812f34b40048389063a158c0528c2300fa02040df809719f60f5607d9486837f34b45f491ff198e068c67d8103290d02962b18d2d1b7e052c00483d501160e0c394803f0c0217ec6d78bcb17d61fd488e82cf053a02946e4866717022f6c6a181bf1aa90296045856d0ade50c46b4836d1b0207ac0528d430f5e35525f5c8ef0d0a1a3c267853a97d334b468992870342331a1ffc56d0ade0ffc2de85270a3a2ff25f1c00917b312646e24097833e068c6898097198d2f2e0048dbf093a33a22d4c9e3171a016402a856d0ade26a44e989db187616a24c0c23d2661257e4f1805900aa00242b6896d12be26043aa4bc78012127c66e4bc39b1e36041b38d68978315b40bd4baf975e00221e5c00907960f4c6d54bb58326175a5d9cd8106d2363a5d8cbdb0f012ebe24c849f19cd2eb60458d2901b2346a4b6c0090ada25b41ca89a497574c249a38a28975308dc16249c59a5a344c0cf8cfa88ef01bc0348476800f03dc02b8007113a0b124d3c593134d270e55289c30b5627125c6c06f00da193257ac6450c4a497404d4a2195ea28841264b8389ae2ea204dc09b0c210bee5d582fa8a7f14fc020491787b60f6448b41cb8396241a58dc6d505f91dce3b9913703dd1b8635b93a30dc11f1e1e987c708b92ab61278e2684b718fc12d4145828a052455641459eda051474c4847a6ee10cc4238342924f2c6c83147a7924e2af225fc7a7006a0784a3d44b7897e12da5b5cb6b1f2a0f547c34b6b87b20f4c7c44b4f942a289c08e8a1290431b0c8d790fa8547208474f82a31d5d079e11b81e6932b27445124111932a044259dd063095a3bfa58ccb1906122d3a4cac53d132a2cea5adc305061a2e0a364c6c923292b5e18686b715ad1b16036806b06460bda1e1c6c50785124e16d84929637417c2a28f7a9287250c5f845878d3e161a3d1c7a316360c245ad4b538d321a945a749b788c6189421947a3861a1e8a239c50308e6458a3d1cb5b060a2e32364c80b110622fa2f9cb85189d06b614581ac87ff26dc64041ff8d3207fa13fcb250be62daa0ffc27f16a61b241ff84ab0f4607fa5d5d54506012d068e9817a8fd30334aa845c787b6171c3f4845c8d571aac80d484b9682212a14cc249053207424aac9551f092d065a0901b06da3fba5d4c4df18492e8607b8b21178d2e7643c8510854f3db474c82a71e952e6e26f8bc2973314845cbc4d709be2fda5cace691e0a069479c458d8b1a3e02018c7410062298a5bfcf371e06069473345d18ba2173c0424aa395463e021f3c3e72aa92de62fe86030ccd2dde075800e96e739ac79d81a51e0d2606291852113012816502900e8efb18943be4b6585160b1a5b1d0231f020db47fb4b4186d60da47f24955968225547694b438bfe18143334ae595ca3dca5a0c19f1e0d2a8e79b81a11ccd1f667358f0703463e12248c4910fb10a8653082a115451246248849909363aea59acec520cd17be01781188a7f24d42f785430a7e38b41278f52965b120c1fd93d2940b40342a08f608ec7148c50287629653033c0648dd2963f3e7c7c74935926a4c7458f8f5a8bdf17bc49a85411faa093c73c4b1f8a7e3d72416cb1f105a14fc2a08f7e96470f448444b2181ee4e4a048c0e701212be626f84d715f10e1e1f383e1070d024e308809315e92c7e41690710a863e02577c11d17352bae1178ef092271a6c39e482da0ee41cc2a28f828e7b1adc9d186de80ef2fb403b45398e161cba03bcae70e621cbc29c8aef0c461cf437c86ef0d0219ec29a81b51f420abc7ce86530cca))) (q (q (ReplayFast.packedGroup 6 0x1fd40cd470182ca13ba372cf7f13463c02371c1b516ad1ae60da8ae48d2b065c0cd80e303751a467ac8e4503423c9a347c10324ed1a162b5935d106d19fe1ec814d0e85052e0a590ce8987521c263936483cb079447b44b9898612e410e467d847a1ffa326ce57207610f481b45658aca40fa1dac3b51c2518e60da8ae68c23151481f4607829a1eea300cabb164d17ee22290de8be3149c8a945d785ae0ccc77e40e581ca4eda047cecb1bae3b340478e028ba705bc1fd86388b9b3d3471a81a31dcd112e225831106e116f6899930f25dd0fb61f68bbe8b5301548eb42bf857e04da2c6c64527b915de21f87df17a915ce9fe817a8ae302c453444cf95660cfa226c6230849041609b8105099d0d2e1a5844d065621ac43e90ca892711f4249409ba4ba026a2b7c96f0be217a4533456daa46212a213c30d0dc1108e21384230441159625690368a9f1a0c17c4543971e31ac08e8bcc8a8303dca7e44cf8fea4f0c16344b7869a287225ad07920d61274764443786a21d0221ac6bd1ab5106e4998a96882724745334411a33a4fe21e0cb3b20b1081e24284690daa4f0426683c10256081a001c0030ee50ffe0018af48137000c04d43e7800612da1f2c00328b10f8e0018ba087ab000c2e643cb800625421dcc0031641024e0018092875b000c47643978006516a1c7c0030dc90e0e001870086ef000c3fb40bb800602ea116c00304590a5e0018296863f000c1c7431d80062b32189c00316390bfe00194b085bf000c6ab42d380061cfa085c00302150b3600182de812b000c04a42c18006445215fc003086d0a2600187028477000c982423180060bfa05ec003017903fe00180fe8447000c25a42218006184210ec0030d2908568aa8c38840f081c45c420f954620d42c641fd8c960dd20f5c8590db902fe09b8135005201e405f41db99120ecc62741d5805a00cc2028808837f040c91393c10261057e9778b1482af18f431b8af082a3099c1ba4149859e04942758ee4828f49e47ce41278c06101c452859e821b1a447c240f396b62c62078c63f128503be0b28b72814b2e748b540978a7a1d8a045c3490e09017634981d4807f1c9c560400b8d0e0c7a004c42307cd000e01f806f00d6000c27a803f001617ec33f828900121c2c0c78bae801300fc1448003001600241c4895f050e175c0c191788007002c2af803f0006029201fc00b00120e2430385fb0cfe00fc02e809701161c2c5d1818f086a03c4093408b8016022c0af803f284623bc02e803f00120e2418e8bfa812f002c045815f007e5302045c05d175e23bc02e803f001600241c480f280bb00fc02e808b0016057c30085fb09ea46144e4408b96ce372411d800b02be00241c4856d09ea0fb418e8db7028e16f422a8447186901760058009071201742eb818d1795017601f800b00ba37245e5818f02ae025c0f58bc2810f05449c4405d9b7e002c0048bcb031e0634652805d1b6e104c86b8a6880bb0b345888bc2807f002c2af805d007e23bc00580090bf619fc0438499175e328c0c7818108361c2c4788d111b1a1c441a4851d1749021e005818d175d017600585591b8d00fe00580090712158418e400b80120e242b6856f0ae6002c036805700b22e3401f8c411a66273c0f48ba6807f002c5c6806b00da01bc0438009071215b42fd856f0ae601744e1803f0a824ab427a8b8d00b2015c004856d0ade35049958577139d00fe0058087051200fc254899080bb002c5c6805500a61eba01fcb8d00b225cc02a805d00ae0124004803f19f635546d78dc9027a08741bb859307721cda005c08700120e2400580ef063a0fb4a1380ef00120e2433e800b063a0fb42eb808b010e17ec33f8149252213d42d3816102aa234408688f303161c2c5d58bc6829300249488bdf024f127c67540ef8116021c07780f1824e2b9a077c08b0016021ca29929117be34cc0778b491b7503be2a18ae6812f00241c48b7d1781022e696808b0016021c004827328a64a442548bdf15ce025c04287f307da36bc6db8dc700a20ddc8fb8cfb027a03bc02880091b920f5c01f8389088e104c1108ca50fa21cdc113822303b635a43eb8d4281df00246e48d2d01160e242fd8573255a00241eb803f07122df46a1839704461f3a04bc00917be37241eb803f0ade15cc09c815b02c205546748d8119f603c41148799059e0b4c1078d548017021c00483890bf619fc04b8ae701de175c00585230a2a2ebc9ff91790292064c38541498ada15bc63587590b56317a005c009071203bc2eb8dbf093a33a49ff867d00162712077c087012e2b9c07781278a4200242b6856f0a2a049c4778214824f23bc55040ef810e15b404b8ae7280e0024342868f0bf636fc1d680ef024e135c24e90d7072a33a46258149099d049e043856d1b7e002486b8395190607644778c5c81df021c2b7856d15ce501c6968dbf075a36bc028814b0116002401f86850d1e1b8c5cb849d21ae133c67481fd223a350c0f582c11765025e04b800917b2372204bc127010e501c57340878d0a1a3c04382310006153c0df4003801215b4144800308c6025c29383950e562752001c289171a016402b80090d0a18042d48be301de126499580028513278c5c6805900ae01542b78dc91aaa36bc3aa89a68463021c342868f014a15440dfc80710c5) (ReplayFast.packedGroup 6 0x2dc02f800122aa22143e285590aa2014c09180490196565a091c05900ae01540d88b1f02821064770404980020b3c29e805f0aa2156405b80cd002e048c2da85b30036455444287c511021f7c31b80490e8a1d0c3c887e50f0a05a40b680b9034609b41ba416d82da110422183f508b905b607b805700a601bc2c98e371c7632d471f8e3d093211741668e39081649520b4c05700a601540b485931dd210f470341698f5618dc374856900b2014c02a85991e1a3834787845d087602e420a81fb038620a200dc05900ae014c02a801b0b9a05a42c98ef282472234395888a811f005c066805f016e00048aa887f10261afc2ac806b00b2014c0368123133224b4191830d231a023c00d816980b2015c02980550b9a068c2c98e5282471644012806d0e5624a418692130246274a00bc0cd00be02dc000915510fe204c35f88db0b5e005c8c68898802f16bc8aa88810f56103c41f887d229a2054024829d033e22344cc869d24420ebc3db89ad0a5626f4ac6954f0f3e05b40b481c5002d067e59b861511ae1702091c6270245063e212802500da048e356866e819b22bc02f80b7000203348849154819b156406688bd0a5622d2066d15510fa1ce486683b3019a26ec2bf816502f221544b040cd8766455443f87f910a502de05b80cd00021cac02c8057131e1e042e585a7132e266449c8699103e4c3ca6640cd816e263c456899b019a265c0118021004a009c3fe86b700b2015c9fc887f1026048c4cc862b2ac2247c8c685a70b6e4a8c2d1898d127219ec9fe8345180d048e9fc8881102a0094036899912d2186409185a70b6e263459b848082472fbc47c40cd915a459a05bc8cd00be15642a8805900ae22b446d80cd0b4e02dc39587810c8617242d2868902461ad400086990c7a22fc39e887f10fa0c341848739128224548e9861b068a203a091c9f5129a275431e8309122502de02f855900d201b42a888ad0e5a236c066806f0bba09dc0358b37064654e405b836305ed02de1af89c1016e0c341848914816f016402980b6819b22b4035806900b2015c029806d2546168c2d085cb064209d433d85f90e5a1c2c1aa835f13822d8c791897b0db602de80f843d1c9d023e035805900a60154036829d061a0c8c77a8ef3087a382202fc05f23c2017c047805300aa18244cc898b06f60a7c05b895702f2262428c8646816f0154029829f1316008c010832502fe1a844c3805300b222b44c7888900ae015447c81b51f323b947aa8f931c6207dc0f983cd0762033405b812280bf023c02f818f03ea0164029851d15b5063e0fa805900a601544fa83b508fa0a140cf818f1359067e029805900aa0ed41fd85a90abe27c416c88bf033e2012142c2851395063e1fd805900a601548a1848310fa453428186eb034a157c73b405f811e017c4de81f504060fac4d6806b00b2014c03789f109e2063a1f5c05900aa12141bc89f109a6259c08e86d51299017e04781f500b2014c02f852315b5017e573808f03ea017c4df805300b201541f5855f0996522c4ce84d913750fae02980550d46008c01082d9053e0fac0bf8e6b0666084c2b184d513761adc587405f8002014c02a805f0abe0a7c0b281790f6222a202fc05900a62b6c013806f0ac6522c24c849b00be3df41d1839f031a18a459741f580a60164035804900de266c4cc888903ea262c22389890892261c4cb84f109b216f4852909d1d02424c18783110a4e0f343f4444980a601542d493b50abe25a42938646888f266c4cf899683eb26644cd853d00d6014c02a806f03ea13b44c3857909ae49e20fac53d00d601bc27a85a8811f023c02980570dc21b4439289cd13e6266c0fa8661089216ac2238fd71cfa093c488444793e601ac029806d088e10f44c2956112620c8c1868e568b5701644cd89f300d601b48468447130a55844988323061a40da0fac0591336188c02b802500da172c4f287270b56275c35685890eb2423422381f513091d6602b80530b26390421e8fd68e4f0164029909b1d0e10f485146d18c12266c4c58059132e264c456898f0b5e01ac034806d00de176c02b86d1126e558448f8323061a4112370c08f0e1a1824398898b00d6016402b806f09ea265c35b84df0d3a3f64849929512721e044c791550b264eea304c28515cd023e034806d0e561c9c04784d50abe09dc00088af0c7a0b64224836d11b61a74370444980b2014c0fec7592005023e29e8563035e016402a84cb00a6023c4d489af130e26ac35b92ef076a21fc44288130f8a07f489e8e7d134a06949fe81851e7907f62248a5d2ac2248418681fd2319023e047805300b2008c0108025004e1ff455e818f89b2522a047c1af011e266c4cb818f068a0d5c8d3830d123d063e02c805527fa0f04304898c811f01a402c805300aa01b40378adb29160ed4256908d0892023c9fe85dd2136192c13a9002811f01640298191031e126c047478180b2015c32194c48aff016402980550afd1dce02980550b2e232414f4763833240140ce47599c9610f48044073817201ca206c5c908190c161848305144d039e07380ae8eab4d24573473f81ee227410e473780b207541e347118c8a0b7a21fc447260d01ce8d58073087d1c165c590e68c671cec97b443f8c660fd4224843e8aef18f405c85768e0747e43e0886a8337)) (q (ReplayFast.packedGroup 6 0x18600b886480ab005c42e4053802e216a024c01710ad00d600b88308063005c01a4025802e0212003c0170e52001c390871905a621e4299801706a21f52003c0170e520a3407b86450de216340128031000e548c988800f0092215c5738057160601540294057a52251b2029c0170b1a001c988802505a60124243828d0de203dc0b383a3091219143128857044220ac3948ae72a4602f40078031053a014c2d28eed07ce19f41f780670cc204e449f814700ae15141774057818e251c6ee8e9b16d61d6c10c8f5480a70a3407b91e5040a014a024c645004a1c8c378858d000e1ca4018804880a70d4499640498c4a548c00780bd00920b4c07b805302161e0a02ac231055d012619b829e800f00c401286450e461ca4378800705a603dc312809b086e03fc029833700920dfc08b882727120a7a029c62505be0e141104049802e0a3407b824b04920cc401a80ff058d001e00b8031004a1914169858d0e520a3407b86250de2215c2438221080601240b383bb07461e0c1a88437030e001c217865f1dd90126573843700922c0c265807d01020f840dd82ae8093005c14680f710ae056c0308783030e0fb42174031804a191439182d30b1a1fd40839485086d009e308903a804b1c6c96087290d9a2b9c13980250e3618943078433055e060c95f4025802e1c6c343872908ce0094960860f0496142c95f81850302003c01840258e521c6c366827300472c4c573401f8e42165a00ec6450441006e38f8546802f006c00b8555003a014c02a801f053d008607381948037007403580172712014c02a829f0036008400e806b002e4e24970801b0e1a01ac0118057023206545c385be804325e400d401d8042009400e8049004e015e02b80168093007401280210092249448c81790a2a248a024c049003a009400d870d002e01ac034806d00de11d4191808f02f20d549c485370cca212a047c01b12ae258435b88bf061a0166193887e804f0164013404980420094024805982f20a1a024c01d004a0084013c90b12cd0076012808f02ca009c0248833110a006c8aa8017003a2332013c025002e009c02bd561084a196423b4027803605943d888e2804b006c00b805900aa009c2ad84cb004a1adc36089aa804b005c01380250e5601b403580b70646015c2b0805900aa156c2658053028e55b400d871310fa433406680cb124103360b2830d25e626ec0bc89608197136451340b7802e01a4037956108e1015e27b8025004e1cac00b856100d601a4036806f00ae0d544f6405780da01ac037801700d211c4ab083232a7a212a012c0270042005c02b8025016e26b2012c51d002e009405bc55b0b5100960b2801b133a05e4012405780ae05e40b2801b016e032c6cc89888197006c8a18881102a032c00b84450bca0fec1fa897108c626cc5de88fc8197006c8a1887d229a005c22293df0aee23f205bc9bd165a266202bc027002e014c02a80b70fb22f1402b40b780361c341b1405780b201548378f07095a41e2024d2f3113100964ac87b113590086010801700d601a4a3a801b0e1a014c02a802502f20d8c580402580420094013c555002d0096970801a8043014c02a8647003f005c035806916d9007602c80570cbe172a00dc8e70036000404787290e4a005c329806900420094037801d08de093416f401d80d601a40118021037605fc3b9401b8de2005c035802500da006c000801d051a0d4400f86f7011e196433286530cbe0c842a092ad06a201ac03481bb002e009c0379473073e108c5828199050e0cdc305401f8036005c034806f08ea01ac03481bb115a015c03687251396253400f89f106420c240da8f4c803b006c00e81af016e006c036806b0632014c02a804911320c1c12840b7836a24f200ec017011e006c036806b06321994450805700a62244182837b003902862919090811f005c034806f08e9017e28e923a803f24344f081f91299006e367835b00bd005e00b801b0dee007c397405f85263b8a00fc01b002e017c00f806b00d206ec29880530e321c84378805500de023c27982f70b2e05e44168aa51342256c0ff893c803f017c00d80170e421c6400f408f80d601b4190832301420ee200fc06b00d206ec02b80230042014c02a806d0b2e05fc047826f066a0ce45b8830106421ae402b80531202007c572408f8042008c03580690376014c02a859702fe01b496083230d8a02dc047895304a102de036806b0646014c02a87a304a1023e03580690376014c02a851916010126036806b0642014c02a8949060a094200dc01700be006c024872f139601ac0348721037606d402c80531e462662024c01700921c941014049802e0124a1b806d00d209dc46b8ae700d601a40dd8934809301ac0348023004e01b403789c70e6222b42ed89db09ea01243159561031e0c8c49481190746115a024c977004e01bc1cf87492406274a00dc01b00be005c3988721154a2af4024844f132d0126035806900a601540dd86e4803727c43928203002f033400b801b157a1cac4f8401b819a005c024808f016e00048aa887f0ff20094036801b06060c24065872b06ae2cdc4a281e911ed032e02b8055129a0a2c58d89ad0766214a024c9990e56264a00dc0b70002455443f88130d7e006c34e86de803702dc02f855900d601b400d83210b4e) (q (ReplayFast.packedGroup 6 0x1adc2db9385231a2742121c365293508ce369859f048e0b8a0f5d2eb29ba065204dc09b09c63e2424d8e9083bf2a6454886e31405069e8ce8712833f1cb48f08732833708b4004410984662afa065c693052a0424065409f8772066a04dc4e30932127c74b4009813615842ad91230a5654040d391e106f20d8400487f50969026e295809b013e158c8969118813f14ac34791188137026c04f91e10e5a042c1b0409f81361ca41bc83608137026c29591232772540404f8181033e077c0c2852b0c1e17f40d1905103d64c5c618833b175507ae273818e83bf4ee42958181224617f41bc8085030a077c8288bab0abe30c20cfd27f063608d40c2819e813714ac37991230bfa180c04d87d8834f14ac2428d7d099652842b1403fa3c204740f5872d147a03dc01f86b704860d149fe80130e1615cc53385f9034e494455a8a970da6091c11688f704962a22121d1e10e5a00fc43d8243152d092e18185bc8487478439681eb084a478408e8a3d03d608b4396803f0d6e17e4315862714ce2a240bd81a70e262ad4595887e83d74784396803f092a28920f4c6d5063d05b680d87212029005e3669501002d05a6181834506d22b92075c351030203aa0adcf631e5a0684727413b8aca3bda099c0790231040603c918881f71fd40ca935b1e6203b672b81a11edd03ae146842a81cf1a6c35e863481c303ec25c8132817b0cb454e409d845a0ab203bc4550bd1006e35b853d08fa0b5486b869d05b6124c0f5801a80c30d0c0c5833a809300940b68ba8805b04ec1f5401d803a012401685550e5e042c29a402d805a199402480610e8253748fa82d880c30184235846907de118c01686590cbe199400e828d01ee01dc2c4854115fe0d941214077805a0184231846b057a2132030c01d009200b40ad8076805b196400e80f70ac214e200ec01d0e362d6400e86cf051a1c6c94e802d030210aa016c01d0e361c643328729000e1c940ad8ae717f62814abf8adc803b1bd407b828d043a00b4030848b2ace027432c8509003900b632c802c811307a42a0402d809203dc37a802d0112054c1cb4089805a1c9400386f50c8a1ca45fd8b77011202f4323408980921ca4299402d8dea03dc146821d000e1c9402487410202123c1c2802d003a03b407380890e522fea044c0890e521e849c4819881130cdc0c0860a80930a3407b8089000e02ec1bb86cd090e012402a865908120072029c6f5050e0a341a0911705c607440ba805281131bd404483cb051a0d0488b80f701c2118c1b28287062609d2070c65901ee14e2044c0ed01ee031c1b2929d04960924029860f02d20a340b88031070e022407582c5004902261258249253a05c4018817902d203dc063918901c20a3429680530c1e0c8423180e70aaa192432f8b712aea02243574243909608d4121817a864331441c385370ada11ba162c1810eda08d416340899eb2389c7a78dd901120ed2076c28d01da08e4137416980f202040ad828d01ee194c32f865902d205641f782cb0642054c03f824915d64ab494f911b0996155429c4169822e1d020adc28d02b60b1c0b082cb046a05a20adc15b07d908ae117822b058908e611c88c487df0c5418b802487d7013401d8c8a83d7219c0f543e18fda1fc485b8b4a85532c5c7d882a92031093e7568ea5049e38021e7c55f26d90eee8328ecf054a41021dcc68f0fea06721dbc15923890076378801c859b0b341b24215876e22048aa821518990ede8dd87ab0fc231f466f8c18876b093c3c74215a28608521d8c6e90d86213a1d7c47f1e050eb6156810485df136c17743a18d3221fc43e88130e724a2c36e439d82ca52321cdd0d70a010e462d294650b3d0e361ca839126510dee07b82cd16c9005e3798016811f18a40474207879e081a070c60d01c10a8e34e86a683f702dc0fd42578546095a1afc67b0a9d0cfea6e833f0fe9082e174822f074200bc105433f850e447219cc2eb085108de11b8583295a4d7a19ac9051d1d0cc61f2835c81471d7c00680a2865b00045738a7f15d22b12193c79510b2240a192c23b0daa11e42e1805486430d9488b4319849605d419f43078e4a02c200bc4851182005a180c69909b648c217bc4db0f650bbe61090c085db146427d408f811e26d4597839d015a0092171c2e311ed0b6649f956d06ce084a169cf2903310ab614580f729ba0e5c17682c6804f009c7b742979722260c636424d83a6093202cc6b700b24bba143c6d507710a1694180fd207909069498d6b0172114c120944704a909de8b980fd1eb909d6243840884631a641184251880a1442126c27d068e19e41564231861248aa103c3d907ba423a070c6050bfe02f607080bc81e309f41a380f0840b09cc157420386aa4be200bc0170e7d07fe00b820683ab005c0ea41fb802e12fa0fbc017108d07d600b85d0814b005c0524077802e01da0f9c01708c1071600b83ac80bb005c02e41c3802e54aa0d1c01714c5067e00b8a84831f005c495417f802e1142055c0170155027600b809c82db005c1db4169802e23aa0b3c0170db1050600b82968273005c1964123802e1082085c01711d103fe00b839a819b005c1c640cb802e2392063c0170ecd02de00b88d2811f005c22f4085802e231a037c017115501b600b889480d7005c4474069802e221a033c01710e5) (ReplayFast.packedGroup 6 0x2d0c40d85fa814300145198a41147e0c04517862509b614f451d83c5076609cc0504169800a29048a188830e7621f439c887f0fe21a8c29187dd26fa437c4f38a2f0c2611141c489b4822300142918a40821700148f88a4081e30014520852f1461039e00280e681bb1bc414f810d0d1a1c6c1f14077800a32245778a5080b30014004852b2232066c1bc8bab2a02121436a93b50e1a1bcc00c8059099213340ff9463067e158c0c2849080b314ac042802f06f2066c9da95490abe00fc42688cf26460d8c039403f800a0d6200cc005033d004e00285310e5d00160888725000a558400980dc800b004c08880050e4a299a002c111000a2b9c3928013007e001454b8abd00ee200a009c019002600fc02c8a9914f6145422785528033042c01f8005143a287c23e80f10032285a078c10b000a287c01f8a1d01e21e7450c410b8c925584085800515ce11f400c8111007e15c2088c00515ce05a4088837d10161cec8168a7b000a27a2088c169007e00145488a9900261adc50e95610222297a0b4c16903be28aa0b4c03f153a0014554851508fa558453691ed22ca205c4f48ac4821700fc54c80050e6200fc18340f1aac2289a028c051009a12ca039cae51fba05a41b68fe8808716242c785cf2aa900fe0028ae700e603c401f810b144e06d45aa8a191436136c3928a25089e010c2a6817b10464ff43e28345132a0dca085c0f10e4a004c0858a55036a2af42588a0c81e3001401f80f10026287c078803f002601cc0028b8702ca06d450c81a925de220c3b790ff13ed06a6009803f145503c6562803f144e042c0d48bb901e22bca0d4c005154a06d401f8a2700e62e1c0b2810b22c621f444190cd0ede4bcc0d480b913f501ce03981bb0e4a00140098aa5158a29a453d863d0a4210fa0ddc0730e4a00fc51381cb145628643c98a168223435c29091d080e701cc002873080e700fc03980dd957a004c512407381ba0014236803f039601cc0098a690a424284390907280e7286450b807313ed037601f80050222004c40e403f889a037421285fd0a161214343850f0bf2021414780052ac211b4a808b37074a2b9c0f4947f007e1db49f28183234a17741df82d10376178c80481fd202620045f341bb9556104a06ec00501ba187203bc2a100ee296c2278a6681bb14c422680f7000a1bbc390820328fe4644ab091a50e320e0c1028117030206ec06e8a070ade1762102c005166e0d5ca3f82c302ba49fc34a85050511080e3908531089a0014ab0863908da3dfc1508907105907a6002820483bf004c56241cb800a2a940098a1e802f14c400b41518692433439c8bf10cda1bfa073c649033d006622a81b5003102c6149832480b300145734013800a004c573403f800a2f72009c1b5061a001400990d700b1004e0098649007e0a7400281cb25061d5c3458ae50e423dba02cc0130c920a7402c87bf0f86204c39d86690162192c2a640b1800a09dc7b591871fc101660098649007e01640a889fb021602c205ec44f148d01661a383708033145c87591fc80270a7400281b5003203f43ab801300b214547cd4059800a435a009c03f053a1c9405e8059002654e45e440bd8dc6282a02cc10b0e4a294a00cc03f0e4a06d4186869f053a001486b80590a42145454b8a6702162d54529827315121bb413e8d790d76006202cc005050a3db201fc059007e042c05e4059807e29643718a10807f0c340028058803311ec19340138026292c00c800515320c3402c4019800a2b9c01f8a9d0d9e0d6c3928293000a0d5410194d12b2a4fac0ba81711406106c138871d13de00c407380fd0eae506c99194ed23fe006417d859d077a14ca00cc0050032082c9b5853e81cf276488e89dc807f0a5c3928a03152e05ec54c80e71469004e0ef8005800200fc009800506aa29520e0c1b106160dc201fc72b000a2af400983450c6200fc51f85d50f6900fe002803f15321cac55e8013068a1c1c0e09139110221f4442878b219a1f143bf8a0c81974ee429580cb03d1070635f86c1156e2a2c63893b90a56032a01fc013068a21ea009c0050e562af49fe86150c6214f401f840b2ac2004c513868111aa23640bd856703820d1c52a926f15321c5423e8881110a0ec43c587df102a1f143d3864f0ca228342dc85bb04660dd4185824114f508ce0d981b1048255420e0c72b000a1e9c01f80130d06001439591e104e228347f4836314f6545405c8e42807f00143958abd0f4e29a453d884310910016123872b03824ff435b91e102f600fc5298a0b181221fc0028a250df2526c14685f90c26203c2d38ac90466090a002c6b7048e1cac0e0803f1416302443e914d10fe204c44087df06a64ff40bd869b084e46342d38ac9000a1b4c529829314f2042c54b954f0b3635aa002c7a50d6e1ba451e8769086a203425581f1151200140048a79075235ac54b403f8e5600fc123c1c127fa05ec12381c127fa05ec07b801327f24e14440891d237655f20e0c35706aa0704395803f14a507061aa834503824fe4440887d110a1e2c86687c5049628543bf89f684974fe443f88130d6e0c3434f918d0822169c1339135049a27ea0e0c17b0c2a1a6c2db82b127f24e1489e897d0bea220443e826b04d20c348dd90cd142a225c2bd867f0ef620f40eb81c10651091e9fc887f1026))))) (q (q (q (ReplayFast.packedGroup 6 0x29c20f9c41d0002044657381110a4a023c0da81d91532047e94588750e76435c2a441118222023c52f8a61077a29a2088c01302220efc18f4111811e0d34513825f077a287205ec465015a070a04ec389040d023e088801280bf1bcc3a3809c802702f49848349068a29640098a530c2e1a8c08f8a4d00be066c52486c122de4adc43f85270ff2291404780f125f64c7a047c08f02f60a0452a405f8692004c52986a3017a2964318861700be116208fc3490026294c05e8a5900372d7c8f84013817a0d2452c9309023e29240098a4d033629544cf8458802702f41a48a59002629143518703148d004e1a4811f14920bb4526801b090a004c92c401b8692047c0f98649114e02f452c88a308b2006c98f42ed8692047c0f980bd14b226e422c8a5508fa20ea0f9c5230a3a149c5268a4b1372291208fc6a3017a0d2452c9309068a366452581f3149a047c2938a55148a27ac1c4916f083e21fc07887f110260a2c103411f869202f452c8d99149607cc52686c10d464c2407b8a55023e29144f5838907c21e3208fc4a70d8e21c408f817a83e702f41a48a5905ee4c7a05ec34923c229340da80bd148a149425382ed10ea18cc52440bd817a18941a491e1149a06d498480f7068a1a8c29182ed1492484497b8a4b1036206420087f10ff21ce44f3928d0df60e240788709125e4fa43a381f285db0d248f08a4d036a02f498482ed08b2460c98f42ed845a18ea05ec0bd0692294a05ec349017a478452640bd85da0d2405e42ed8c2e0d244fd8bbd108a478439c937d14990b1619b8072852b1584108c86d1f41081e26c913308f6210425241dfa29a1ce417640f3922e077c103909e81d747140ce408ba3c2022a050c30501e1022e57380a101d6135c04540eb8e321c6c83c40a18d9a09ca045c08b23c21b34541408b8d9a090c05086cd01162d4c36780f30cf603ac8e487bf0f7a1ce437e8b410c262a2c6038a1a81d70d3450d40a18d9e0282045c6cf0d961b345198351042206d429e808b058a0a54177830903f203aca3f928124fe0d5c7e5408b811629741dfc0070031022e1a8808b0e321c6c828408b8a4a0d4410881b50a7a022c945830910ea1cec8738aed077e03aca3f927f1f990efe0fc8a8681d71c6c7a7408b95160d1408281b50116049438d92bf01d63b721dec1b52305032e06580088773398c07f43b581ee06b4a8c948287633c6493e90a4875317bc04243a187e20584012438786a2559a15cc2b920210e162cb837d83161282192c3251491067e291819e842b29341a481ba800b001410a4377800a150a0edc00503b5057e002815e86b300142f9427f800a09fa1abc0051735025e002809686ab00145d54353800a2a3a1a5c005153d0cfe002895c866f001446440a7800a029a197c00517090cb60028bd686530014817425f800a097a193c00526f50c96002933a86430014637431f800a1cba189c00513bd0c2e002894a860f00145ba4301800a2c2217dc00515a90bbe0028afa85c700145dd42db800a309a16cc005168d0b560028ac285a3001461f42c5800a313a161c00517c10aee0028b32856300144b242ad800a258a154c00518d50a860028bcc852f00145cf4295800a3132147c005183d0a1e0028ac6850b0014470427d800a237213bc005164909d60028b6e84e300145a8426b800a2d72134c0051451099e0028b6884b300145bd424d800a3062125c00514d5091e0028a0e848700145464241800a29f2119c00514ad08160028ab88407001461b41fd800a1aca068c0d1236507a60f481fd20d2126c76141fd893a126476341e9966a41da0f2c86f28ba0742052c03509a202941a18405080e0a6c01841df87b60f7459141cba64e53745b241bb800a2a9a0d4c0051535067e002915082d700149904169852a0aea0a8c13b09962972088c34500d9042e1548aae811f1d1c07b8629011e1f2c0f240f98bae2c02078c0a1146e0004002810b146603c40508a3701ce28f451f84d91482149c517851d146a27ac1c4847b0d4645bc2de887f061a0c3c3f887f91026284c25285f710a64314091856b07a228b43af80f90fce28c41e185c48217001452080f1014228dc004851d146903c651889f9000a29040788a4322c621f439c815125a228b41a2834d142601b49618701146903c605091e1146d028608889f91462028404580b901e214c429e81b5160e4c042728e6881e328c405c8e832602237a050c005022202845168a4114860d2c50980f701e228d429e8a3122c621fc43e87f11026433439c925f021605ec51e86210d4648942f68a2f170e059419786770ce605ac51f40a1814228cc0788a35090a05a443e8739033e49bc517419f800a29049458a3e82d3290c8b18a3081e300145218a4101e221ac42f937d10fa177c38a40f1800a290428c90b711f502860028a430d82290405092411469028600280a114861b0444d889f1482044435184d70af205a492585470e260e8451f40a1800a290c12c8a40811728cc04580f11479022e0458a35014228fa045ca33033e022c517419f800a290428f8a3e811728cc51f80051482146426d82ef0116284c0038a2c8143001451984db148202845178525245a4a2a050ca31014200143228a3314821b2c0cf817b0f1210e20cfc0050d961c443228a33148217242068ff30e6a) (ReplayFast.packedGroup 6 0x2da026c13d009a0dac6f98d8901aa03dc14e8057057a0ad40478eb9044e08642b590531fa21d7c19c875100320874054865f081643a41bf944e80af37cc7da821f00ad016601a836b00e6034407980ab000e0162055c15301560a2c148812e81570f240a98d8901ee0b2c07a904b018a01241f7905301c202aa07ac3d9079a41349f9904881e70ae403940d182a6089c10c90531fa20ba49c840c5803211ac32f9453016f414c055c3dd2099025e82583db07a6414c11b9046811f0dac15e8eb9028637cc06a805680b300d4039836b1be6035414281b100af00e414e80d10e861d6c006877b1d72075c15e8fb4806b3dcc0ce8f590032004c039815905aa015c02c86450069016615e8f49056e03dc14e801305aa016424b80f11e9e04749868779069d01660098287063e0b5400c830300b21adc2de8243033606a4928824b05a6100c4db405981ee4ea406385bd0485015e1918355264608bc3cb8f4f155a091a01ad1e10376348c07b82b709be3e0402b8273044642aa019d11b07d206fa00bc60f005e00cc5fa8581024d0056301860f0daa134c26684e707022b843dc4007800e005400980352692023c0098007002a00d49a485f10d4601642be801714ce2974360916f08f629a443f841f09b21fe407884af167229941d98a5a802f004c01a8007002a4d242f886a30dfa016406290cb10fe204c3f8887d0bc215f4373801702ca05e43d68a4914a61b0423d8b4513d6214452a818b071209e42de8207012d005e0098035000e00549a485f10d461bf42ef8059219622143e2887f102622043ef878b0bca179c2be80ab116622c45378a8b14021adc22580168157001c06290d9091a1a1c23c8681002600d49f18015269217c45a086a30dfa177c02c90cb110a1f1443f88130ff222043c5887d0bc2184c2f3857d23a61b9c3608051027e214407a8463168a27ac731935b015648cc07980b70b925222079c6c10d0e1a0440987f914f6107c2de84d90c5e17dc21380f10606043c08d8a1902d20ed205bc0b7218a1f6c55b40b7a43a118c2d39483016e07ec072818f12761544079811309b22354506932504c64a4a089c3c3156e109c51140f590261fe453c8abd0b7a1364862830f0c5e214c21383c301ea044c1d587610b89031600980350ea90166062805915cd031655493b514d900d60038015006a14f418f4035806a001c00a808f80022aa201ac86b216e001c8b1916f006a29cc02c8a6e806b21dc3e288750e7621ac3b590b710e21fc43518013036a148c3d990dd25a6023c1b8837309c2137438980d9044a19c413687cd0f2200d42d8408f836a148c2a54007800e023c54e80c5011e1a8c0038a9d116e22ec00d853d002617c437e857d0bce177c2f28a99248a1adc387888110fe1e2c3ef8813089629c45018017a52602e42bb826304ca005c22140c590d642dc8b18a70811f001c20e80130ee1006e003801b15521074548401b800e06d40098327011e22ec45b8a9d00364b7c3d9934909c2137439d886b10ee152c85b87c525a60dc41b982251619023e00981df10fa06d49a4918310d6459485e85eb0e2a2b12003d1e1000d00d6a5b804b0355001e0038ae7036a00d48c18a7a806b004c3ae8006802f0f348d04007800e005600b8035002a004c0da808f090a14c41169259018a2914292915310ee1f1404b8370818b03141958819033e19d44fe90e713fd03164fb8a170a4a1c1450c4097942a0c3452a408f802a06d401a8013011e499c524408f802a1a8c291937123cd005e01a8015002603c404780c5036a005c04b8149278a3dec7c28b610d1a00fc38d80f70a25005e00b8015036a031401a8013007e0d747b94111807e2b72062c03506ba03c400a808f006a094c981915d012d023e0788035002a004c29880c5007e1c8404781b526063be40928a4912d6286a062c0c5035e03c400a801324ce14c401a80970029031600a80c5036a148c43040c58e3203dc29886f1057e14c40788035002a06d476e8125012f29241188a8a811f06d47b94035802a004c0918035036a28643e98a1726fe499c50d403582f200d41ad80a4806b1a940bc801501e209743df87bd0f4a1ce497291f9006a006432282df048a297200ad1e115cd001e00c91e1000e292c54c90d70d322a4419391e6800f005454c91e1152206d40038a5f012e047a00aca9923c22a440da8013143a0c341b880130f7a1ce419392fc802704448f0808f03e6004c1a284b7153200540788a9d083e2a0450180f1153a16541b2823f02722a540fc912114e1005604781f3096e0d140098019003a2a7454c8699051a03dc501838b10fe21f43f888130e7200543c1860f018e2a04253820714be0e244974015811e004c0f98a9d153212dc1a28a03071621f439c887f1026006400e86b70d32044411c86df002a169c062423982ca023c0f98a9d1532280c35b836904bd031614683150472129c21b8b7914be061c4db4015811e07cc54c8a9d140605941c588810fbe1e2c16786b7116e031400a826e818b023c0f98a9d15321adc0b28a03071622043ef878b059e22dc12d8015818a29c431f801484b70d1404781f3096e004c54e8a990d6e006400e828102ca280c1c588810fbe1e2c31f82cf116e47fc49d8a71002b523405c836b0362005412d428182ca280c0d7825fa91a)) (q (ReplayFast.packedGroup 6 0x7c2988167001a060c0078721014e2b9c09e8027033e41da007c1670046007c282800d001e2b9c0c285310e42013400980571fee0d9c811404da09e02dc826400f871e003a006c01f004614c4282804d001a1bc438c805d00461c84573801f02ce0034416818929660cd41d7849b160101761f1803e801b008c00f850500ba0a24298810515ce059c390807524024d6c0064075875e1284009835680bb2b9c0b380230a62007c026835515be1c84a59877509421fbc162404d82f2007e011853102ce1c84573805d009a007a02ed301004651fc57387210e3214c402e81670de24dc45bf8383260620e404393cf03fa0d7c01780f504190176011853102ce1c84573805d003e05745bb800f01c60e3ca22813d172a2e645bf405d95ce008c390853102ce01d4026c04d041e009e5cc80dc803f008c00f805d004614c40b380a30de25374105802715460d5c5c18013036a1f4c5cb8095080223d4052833f032a024c0d6405d80ba122c128405d8046007c0118531014602fc1e3805d29ba059c0ca9473036a026a02ec0230a62059c3908aa30aba2e0a013c7210047059c0518ae70046075403c808d004e4b7402e808b053e0bcc068848517a61ac405d835503fa0564a50803f124d0346051802300f20234013808b053e0bcc36793e303aa2b9c0b386f107221cdc06887a1072e1a0428640dd97062e5c3828af881a306d41648b831f39022e0b3807915ce1bc404582ae804f008c03c8ae702ce034435880a106363cc401391f501d90346051802300f202349f18ae702ce034414f9327026a1e8401380dd01410346011807915ce059c37880d10246022c050831b004d0346051835d011902fe3658390811b21a48558955017e0432045d1db26c6026408e40798046059c286850f27c644642468407279e2b9ca3482e717323d0478b81a51d01008e0b380a300f21c8c8558689011602340688023030210ac1aa905081a32b9c0c282af29661f62046c07901462cc430781dd15ce059c081828302620344157407d80260d6203cc079022206040bc8177010a061403e81c9039e051c16580fc80fb04440c1807902f205dc0be813d030a51fc0c081dd15ce059c04680fd001e49fc144807d24aa465c2488325033e0ec2046c111030601e40bc817702fa04f40c28085030254040ee8ae702ce028c37881a306aa0734110808d0e3605a4050816c811b1aac5a78a2717ea023485683c0839b0d54a80808f074a12420bec0a327122ddc06881478c1e2d340e640d181a21e82088c07903ba2b9c0b382af23ea051c32380b78a460d5a03cc1dd15ce059c05186f10506537499392eb09d6020403c93dd055e02dc17f846f02fa28841aa811083bb059c05186f110d212141ef8bd30206077403e80792312224c1f281fd02b2230a0eec0a310d2059c1ef848517a62b9c378876503ba05e45e8833083bb10045e782ae82cf09cc2428531014621a4366945303ba034494181df03c607cc2038167015e1d8a0f9d48f04e5078e139911f066609cc2428167007d077e122827283bb09cc29884850c1e142a046ca5d167e09c40468aca83af00fc42641d1aaee06520e5d0352086511c7e6419784c228e41b58efc82bf4b4c0af417382f20d8a034c4050802183c0ce8197109a4d6c0b9850700d201e41099051225a224c17881d0837f00540fe41bb93623ab207fc049156203fa0d5c31927d606ac14d80fe835718a473193eb067a05c407f4019925e0062021c043003105f6388801882c32d1400c4159881a00620a4cb390031050e0ff8018827f26dc00c413d967a0062026c04d003104e6a448018825f07d400c412796f20062092c77d0031047e5a18018823b0f2c00c41138dae0062069c0d30031043e4f5801881eb10c400c40f39dda0062066c0cd003103861cc801881ab05f400c40d185be0062067c65d0031031632d8018816f196400c40ab8cae0062054c6550031028e3228018812f190c00c40958c4a0062047c62100310226231801880e711ac00c40718cce0062032cad10e124f4431e89fe8087188402140638396041202dc013069501660bc8386809b1bc41ff40498c52078c1dc40398d6e1b04545403584ea09fc15d401d84b20a3c3548a5c8023031c9d4400d801a01cc0cc83b70339003601a807300923784067800d0022006432f8ff5003a00e47fb854515cd00e611e9453074100763248de10a7a3fe420b845d0fc61d340544011809200d47f480131bc200447fa801916862de488b801d136e3fe420b824a803b06d410a401180923fa400c801d00223fdc0098039009a015e1ab8ae68073357c07b8039009b15547fd40398032194c32c831f0d9a21a48fa831d0d210046039816107d9003602480351bc2033c03982b900c6378414e8fab00723aac3a9800d00224bd201ccfab00ca0f246af80f7053a0adc08a80390e9e1ddc0eb81dd261a06f42ba83931f8a3fc411588ff012a0bac04440399f56018c02d8065079200e4054840b071a3fc41d38ff9040200647fa865f2905012614e803500e60dac06a8df300b23be402680571f6a012415b8eb90d0a028c2b540499b1203dc1658049018a412c1e983d9079a411c826904907ce01c2024c2cb02b20f2407b804920a600641e883d7290641249fa904680af0f2411a8097018a0fbc00c946d0cbe) (ReplayFast.packedGroup 6 0x4082028d35b02b5008601a8069009a010c14e80a106360094812902100a2016481280330042064c757849b0aa2408a010c095024a07dc9059579030a0082028c40b082e37ac06d818b0322056a01ac069053a028418d835500690136034829d01420c6c813404380b20224021805101220132029c013002101462b08058809b01642aa8059000a010c044803300e60a74050831b00221dd48ff956d013e29d4293860a808701a402c8561053a028418d804301f62552021c55500b100f62748058804b001c16a85a7004a002201bc1db05a1009601292ee806b00fc80a4025a61e128a011c2a51d8d00460118011006600d40d44023802200cc1548b0b0135004616a81a9001a09a402e86b70e2622143e2887f10261e6c44087ab0fbe1e2c008802301120a4c18684a3217e169c26a8025068a091c01b837504c2047c120839d068100de1238089035e0dac2b185a700ba090403280b91ad6034c12a859300a1009602e86b7217e128c1ee85a7061a022404a840b052614f48d381c1034e09841138071023e04949ad809700c200dc0498024806f00ec01e8042804b039c13081b3035e1d143f2845d004a0ccc0c9890f12360b9424d9038804b253c1728a4e8047039c02e800d0a7a008c15082bb05860ab415886b7061a009438991a7034e21fc0d881b31026128c85f83dd044e1d143f2803500661174044803f00ce412a01ad25b00b900960068354804701740068023144e09ac35b802502de1c4c96b887d219a0bec2e9805a804b0174006804d0047017424a834700ba21ec154401180ba00340088377006a008c40f887d219a00949cc82c2804b017401a8023103e21fc3d2880d03e2204c13d85872262169c26c832f172603cc03b402380ba0a5c24a8306802300440118301013621f48a6882f0065004602e800d01420c6c035801100d205d46b890251e5a4b4c43f81a905aa13e40434023812a0224731824700230034134805d001a0c6c05080690c7e03c413d90271042156408d8022801b001c0d48007001a11f4008400d801a001c0b782328023017412083fb08e50036003800d00c6022407b86f5051a0d4403a809b10fe21f43f88813229a11f4012803702ca05c4281809d07e6004406380530092029201bc68706a20a3404a80f70f0601543029377104e0dfc53b80a3022a00da012c0f7000e0034031807508fa026c43e914d10fe204c3f880950112398c06183510e8e0a3437a823b00ca0eb404e816501de4de403d808d0049027602e8039012a140c57183f305a20b6c216869d013902960b28095000e04fc1108187012e0b1c1bd830308f2140c1fd835305a2484c101402585ba0d443a380950112398c07b80bd006201bc0e180e1085a23fc1f78025047610dc5048065031a158a03ac351051a026c03a887d02ca453405283fb0481029623e8502814703949af807080c7146c019400d800e03dc051828d06a2026c43e914d258e02940b292bf00c6029c00693a6814f0b5c2ac82e6814b4b1c058816500e9028e02e847d09fa0b0c36482e28137057c02e405381ee031c02940998a7a0162049cbb70625023638b80fe81174d6c1be408781e2198c134402b8e2a4b4c0ab400d801a00aa004c00d001100d60068034810b003454e407b801a0b3203cc00d0c0101d6006955280d700341904069801a0d92033c00d06c50196006853a80bb00341434059801a0c7a02bc647030a0b9a028c0070409013615d887b04d5010e155866d056500ce003824a805b482c9ad8355001a0664015d3e528d20264267402783da079c04780708047030c0904021a312048200fc551000900762958004803704f400a401784e20ecc1334015800e0b540038015000a00042958039000e1c4c43f88130ff222043ef91e108f613642de8051217e0c3c1888241102643143fc885307a217dc26c847b083e1a743f8863d0786006c0a4801d0616005a00dc8cb049a005e1b7802d0e8612943e483950b890056002852b0485002e1a2806d06a900260038286800b1bcc0058085037206dca80802b005e001400f801b0012066c24286d50282448c88c8355023200540fe85fd030a005c09780330b1607840c784e70921006e00d801f801605840c193e28037002c2af8085005e4f3c00291e1005651a4a80801b019a0e941b18b73030207a200dc00b010a00bc9e7800523c200aca34835515fa06141b18b72800b002c042802b28d200bc0db837902f201641fe806700d64f3c17383a90abe158400280a103ca3acc919864d0276054429382da800b002c04281b7005601641fe81790a1e143434085610c0617f4343806d068a06e4057802f06f24f3c033801b03e2071c1048af70086049c06a82a30b4e000401c80050e962aac032870927a219045f2401b85320bf419187cb27b100560659123010a12140df80088017002c89180cb2a020de404291e1276a002436a8485033607f400a911d0036158c00f912906aa00fc0348363157d007e03d81d6803700242ad814280174784042802b0016030c14f81730fb1003e8f08360801753740058085005e54fc2b191e106c60214015817907fa0082005d4dd010a00bc09881372a7e054c0409501001e002c92c839f03d1003e8b681c7035a0d5401f9050801b4784006801b15ce09040da82d5073606a2006d1e10046))) (q (q (ReplayFast.packedGroup 5 0xbe02c8011010a011c9e8402780b200940008125006615640dc83cf00260a740388027011e00bc0f793cf01064e84555403580b200d40dc80c0806b00d49ad819c806b019c1998824805b0004085802d00ce0a9c085800103760ccc0ca935b008606841b68f2e805b016401285590322049427f803280030164000856100b2039c000802d03220d140d78261003600448b092d0805b004c000802d006a16b40094043959e380201ec067209d00a602c80110d4a187c8f7886b22ca44ec001c085008e4ada000c001004a004c0168021053a4354021800300521bd4abc9445009a3db47d18f9b1c5e08a40a686db00963e0c1f288d5007a02d40598af2809b016400080430026009414e90d5000600a40109579288a1bd4016804d1caa3a1473f84bb04521b6c73482f307ca38fc46a804f007a2ca406b8e7b0112033c05583d4807b039c1ee803c809b039c0098021004a012c0d080c91e5e3d1479c8f3f0452053436d83dd07ca235401ed3250aea07f2014c03f06aa397c79981a11ef1000e07380590002010c86a8013005a0a7401480c50152013403f814f007a1bcc00a8401007e000c085403d802600b400090d5008600a406280a9009a053c010803d00c9013604c80590026040c0128131290e12a400e8ad9038a360c6648dc11a5e372c06486db11aa181a021c0590eea158a014c01302f200840128065098e1b5409c84c5047600b4021835f005209241fb4043802600b41998043030e039408540438666004c010817900ca04ac14e80ea8053004c0bc802100ca1b54149802d053a0cec08481890d2d00060098021053a0554014812d0232000406f935b1525000602c80130052130401280210daa04e425e801d042205942ad801115b629c400084ef005500a6009953f020e00a4017815525d65374016829d03d60744a5e80ad21b20a9ca37806510d900b614e89088027016401680a700b200b40098b010ab241ea009c059005a019c0bc80130ab2010c07c401380b2019c0bc80110666004c832402d853a00b499180c0805b0134016829d26b64c0406180c1032a00a4099404da41600b6016829d009a00fc1aa8efc809b0b5c07c81790087014c02c402d80b200b42ac80a700ae060401ac0e9021500b602c802d0ab200b402b82e703020eea016c2d7160239240cb833300cd008614e8069006a008418c80550086013420580a1063600b406d80af00a20404090402d81420c6c04f8121204a00b420b8de8809b01642ac804c80870164026855900b200cc010803500d24fac037813f053a010c0d581ed01420c6c80a8257005a061c0ad405580d2010c14e80a10636) (ReplayFast.packedGroup 4 0x4c1748113005100260018001053a004c012811f00420b9401f83550011006607380990006000414e801302a60c8c11a941b00420b941748025059e4d6c0208ff920fa41cc7e98fbb07b6036410b87870fd6116c02284c320f5000e009829d223a006402c800300e602242b0884c8033016400180010032008c199855500b247d414a4023804200040018019052605fc010829d0d2e4fb417c86d500ca41ea00cc05900ce3fe4812836d1f06155c83d40038032000c0119024803300940008003023e0084004801905260d0c0c2860a80330a7401f4009a75200f2001c01300420bc40128001023e00b403380030682059403682f30dea044c09383bb005200cc0178018800701640738099004a0004009802d006a019c37a802105e6086c08982f1024e0d141998027127605141088551000600cc04a8e630032446c017801d24de122c2469491006202040de83a30aea00240159099206a424484586db0b8d00ae012802102260b3c196824f0076072c186803680134b4443590b700560022017c0590712074c009802100220194619812b025a0b042c2817a8007039c02c840b002a0044352861f03b2000a013c059068a00940008013005a0084179811305ea15640c88005024a004401986a525a2187c4359165004e18b401783f92179)) (q (ReplayFast.packedGroup 3 0x48c00e801502c2003c47a808b0cd5006602c8019003a000a00cc001144e028403c85bd1435004e00084d5002601e4513869d000e4a5413b401380b2007c006400b80b2017c9ad80050de614140c3837b066a126c1d7400980b205849ad816b003a003c47a807d09b20eba000c05900020a7400580528003001c04c80e700b2017400183290002007401c870f110a1f1443f881309ee005420585291022091c142827d05aa128c85f8ad72b3e089c0d9814a80070164003801080030084009800305ca000402c855520f5000602c80e70002000c009802105c20b94012811f0032049400d803300120d0c0b280250042) (q (ReplayFast.packedGroup 2 0xc513801d00ba09c416c92ef0b7a21fc05087f90292005c429400d80b2001c0088059003e001c000826900b2003c0db8117062e058c094828b0ff61d1c040800d01ce016400a8161021e0224024818b11fe4362007c0e700b206dc0098019022e006c09180150012003a00dc059001a0062007c0e700b2) (ReplayFast.packedGroup 1 0x1ce016400180010246003400e8005002a1004a48816126b615642a88007070a2c042cb834500160022003c12300cd000600380590002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30560 : (runProg 6 (evenMask 217) (s30560,get4 s30560 0) p30560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h42 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R Z7663 u110 110),(R u1 Z4 1)⟩,⟨Z942,(R (R (R Z5064 u22 22) u86 86) u87 87),Z942,Z942⟩,⟨(R u117 Z1905 117),Z5683,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),(R Z6897 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3884,(R Z7800 u47 47),(R u68 Z172 68)⟩,⟨(R u57 Z1250 57),(R (R Z5157 u22 22) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5858,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2933 121),(R Z7028 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4228 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5286 u87 87),Z1393,Z1393⟩,⟨Z2320,Z6234,Z2320,Z2320⟩,⟨(R Z3182 u64 64),(R Z7259 u31 31),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4508,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1698 65),Z5477,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,(R Z6518 u110 110),Z2601,Z2601⟩,⟨Z3500,(R Z7456 u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7699 u31 31),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z5082 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1950,(R Z5717 u103 103),Z1950,Z1950⟩,⟨(R u117 Z2780 117),(R Z6929 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z228,(R (R Z4132 u22 22) u86 86),(R (R Z7837 u47 47) u110 110),Z228⟩,⟨Z1293,(R (R Z5173 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u42 Z2157 42),Z6006,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2951 57),(R Z7091 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4280,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5323,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u42 Z2359 42),(R Z6314 u31 31),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u128 Z3247 128),Z7300,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4596,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1761,(R Z5521 u103 103),Z1761,Z1761⟩,⟨Z2662,Z6606,Z2662,Z2662⟩,⟨Z3572,(R (R Z7483 u47 47) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R (R Z7727 u47 47) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5100 u22 22) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2002 u47 47),(R (R Z5751 u103 103) u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2822 53),(R Z6968 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4163 u22 22) u86 86),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1331,(R (R Z5189 u22 22) u86 86),Z1331,Z1331⟩,⟨Z2224,Z6077,Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R Z7134 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4348,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z5366 u103 103),Z1498,Z1498⟩,⟨Z2467,Z6382,Z2467,Z2467⟩,⟨Z3351,(R Z7389 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z819 1),Z4650,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1814 u103 103),Z5555,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2683,(R Z6676 u110 110),Z2683,Z2683⟩,⟨Z3617,(R (R Z7561 u47 47) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3862,(R Z7759 u110 110),(R u4 Z154 4)⟩,⟨Z1182,(R (R Z5131 u22 22) u86 86),Z1182,Z1182⟩,⟨Z2068,Z5827,Z2068,Z2068⟩,⟨(R u128 Z2903 128),(R Z6998 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4183 u22 22) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1370,(R Z5226 u87 87),Z1370,Z1370⟩,⟨(R u42 Z2255 42),Z6138,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3075 u64 64),Z7196,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4412 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5399,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u128 Z2500 128),Z6462,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3418,(R Z7431 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z894,Z4704,Z894,Z894⟩,⟨(R u68 Z1851 68),(R Z5584 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),(R Z6820 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,Z7638,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R Z7675 u47 47),(R u1 Z9 1)⟩,⟨Z958,(R (R (R Z5068 u22 22) u86 86) u87 87),Z958,Z958⟩,⟨(R Z1919 u103 103),Z5689,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3930 u103 103),Z7818,(R u1 Z176 1)⟩,⟨Z1256,(R (R Z5161 u22 22) u86 86),Z1256,Z1256⟩,⟨(R u121 Z2125 121),(R Z5866 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z7044 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4244 u87 87) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1401 32),(R Z5290 u87 87),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2339,Z6254,Z2339,Z2339⟩,⟨(R u128 Z3199 128),Z7266,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4524 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1712,Z5482,Z1712,Z1712⟩,⟨Z2608,(R Z6536 u31 31),Z2608,Z2608⟩,⟨Z3538,Z7463,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z7703 u31 31),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R Z5086 u22 22) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,(R Z5727 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6939,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4136 u22 22) u86 86),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1305,(R (R Z5177 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7108,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z522,Z4300,Z522,Z522⟩,⟨(R Z1469 u31 31),(R Z5329 u103 103),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2372 u14 14),Z6326,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u128 Z3298 128),(R Z7339 u110 110),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4608,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨Z2667,Z6622,Z2667,Z2667⟩,⟨Z3585,Z7502,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7734 u31 31),Z88⟩,⟨(R u117 Z1067 117),(R (R Z5106 u22 22) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,Z5802,Z2033,Z2033⟩,⟨Z2859,(R Z6978 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4168 u22 22) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1338,(R Z5193 u87 87),Z1338,Z1338⟩,⟨Z2236,(R Z6088 u110 110),Z2236,Z2236⟩,⟨(R u57 Z3015 57),(R (R Z7142 u31 31) u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4360 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1504 32),(R Z5372 u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6406,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3357,(R Z7402 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R Z4662 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨Z2693,(R Z6694 u110 110),Z2693,Z2693⟩,⟨Z3633,Z7578,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R (R Z7772 u31 31) u110 110),(R u68 Z160 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z5135 u22 22) u86 86) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2073,Z5833,Z2073,Z2073⟩,⟨(R u57 Z2914 57),(R (R Z7005 u31 31) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4190 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1375,(R (R Z5255 u87 87) u124 124),Z1375,Z1375⟩,⟨Z2275,(R Z6154 u110 110),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7221,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4472 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1618 32),Z5410,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6478 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z7438,Z3430,Z3430⟩⟩,⟨⟨(R Z913 u86 86),(R Z4712 u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1859 68),(R (R Z5660 u103 103) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6829,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3694,(R Z7643 u31 31),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R Z7683 u110 110),(R u1 Z15 1)⟩,⟨(R Z968 u87 87),(R (R (R Z5072 u22 22) u86 86) u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1935,Z5694,Z1935,Z1935⟩,⟨(R u117 Z2752 117),(R Z6913 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4124 u22 22) u86 86) u87 87),(R Z7823 u110 110),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R (R Z5165 u22 22) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2137 42),Z5962,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2943 121),Z7074,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4252 u87 87),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u32 Z1413 32),(R Z5305 u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2346 u110 110),Z6274,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7275 u47 47),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4538 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u42 Z1723 42),Z5487,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2613,(R Z6558 u47 47),Z2613,Z2613⟩,⟨Z3547,(R Z7470 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7710,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5091 u22 22) u86 86) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,(R Z5732 u103 103),Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z6943 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,(R (R Z4153 u22 22) u86 86),Z281,Z281⟩,⟨Z1313,(R (R Z5181 u22 22) u86 86),Z1313,Z1313⟩,⟨(R Z2212 u47 47),Z6046,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),Z7120,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4312,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1475,Z5336,Z1475,Z1475⟩,⟨Z2439,(R Z6338 u47 47),Z2439,Z2439⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7350 u47 47),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4624,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1779,Z5531,Z1779,Z1779⟩,⟨Z2672,(R Z6642 u47 47),Z2672,Z2672⟩,⟨Z3594,(R Z7518 u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R (R Z7738 u31 31) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1139,(R (R Z5110 u22 22) u86 86),Z1139,Z1139⟩,⟨Z2039,Z5817,Z2039,Z2039⟩,⟨(R Z2883 u64 64),Z6984,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4175 u22 22) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1343,(R Z5202 u87 87),Z1343,Z1343⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨(R u121 Z3039 121),Z7176,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4374,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1532 78),Z5388,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u128 Z2486 128),Z6426,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3376,Z7417,Z3376,Z3376⟩⟩,⟨⟨Z859,Z4678,Z859,Z859⟩,⟨(R u4 Z1828 4),Z5567,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,Z6725,Z2705,Z2705⟩,⟨Z3642,(R Z7588 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R Z7782 u31 31),(R u68 Z164 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z5140 u22 22) u86 86) u103 103),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R Z2079 u103 103),Z5838,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2921 57),(R Z7013 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4206 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5263 u87 87) u103 103),Z1379,Z1379⟩,⟨(R (R Z2292 u106 106) u124 124),Z6194,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7239 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4484,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5424,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6497 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,Z7442,Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z4724 u124 124),Z917,Z917⟩,⟨(R u68 Z1864 68),Z5674,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6837,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,(R Z7652 u31 31),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7693 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5077 u22 22) u86 86) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1941,Z5700,Z1941,Z1941⟩,⟨(R u53 Z2756 53),Z6925,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4128 u22 22) u86 86),(R Z7828 u110 110),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5169 u22 22) u86 86) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2147 42),Z5986,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2947 57),(R Z7078 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4260,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1441 u96 96),Z5318,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2351,Z6298,Z2351,Z2351⟩,⟨(R u128 Z3243 128),(R (R Z7287 u47 47) u110 110),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4548 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1739,(R Z5500 u124 124),Z1739,Z1739⟩,⟨Z2639,(R (R Z6585 u31 31) u110 110),Z2639,Z2639⟩,⟨Z3560,(R Z7476 u47 47),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R Z7719 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5096 u22 22) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1978,(R Z5745 u103 103),Z1978,Z1978⟩,⟨(R u53 Z2818 53),Z6963,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4158 u22 22) u86 86),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1325,(R (R Z5185 u22 22) u86 86),Z1325,Z1325⟩,⟨Z2219,Z6058,Z2219,Z2219⟩,⟨(R u57 Z3001 57),(R Z7128 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R Z4328 u103 103),Z546,Z546⟩,⟨Z1490,Z5356,Z1490,Z1490⟩,⟨(R (R Z2452 u79 79) u103 103),Z6358,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3331,(R (R Z7366 u31 31) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z799 78),(R Z4639 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1789,(R (R Z5539 u103 103) u124 124),Z1789,Z1789⟩,⟨Z2678,(R Z6662 u47 47),Z2678,Z2678⟩,⟨Z3613,(R Z7528 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R Z7751 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,(R (R Z5114 u22 22) u86 86),Z1152,Z1152⟩,⟨Z2053,Z5821,Z2053,Z2053⟩,⟨(R u128 Z2899 128),Z6990,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4179 u22 22) u86 86) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1364 u31 31),(R Z5214 u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u42 Z2245 42),Z6122,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3061,(R Z7184 u110 110),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z586 68),Z4388,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5393,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u128 Z2490 128),Z6450,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3412,(R Z7425 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R Z887 u22 22),Z4694,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),(R Z6784 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3675,(R Z7624 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R (R Z7788 u31 31) u47 47),(R u68 Z168 68)⟩,⟨Z1235,(R (R (R Z5144 u22 22) u86 86) u103 103),Z1235,Z1235⟩,⟨Z2083,(R Z5850 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7022,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4212 u87 87) u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,(R (R Z5282 u87 87) u124 124),Z1389,Z1389⟩,⟨Z2302,Z6214,Z2302,Z2302⟩,⟨Z3175,(R Z7248 u31 31),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z635 78),(R Z4501 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1666 1),Z5446,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6513,Z2581,Z2581⟩,⟨Z3493,(R Z7449 u110 110),Z3493,Z3493⟩⟩,⟨⟨Z935,(R (R (R Z5058 u22 22) u86 86) u87 87),Z935,Z935⟩,⟨(R u53 Z1879 53),Z5678,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R (R Z6878 u47 47) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R (R Z7656 u31 31) u110 110),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z7670 u47 47),(R u1 Z5 1)⟩,⟨Z943,(R (R (R Z5065 u22 22) u86 86) u87 87),Z943,Z943⟩,⟨(R u117 Z1907 117),(R Z5684 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),(R Z6898 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3885,(R Z7805 u47 47),(R u68 Z173 68)⟩,⟨(R u57 Z1251 57),(R (R Z5158 u22 22) u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),(R Z5860 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),(R (R Z7031 u47 47) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4230 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5287 u87 87),Z1394,Z1394⟩,⟨(R Z2321 u47 47),Z6238,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3183,(R Z7260 u31 31),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z680 78),Z4510,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),(R Z5478 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z6520 u110 110),Z2602,Z2602⟩,⟨Z3503,(R (R Z7457 u31 31) u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,(R Z7700 u31 31),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z5083 u22 22) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R Z5721 u103 103),Z1951,Z1951⟩,⟨(R u117 Z2781 117),Z6934,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4133 u22 22) u86 86),(R Z7840 u47 47),(R (R Z249 u14 14) u22 22)⟩,⟨Z1299,(R (R Z5174 u22 22) u86 86),Z1299,Z1299⟩,⟨(R u42 Z2159 42),Z6010,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7092 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4284,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5324 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u42 Z2360 42),(R Z6316 u31 31),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3263,(R Z7303 u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z710 15),Z4598,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1762 u106 106),Z5523,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,Z6610,Z2663,Z2663⟩,⟨Z3574,(R Z7484 u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R Z7728 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5101 u22 22) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),Z5792,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2833 117),Z6972,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4164 u22 22) u86 86),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1335,(R (R (R Z5190 u22 22) u86 86) u124 124),Z1335,Z1335⟩,⟨Z2225,Z6078,Z2225,Z2225⟩,⟨(R u57 Z3012 57),(R Z7137 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4354,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5369 u103 103),Z1499,Z1499⟩,⟨Z2469,(R Z6386 u110 110),Z2469,Z2469⟩,⟨Z3352,(R (R Z7392 u47 47) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4652,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,(R Z5556 u124 124),Z1815,Z1815⟩,⟨Z2684,(R Z6678 u47 47),Z2684,Z2684⟩,⟨Z3618,Z7567,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3863,(R Z7760 u47 47),(R u4 Z156 4)⟩,⟨(R u32 Z1187 32),(R (R Z5132 u22 22) u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2070,(R Z5829 u124 124),Z2070,Z2070⟩,⟨Z2904,(R Z7002 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4184 u22 22) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1372,(R Z5233 u87 87),Z1372,Z1372⟩,⟨(R u42 Z2258 42),Z6142,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3077 u64 64),(R Z7198 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z595,Z4413,Z595,Z595⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5403,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2502 u110 110),Z6466,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3422,(R Z7435 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z899,Z4706,Z899,Z899⟩,⟨(R u68 Z1853 68),(R Z5657 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2723 53),Z6821,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3690,(R Z7639 u110 110),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7678 u110 110),(R u1 Z12 1)⟩,⟨(R Z964 u87 87),(R (R (R Z5069 u22 22) u86 86) u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1924,(R Z5690 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2749 117),(R Z6908 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3958,(R Z7819 u110 110),(R u1 Z180 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z5162 u22 22) u86 86) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R Z5869 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z7047,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4245 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1406 32),(R Z5292 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2342 u110 110),(R Z6258 u31 31),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3209 u110 110),(R Z7268 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4528 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u42 Z1717 42),Z5483,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2609,Z6538,Z2609,Z2609⟩,⟨Z3540,(R Z7464 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7707,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z5087 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z5728 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2787 117),Z6940,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4142 u22 22) u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1309,(R (R Z5178 u22 22) u86 86),Z1309,Z1309⟩,⟨Z2193,Z6034,Z2193,Z2193⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7109 u31 31),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z529,(R Z4302 u124 124),Z529,Z529⟩,⟨(R Z1470 u31 31),Z5332,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2428,Z6330,Z2428,Z2428⟩,⟨(R u128 Z3304 128),(R Z7340 u47 47),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z4612 u124 124),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1770,Z5528,Z1770,Z1770⟩,⟨Z2668,Z6630,Z2668,Z2668⟩,⟨Z3589,(R Z7503 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R Z7735 u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5107 u22 22) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2034,(R Z5804 u124 124),Z2034,Z2034⟩,⟨Z2878,(R Z6979 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4169 u22 22) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1339,(R Z5199 u87 87),Z1339,Z1339⟩,⟨Z2237,(R Z6090 u47 47),Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R Z7155 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4361,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z5383,Z1507,Z1507⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6414 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3359,(R Z7407 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5563 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,(R Z6696 u110 110),Z2698,Z2698⟩,⟨Z3635,Z7583,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R (R Z7773 u31 31) u47 47),(R u68 Z161 68)⟩,⟨(R u32 Z1202 32),(R (R Z5136 u22 22) u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2076,(R Z5835 u124 124),Z2076,Z2076⟩,⟨(R u57 Z2917 57),(R (R Z7006 u31 31) u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4194 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1376,(R Z5256 u87 87),Z1376,Z1376⟩,⟨(R (R Z2289 u106 106) u124 124),Z6162,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7229 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4478,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u32 Z1620 32),(R Z5415 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6481 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3460,Z7439,Z3460,Z3460⟩⟩,⟨⟨Z914,Z4714,Z914,Z914⟩,⟨(R u68 Z1860 68),(R Z5661 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),(R Z6830 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,Z7646,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R Z7685 u47 47),(R u1 Z16 1)⟩,⟨(R Z969 u87 87),(R (R Z5073 u22 22) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1937,(R Z5695 u124 124),Z1937,Z1937⟩,⟨Z2753,(R Z6914 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4125 u22 22) u86 86),(R Z7824 u47 47),(R u65 Z207 65)⟩,⟨(R u121 Z1274 121),(R (R Z5166 u22 22) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2138 42),Z5970,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2944 121),Z7075,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4254,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1418,(R Z5308 u87 87),Z1418,Z1418⟩,⟨Z2347,(R Z6278 u110 110),Z2347,Z2347⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7279 u110 110),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4540 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u42 Z1726 42),Z5488,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2623,(R Z6570 u31 31),Z2623,Z2623⟩,⟨Z3550,(R Z7471 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7712,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z5093 u22 22) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),(R (R Z5735 u103 103) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2809 53),(R Z6955 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4155 u22 22) u86 86),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1314,(R (R Z5182 u22 22) u86 86),Z1314,Z1314⟩,⟨(R Z2215 u47 47),Z6050,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7123,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z543,Z4314,Z543,Z543⟩,⟨Z1476,Z5338,Z1476,Z1476⟩,⟨(R (R Z2449 u79 79) u103 103),Z6342,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z7358 u110 110),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4636,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1782,(R Z5533 u103 103),Z1782,Z1782⟩,⟨Z2674,Z6646,Z2674,Z2674⟩,⟨Z3595,Z7520,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R Z7739 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,(R (R Z5111 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2040,Z5818,Z2040,Z2040⟩,⟨(R u128 Z2893 128),Z6985,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4176 u22 22) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R (R Z5205 u87 87) u124 124),Z1349,Z1349⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,⟨(R u121 Z3040 121),(R Z7179 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4376,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z5390,Z1533,Z1533⟩,⟨Z2487,Z6430,Z2487,Z2487⟩,⟨Z3378,Z7418,Z3378,Z3378⟩⟩,⟨⟨Z864,Z4680,Z864,Z864⟩,⟨(R u4 Z1831 4),Z5568,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u124 124),(R Z6727 u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3647,(R (R Z7601 u31 31) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R (R Z7783 u31 31) u110 110),(R u68 Z165 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z5141 u22 22) u86 86) u103 103),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R Z2080 u103 103),Z5839,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2922 57),Z7016,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4208 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R (R Z5265 u87 87) u103 103) u124 124),Z1384,Z1384⟩,⟨(R Z2293 u124 124),Z6202,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7241,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4488,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5425,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6501,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,(R Z7444 u31 31),Z3488,Z3488⟩⟩,⟨⟨Z924,(R Z4728 u124 124),Z924,Z924⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R u53 Z2734 53),(R Z6839 u31 31),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3712,(R Z7653 u31 31),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7694 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z5079 u22 22) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,(R Z5702 u124 124),Z1942,Z1942⟩,⟨(R u53 Z2758 53),Z6926,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4129 u22 22) u86 86),(R Z7830 u47 47),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R (R Z5170 u22 22) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2149 42),Z5990,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2948 57),(R Z7079 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4266,Z493,Z493⟩,⟨(R (R Z1442 u96 96) u124 124),Z5319,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u42 Z2353 42),Z6302,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u128 Z3244 128),(R Z7290 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4552 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1744,Z5501,Z1744,Z1744⟩,⟨Z2648,(R (R Z6586 u31 31) u110 110),Z2648,Z2648⟩,⟨Z3566,(R Z7479 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R Z7720 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5097 u22 22) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1981,(R (R Z5747 u103 103) u124 124),Z1981,Z1981⟩,⟨(R u53 Z2819 53),Z6965,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,(R (R Z4159 u22 22) u86 86),Z304,Z304⟩,⟨Z1326,(R (R Z5186 u22 22) u86 86),Z1326,Z1326⟩,⟨Z2221,Z6062,Z2221,Z2221⟩,⟨(R u57 Z3002 57),Z7129,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4338,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,Z5359,Z1495,Z1495⟩,⟨(R (R Z2453 u79 79) u103 103),Z6362,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3337,(R (R Z7367 u31 31) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4640 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1799,(R Z5540 u103 103),Z1799,Z1799⟩,⟨Z2679,Z6666,Z2679,Z2679⟩,⟨Z3614,(R (R Z7535 u31 31) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3859,Z7754,(R u4 Z147 4)⟩,⟨(R Z1153 u31 31),(R (R (R Z5127 u22 22) u86 86) u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2055,Z5823,Z2055,Z2055⟩,⟨(R u128 Z2900 128),(R Z6992 u31 31),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4180 u22 22) u86 86) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1366 u31 31),(R Z5215 u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2248,Z6126,Z2248,Z2248⟩,⟨Z3072,(R Z7185 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z587 68),Z4396,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1592,(R Z5394 u124 124),Z1592,Z1592⟩,⟨(R u128 Z2497 128),Z6454,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3413,Z7428,Z3413,Z3413⟩⟩,⟨⟨Z888,Z4696,Z888,Z888⟩,⟨(R u4 Z1837 4),Z5579,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2717 u124 124),Z6787,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3680,Z7633,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R (R (R Z7791 u31 31) u47 47) u110 110),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5145 u22 22) u86 86) u103 103) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5854 u124 124),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2930 121),(R Z7023 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4218 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5283 u87 87),Z1390,Z1390⟩,⟨(R Z2316 u47 47),(R Z6218 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3179 u64 64),Z7251,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z644,(R Z4502 u124 124),Z644,Z644⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6514,Z2582,Z2582⟩,⟨Z3495,(R Z7450 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z938,(R (R (R Z5059 u22 22) u86 86) u87 87),Z938,Z938⟩,⟨(R u53 Z1885 53),Z5680,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z6886,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3721,(R (R Z7657 u31 31) u47 47),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7673,(R u1 Z7 1)⟩,⟨Z947,(R (R (R Z5066 u22 22) u86 86) u87 87),Z947,Z947⟩,⟨(R u117 Z1914 117),Z5685,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6902,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3886,(R Z7809 u47 47),(R u68 Z174 68)⟩,⟨(R u57 Z1253 57),(R (R Z5159 u22 22) u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),(R Z5861 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z7032 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4234 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),(R Z5288 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2334,Z6246,Z2334,Z2334⟩,⟨(R Z3184 u64 64),(R (R Z7261 u31 31) u110 110),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4512,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1703 65),Z5479,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2606,Z6526,Z2606,Z2606⟩,⟨Z3505,(R (R Z7458 u31 31) u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R (R Z7701 u31 31) u110 110),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R (R Z5084 u22 22) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R (R Z5722 u103 103) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2782 117),Z6935,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4134 u22 22) u86 86),(R (R Z7843 u47 47) u110 110),(R Z250 u14 14)⟩,⟨Z1300,(R (R (R Z5175 u22 22) u86 86) u124 124),Z1300,Z1300⟩,⟨(R u42 Z2160 42),(R Z6014 u110 110),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2953 57),(R Z7103 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4288,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1447,Z5325,Z1447,Z1447⟩,⟨Z2362,Z6318,Z2362,Z2362⟩,⟨(R u128 Z3292 128),(R Z7304 u47 47),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4600,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1763 u106 106),Z5524,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R Z6614 u110 110),Z2665,Z2665⟩,⟨Z3575,(R Z7486 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R Z7730 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),(R (R Z5103 u22 22) u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u117 Z2834 117),(R Z6973 u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z334,(R (R Z4165 u22 22) u86 86),Z334,Z334⟩,⟨Z1336,(R (R (R Z5191 u22 22) u86 86) u124 124),Z1336,Z1336⟩,⟨Z2228,Z6082,Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R Z7140 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4356,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R (R Z5370 u103 103) u124 124),Z1500,Z1500⟩,⟨Z2472,Z6394,Z2472,Z2472⟩,⟨Z3353,(R Z7393 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),Z4656,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1816 u103 103),Z5557,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2689,Z6682,Z2689,Z2689⟩,⟨Z3619,(R Z7569 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3864,(R (R Z7763 u47 47) u110 110),(R u4 Z157 4)⟩,⟨(R u32 Z1190 32),(R (R Z5133 u22 22) u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2071,Z5830,Z2071,Z2071⟩,⟨(R u128 Z2905 128),(R Z7003 u31 31),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4186 u22 22) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1373,(R (R Z5247 u87 87) u103 103),Z1373,Z1373⟩,⟨Z2267,Z6146,Z2267,Z2267⟩,⟨(R Z3078 u64 64),(R Z7199 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z599,Z4415,Z599,Z599⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5405 u124 124),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2507,Z6470,Z2507,Z2507⟩,⟨Z3424,Z7436,Z3424,Z3424⟩⟩,⟨⟨Z905,Z4708,Z905,Z905⟩,⟨(R u68 Z1854 68),(R Z5658 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6823,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z7640 u47 47),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R Z7679 u47 47),(R u1 Z13 1)⟩,⟨(R Z966 u87 87),(R (R (R (R Z5070 u22 22) u86 86) u87 87) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1925,Z5691,Z1925,Z1925⟩,⟨(R u117 Z2750 117),Z6910,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3966,(R Z7820 u47 47),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R (R Z5163 u22 22) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z7062,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R Z4248 u87 87),Z436,Z436⟩,⟨(R u32 Z1407 32),(R (R Z5295 u87 87) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2344 u110 110),Z6262,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3211,Z7272,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z689 78),(R Z4532 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1718,(R Z5485 u124 124),Z1718,Z1718⟩,⟨Z2610,Z6550,Z2610,Z2610⟩,⟨Z3543,(R Z7465 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R Z7708 u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z5088 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u110 110),(R (R Z5729 u103 103) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,Z6941,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4144 u22 22) u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1310,(R (R Z5179 u22 22) u86 86),Z1310,Z1310⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R Z7114 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z535,Z4308,Z535,Z535⟩,⟨(R Z1471 u31 31),Z5333,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2430,(R Z6334 u110 110),Z2430,Z2430⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z7344 u31 31),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4616,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1773,(R Z5529 u124 124),Z1773,Z1773⟩,⟨Z2670,Z6634,Z2670,Z2670⟩,⟨Z3591,(R Z7508 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3831,(R Z7736 u31 31),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5108 u22 22) u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2035,Z5809,Z2035,Z2035⟩,⟨(R Z2880 u64 64),Z6982,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4172 u22 22) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1340,(R Z5200 u87 87),Z1340,Z1340⟩,⟨Z2238,Z6094,Z2238,Z2238⟩,⟨(R u121 Z3037 121),(R Z7160 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4364,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1513 32),Z5386,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6418,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4672,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5564,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,(R Z6702 u47 47),Z2699,Z2699⟩,⟨Z3637,(R Z7584 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,(R (R Z7778 u31 31) u110 110),(R u68 Z162 68)⟩,⟨(R Z1205 u22 22),(R (R Z5137 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2077 u103 103),(R Z5836 u124 124),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2918 57),Z7010,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4196 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1377,(R (R Z5259 u87 87) u103 103),Z1377,Z1377⟩,⟨(R Z2290 u106 106),Z6170,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7234 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4480,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1623 32),(R Z5416 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6486,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,(R Z7440 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R Z915 u86 86),Z4716,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1862 68),(R Z5662 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z6831,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,Z7647,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7688 u31 31),(R u1 Z17 1)⟩,⟨Z970,(R (R Z5074 u22 22) u86 86),Z970,Z970⟩,⟨Z1938,Z5698,Z1938,Z1938⟩,⟨(R u53 Z2754 53),Z6920,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4126 u22 22) u86 86),Z7825,(R u65 Z208 65)⟩,⟨(R u121 Z1276 121),(R (R Z5167 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2140 42),Z5974,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2945 121),Z7076,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4256,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1422,(R (R Z5310 u87 87) u124 124),Z1422,Z1422⟩,⟨(R u42 Z2349 42),Z6286,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7280 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4542 u103 103) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u42 Z1729 42),Z5490,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2634,(R Z6578 u31 31),Z2634,Z2634⟩,⟨Z3553,Z7474,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R Z7714 u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R (R Z5094 u22 22) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),(R Z5739 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2810 53),Z6960,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4156 u22 22) u86 86),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1316,(R (R Z5183 u22 22) u86 86),Z1316,Z1316⟩,⟨Z2216,Z6052,Z2216,Z2216⟩,⟨Z2999,(R Z7124 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R Z544 u79 79),Z4322,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1481,(R Z5352 u103 103),Z1481,Z1481⟩,⟨(R Z2450 u79 79),Z6350,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3317,(R Z7364 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4637 u124 124),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1787,(R Z5534 u103 103),Z1787,Z1787⟩,⟨Z2675,Z6654,Z2675,Z2675⟩,⟨Z3596,(R Z7522 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,Z7743,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1150 u31 31),(R (R (R Z5112 u22 22) u86 86) u124 124),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2044,Z5819,Z2044,Z2044⟩,⟨(R u128 Z2894 128),(R Z6988 u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4177 u22 22) u86 86) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1355,(R Z5206 u87 87),Z1355,Z1355⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R u121 Z3041 121),Z7181,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4378 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1536 78),Z5391,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u128 Z2488 128),(R Z6434 u110 110),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3380,(R Z7420 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z879,Z4688,Z879,Z879⟩,⟨(R u4 Z1833 4),(R Z5569 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u124 124),Z6734,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3649,Z7618,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,(R (R Z7784 u31 31) u47 47),(R u68 Z166 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5142 u22 22) u86 86) u103 103),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2081 u103 103),Z5843,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2927 57),(R Z7018 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4209 u87 87) u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1386,(R (R Z5266 u87 87) u103 103),Z1386,Z1386⟩,⟨(R (R Z2294 u106 106) u124 124),Z6206,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7242,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4496,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5429,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3489,Z7447,Z3489,Z3489⟩⟩,⟨⟨Z928,Z4732,Z928,Z928⟩,⟨(R u53 Z1874 53),Z5676,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R Z6860 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3713,(R Z7654 u31 31),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R Z7697 u31 31),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R Z5080 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1945,(R Z5706 u124 124),Z1945,Z1945⟩,⟨(R u53 Z2759 53),Z6927,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4130 u22 22) u86 86),(R Z7834 u47 47),(R u65 Z218 65)⟩,⟨Z1288,(R (R Z5171 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u42 Z2151 42),(R Z5994 u31 31),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7083,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4268,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5320,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u42 Z2354 42),Z6306,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u128 Z3245 128),Z7295,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4592,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1750,Z5504,Z1750,Z1750⟩,⟨Z2660,(R Z6594 u31 31),Z2660,Z2660⟩,⟨Z3568,(R Z7480 u47 47),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R Z7723 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5098 u22 22) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5748 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z6966,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4160 u22 22) u86 86),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1328,(R (R (R Z5187 u22 22) u86 86) u124 124),Z1328,Z1328⟩,⟨Z2222,Z6070,Z2222,Z2222⟩,⟨(R u57 Z3003 57),Z7132,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4344,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,(R Z5360 u124 124),Z1496,Z1496⟩,⟨Z2454,Z6370,Z2454,Z2454⟩,⟨Z3339,(R Z7385 u47 47),Z3339,Z3339⟩⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1805,Z5551,Z1805,Z1805⟩,⟨Z2680,(R Z6673 u110 110),Z2680,Z2680⟩,⟨Z3615,(R (R Z7536 u31 31) u47 47),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3860,(R Z7755 u110 110),(R u4 Z152 4)⟩,⟨(R Z1154 u31 31),(R (R Z5129 u22 22) u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2056,(R Z5825 u124 124),Z2056,Z2056⟩,⟨Z2901,Z6995,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4181 u22 22) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1367 u31 31),(R Z5220 u87 87),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u42 Z2253 42),Z6130,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3073 u64 64),(R Z7193 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4398,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5395,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2498,(R Z6457 u31 31),Z2498,Z2498⟩,⟨Z3415,Z7429,Z3415,Z3415⟩⟩,⟨⟨(R Z890 u22 22),(R Z4700 u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1838 4),(R Z5581 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u124 124),(R Z6790 u47 47),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3682,(R Z7634 u31 31),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R (R Z7792 u31 31) u110 110),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5146 u22 22) u86 86) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5855,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2931 121),(R Z7024 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4224 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5284 u87 87),Z1391,Z1391⟩,⟨(R Z2318 u47 47),(R Z6222 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3180 u64 64),(R Z7253 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z645,(R Z4503 u124 124),Z645,Z645⟩,⟨(R u65 Z1692 65),(R Z5462 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6515,Z2584,Z2584⟩,⟨Z3496,(R Z7454 u31 31),Z3496,Z3496⟩⟩,⟨⟨Z940,(R (R (R Z5061 u22 22) u86 86) u87 87),Z940,Z940⟩,⟨(R u53 Z1888 53),Z5681,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),(R Z6892 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,(R Z7658 u31 31),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R Z7674 u110 110),(R u1 Z8 1)⟩,⟨Z952,(R (R (R Z5067 u22 22) u86 86) u87 87),Z952,Z952⟩,⟨(R u117 Z1917 117),Z5686,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6904,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,(R (R Z3903 u22 22) u86 86),(R (R Z7812 u47 47) u110 110),Z175⟩,⟨(R u57 Z1254 57),(R (R Z5160 u22 22) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z5864,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R Z7034 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4242 u87 87) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,(R (R Z5289 u87 87) u124 124),Z1398,Z1398⟩,⟨Z2336,Z6250,Z2336,Z2336⟩,⟨(R u128 Z3197 128),(R (R Z7262 u31 31) u47 47),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4520 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1706,Z5481,Z1706,Z1706⟩,⟨Z2607,(R Z6534 u31 31),Z2607,Z2607⟩,⟨Z3506,Z7462,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R (R Z7702 u31 31) u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5085 u22 22) u86 86) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,(R Z5723 u103 103),Z1962,Z1962⟩,⟨(R u117 Z2784 117),(R Z6937 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z4135 u22 22) u86 86),(R Z7844 u110 110),(R (R Z253 u14 14) u22 22)⟩,⟨Z1302,(R (R Z5176 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u42 Z2161 42),(R Z6018 u47 47),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7107,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z517,Z4290,Z517,Z517⟩,⟨Z1464,Z5326,Z1464,Z1464⟩,⟨(R u42 Z2365 42),Z6322,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u128 Z3293 128),(R Z7334 u31 31),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4604,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R Z1764 u106 106),Z5525,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z6618 u47 47),Z2666,Z2666⟩,⟨Z3577,Z7501,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R Z7733 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z5104 u22 22) u86 86) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2032,Z5798,Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6976,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4166 u22 22) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1337,(R (R Z5192 u22 22) u86 86),Z1337,Z1337⟩,⟨Z2233,(R Z6086 u110 110),Z2233,Z2233⟩,⟨(R u57 Z3014 57),(R (R Z7141 u31 31) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4358 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),(R Z5371 u103 103),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6402,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z4660,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u103 103),Z5559,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2692,(R (R Z6690 u47 47) u110 110),Z2692,Z2692⟩,⟨Z3620,Z7576,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R Z7771 u31 31),(R u4 Z158 4)⟩,⟨(R u32 Z1191 32),(R (R Z5134 u22 22) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2072,(R Z5832 u124 124),Z2072,Z2072⟩,⟨Z2908,(R Z7004 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4188 u22 22) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1374,(R Z5250 u87 87),Z1374,Z1374⟩,⟨Z2273,Z6150,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7216,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4416,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1617 32),Z5407,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z7437,Z3427,Z3427⟩⟩,⟨⟨(R Z911 u86 86),(R Z4710 u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1857 68),(R Z5659 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R Z6825 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,Z7641,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3743,(R (R Z7682 u47 47) u110 110),(R u1 Z14 1)⟩,⟨Z967,(R (R (R Z5071 u22 22) u86 86) u87 87),Z967,Z967⟩,⟨Z1926,Z5693,Z1926,Z1926⟩,⟨(R u117 Z2751 117),Z6911,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4122 u22 22) u86 86) u87 87),Z7821,(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R (R Z5164 u22 22) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),Z5958,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),(R Z7073 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R Z4250 u87 87),Z440,Z440⟩,⟨(R u32 Z1412 32),(R Z5296 u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2345 u110 110),Z6270,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7274 u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4536 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u42 Z1720 42),Z5486,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2611,(R Z6554 u110 110),Z2611,Z2611⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7709 u47 47),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R Z5090 u22 22) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u110 110),(R Z5730 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),(R Z6942 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4148 u22 22) u86 86) u103 103),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1311,(R (R (R Z5180 u22 22) u86 86) u124 124),Z1311,Z1311⟩,⟨(R Z2210 u47 47),Z6042,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2979 121),(R Z7119 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4309,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1473 u31 31),Z5335,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2433,(R Z6336 u110 110),Z2433,Z2433⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7349 u110 110),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨Z1777,Z5530,Z1777,Z1777⟩,⟨Z2671,(R Z6638 u110 110),Z2671,Z2671⟩,⟨Z3593,(R Z7513 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R (R Z7737 u31 31) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R (R Z5109 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2038,(R Z5814 u124 124),Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R Z6983 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4174 u22 22) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1341,(R Z5201 u87 87),Z1341,Z1341⟩,⟨Z2239,Z6102,Z2239,Z2239⟩,⟨(R u121 Z3038 121),(R (R Z7167 u47 47) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4368,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5387 u124 124),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2485,Z6422,Z2485,Z2485⟩,⟨Z3375,(R Z7414 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),Z4676,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z5566,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,Z6716,Z2704,Z2704⟩,⟨Z3641,Z7586,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R (R Z7779 u31 31) u47 47),(R u68 Z163 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z5139 u22 22) u86 86) u103 103),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2078 u103 103),Z5837,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2920 57),(R Z7012 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4198 u87 87),Z387,Z387⟩,⟨Z1378,(R (R Z5261 u87 87) u103 103),Z1378,Z1378⟩,⟨(R (R Z2291 u106 106) u124 124),Z6174,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7235 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4482,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5417,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6494,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,(R Z7441 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R Z916 u86 86),Z4720,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1863 68),Z5672,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),(R Z6836 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3708,(R Z7649 u47 47),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7691,(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R Z5076 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,(R Z5699 u124 124),Z1939,Z1939⟩,⟨(R u53 Z2755 53),(R Z6923 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4127 u22 22) u86 86),(R (R Z7827 u47 47) u110 110),(R u65 Z212 65)⟩,⟨(R u121 Z1277 121),(R (R Z5168 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2141 42),Z5982,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2946,Z7077,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z478 78),Z4258,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1423,(R (R Z5311 u87 87) u124 124),Z1423,Z1423⟩,⟨Z2350,Z6294,Z2350,Z2350⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7284 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4544 u103 103) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨Z2635,(R Z6581 u31 31),Z2635,Z2635⟩,⟨Z3559,(R Z7475 u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R Z7715 u47 47),Z35⟩,⟨(R u68 Z1012 68),(R (R Z5095 u22 22) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),(R Z5741 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2817 53),(R Z6962 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4157 u22 22) u86 86),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1317,(R (R (R Z5184 u22 22) u86 86) u124 124),Z1317,Z1317⟩,⟨Z2217,Z6054,Z2217,Z2217⟩,⟨(R u57 Z3000 57),Z7126,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4324,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1487,Z5355,Z1487,Z1487⟩,⟨(R (R Z2451 u79 79) u103 103),Z6354,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3323,(R Z7365 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z797 78),(R Z4638 u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1788,(R Z5536 u103 103),Z1788,Z1788⟩,⟨Z2677,(R Z6658 u110 110),Z2677,Z2677⟩,⟨Z3602,(R Z7527 u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R Z7744 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u31 31),(R (R Z5113 u22 22) u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2052,(R Z5820 u124 124),Z2052,Z2052⟩,⟨Z2895,(R Z6989 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4178 u22 22) u86 86) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1363 u31 31),(R Z5207 u87 87),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2243 42),Z6118,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3060,Z7182,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z583 68),(R Z4380 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1545 78),Z5392,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2489,Z6442,Z2489,Z2489⟩,⟨Z3385,Z7423,Z3385,Z3385⟩⟩,⟨⟨(R Z885 u22 22),Z4692,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1834 4),Z5572,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,(R Z6745 u47 47),Z2715,Z2715⟩,⟨Z3651,(R Z7620 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3879,(R (R Z7787 u31 31) u110 110),(R u68 Z167 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z5143 u22 22) u86 86) u103 103),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2082,Z5845,Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R Z7019 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4210 u87 87) u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1388,(R Z5278 u87 87),Z1388,Z1388⟩,⟨Z2295,Z6210,Z2295,Z2295⟩,⟨Z3158,(R Z7245 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z634 78),Z4500,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u1 Z1663 1),Z5445,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨Z3491,Z7448,Z3491,Z3491⟩⟩,⟨⟨Z930,(R (R (R Z5057 u22 22) u86 86) u87 87),Z930,Z930⟩,⟨(R u53 Z1877 53),(R Z5677 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2736 53),(R Z6871 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3716,(R Z7655 u31 31),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7698 u31 31),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R Z5081 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1949,Z5707,Z1949,Z1949⟩,⟨(R u53 Z2761 53),(R Z6928 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4131 u22 22) u86 86),Z7835,(R u65 Z219 65)⟩,⟨Z1291,(R (R Z5172 u22 22) u86 86),Z1291,Z1291⟩,⟨(R u42 Z2154 42),Z5998,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2950 57),(R Z7086 u31 31),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4272 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1444 u124 124),Z5321,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2356,Z6310,Z2356,Z2356⟩,⟨(R u128 Z3246 128),(R Z7298 u31 31),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4594,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1760 u106 106),(R Z5506 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z6602,Z2661,Z2661⟩,⟨Z3570,Z7481,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R Z7724 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R (R Z5099 u22 22) u86 86) u124 124),Z1023,Z1023⟩,⟨(R Z2001 u47 47),(R (R Z5750 u103 103) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2821 53),(R Z6967 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4161 u22 22) u86 86),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1330,(R (R Z5188 u22 22) u86 86),Z1330,Z1330⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨(R u57 Z3010 57),(R Z7133 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4346,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R Z5364 u103 103),Z1497,Z1497⟩,⟨Z2465,Z6378,Z2465,Z2465⟩,⟨Z3341,(R Z7388 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4648,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u103 103),Z5552,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2681,(R Z6674 u110 110),Z2681,Z2681⟩,⟨Z3616,(R Z7554 u47 47),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R Z7756 u47 47),(R u4 Z153 4)⟩,⟨(R Z1155 u31 31),(R (R Z5130 u22 22) u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2067,Z5826,Z2067,Z2067⟩,⟨(R u128 Z2902 128),(R Z6997 u110 110),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4182 u22 22) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1368,(R Z5223 u87 87),Z1368,Z1368⟩,⟨(R u42 Z2254 42),(R Z6133 u31 31),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3074 u64 64),Z7195,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4410 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5397,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u128 Z2499 128),(R Z6460 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3417,(R Z7430 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z892,Z4703,Z892,Z892⟩,⟨(R u68 Z1848 68),Z5582,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R Z6803 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,Z7637,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R (R Z7794 u31 31) u47 47),(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5147 u22 22) u86 86) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5856,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2932 121),(R Z7027 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4226 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5285 u87 87),Z1392,Z1392⟩,⟨(R Z2319 u47 47),Z6226,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3181 u64 64),(R Z7254 u47 47),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4504 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),Z5473,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6517 u110 110),Z2585,Z2585⟩,⟨Z3498,(R Z7455 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z941,(R (R (R (R Z5062 u22 22) u86 86) u87 87) u103 103),Z941,Z941⟩,⟨(R u117 Z1903 117),Z5682,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6895,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3727,Z7661,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30560 ok30560)
