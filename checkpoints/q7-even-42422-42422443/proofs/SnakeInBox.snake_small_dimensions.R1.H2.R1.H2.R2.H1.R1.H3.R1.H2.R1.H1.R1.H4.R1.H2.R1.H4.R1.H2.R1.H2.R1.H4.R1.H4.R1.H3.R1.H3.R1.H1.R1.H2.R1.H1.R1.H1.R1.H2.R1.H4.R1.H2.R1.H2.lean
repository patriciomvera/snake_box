import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s28174 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 1026943867054456860) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300559) (lf 16845553686) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 91270471270436) (lf 974965) (lf 974965))) (node (node (lf 7379454317793767374980) (lf 95666437537838) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 1035941170838618142) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 990873291277369356) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 14765719640) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 1144016568860000314) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 9150503893848021368884) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446862) (lf 84671925010446) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227927)) (node (node (lf 18143888236557) (lf 138546786844700) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489704943750) (lf 9298276008120105762874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757233557544) (lf 999887088273063958) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3178833))) (node (node (node (lf 1335431) (lf 8925921308) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 837765192095219742) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 124805308022816) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056439) (lf 114360350015526) (lf 2056439) (lf 2056439))) (node (node (lf 1946296333) (lf 1135002772535476270) (lf 1946296333) (lf 1946296333)) (node (lf 101716973740181) (lf 1135032458745249822) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 6051252709085342334988) (lf 135804653068487) (lf 135804653068487)) (lf 1711436585663037500)) (node (node (lf 10268876947) (lf 1117005966212005966) (lf 10268876947) (lf 10268876947)) (node (lf 1532079) (lf 1135009369000722486) (lf 1532079) (lf 1532079)) (node (lf 123710025113761) (lf 999900281875922958) (lf 123710025113761) (lf 123710025113761)) (lf 3424547)) (node (node (lf 1288047087694594062) (lf 918833285130780700) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 14564270277) (lf 9372081008709192351820) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 114359276273686) (lf 1941675) (lf 1941675)) (lf 3473755))) (node (node (node (lf 1613957) (lf 136348502523932) (lf 1613957) (lf 1613957)) (node (lf 11068532865974057336844) (lf 1135006070465789982) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 15101206673) (lf 846777891659677752) (lf 15101206673) (lf 15101206673)) (node (lf 7852564533) (lf 14899609648) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600842263877932630150) (lf 1144013270459334708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512780695877238806) (lf 8264979110216524578862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 101164465455116) (lf 66526963769369) (lf 66526963769369)) (lf 17114718431)) (node (node (lf 3825410071) (lf 1117015861950873696) (lf 3825410071) (lf 3825410071)) (node (lf 4765294659) (lf 1117018059967332406) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 6936669407425293664276) (lf 1859779) (lf 1859779)) (lf 3424567)) (node (node (lf 11208532131) (lf 136347495350300) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 1024109) (lf 91269800181786) (lf 1024109) (lf 1024109)) (lf 3539303))) (node (node (node (lf 79791760605869320014184452) (lf 112159246352414) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16040468655) (lf 1026922976333217822) (lf 16040468655) (lf 16040468655)) (node (lf 14832836805) (lf 124809066119256) (lf 14832836805) (lf 14832836805)) (node (lf 8523800679) (lf 114361826410556) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 136348368306230) (lf 11879456911) (lf 11879456911)) (node (lf 16711622809) (lf 9298194936729743179822) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 5682263785514463297550) (lf 136904298930329) (lf 136904298930329)) (lf 3244301)) (node (node (lf 14563942553) (lf 1144050653854679160) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 9150512904345811009594) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 990895282047123476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178821)) (node (node (lf 30239724216359) (lf 1117004865827602460) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306960629957) (lf 675618016075104270) (lf 130306960629957) (lf 130306960629957)) (node (lf 2089199) (lf 91270202834976) (lf 2089199) (lf 2089199)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 1144037459110920220) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945487) (lf 124809334964250) (lf 122609573945487) (lf 122609573945487)) (node (lf 974947) (lf 999902482375606308) (lf 974947) (lf 974947))) (node (node (lf 2885787659) (lf 837765197262700590) (lf 2885787659) (lf 2885787659)) (node (lf 12148170915) (lf 1008923970718318622) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788950) (lf 6124994649384040972300) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905641107641) (lf 1818728) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 1035940073407561804) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 9371954894725486215220) (lf 4094124061) (lf 4094124061)) (node (lf 1144037465621446862) (lf 990879888481452046) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3195163)) (node (node (lf 33537051025421) (lf 837765192095219740) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973286983) (lf 9298086866831360507980) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 90170020102166) (lf 892971) (lf 892971)) (lf 3424599))) (node (node (node (lf 1335443) (lf 102258473926663) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 1008901980485435422) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396576851988690042896) (lf 1022420480512458788) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 11140923430) (lf 2056403) (lf 2056403))) (node (node (lf 79174300680324) (lf 837768495663366196) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973625493) (lf 1135043453861691422) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 999887087601975308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703836)) (node (node (lf 1237015) (lf 1008923970718318597) (lf 1237015) (lf 1237015)) (node (lf 17047175342) (lf 1135019264605519926) (lf 17047175342) (lf 17047175342)) (node (lf 123709622460577) (lf 103363622961166) (lf 123709622460577) (lf 123709622460577)) (lf 3522861)) (node (node (lf 18144022470673) (lf 1026919677798285340) (lf 18144022470673) (lf 18144022470673)) (node (lf 630859) (lf 9298194954321929224270) (lf 630859) (lf 630859)) (node (lf 1958059) (lf 14899396630) (lf 1958059) (lf 1958059)) (lf 3375457))) (node (node (node (lf 319495) (lf 138547525812252) (lf 319495) (lf 319495)) (node (lf 61026049777679) (lf 113254932594718) (lf 61026049777679) (lf 61026049777679)) (node (lf 680003) (lf 124807187071036) (lf 680003) (lf 680003)) (node (lf 16712114357) (lf 990895284463042616) (lf 16712114357) (lf 16712114357))) (node (node (lf 1140973581) (lf 102263641554998) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136309) (lf 9371783754641110941742) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987383320) (lf 103363488743436) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3416479)) (node (node (lf 5972893717) (lf 1035953267547095140) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 1135033558256894006) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 6936696429023057936404) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211577)) (node (node (lf 12013854883) (lf 927843783054671900) (lf 12013854883) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 9372081019704308629600) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941709) (lf 7305757414586021543962) (lf 1941709) (lf 1941709)) (lf 3359083))) (node (node (node (lf 1384583) (lf 117656804573214) (lf 1384583) (lf 1384583)) (node (lf 16040452239) (lf 1144016568389681182) (lf 16040452239) (lf 16040452239)) (node (lf 14564237461) (lf 2056412) (lf 14564237461) (lf 14564237461)) (node (lf 7986798647) (lf 122060556173372) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 139646903238710) (lf 14026940557) (lf 14026940557)) (node (lf 1414163272303001626) (lf 1026919677798301748) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 23220273178) (lf 81373390077966) (lf 23220273178) (lf 23220273178)) (lf 3211535)) (node (node (lf 32437673631771) (lf 1144052852877934716) (lf 32437673631771) (lf 32437673631771)) (node (lf 98530627489893313900199942) (lf 9150548933142830039098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 108861583835156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293509)) (node (node (lf 56628540203047) (lf 1008919572671741980) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 124809334865934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 7969840204539308245024) (lf 16040911055) (lf 16040911055)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 136348368306183) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 1117019159478976540) (lf 11879653541) (lf 11879653541)) (node (lf 122609439662223) (lf 1022413883174158368) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 118758262374436) (lf 811059) (lf 811059))) (node (node (lf 10403029131) (lf 927837189810274350) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 1135024762163740702) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 5903651734897633214476) (lf 122610110881991) (lf 122610110881991)) (lf 1121531563521802424)) (node (node (lf 7748434236364146507923) (lf 1135019265344110668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 9372062981116543303732) (lf 8389107765) (lf 8389107765)) (node (lf 193520556769360) (lf 6789140487533087719438) (lf 193520556769360) (lf 193520556769360)) (lf 3522845)) (node (node (lf 33537050976269) (lf 1008901980485435420) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028805) (lf 9150548943038434689100) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 6936804516513626652694) (lf 811083) (lf 811083)) (lf 3178841))) (node (node (node (lf 1089541) (lf 113258623778844) (lf 1089541) (lf 1089541)) (node (lf 4094042125) (lf 1144009971319816222) (lf 4094042125) (lf 4094042125)) (node (lf 14027448525) (lf 16845668388) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 103365904662576) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 1026919680013271092) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 9150395804158429397038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 6936714439023520940044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9335178535360133824700)) (node (node (lf 84023517546404981246148614) (lf 1135024762768031830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515697) (lf 1026938369496236086) (lf 1515697) (lf 1515697)) (node (lf 1013431976714698912) (lf 118756785979406) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506479)) (node (node (lf 87046200935750735069642768) (lf 1144013269854748700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893214411) (lf 9298167937122211463254) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 6936696432321592819738) (lf 2056363) (lf 2056363)) (lf 3375461))) (node (node (node (lf 1368199) (lf 98965106622494) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013425166) (lf 126450682740766) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728659) (lf 1022425980218163268) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 118759604551736) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 113258757996598) (lf 2214731789) (lf 2214731789)) (node (lf 11511025036863824265240) (lf 9150512897748741242926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 114358605185036) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 10268893333) (lf 1144039658604183652) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 7896125300132025040954) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 6125057704176870785044) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359035)) (node (node (lf 3557105701) (lf 1035930175722176540) (lf 3557105701) (lf 3557105701)) (node (lf 114912724082829) (lf 9372081023002843512934) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 108861986488346) (lf 1957999) (lf 1957999)) (lf 3539307))) (node (node (node (lf 1384581) (lf 138546786844677) (lf 1384581) (lf 1384581)) (node (lf 3288719377) (lf 1026932871938015262) (lf 3288719377) (lf 3288719377)) (node (lf 16443482261) (lf 6051171644292049518604) (lf 16443482261) (lf 16443482261)) (node (lf 16712130775) (lf 12617318460) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 963872583764852794) (lf 1204243) (lf 1204243)) (node (lf 12685107371) (lf 7600896326860307644468) (lf 12685107371) (lf 12685107371)) (node (lf 16980386013) (lf 990874390923231246) (lf 16980386013) (lf 16980386013)) (lf 3178773)) (node (node (lf 85231410240267290920763402) (lf 102258473943068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 118211393167559) (lf 9298167921729048674362) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 14899380244) (lf 66527500755045) (lf 66527500755045)) (lf 3227975)) (node (node (lf 1035920284480454790) (lf 1135020364117164060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695823) (lf 1022405086275698708) (lf 1695823) (lf 1695823)) (node (lf 16040730801) (lf 114359947362336) (lf 16040730801) (lf 16040730801)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 95666437472284) (lf 1335429) (lf 1335429)) (node (lf 385067) (lf 1144050653250650140) (lf 385067) (lf 385067)) (node (lf 8781650092566125297806) (lf 1022425977802244128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056437) (lf 96768163708966) (lf 2056437) (lf 2056437))) (node (node (lf 11476787339) (lf 1035923580733145134) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1135030259721961502) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 6936669403027247153164) (lf 135804250415255) (lf 135804250415255)) (lf 2089211)) (node (node (lf 10182728842672787832836) (lf 963883579015348302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091067) (lf 963872580610506806) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212113) (lf 90169483231246) (lf 123710025212113) (lf 123710025212113)) (lf 3178785)) (node (node (lf 18144022454295) (lf 1135002771930857500) (lf 18144022454295) (lf 18144022454295)) (node (lf 13490512069) (lf 9371954907919625748556) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 103364159832086) (lf 1958125) (lf 1958125)) (lf 3342681))) (node (node (node (lf 565253) (lf 125353251864604) (lf 565253) (lf 565253)) (node (lf 11068316686594471133196) (lf 927840484519739422) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 14027432137) (lf 1022431476434206768) (lf 14027432137) (lf 14027432137)) (node (lf 8121131109) (lf 114361021104176) (lf 8121131109) (lf 8121131109))) (node (node (lf 81605370651179753903570950) (lf 1116991671687872519) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339772796951) (lf 1135002771930923054) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 91268860657676) (lf 66526963769431) (lf 66526963769431)) (lf 25636626550)) (node (node (lf 117657878806662) (lf 1035951068523839584) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685025441) (lf 1026943867054456886) (lf 12685025441) (lf 12685025441)) (node (lf 843875) (lf 9530310670) (lf 843875) (lf 843875)) (lf 3375413)) (node (node (lf 15100813457) (lf 117653515976732) (lf 15100813457) (lf 15100813457)) (node (lf 13893197963) (lf 9298276023513268551766) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 87971265249306) (lf 8389501029) (lf 8389501029)) (lf 3408231))) (node (node (node (lf 598023) (lf 102263507337246) (lf 598023) (lf 598023)) (node (lf 97318524510351) (lf 918836583665713182) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352197) (lf 124809469624400) (lf 14564352197) (lf 14564352197)) (node (lf 8523817079) (lf 107764756545596) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 125353251864630) (lf 5436088337) (lf 5436088337)) (node (lf 12416622761) (lf 9150593962542034059310) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 120955675148300) (lf 15101272217) (lf 15101272217)) (lf 3260681)) (node (node (lf 10805780629) (lf 1144040758115811430) (lf 10805780629) (lf 10805780629)) (node (lf 11953940561512800755716) (lf 9150503897146556252218) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 96766955749396) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 8412526037914533249156) (lf 927853678659469340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 138003474382860) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 14765211674) (lf 8523735119) (lf 8523735119)) (lf 3391859))) (node (node (node (lf 1646737) (lf 139646903238686) (lf 1646737) (lf 1646737)) (node (lf 1450159) (lf 1144026463994478622) (lf 1450159) (lf 1450159)) (node (lf 1098999269854691476) (lf 78074720927756) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1144050661371723990) (lf 14899789894) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5570207763) (lf 1116994971095728186) (lf 5570207763) (lf 5570207763)) (node (lf 12550824107) (lf 9150422829054728552500) (lf 12550824107) (lf 12550824107)) (node (lf 123710025162959) (lf 6051225688587089690638) (lf 123710025162959) (lf 123710025162959)) (lf 3293461)) (node (node (lf 12483518602) (lf 123151745007644) (lf 12483518602) (lf 12483518602)) (node (lf 7896134315035445444742) (lf 9298185936127558189114) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 999883789738131478) (lf 66527500738601) (lf 66527500738601)) (lf 3457357)) (node (node (lf 3288670247) (lf 1035945568885194780) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551566) (lf 1022405086409916438) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 130857723101360) (lf 14899478560) (lf 130857723101360) (lf 130857723101360)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 1035951066443415580) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945543) (lf 1022405086678351898) (lf 122609573945543) (lf 122609573945543)) (node (lf 958563) (lf 96768029491236) (lf 958563) (lf 958563))) (node (node (lf 1138699) (lf 837765192095219717) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 1117005965339246622) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 999880490532110348) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 14899937368) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013707411) (lf 927853682484691020) (lf 12013707411) (lf 12013707411)) (node (lf 4094124085) (lf 9298086853637220974644) (lf 4094124085) (lf 4094124085)) (node (lf 123160269340878) (lf 6051252710184853962766) (lf 123160269340878) (lf 123160269340878)) (lf 3277079)) (node (node (lf 33537319477275) (lf 139646432690204) (lf 33537319477275) (lf 33537319477275)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 87970996813846) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 1204363) (lf 9060139036) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 918829986595848222) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412305) (lf 15235022880) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023651) (lf 118758396592166) (lf 2023651) (lf 2023651))) (node (node (lf 5167620109) (lf 1135002772669693998) (lf 5167620109) (lf 5167620109)) (node (lf 103915996995733) (lf 1144039658134208542) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 6936696424625011425292) (lf 122609976533143) (lf 122609976533143)) (lf 208915598835772)) (node (node (lf 12147925139) (lf 1135020364721520718) (lf 12147925139) (lf 12147925139)) (node (lf 2089147) (lf 963882476215304246) (lf 2089147) (lf 2089147)) (node (lf 123709890961617) (lf 101164599672846) (lf 123709890961617) (lf 123709890961617)) (lf 3162407)) (node (node (lf 1288046537603203086) (lf 927840484519739420) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 14564335817) (lf 9298122896727891165262) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 118757322850326) (lf 1958115) (lf 1958115)) (lf 3490139))) (node (node (node (lf 1105927) (lf 138546786828293) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1144013269854748702) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 15235219512) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980582645) (lf 11812012080) (lf 16980582645) (lf 16980582645))) (node (node (lf 927837190414786694) (lf 102258474139653) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1515577) (lf 8412553062806469427246) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 7969840193544191967244) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1148555360443678942)) (node (node (lf 5972893719) (lf 1135030260326170720) (lf 5972893719) (lf 5972893719)) (node (lf 5570601027) (lf 1135032458745249846) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 990876590349172756) (lf 1859747) (lf 1859747)) (lf 3506487)) (node (node (lf 11476967587) (lf 138546787041308) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386436) (lf 9150621011627589025888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893005) (lf 96767358402586) (lf 893005) (lf 893005)) (lf 3228009))) (node (node (node (lf 1106053) (lf 113258757996574) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 1035930175722176542) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 15235481688) (lf 16443482329) (lf 16443482329)) (node (lf 8523800663) (lf 990910677894496316) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 136348502523958) (lf 14026940559) (lf 14026940559)) (node (lf 1116994424494424216) (lf 9298276001523035996206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9150593986187843141784) (lf 6051198666989325418510) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3260685)) (node (node (lf 14564139161) (lf 1144052852273938437) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 999902481301864468) (lf 131407143297191) (lf 131407143297191)) (lf 3195205)) (node (node (lf 56628003282983) (lf 1135019264605519900) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793800333) (lf 1022405085873045518) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 96767761055776) (lf 1958095) (lf 1958095)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 9059926021) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 1117018059967332380) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967695) (lf 16845586458) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 103365099356196) (lf 974931) (lf 974931))) (node (node (lf 1812062219) (lf 918829990421299246) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 1026938369496236062) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713690646) (lf 990874390789013516) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 136905708437720)) (node (node (lf 14161207443) (lf 1035940073541779532) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 9150611980239078457396) (lf 8389107771) (lf 8389107771)) (node (lf 139652943757518) (lf 999887087736193038) (lf 139652943757518) (lf 139652943757518)) (lf 3244315)) (node (node (lf 18143888187405) (lf 918829986595848220) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028807) (lf 9371873843126332932172) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 999890386807996438) (lf 909411) (lf 909411)) (lf 3473751))) (node (node (node (lf 1597587) (lf 102263641554972) (lf 1597587) (lf 1597587)) (node (lf 4093992973) (lf 1026916379263352862) (lf 4093992973) (lf 4093992973)) (node (lf 12396644407632502259728) (lf 1022424878559035428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 6936804530807277813808) (lf 2056371) (lf 2056371))) (node (node (lf 918813498284261508) (lf 837768495797583924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 1144050653250650142) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 87970325725196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054703804)) (node (node (lf 47832447049751) (lf 1008923973201428566) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 1026933971449659446) (lf 1548473) (lf 1548473)) (node (lf 1013431976714764496) (lf 107761669537806) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408175)) (node (node (lf 53328528793629) (lf 1035926877187244060) (lf 53328528793629) (lf 53328528793629)) (node (lf 647243) (lf 9298276019115222040654) (lf 647243) (lf 647243)) (node (lf 1859787) (lf 10067181590) (lf 1859787) (lf 1859787)) (lf 3408225))) (node (node (node (lf 581639) (lf 139646903238684) (lf 581639) (lf 581639)) (node (lf 11142049619144025096206) (lf 117653515976734) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 679955) (lf 12617277500) (lf 679955) (lf 679955)) (node (lf 16980549861) (lf 103366441533496) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731791) (lf 112159112134710) (lf 2214731791) (lf 2214731791)) (node (lf 66524279136297) (lf 7896125293534955274286) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272279) (lf 107761535320076) (lf 15101272279) (lf 15101272279)) (lf 3482023)) (node (node (lf 3825475609) (lf 1117018060839911524) (lf 3825475609) (lf 3825475609)) (node (lf 13624729795) (lf 1135043453861691446) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 990879888884105236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227961)) (node (node (lf 12013887651) (lf 963872580610506780) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531337228) (lf 9298276031209849946212) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484325) (lf 7969840201240773361690) (lf 16980484325) (lf 16980484325)) (lf 3391851))) (node (node (node (lf 1646727) (lf 125353386082334) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 927853678659469342) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449493) (lf 2056414) (lf 16443449493) (lf 16443449493)) (node (lf 7986667575) (lf 120958896373820) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 139647037456438) (lf 11879587985) (lf 11879587985)) (node (lf 1414163272302936090) (lf 1116991671687888948) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 190221015138330) (lf 6051207674188580175886) (lf 190221015138330) (lf 190221015138330)) (lf 3244303)) (node (node (lf 2080612379) (lf 95660598870044) (lf 2080612379) (lf 2080612379)) (node (lf 98531217785703672605851654) (lf 9298122885732774887482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 114359142055956) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 1026933971449659420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707800064226900869260) (lf 15234875406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 990895282852429856) (lf 16040911023) (lf 16040911023)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1135033558256893980) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297862) (lf 1022418281220735008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 14765293604) (lf 679987) (lf 679987))) (node (node (lf 11476770955) (lf 963865986695086126) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1144031961552699422) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 6051225687487578062860) (lf 135804653084887) (lf 135804653084887)) (lf 136905708208312)) (node (node (lf 1220629) (lf 1144026464464650316) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 9372080995515052818484) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556769312) (lf 6936714440123032567822) (lf 193520556769312) (lf 193520556769312)) (lf 3408159)) (node (node (lf 10478020867438799962132) (lf 1026916379263352860) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5973352521) (lf 9298122895628379537484) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 101165136543766) (lf 811051) (lf 811051)) (lf 3211609))) (node (node (node (lf 106501) (lf 113258757996572) (lf 106501) (lf 106501)) (node (lf 7315267597) (lf 98959670804510) (lf 7315267597) (lf 7315267597)) (node (lf 14027448521) (lf 1022424878693253158) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056518695862450) (lf 107763951239216) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 25840603766799) (lf 1026919677798285319) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 9297969756748374245422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 7969732107153134878732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087)) (node (node (lf 83573018345606) (lf 1135024762163740679) (lf 83573018345606) (lf 83573018345606)) (node (lf 1515681) (lf 1035945568885194806) (lf 1515681) (lf 1515681)) (node (lf 1013431976446263456) (lf 122060555796494) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522863)) (node (node (lf 10625756950164884619280) (lf 102258474139676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758980291) (lf 8486529212276024311894) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 7969714100451206758426) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 1630343) (lf 8925921310) (lf 1630343) (lf 1630343)) (node (lf 11142328842320922066958) (lf 136347495350302) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134467) (lf 15235317828) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 14765457464) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 117656670355510) (lf 3288473613) (lf 3288473613)) (node (lf 94300641405253634983526424) (lf 9298086850338686091310) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930391) (lf 990910674673270796) (lf 136904298930391) (lf 136904298930391)) (lf 3178761)) (node (node (lf 10805780631) (lf 1144039658738401380) (lf 10805780631) (lf 10805780631)) (node (lf 55530505150531) (lf 8265060181606887161914) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260004) (lf 6936714443421567451156) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391803)) (node (node (lf 6778429477) (lf 1116994970222805020) (lf 6778429477) (lf 6778429477)) (node (lf 112713566560397) (lf 9372081032898448162936) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 114359544709146) (lf 8523735143) (lf 8523735143)) (lf 3285391))) (node (node (node (lf 1646725) (lf 138547391594526) (lf 1646725) (lf 1646725)) (node (lf 1369121227842846736) (lf 1035940071326973982) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443285653) (lf 6124958620587021942796) (lf 16443285653) (lf 16443285653)) (node (lf 17114783975) (lf 14765555780) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 1008908580038639674) (lf 1543675923) (lf 1543675923)) (node (lf 12685107355) (lf 7896044232040197341236) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218701) (lf 999881590177972238) (lf 139103322218701) (lf 139103322218701)) (lf 3195157)) (node (node (lf 102264984453258) (lf 112155286552604) (lf 102264984453258) (lf 102264984453258)) (node (lf 127008023060679) (lf 9371954898024021098554) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 9932963860) (lf 57731273498665) (lf 57731273498665)) (lf 3260743)) (node (node (lf 1035923583082487942) (lf 1144027563506122780) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523106831) (lf 1022420479438716948) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906513073) (lf 118757993938976) (lf 15906513073) (lf 15906513073)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 95666571690012) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 1144052852273938460) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 1022431475360464928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007267) (lf 6936804525309719674918) (lf 2007267) (lf 2007267))) (node (node (lf 13624270987) (lf 1035923580867362862) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 1144037459110920222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631495) (lf 7969687071156861091852) (lf 122609976631495) (lf 122609976631495)) (lf 2056379)) (node (node (lf 10182836929063844724740) (lf 1008919575154917454) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139100906021045) (lf 1008908577555300406) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 91268994875406) (lf 123710025212065) (lf 123710025212065)) (lf 3211553)) (node (node (lf 18144022454287) (lf 1144009971319816220) (lf 18144022454287) (lf 18144022454287)) (node (lf 14027399367) (lf 9371972922318135263308) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 107762206408726) (lf 1941731) (lf 1941731)) (lf 3359067))) (node (node (node (lf 1155205) (lf 125353386082332) (lf 1155205) (lf 1155205)) (node (lf 11068532865974057386020) (lf 1008905279020367902) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 15101206733) (lf 124809335144496) (lf 15101206733) (lf 15101206733)) (node (lf 8121131061) (lf 118759067680816) (lf 8121131061) (lf 8121131061))) (node (node (lf 113811198697611) (lf 1135006071070359604) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339772698647) (lf 7527109347266800336942) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 96766418878476) (lf 66526426882121) (lf 66526426882121)) (lf 25636626542)) (node (node (lf 1253401) (lf 1117015860944044037) (lf 1253401) (lf 1253401)) (node (lf 12416589985) (lf 1117015860944044086) (lf 12416589985) (lf 12416589985)) (node (lf 811043) (lf 999881590580625428) (lf 811043) (lf 811043)) (lf 3424565)) (node (node (lf 123156108083344) (lf 123151745204252) (lf 123156108083344) (lf 123156108083344)) (node (lf 927853687049044106) (lf 9372062999808240975958) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 6936714446720102334490) (lf 7315693645) (lf 7315693645)) (lf 3424615))) (node (node (node (lf 204817) (lf 102258473943047) (lf 204817) (lf 204817)) (node (lf 11879702695) (lf 927843783054671902) (lf 11879702695) (lf 11879702695)) (node (lf 14564352149) (lf 15235416144) (lf 14564352149) (lf 14564352149)) (node (lf 8121147495) (lf 990900782289698876) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 125353386082358) (lf 5436219409) (lf 5436219409)) (node (lf 12416622745) (lf 9298167915131978907694) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 14765096972) (lf 16711885001) (lf 16711885001)) (lf 3293449)) (node (node (lf 12416393365) (lf 1135043454465704056) (lf 12416393365) (lf 12416393365)) (node (lf 13758931139) (lf 9298077849736501100602) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 6936804515414115024916) (lf 57731273252903) (lf 57731273252903)) (lf 3522875)) (node (node (lf 1026919682161262724) (lf 963882476215304220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724033677) (lf 124809469067276) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 14899429402) (lf 8523735087) (lf 8523735087)) (lf 3424627))) (node (node (node (lf 1384601) (lf 139647037456414) (lf 1384601) (lf 1384601)) (node (lf 1450153) (lf 963883575726948382) (lf 1450153) (lf 1450153)) (node (lf 1098997070428668052) (lf 5682263784414951669772) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2039929) (lf 14765654096) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1116994971229945914) (lf 1812127763) (lf 1812127763)) (node (lf 12550824091) (lf 9297996781644673400884) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862871) (lf 6789095451536813932558) (lf 140202833862871) (lf 140202833862871)) (lf 3326229)) (node (node (lf 102264984453258) (lf 125351036698652) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486430125394151096454) (lf 9150620990736868098106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 84672461881366) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359055)) (node (node (lf 3825541159) (lf 1117010363385823260) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758518798) (lf 124809334931478) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 130857723101360) (lf 10738270240) (lf 130857723101360) (lf 130857723101360)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 1117015860944044060) (lf 3825606697) (lf 3825606697)) (node (lf 114912858267791) (lf 1022420479841370138) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 6936804524210208047140) (lf 958547) (lf 958547))) (node (node (lf 1006739467) (lf 837765197128482862) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 1135020364117164062) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 81373255860236) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466033208) (lf 14899970152) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161191059) (lf 963882479369502796) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 9298122882434240004148) (lf 33539064504349) (lf 33539064504349)) (node (lf 139653010940118) (lf 6125039686479826386958) (lf 139653010940118) (lf 139653010940118)) (lf 3293463)) (node (node (lf 15944730714125) (lf 810743593928343580) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 7896134317226884448332) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 6125057705276382412822) (lf 893027) (lf 893027)) (lf 3260753))) (node (node (node (lf 1335435) (lf 102258473926661) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 927837185984806942) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395921) (lf 16845635616) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 14765309990) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 1144009971790233646) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1117019159478976542) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 7969714092754625363980) (lf 135804653068439) (lf 135804653068439)) (lf 208915598770236)) (node (node (lf 12147957909) (lf 1135020364855738446) (lf 12147957909) (lf 12147957909)) (node (lf 2089135) (lf 1026932871938015286) (lf 2089135) (lf 2089135)) (node (lf 123709890961569) (lf 990895281644470286) (lf 123709890961569) (lf 123709890961569)) (lf 3375405)) (node (node (lf 1318945) (lf 963869282075574300) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 9150593980134220103758) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 122060555862038) (lf 2056431) (lf 2056431)) (lf 3539291))) (node (node (node (lf 122887) (lf 138547391594524) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 102258474139678) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 16845832248) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 7231970454783723536440) (lf 16712114405) (lf 16712114405))) (node (node (lf 927837190347636870) (lf 102263507337270) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772813353) (lf 9150422825756193669166) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601495359512) (lf 990895281510252556) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162371)) (node (node (lf 2214797333) (lf 1144037459580928096) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 1144039658134208566) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 999883789603913748) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 12013838499) (lf 139646432886812) (lf 12013838499) (lf 12013838499)) (node (lf 12248998395249496195084) (lf 9298276029010826690656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941733) (lf 990893083426488346) (lf 1941733) (lf 1941733)) (lf 3260777))) (node (node (node (lf 1187975) (lf 117653515780101) (lf 1187975) (lf 1187975)) (node (lf 11745452175) (lf 1116994970222805022) (lf 11745452175) (lf 11745452175)) (node (lf 14832836757) (lf 16846094424) (lf 14832836757) (lf 14832836757)) (node (lf 8523800631) (lf 999917877149237308) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 138547391594550) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 23220338762) (lf 990873291411587086) (lf 23220338762) (lf 23220338762)) (lf 3326221)) (node (node (lf 7969822190145161576596) (lf 1144052852743716988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687899719) (lf 8412679170193105797178) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 103364025614356) (lf 135805189808295) (lf 135805189808295)) (lf 3227973)) (node (node (lf 56628540153895) (lf 1144026463994478620) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 1022413881966198798) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 6936804522011184791584) (lf 1958063) (lf 1958063)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 9060139013) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 1135032458745249820) (lf 11879653543) (lf 11879653543)) (node (lf 122609439695047) (lf 1022407286104293408) (lf 122609439695047) (lf 122609439695047)) (node (lf 974899) (lf 107763145932836) (lf 974899) (lf 974899))) (node (node (lf 5033287691) (lf 918829990555516974) (lf 5033287691) (lf 5033287691)) (node (lf 12550824099) (lf 1035945568885194782) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 999881590043754508) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136905708437688)) (node (node (lf 12013756563) (lf 1117004866700378188) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 9150620987438333214772) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 87970459942926) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 33537319477269) (lf 927837185984806940) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416069) (lf 8265105227498765598796) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 91269531746326) (lf 909387) (lf 909387)) (lf 3490135))) (node (node (node (lf 1597603) (lf 112159112134684) (lf 1597603) (lf 1597603)) (node (lf 4094042149) (lf 1116988373152940062) (lf 4094042149) (lf 4094042149)) (node (lf 12396644407632368042000) (lf 1022425978070679588) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859795) (lf 101166881374256) (lf 1859795) (lf 1859795))) (node (node (lf 112159649513604) (lf 918833288956182580) (lf 112159649513604) (lf 112159649513604)) (node (lf 6936804533563976614036) (lf 1144052852273938462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 6125057699778824273932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1139548161054572732)) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548465) (lf 1117005965339246646) (lf 1548465) (lf 1548465)) (node (lf 8302034753247350751392) (lf 108861181181966) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440943)) (node (node (lf 53328528793617) (lf 1116991671687872540) (lf 53328528793617) (lf 53328528793617)) (node (lf 614467) (lf 9372081009808703979598) (lf 614467) (lf 614467)) (node (lf 1859755) (lf 6125039693076896153626) (lf 1859755) (lf 1859755)) (lf 3490145))) (node (node (node (lf 1171591) (lf 139647037456412) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013457958) (lf 123151745204254) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1761491) (lf 15235252284) (lf 1761491) (lf 1761491)) (node (lf 2072821) (lf 108863999754296) (lf 2072821) (lf 2072821))) (node (node (lf 3288473615) (lf 112159246352438) (lf 3288473615) (lf 3288473615)) (node (lf 66524279136281) (lf 8412634127599762243630) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384969) (lf 990900779068473356) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 5972959257) (lf 1117018059967332359) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 1144052852273938486) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 999887088138846228) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113)) (node (node (lf 1351717) (lf 1008908577555300380) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 9372063007504822370404) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 990895282449776666) (lf 15906676941) (lf 15906676941)) (lf 3457387))) (node (node (node (lf 1187973) (lf 126452897726494) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 963882476215304222) (lf 1450033) (lf 1450033)) (node (lf 16443482309) (lf 1859688) (lf 16443482309) (lf 16443482309)) (node (lf 17114800375) (lf 14765490236) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 918836587491065914) (lf 14027071633) (lf 14027071633)) (node (lf 11584825526706189451290) (lf 1135006070465806388) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 190221015138330) (lf 6789077437138304417806) (lf 190221015138330) (lf 190221015138330)) (lf 3260687)) (node (node (lf 3959660571) (lf 98959536406556) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 8486511182484352008250) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108012517094375590) (lf 118757188632596) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162439)) (node (node (lf 783718705347707014) (lf 1035941170838618140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854109071898132620) (lf 16845488142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 999902482107170848) (lf 17114718415) (lf 17114718415)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 8925724700) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 1144040757645852700) (lf 12416589993) (lf 12416589993)) (node (lf 8191291231262545068174) (lf 1022420480244023328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13651122103079349665842) (lf 14899511332) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 13624254603) (lf 963865986829303854) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 1026943867054456862) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 6125012663782550487052) (lf 122610110881943) (lf 122610110881943)) (lf 136905573990584)) (node (node (lf 29139004497941) (lf 1144026464598868044) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 918836583665713206) (lf 8389107741) (lf 8389107741)) (node (lf 193520556703776) (lf 7231862345302922264590) (lf 193520556703776) (lf 193520556703776)) (lf 3490079)) (node (node (lf 10478020867438799962124) (lf 1035923578652311580) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047094345) (lf 9371909871923351961676) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 990895282181341206) (lf 614443) (lf 614443)) (lf 3227993))) (node (node (node (lf 172037) (lf 117656670355484) (lf 172037) (lf 172037)) (node (lf 4093943821) (lf 837768490630152222) (lf 4093943821) (lf 4093943821)) (node (lf 15101206735) (lf 11140882470) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 1035926879268028468) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 837765192095285294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 90169349013516) (lf 1777753) (lf 1777753)) (lf 210015244697710)) (node (node (lf 963853893275631750) (lf 1135024762902249558) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1450145) (lf 1117010363385823286) (lf 1450145) (lf 1450145)) (node (lf 1013430876934635680) (lf 14765113358) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260721)) (node (node (lf 10625756950164750401552) (lf 112155286749212) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980235) (lf 9298185951520720978006) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 990879889286758426) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381))) (node (node (node (lf 204807) (lf 9060139038) (lf 204807) (lf 204807)) (node (lf 97318524510375) (lf 138546787041310) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 124807858159686) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 14899675192) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 117656804573238) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289750265880) (lf 9150548926545760272430) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272265) (lf 118756651761676) (lf 15101272265) (lf 15101272265)) (lf 3211529)) (node (node (lf 12416393367) (lf 1135033558861054054) (lf 12416393367) (lf 12416393367)) (node (lf 11953832472922519257092) (lf 8412634134196832010298) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1099004218327990436) (lf 90169885884436) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440955)) (node (node (lf 810740302977712260) (lf 1135009369000722460) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793849485) (lf 1022395190134030348) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 118757591285786) (lf 7449927759) (lf 7449927759)) (lf 3482023))) (node (node (node (lf 1253521) (lf 138546786844679) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 1117004865827602462) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854691524) (lf 990869992742436876) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114783959) (lf 999917877820325958) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 1026922978548154426) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648923) (lf 8412553066105004310580) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 82472901722126) (lf 16980353229) (lf 16980353229)) (lf 3227925)) (node (node (lf 10403070090) (lf 113254932398108) (lf 10403070090) (lf 10403070090)) (node (lf 118211393151171) (lf 8486529196882861523002) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755017) (lf 6789095455934860443670) (lf 66527500755017) (lf 66527500755017)) (lf 3342663)) (node (node (lf 1035923583015338118) (lf 1008923970718318620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43435743043599) (lf 124809334915092) (lf 43435743043599) (lf 43435743043599)) (node (lf 15973843152) (lf 122060555943968) (lf 15973843152) (lf 15973843152)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 98964972404764) (lf 1138823) (lf 1138823)) (node (lf 483371) (lf 810743593928343582) (lf 483371) (lf 483371)) (node (lf 1712209) (lf 1022435873407041568) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 101166210285606) (lf 2007251) (lf 2007251))) (node (node (lf 11476885643) (lf 1116988374025961518) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 1035953265466703902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 990876589812301836) (lf 122609976631447) (lf 122609976631447)) (lf 2072701)) (node (node (lf 10182836931263069331460) (lf 1026933973664432206) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16980091061) (lf 1026922976333217846) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179345) (lf 96766553096206) (lf 123710025179345) (lf 123710025179345)) (lf 3244321)) (node (node (lf 18144022421519) (lf 98959670804508) (lf 18144022421519) (lf 18144022421519)) (node (lf 14564270279) (lf 9298276018015710412876) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 999907978994302998) (lf 2056429) (lf 2056429)) (lf 3391835))) (node (node (node (lf 1220741) (lf 126452897726492) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057385996) (lf 1035926877187244062) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 14027432081) (lf 15235153968) (lf 14027432081) (lf 14027432081)) (node (lf 8389566565) (lf 122060556075056) (lf 8389566565) (lf 8389566565))) (node (node (lf 783705509597364358) (lf 1135006071204577332) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11437512781245968695334) (lf 7600896323561772761134) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426882073) (lf 6936804511016068513804) (lf 66526426882073) (lf 66526426882073)) (lf 210015244697710)) (node (node (lf 1677910037) (lf 1117015861816655968) (lf 1677910037) (lf 1677910037)) (node (lf 103366442483872) (lf 1135030259721961526) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876195) (lf 82473304375316) (lf 1876195) (lf 1876195)) (lf 3522869)) (node (node (lf 1335331) (lf 125351036895260) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 9372081014206750490710) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 90170288537626) (lf 893029) (lf 893029)) (lf 3457383))) (node (node (node (lf 598033) (lf 102263641554974) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 963872580610506782) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832787653) (lf 16846028880) (lf 14832787653) (lf 14832787653)) (node (lf 8121147479) (lf 999907981544439868) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 126452763508790) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 9298185929530488422446) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 14899314700) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 14563877013) (lf 1135043454599921784) (lf 14563877013) (lf 14563877013)) (node (lf 15369543875) (lf 9371864826031473524794) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 990893083023835156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 1026919682362613892) (lf 1008918473160097820) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 121510062301325) (lf 15234859020) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 6125057710773940551712) (lf 7449731119) (lf 7449731119)) (lf 3506547))) (node (node (node (lf 1646745) (lf 810743593928343557) (lf 1646745) (lf 1646745)) (node (lf 1450129) (lf 1008919572671741982) (lf 1450129) (lf 1450129)) (node (lf 1098999269451923604) (lf 5903624713299868942348) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528305946681) (lf 14899871824) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570224147) (lf 1135009369605242938) (lf 5570224147) (lf 5570224147)) (node (lf 12550758555) (lf 7896125296833490157620) (lf 12550758555) (lf 12550758555)) (node (lf 140202833862863) (lf 6936669404126758780942) (lf 140202833862863) (lf 140202833862863)) (lf 3162391)) (node (node (lf 102264984453258) (lf 126450682544156) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 9298194943326812946490) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 6789122477532624715798) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457359)) (node (node (lf 7046766631) (lf 1135024762163740700) (lf 7046766631) (lf 7046766631)) (node (lf 12322920480632667160590) (lf 124804636934166) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15973613744) (lf 6936723459416915230756) (lf 15973613744) (lf 15973613744)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 1135030259721961500) (lf 7046832169) (lf 7046832169)) (node (lf 131406606508239) (lf 972862188551864346) (lf 131406606508239) (lf 131406606508239)) (node (lf 958515) (lf 101166076067876) (lf 958515) (lf 958515))) (node (node (lf 1812045835) (lf 837765192095219719) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 1144027563506122782) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788998) (lf 5682272791614206427148) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775325369) (lf 1818844) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 1026932874152804428) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 9150593965840568942644) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010940110) (lf 6789122473134578204686) (lf 139653010940110) (lf 139653010940110)) (lf 3326231)) (node (node (lf 33537051025429) (lf 95661135872028) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416071) (lf 9150512914241415659596) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 6936714444521079078934) (lf 893003) (lf 893003)) (lf 3408215))) (node (node (node (lf 1597579) (lf 102263507337244) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 963865983540641822) (lf 12550758539) (lf 12550758539)) (node (lf 101553310987325458780586000) (lf 1022408385884373028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 14899527718) (lf 2023603) (lf 2023603))) (node (node (lf 112709673787531) (lf 98964972421172) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447573) (lf 1135033558256893982) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 990879888347234316) (lf 135804116066455) (lf 135804116066455)) (lf 1711436585663037500)) (node (node (lf 810731505810817156) (lf 1144027563976278094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114292399) (lf 1117004865827602486) (lf 17114292399) (lf 17114292399)) (node (lf 123709890896033) (lf 999902480899211278) (lf 123709890896033) (lf 123709890896033)) (lf 3457325)) (node (node (lf 18144022470681) (lf 1008905279020367900) (lf 18144022470681) (lf 18144022470681)) (node (lf 5302231115) (lf 9150611994532729618510) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 14765178902) (lf 1958091) (lf 1958091)) (lf 3318163))) (node (node (node (lf 188423) (lf 138546786828295) (lf 188423) (lf 188423)) (node (lf 25841409253391) (lf 112155286749214) (lf 25841409253391) (lf 25841409253391)) (node (lf 712787) (lf 138003474776124) (lf 712787) (lf 712787)) (node (lf 2040053) (lf 7305757431078695960632) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 102258474139655) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 9297996778346138517550) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048137830297584074776) (lf 999902480764993548) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227907)) (node (node (lf 3825410069) (lf 1144037459715145824) (lf 3825410069) (lf 3825410069)) (node (lf 5570617411) (lf 1117019159478976566) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 84672327663636) (lf 57731139018789) (lf 57731139018789)) (lf 3178809)) (node (node (lf 11476983971) (lf 918836583665713180) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386380) (lf 9372063005305799114848) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2072813) (lf 101165404979226) (lf 2072813) (lf 2072813)) (lf 3309929))) (node (node (node (lf 1253511) (lf 117653515780103) (lf 1253511) (lf 1253511)) (node (lf 11745419407) (lf 1135009369000722462) (lf 11745419407) (lf 11745419407)) (node (lf 16443449541) (lf 1859804) (lf 16443449541) (lf 16443449541)) (node (lf 7986798679) (lf 118759872987196) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 138547525812278) (lf 11879456909) (lf 11879456909)) (node (lf 1414163272303001642) (lf 837768490630168628) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 23220338714) (lf 999880490666328078) (lf 23220338714) (lf 23220338714)) (lf 3162383)) (node (node (lf 1269787) (lf 1144052852273938439) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 8486466146488078221370) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846534) (lf 107762072190996) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260741)) (node (node (lf 30239724199971) (lf 963883575726948380) (lf 30239724199971) (lf 30239724199971)) (node (lf 130306960629901) (lf 1022431474152505358) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 101165807632416) (lf 17114718439) (lf 17114718439)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 8925921287) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 1144039658134208540) (lf 12416524455) (lf 12416524455)) (node (lf 122609439694991) (lf 1022408385615937568) (lf 122609439694991) (lf 122609439694991)) (node (lf 811091) (lf 114360215797796) (lf 811091) (lf 811091))) (node (node (lf 9597722763) (lf 927837189676056622) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 1117010363385823262) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 82472767504396) (lf 122610110882003) (lf 122610110882003)) (lf 1121531563521802424)) (node (node (lf 14161240211) (lf 1135019265209892940) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 9298276004821570879540) (lf 4094074909) (lf 4094074909)) (node (lf 53332287299617) (lf 6125057700878335901710) (lf 53332287299617) (lf 53332287299617)) (lf 3490077)) (node (node (lf 33537319477261) (lf 963865983540641820) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286981) (lf 8486466156383682871372) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 96767089967126) (lf 909355) (lf 909355)) (lf 3539287))) (node (node (node (lf 7158066364012550996100) (lf 112159246352412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288637453) (lf 1135002771930857502) (lf 3288637453) (lf 3288637453)) (node (lf 123709085573325) (lf 15235055652) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 999902483180912688) (lf 1859763) (lf 1859763))) (node (node (lf 112159850864772) (lf 927840488210939956) (lf 112159850864772) (lf 112159850864772)) (node (lf 9002857885867424759972) (lf 6862999539014284247086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 6789140486433576091660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548160517701820)) (node (node (lf 84023517438318590189256710) (lf 1135024762163740677) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548449) (lf 1135020364117164086) (lf 1548449) (lf 1548449)) (node (lf 1013431976714764448) (lf 114358739402766) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327)) (node (node (lf 10625473221738958618640) (lf 1135006070465789980) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 614411) (lf 9150593984532266614870) (lf 614411) (lf 614411)) (node (lf 2056395) (lf 6789122479731647971354) (lf 2056395) (lf 2056395)) (lf 3514795))) (node (node (node (lf 1237127) (lf 95666571690014) (lf 1237127) (lf 1237127)) (node (lf 11142328842871013457934) (lf 125351036895262) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728707) (lf 16845865020) (lf 1728707) (lf 1728707)) (node (lf 16980549813) (lf 114361557975096) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435957263) (lf 113258623778870) (lf 5435957263) (lf 5435957263)) (node (lf 66524279119913) (lf 9298077843139431333934) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885015) (lf 108861046964236) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 5973155865) (lf 1135032459349426276) (lf 5973155865) (lf 5973155865)) (node (lf 8338874188302428700867) (lf 7600977394952135344186) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 87970862596116) (lf 130307497435301) (lf 130307497435301)) (lf 3309881)) (node (node (lf 3557072931) (lf 1026922976333217820) (lf 3557072931) (lf 3557072931)) (node (lf 121510062301387) (lf 9372081021903331885156) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 103364428267546) (lf 16980484301) (lf 16980484301)) (lf 3506539))) (node (node (node (lf 1253509) (lf 136348502523934) (lf 1253509) (lf 1253509)) (node (lf 3288719401) (lf 1008918473160097822) (lf 3288719401) (lf 3288719401)) (node (lf 14832672917) (lf 5682236762817187397644) (lf 14832672917) (lf 14832672917)) (node (lf 16712130791) (lf 14899707964) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 927843786745823290) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 7527109350565335220276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 6936651389728249266190) (lf 15101305037) (lf 15101305037)) (lf 3326223)) (node (node (lf 3959676955) (lf 3624124444) (lf 3959676955) (lf 3959676955)) (node (lf 98531217821735768226848774) (lf 9150593969139103825978) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 14765162516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 8486285992611741450374) (lf 1117005965339246620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898083468) (lf 1022401787740766228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040714415) (lf 103364830920736) (lf 16040714415) (lf 16040714415)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 9059942428) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1135043453861691420) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 1022424878290599968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 11006705700) (lf 2023669) (lf 2023669))) (node (node (lf 10403045515) (lf 1026916381478387758) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 1117015860944044062) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 6789095450437302304780) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 83417800140907063963435012) (lf 963883578881130574) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107381) (lf 927843783054671926) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212121) (lf 7305649321597894688782) (lf 123710025212121) (lf 123710025212121)) (lf 3522847)) (node (node (lf 10478020865789331144716) (lf 1116988373152940060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047159881) (lf 9150593979034708475980) (lf 7047159881) (lf 7047159881)) (node (lf 13355938164704931299370) (lf 999902481436082198) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3277145))) (node (node (node (lf 303109) (lf 117656804573212) (lf 303109) (lf 303109)) (node (lf 7315365901) (lf 918833285130780702) (lf 7315365901) (lf 7315365901)) (node (lf 14027448465) (lf 16845684774) (lf 14027448465) (lf 14027448465)) (node (lf 8389599349) (lf 999913478297354288) (lf 8389599349) (lf 8389599349))) (node (node (lf 81604190059559036492267526) (lf 1116991672560844852) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424645268) (lf 918829986595913774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 6936723446222775697420) (lf 53332287348809) (lf 53332287348809)) (lf 210015244697710)) (node (node (lf 117657945956486) (lf 1144031962022789206) (lf 117657945956486) (lf 117657945956486)) (node (lf 12685090993) (lf 1135024762163740726) (lf 12685090993) (lf 12685090993)) (node (lf 827491) (lf 14899331086) (lf 827491) (lf 827491)) (lf 3309873)) (node (node (lf 15100813465) (lf 113254932594716) (lf 15100813465) (lf 15100813465)) (node (lf 13893198019) (lf 9298194958719975735382) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 999887088541499418) (lf 1941613) (lf 1941613)) (lf 3359079))) (node (node (node (lf 335879) (lf 102258473943045) (lf 335879) (lf 335879)) (node (lf 11879702699) (lf 139646432886814) (lf 11879702699) (lf 11879702699)) (node (lf 14832836819) (lf 124809335406672) (lf 14832836819) (lf 14832836819)) (node (lf 2023543) (lf 12348883000) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 123154362794038) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289616048152) (lf 9298122879135705120814) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711950553) (lf 122060555780108) (lf 16711950553) (lf 16711950553)) (lf 3227913)) (node (node (lf 14563877015) (lf 1135033558995271782) (lf 14563877015) (lf 14563877015)) (node (lf 11953940559313576148996) (lf 8486421110491804434490) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 91269397528596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473723)) (node (node (lf 1026913085091496068) (lf 1144016568389681180) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510062301381) (lf 1022431474018287628) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 122060555894810) (lf 7449927727) (lf 7449927727)) (lf 3359091))) (node (node (node (lf 1384593) (lf 138547525812254) (lf 1384593) (lf 1384593)) (node (lf 11879702673) (lf 1135019264605519902) (lf 11879702673) (lf 11879702673)) (node (lf 990910679371776148) (lf 999877191997177868) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577781975) (lf 14765572166) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 1035930177802911802) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 8486340042399976734772) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 5903651735997144842254) (lf 138553499295948) (lf 138553499295948)) (lf 3277077)) (node (node (lf 12483518610) (lf 117653515780124) (lf 12483518610) (lf 12483518610)) (node (lf 127008023109831) (lf 9150611983537613340730) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 990876590483390486) (lf 66527500754985) (lf 66527500754985)) (lf 3375437)) (node (node (lf 1384489) (lf 1026938369496236060) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551622) (lf 16845537300) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15973843120) (lf 14765260832) (lf 15973843120) (lf 15973843120)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 98965106622492) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 95661135872030) (lf 3959808043) (lf 3959808043)) (node (lf 44535523156041) (lf 124809335013408) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007219) (lf 103365233573926) (lf 2007219) (lf 2007219))) (node (node (lf 13624369291) (lf 1116988374160179246) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 1117018059967332382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 84671790792716) (lf 118211661586583) (lf 118211661586583)) (lf 208915598835820)) (node (node (lf 99516071190675) (lf 1035941173053407310) (lf 99516071190675) (lf 99516071190675)) (node (lf 138551150198964) (lf 1116994970222805046) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025179297) (lf 6936804512115580141582) (lf 123710025179297) (lf 123710025179297)) (lf 3277089)) (node (node (lf 17044242358287) (lf 837768490630152220) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027399365) (lf 9372062994310682837068) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 108861718052886) (lf 1941707) (lf 1941707)) (lf 3440987))) (node (node (node (lf 1351813) (lf 136348368306204) (lf 1351813) (lf 1351813)) (node (lf 11068532865973654683660) (lf 1116991671687872542) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 15101206729) (lf 16845766704) (lf 15101206729) (lf 15101206729)) (node (lf 8389566517) (lf 14765391920) (lf 8389566517) (lf 8389566517))) (node (node (lf 927820697673220230) (lf 1144013270325116980) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512781245968695318) (lf 7896044228741662457902) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526963769417) (lf 990893082486964236) (lf 66526963769417) (lf 66526963769417)) (lf 17114783967)) (node (node (lf 2214797335) (lf 1117015860944044039) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 1035953265466703926) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 5903651739295679725588) (lf 1892579) (lf 1892579)) (lf 3408183)) (node (node (lf 87650737709102135901454371) (lf 126450682740764) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 6936723453919357091866) (lf 8389501005) (lf 8389501005)) (lf 3506535))) (node (node (node (lf 598057) (lf 112159112134686) (lf 598057) (lf 598057)) (node (lf 11879702671) (lf 1008908577555300382) (lf 11879702671) (lf 11879702671)) (node (lf 14832787605) (lf 124809335472216) (lf 14832787605) (lf 14832787605)) (node (lf 8121147447) (lf 108864268189756) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715087) (lf 126452897726518) (lf 10805715087) (lf 10805715087)) (node (lf 16711622825) (lf 9150620984139798331438) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930377) (lf 9396092940) (lf 136904298930377) (lf 136904298930377)) (lf 3195149)) (node (node (lf 12416458905) (lf 1144050653720461432) (lf 12416458905) (lf 12416458905)) (node (lf 15369609413) (lf 8486430117691059191866) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 101165002326036) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 1368103) (lf 1026932871938015260) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 16845471756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 90170691190816) (lf 1958119) (lf 1958119)) (lf 3539315))) (node (node (node (lf 1646761) (lf 810743599364210734) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 1026933971449659422) (lf 1466419) (lf 1466419)) (node (lf 1098999269854576788) (lf 6936642381429482881036) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66527500640313) (lf 122060556402776) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 1135009369739460666) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 8412634130898297126964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 990876589946519566) (lf 140202699579599) (lf 140202699579599)) (lf 3211543)) (node (node (lf 18143888236565) (lf 136347495153692) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486466157489772093574) (lf 9371981919621785370682) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282196222757367775272) (lf 990879889018322966) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490127)) (node (node (lf 3288670245) (lf 1144031961552699420) (lf 3288670245) (lf 3288670245)) (node (lf 122609573945547) (lf 10067140630) (lf 122609573945547) (lf 122609573945547)) (node (lf 15839396016) (lf 7305658340891777351716) (lf 15839396016) (lf 15839396016)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p28174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f663f087949faf1c64373c7eb0dcd3f563ca8fd38fc21c7236fc7ed0dbd18862d285f70c321884198868c9fa303b40404fcf834a0cf27e6c4dd0d1d3f2e760873e9f93132436cc0610db21e5a7e3c6d70fc21e0a4a9c95112a602027e2c0e301013f0e0b180809f83302c0bcc69b02ef05e401181769f7f09f413d80809f7b161c34f44ed85d611fe3ad84ec88ef11dc30e847e9f7706ac28a434d869a0d2423a4fb9850a05bc76584e70eb71d6c3af87a49dc73b8c3cd4f4b8cd63d2a799c6971e653e9e7d38af90d931b241918b108f131fa43c44fa79f4e171c5874fb78f5e1dfa7dac163042a3ece07780809df705b477d4fb18ebe1d6a3dec7d50f793e9e7d887ff0fde3e9a7d8c21d06161d44173828515d53ebe1bb85669f5b1ff43a88fab8d6e18341734fa99dda1fba7d3c5b71f4b0c2c3524f7982de13a23bdc7ef0ffe1dea7a1c5391e853d3e31e85b91ee13d2e09582c09d2b0d9c2ae4ab18f5a3d5a364c6c906422ac2585c09702e91aae2e386aa8d9326b43648a3f0bb605ac18c8f4b161d1f2e21884168d9328fc2ed86bb10021b243e58f4f161d1f2e7bc85db0d76200436487cb0d363a542db85cf0b962c0458583a9043214dc2cb4f798bb61aec40086c90f3a28fc7bc8b0f09ea2c0475289ac9ef3176c35d88010d9228fc7a7cf4f1ef13e8e1d58fa1888e13927cfc71f1f3b1b640304f9b8e3a1d2e3f0874a9f3302d469b474f8f4e1d3a7cbc44709111b4636887249f2b17242fa4f938bca17ea3e6c7cd0b2d3e462f086c29f1f028c66e4f8d8cea1b0a7c5c3671cf13e2636487f09e771ff440086d10d921fbc3ce8f3b1f0f161c3524f4d875216fc7a64f85844216d27c1c61f0c6211e27c0c7ff0f353d5e27484e70b1a3d5a7bcc79d0fe23de27bfc1ab1bf13df603c807d03753dee2ec86ba8f5b1ff440086d10d921fbc3ce8f788d9b1b343d64f7989d2139c2c386050d3d3dde08381389eeb13dc7434f4b8b820c5435284b10fde182c368879b09cd12c62e08f4a889f113c228802e895712c431284aa9ee7176c77943b987720edc0174f718d3e1d4c7b7c6610ba61ada2b0c5390ac13db610585529ed714fc2a181ee8f931b443e485969ed3165c12687cb0fe61caa353c6a71ecf165c3f787ff0f911e8e36687a29ecb16fc7b1cf610d3e3b4e3f786d10f361ff47694f618756176430086050d6a3d7e77084e4876b1fcc3ce43b3876a0ecc0174f5d89d21ad4770cee10f393d6e01581749eb31eec4014f578c161ad27aac6630d691de63ea877889e713cc2e786ae9ea718f43504f518c7a1a7a7a7c16b13593d3640086c90f3a1ff436887ef0d3e18142724f4b8d4a3d263f78ea18da21ff435a47539e5a1ff2399c5391d411b2e29c87530eae1b24365872b0f721f34129856107ea165a367c6cf0e653d1e39687bb8fd21eea7a2c21f04993a7674e85969e870d9c2b04f418d7a3cfe793824c9e7b165c3d087d50f993b660b68ed89e77139430286a29e730a141734f37843e3cd614282ee9e6713c432686a89e6313941e3879b0ffe1dda797c79b1e5b1ffc3f74f2b8faa1cba794c2530d7a3c9e39787d510093c960f685eb03e13c8e16a80610e9a1b663e986d89e430d241bd42b7807e082c0e081d8855b0ab430f82b69e3f0144106825b03d93c7637987ed0e35041606881ae8207041408186328153179405780a90b92025411185b48927189c31884a8891f123c24986329e3700f40ad80809e3307040eb440d87fe1474221434b881a0d2c1bc4e8d9d1a3c641bf837d08060d241f44f1987320e6c1f44e8d881a3a32789c0511e253c5e08081269e2b04040ad81269e2707c4016837c9e23128424d86329e1f0cc46f14f0d8a7e1a6433986329e17040415481269e1300ec0544f07841601440e081f09e0b096c0f9c051041a07ca3b6c06106d21b4c389c7eb0ed9068e17781a30ea61fcc3894f039dfa13a4174879b0c0e3c063688eff8fde1a9a77ec7510eb21b4436687ef0f46139c27486050b0e1a9a77dc2ed1df3184c2754ef78d2e172c32586aa9deb0b7c17080809de7199435e45858b0a1a9c3f786d10ea21f5c17385930c2916162c285890c2a0b9c778c7db0fd21d52768cee91da13bbe75d859507913bb63ff87509dd70bbc774cec30d6d3b9e24183f69dcb3b242884ee38ffe1ea2770c6c910013b7e21083a7078d3b7621085149db71d4c3ac86c90d9a20043d186b50b1a13a275dc5c31d753b662ed821f0d763b0c1754eb58a6e19042de8eb49daf0a1c15a4ed58a7a1542769c5d907561ad430584e49d4b05ac7524ed182d20c2410e82ea9d9f0b741584ecd87421a2a765c16f05dd3b2674b87a88d5b1a5c3564ec78a7a0d7c2ab4ec58c7e170418886a09d7f05a475f86d10fde1a8c30086070d720ba4761c8011d831fcc3a94ebf8ea21ff475ec2e90c1a1ae275dc0a3047d3ae614182e69d6f1a5c3554eb583a61532759c4210a213ac63f78eaf8da21ff435c4ead8f361e7436886c90fde2004755c69f0b061ad2753c16f043e3a9c2734ea98b9e1a5c27a86ae9d4f184c17747818dce1fac3c04ea5875213a2751c5db04323a8635b8e9f8b2e200474ec7f30f953a6e14282ec9d3305bc1754e978ffe1ff274ac64d0d613a4e33286b89d231b344034e8f81460652746c34b07013a2e1d3836707ed) (q (ReplayFast.packedGroup 6 0x3c5278bc03d1e2d40ee0488f0883db01440f641ef80a207ba0f8c05103e107d602881f486fb014c1be438180a60e021bdc05306f50de6029837886ff014c1bf46c38d321b0a0ebc03f03ad02b601d80ac869f15041a74127807a049a060c04d0181031602680c48adf14fc2b74135809e04d209cc04f027104de02781368187013406140bd809a02f205fc04d017d02ae01d80aa815f00ec0574133809e04ca2a9c53d0aa5155629e85548adb14fc2b6456b8a7e15aa2b4c53f0ad1159e29f856683ab00fc0ea41dd807e07720ecc03f03b1076e01f81da86c301041b042ff8d360bfa2abc53d0aad1ac634b86b08d5f1a5c35746a98d2e1aa2806c04d20193fee2e28ffa9ed701447b55039861605bc77e8e98845b08c41168cb48d8b1b1400950378cda40d6323868ca0670e1c7f95031817a0264817c09b0b6940b634087e50fe31fcc3f8869ea05737046f0819b1a3540a62d68227044a18cc2298455005d40966f78e610a1e399a7f3c14900723f9a811c02b00460eea80fc3ff0a32110a748c5d30abd1af62ec83f90d7a1dfe748877ea01b038c2009009813602fa39ec2810c82074c14d90090e79400e2ed80b51de63c9c1294ff78c8a1a2a7e6c5bd03a608ea7d7c6710bc63bfe29f8fae9d9b014c2554ea1874e10841fc4d7f8c8e3f325dbc6610cc62eda2a8c6451d9a154268bcdc3030232ea689cd5f02fe371a688c6710c8e133c3474ae18bb6174c5704d09889a11ea34ac6471fed1a4e34986170d29138626f84e0923b05fc0c58c9c91ef178c1d88418916b36d46bf819f1a1122be00e801f02e9203e2f184310bf51cce2f184370bf5018e7fe80630c920b747fc872f8c4e1a32365c5390bae19a468941e38c7a087c67540638e66078c68880411ff6018c00c8071101e07b480c88f710fe22c445488b50b72087c14282e703d219a42eb87570d961f5439788ae91ef018c03880190e66078c688880f03da40640208ffb0b8223dc44b88f51292086475c81e90cd2175c3ab86cb0faa2474397c72f0bc6408c12648f78e66078c688880f0b820a0431f88f7110a345610e900a91ef1ccc0f18d11101e00642e0863f00c601c40f6900d03a6406401f900311ed344e0f4855e9a230c2c18888a899d7176c6d84751807a010480f46d18da21d42407c1e3114e01047fd863f118a23644408eb90b723c020f1c1e30c920a1c7fc41e380c601c400c81ed203200fc01d80411ff619ec191902b03c61994407831110fe22d42ed821903d233ac65682311e8133ae10c85db045a3d02407c0411ff601c400c806303da4064191902b101e225c4588ec519c7176c3328f48901f01047fd80710032018c0f69019064640ac3328ce31132176c4074ce38cca174c40748538e720a6c161868c901f3a8431e85b91dfd1ff631e85b90d41078e01f83232056005c03780630266005403680bd00e200640f6803d0062006c020807311b2203c453888110a623742dc85db062208640e986612052078c81285e3119e0dec05a8d131a2a33ac68b8ce3065e0cac09e83850ffa3c8c68850259d424092815c01700de018c099801500da02f4038801903da00fc45288bf12a223a443c89590622074c0f49028a03314fc80c50299bfa3614687832f033a3772813cca31a814096392823b204709b42fb4d879c0a361c15d8dfc8e4f1f5439350219c16359414c8e4aa03f135c23b43ef8076010421d83ee98070614601501d8bc617da80dc5e3086a106a75cc21f1d714066337879aa02f09b412650159a9e32ac0c28db8a027074c70550118bc610d42fd4fad8bbe17da796c44709cd36c63508f2d1f591df63ea877c9947403c65181851b61403e0bf818b1931403610f828320170b9c780cf010ea13fe601e803f1ff13ba67748f38a0131d7c40486bca00f0a443195005843e0b9a801c1e91c0140062d485fa9de33cac3ab4d039de21852399c733007e30bc39980411ff6253c629854718d931c62f184350be91ff63fe803b007e31c40688d028ffb00ec01f87fc9fff1ffc3a882e68ffb032c0648ca08e67191c399479b8bbe15a2399c73312ca19b42f0868d066217da399c7331246178c2fa841d086a250c3cd86250cae19bc4aa85d30d6a1ff43ff87a9007a010423d84b50a211e6e39989230bc617d420e843508621a2c2678931096a243c4a183a9088e13943cd87ff0f521442399c7331ffb179413c85f68e6701047fd894f00c60064038873312aa19bc2ef81ed0ad11cce2de801507e2018c03680c111420064038855903de3ff4472807300360fc4031855906f6198410c85d9007600fc0f487331e8208b41178cb69ffb01c403180190ab207bc039801b07e20dec33085bd1142086400a806d0182176401f830111ca07a439986cb03a63ce445d831711f91cce33085d903d2343c6ff83f50e653fee29e86450aa13fe616e82b28f6b1f543da4ff789ae11ea7fac42b03661e143e9871e8daf1f8436b80609fe710ac7e3cfc700c13fc63d987e90fe91e563f0879509913fbe12d81ee898f3f542634fed8f221bf63f586fc89c3138404047d98fe61f6430a4feb98020aec61b4fd39fa61c027f3cfe702323fa63c986f38fda1bca7f3c38f09913f9627b8c689fc71c740da4fe181e604ba7efc15702653f7622080808e831fa43a04fdb8c821f6e3f487db0c29) (ReplayFast.packedGroup 6 0x44f60e986410a9544ee7608eca8c1b1aec35c858f0c1a0bba89cc3071d7144de2ed86baa26b193c75b51338cb61f6a898c64f063a3ada897c21f1d9544b610f87a51f623b2a895c16f05d944a60e9829aa11319b484443fd875617741fe42f585ea18ca893c3a91ef10ee61dc85b48c2b1d1430a5125816a0e9c12991238d9e165a890ceb10d3d447e186816d21b9410e2678647089a19c468884ad0c660b848215029a0520bfa88ec4d3221d446e3298ed48adb19142b651198b22139288bc08f005d44560d58db6a227170434f42df8c8a0b7a888c66f0c91443e3388648a13318fc84c510d889a12ba885c5d91de544263368648a0e716fc83946498c920b74347510782560d9c24651059d5a2ac2881c66502da43ea880c151026543fe14382fea1fb19dc2b450fb8f5a1ae2785c5dd1e1543e6142816f05de16547bc50f7862618fc35150f5843a0c2c79c50f3816a177412750e582de0a1487250f18dba1fba7cfcf9f035d43be1618d10a1b305b418690d8a1db0a147a550eb869211ea750c0b50bba3a82874c7210911439e31b9056a1cb3ee4273859321293b3e3248ecea1c704ac3358f96a1c30eac05a85dd07f1437e14282e8a1bb3bf417450db82ae04da86ccefd1e6d435e223821f1f71435603b807b0375434e0af90d1837601dc17150cf889a11e2866c2870561432e1798176a193054c09950c78de61b4a862c5ef0b69430e14386329f8f08741764429872a08247e384288fe31fc44004f518b723d42860c227089d42fe0498f08895319dc1bb844d099612a22b6c66f0ad942f627490bb8f46201c35c50b98ce6179c36150b7888e198c31b8f499d5a13942c3858d1e921a7a85ac2dd0d193aae3d587a91f123a5c75550b39d2e13942c686b49d1f05ac74750b18f46139a2b6c5670ada16642f590af9eda42bc0f64f258ea61a8216fc66f0d161a3425a82df090e0d8c2b3856d0b323c94857c1c10aa542b61a48378a157415c2109053a0a61fe2854c1990911429e3508fa905d11c863c68720a14b179c339839d0acd428e3ed879f09c942862dc8f62a13f113423a509d826612ba84dc7f90d3d426618986a08fc70d543ae80608f6f1edc3f150979f121e1a84ac7a30e41424e04b80bca123191c26d868e8d4f0e9c353508f820e42360aa8132a11718e42b88682a113135c345508789ae4216323868a8f7f0eac22387b90f7e0ed47db878d09d60ff40cf848ca1070ed427250818f121e7a83fc15b024d41f683984e8a0f7025c06250798206049a83bcdfb1be619fc6f347378daa1cdc1394efb9df63a2283ac4ef0a6941ce79786a0a0e31704350506f841207ec3e94ee3835605ac771506d812e02fa835c4d70d2509de333906b100509d613b8275010141ae3c48487096a1a4a747c1ab1d1d3b8e2738ee30a25415e2df869ea073173481c45cf8b9e193482b47d788421f5a831c21f20c541a631b90678b7e4144832cf2f0d3d418e18686a120c33ea4175505f81c6030a82ec5cf1d6d416e2f68f8ca0b3173c82bc4f50d51415607681baa0a71b342885051888e413e1d484e4a09b17b427e86c28d4f087c18686a6a097376c0cc8da8a09308440ee50478c861a32822c3ab09c9410e0848132a083041c09950398ca20d7c76a503389721a02818c21f05dd407e10881d4a01f06746fc4fef8cda3f862f686c29e1f03840614f0b84321f1a745c0b31d1510562d384149df7395433f8e829d7f0d241be4e959d3a1ee2748c5710d013a361d487c69d171b14363485386320ca239ec6630e791ffe32088528fdb012c81947eb843a40e23f4c04d20611f9e1d48efa815300ec05445518a7a15423f0c6671d291f7e0298e8c8fbb0c3475f47d78baa3a2a3eac3cf203d1f4e29c8e908fa3063480747cf808e3f823e6c0511fdd10361d1840c8f8b056c78547c386663c3a2a4c5370a91045e01a81168abb14e42ae435580720d521abc03906ad029601980a48263011c098412f808e04ba096c0470259046e01a811a816f011405b40b9808a02e20f5c04903d5047601a811c86b300e41ac4119806a04621b5c04b06d50db6025836c86d3012c1b4436f80960dba2afc5390abd1b763ff86dc8f6f1ffc3db47678fa61d9a371c7d30dc51ebe3e987c48e6b1f4c39a46ed8fa61bb23c2c7d30f091dce3e9877280271f8400947718fc21f0a3b2c7e10ec91c063f087008deb1f8437a475f8fc21dc23a2c75f0e891ca63af87288e2f1d7c38b47118ebe1c423c6c7af0f191c563d787148e1f1ebc38747c78faa1f320dfc7e9037d1ece3f487e68e771fa439d476b8fd21eca3aec75d0ed51e663ae87988eeb1d743ba47a78f4e1f1a39bc7a70e6d1d8e3f687628e131fb438446c58fd61b12391c7eb0e4518563ef86148e431f7430a46dd8fae18522cbc7d10b2d1b6e3e78596837f1c840df40618dba018236ac6db00c11b4e36a80608d8f1b4c03040138d8e004a3f9c16f05d2184c17585950c1a163c35b88010f3b1fcc3ce84ea8a9714dc2a5454d8a6e1532804c04d20113f7e0278fde9ff319247fc479b8a7e1e6a47bc43111ed203e2e4880e87df17241f746ab8d2e1aaa7c8c6991f213e3634c8f8c9e4b0144792503f81ce3c227b6c53d1ed93c860298f209eef013c7bb44f38d2e13ca81ec5d91ea90d2e029834a9e33082c78c4f15807a))) (q (q (ReplayFast.packedGroup 6 0x11660258d2d0092346c24f8d390aca00245f68beb0c3e191c3288723056e348c68c84731a6211642358d2b116633a224fc0491a36012c6968bed17d6129c0f880290392253424f8f13026925360258d2d0092346c25381f1005220446988f071a32002432387231a4634e4239c6510c8e253433f8d2b117211cc14c8ce89023055c8cc44a78092346c7838d19009634b403f807b094e34c424b837d005604d2253c0491a36083c6918d3900f6002425a867f0d2622e414c8ce900ab03fc0934009809634b49078009094e05540ab8d231a6219fc69c40098526002402a84a7024a0d2c67487930de6046a253c4a70caa012468d804b1a5a2fb45f588108697015402c815302ae3434698834b0991158e0258d2d00aa01642408497098a34c2253c4a7009634b41ce839900fa195423d844d08a204d2253c07d0caa012c6968bed17d603fc2538d230542158a253c04b1a5a0e7403f807d00f21954253494d8cfe151c4a652118ece1e5a459c2990a8e22ca408c1350056042c2b2837c894f012468d804b1a5a2fb45f584a703e200a40e48563893e04d2253cd310092346c0258d2d009e2fb45f585650ac634e4085867f026a20441b98080893f127c2538632a41f128c69b520d8e3a06ca789c07d00f63c4a905c0ff02a204d22b1c5650d150d2e0248d1b009634b45f68beb0a1a143c6978d370736100c8ca84a306960dfc015802d0ac604d403d807503da110c2e485f704aa4792717c15102aa33a414c8d229b7707040ea4487888e121a6a9cdbb196206146a94e09998e38241178e2ea413172421e80e507d9481e06f9092a3cb17cc2f885b4931b0c8c4cd898d23ca263a902c44709d5480e2fe833b0d2547e677a8692a38f132c299498d8646266c8e387ef1d2e3dbc4ca85e91319471e8fc898523e63b144cc498d931a17648e351f9850e0c8c4cd91f313321ac434d91f910023dbc8fb8994a403084c0ee51ff899e443a8fec8011f123b128fdc80123f33e2488951f78a7e19dc7a0513588f60f8c23c431b8b8e0c6c89a4f41889a3d027a4c663088e3d22839d07320a13c9679286b4a3eb111c8f451e58d6247942238f49133247ce18c91f18c9a1aaa2ffcfbf0bfb17fc2cc85fca3df172421d85f48fc314e43f051ed864614128f5c6430d5547a634f8f2f2089479e32e84b920591b76140866b0db947963358986a3c704ac6c051e182aa04da7f1c6d71fc53ade3268eb6a0b3191c82c4ec78ca23b1a3dbd1dd1331157634087b70ab9477e35b858f05cd47762e38f32a3b7177c2fa51d98bc23e328ebc4fd2171474e27e8feea0ff41fc34750afa08a262e3d187f90d491ac6358899b0c0a261c191898912d608747dc46b1a15e26644c589970c72264c77b898b132e18ec4c290af13320c6c3588988a3a30c74356498b9316264c3208985215e26642e391d2931742bc4cc898b0c0a18d42e586a9209e1e8c4038ffb08c23fdc33791d0a3ab0ea41e151d3a15e44c44cc51c3843a0b9a857c98b0c6a18dc31e863f0b7e265c4c98985215e20047c486a506023fec8e1828705ba1a4c23482b0a15f18f44c98637132e18d47b789950b8a42bc80c51d19ede26524c5c98b0c6a474482c8998a3a318dc31e89971326473e1af8ffa8d63087431b89990c72264c2e586070c02181431a86b910020ed476082e706021ac427284f50752262a8e6c64d0d59430631891b921820bfa8e5c627055d441e3c49106a393113427151c78d6e19944c351c58c7e0c1c35051c3861626228e0c0ed0a5206ea8dfc1550d121a1c09a810b8216042431951bd811e03747844775802200341f980b906d21bbe3ba86eea37703cc08d43d587ce0f542da51b9851a089417f46f9822e0b443a786f88e47055410782e283d71c8c0f58243017946de0688033008e03cc36986f3236546d6014802502f546ce0c5811886b31d8c1ac854503b946c607a817f0231194e3298556a35f1dd4383441b86820d5220ac41508353a0e2878e828dcb0d543ae86e4a35b01d427151ab8eba1bea8d4c16109c5469e0838fdea34b04ac8b58da2a3470f441ef85b488cf080401b804702823e7222cc45908ce18ca8d0c0270155467e0798118a33b0a94093519b841607b28ccc4970269465e07a81850231465620184a306f1464e04880aaa32302740ba46e9810a02e405286df0dd1463e08b9165025d463604780dd017d3eae74b8eed1f55462e35b91899d860b9a8c3cf9d00c21c0c3ba813100220da28c2c3930a1e03647f944878cba12e4243444f8caa113c23d45499fe215228c1c0fb0259460604580b8a2ff1c0409645818daa1e9c2c0517d8c4e18c4256517b843e093a75fc3991d7d45e627c87dea0c705b483151778cca44828bac1e9200545ce18a91718b821a928b7c36307f545b607280aea2d7054c09b516981be030a8b3c11722cb1bcc37f5163812205d28b0c0dd015d457e2ed86b6853b1cec14e515d8b420bfa8adc6370d45456637186f687930ea41e451559f3a4552386cf810e19455e32c86b8a2ab1e5c26251538c861a2a8a8c6630d71453e0838134a29b182c2c684e4a2970a0415f5149900e1fe435d86b90b06451e300869ea28b04ac15f5143843e3a628a0c1cd06a2155a89fc65922413d0632a86328c1b1e943d18fb1100e183277fc5db1e8117a62f486771dfd) (ReplayFast.packedGroup 6 0x3d6a970c093207d35766ae8dc5030a32fa96fcf3d09d54b76074903a9ceb0d9c73a47bf8baa0d9c3df8560a5b71e3424652d98762172447b91bd07d94b5e1d485970f8e3ec43d087e69ebf3d542238f5ea5ab024405651cb8c2e472a969c09905fd4b468f0813702a20ac2681c28502de111c68190de8a9716e431e854aa59f05bc87d52cd8d423ea479c52cb82d62ac2891c3ab224643ca964d2c323714b1e2b886ca89db05bc35d86b90b1e163430584eca58b3b143a991368e2b176c05a87150d6d4b0e012802902e941f61d4907ca38b0ea495b4cb181460c3c65847299f9a1ca43fd4fdd887e3f7289cd1c51f5244e2960c2830606470a90ec2c90cbe1a0a892c5dd224940a634d9028a30f0e248c34fe9828a48720a4c1491fd1001602580048df3051c37c5185829a4612798c3a91e613ba63328ee8a56b173495a52118712484216ac14f05a949e632c9278a477022c91d4775819e1dd28dbc13f236d440607f9100a57f0a148e152bb8bce4aea7e8c04f1fa148b60a1922c8183038406051b3828a46ca374c0c90dd147060ac91c088370e2420d508b828646ea29dc65b211506fe29d81bea57b102482f444f8246113a3f0c5d50fc146562e291daa15b0e6c8ca506f8422075a4c4c66120dd1f4e33087d28f9f04f43e747cd841a1f323e2c03d0f890ba64c689888013011400440dd81ba0ba2310c399215916762ce86209e430e647904f19807e3c6295dc6730acd4a76145929ca013052480452b98cda3e4295bc16d09d14ad68ed83d71da94ace2c1858923153f0e10a8fc2a34346841b0521182860d04241835724221312958c0e9015d15563288554a55f0e6c201837e85ab19fc16a51878096120c8c3800500061c0c09852ad808e050c36b511b83aa446c0eb52ab8c8a154a836c0e3081241b2954c59f08314a9e2f78416801700e43b286d700160d52952c0e720751e060709092884f1e0421352a381d20f748c952a18336485a04ec09f013a16d294fc65124e149960749264a53b0a24017529b8922140a8cdc1c123354a662f183b1252f17242da51d58b7e47527e8c1531fa13f2e14282c11f960b9a861c69b21854a562e483b111ee4a4e12c929181c21fa21e1c3a707854a3e30e86250d1d0dee1cd837aa51b1b9c37e80b9001a04b28d6c07923594a2e59784fd16794a2627d84fd14f54a1e40486baa50b0a1c18b8ecea5070c2c4e647158e2a0682940c153208149fe06f906c8e2b1c54403527d8906397a93dc0e5207549e631b8f24a4ef177c2b352758c4a1874345519f827a467a939c4a3026949c62e28552a4df02149374ec78b9a3b1a937c0c9014949b601c838d1f3949ae1ce8080a47f04fc91f5269873610141bc5267882246327f4c1191fd21312932c3db0155498e28d91ed02ed498620480e3017d113e011801f002e00a4227525f8526046a92ec55903e1496e0118f0883673f4c0d95259830a493a789cf13035d131e26381b4a4af03940554117822e495678e81aea4a70394784525181aa0f04052524f810e0292926c0c3064a1422925c12d05aa49263a78704a48f021406480b8a48b17142fb52438e3606d243dc87b10f20202920c015003a020291fc04703323e7a8d8c145236148f61538f148127024c04a85b4a46712549194dbb841636ea91dc19f048a02da91cc19f2301483e01a920ea46f00d40a48393241d48d627891cca467055c8a744018802102c2da5231870a0d041b483550ec61dba917c6370d41416e27f905a84c71714638425984b2098c2da522d890604ba120c0e907a202540554239847216241204fd583623f54261522b8a3606ea914c157092a04d2913c6d5244b1d3c168500982323fa4261440f881e4022911c41106f14886208906ca43f1134267864708f500163b98f9d000a0da224fc0d7093d48760d88f1d0231486e1cc84112159030612e81ef004a030290cc039071e3e7290bc08b016d1f463e88c7b030631fa5fec48317f9485614b8147022d484e09e80f30259483e7ce86f70231483606e808f01790b5e7ce867f0e9a0b5a8dfc0db019a2f9a615c0e3011e0f740554c05807200dc6154bf397e606340c18bee97e72fcc0bf8c04a33346643694bd781a203645eb51998de60472387c01d00ca02aa0ecc2a903b10ba604780c083270ba40c9870f0eb13fb60978fed098501560a880549e271c6437e812c83b314f42a181d89c5f008c0554c178a8e305a631c13f025d310e055894d8046049a45cc6230c5a14fc2a084af095a100c1bd481f98da318c33f8c429037165427547af881246323d3c16d1e591e5e3d386d48e47207440f80808db3206440d80808afb0f5c2b2c39f06c1158e15d8bf8893f1b5c906447381d2110a0ecc21303b111663d28fb105d10d2e1d584e8856f196435b4009808e002467a40598db2130a004cbed17d6012c0248d2d1a36127c2b2845900121a2c3468497237d00265f58bed0092346c0258d2d093e159422c810b001220446984009856e151400480491a361c8c6918beb17da012c696849f0aca11640858d390ab2016402b867f0afa1ebc3cb8563069604d215bc0090092346c3918d2317d62fb40258d2d093e159422c810b1a720adc68c84731a6219fc45c8e2f11670a64253c12719d111ce0248d1b17d62fb40258d2d093e159422c810b1021)) (q (ReplayFast.packedGroup 6 0x43a20d1c12b0345045e07a8145022d41963328f249d4f3e047768ea6a0b310d42fe4fb58b923e125bfc141244d2df626b8b7b8c8e1a3a5bac6450bc219b42a84b6d8f2e15fa5abc5ed08252bde39b8205040e1a0a531c5bf0c161804832904e93a32bdc5ab93b716da298c4e88177035605ac0518db922da327a5afcf4d22921ae43d1860b209d15462e292451fee15442fa8fb50d192bde53189d102d62bdc5bd8b5f16fe19642e78b7d16cf18dc8824b5f95ee2dec53189d102d62d7c3d187f92752173c5be4b5f89d22d7c2734af7a1ee2bdc53189d102d641645be8b6716fe2ac43d187f916e92d9e16e93b716da298c8848d11096a2d9c2238ee2a1ef298c4e8816b20b22df487b87ef1f024b2c27484e716fe2d7e1d5844716bd426e3d68ab121f61aec3d186010b06426a9dcc23119b54ede9db93b916fa298c27789d116ae05ac2df83a909d21e8c3fc83150d492d7e5b3905b16bd09560bb8254a77313c49dbca6313a24d560bb9354a76b0ea47af53b38b86028c79853b1a1764142986c51106c64c329d7c029203d4eb631e85b922414eae1d585d91ebd2dd67a891cf16e94ea631b9112a74f133c345425582d6376a0e3c20d038e09540f653a5810a02da1e4c3a90b86028c1e3838d07914e8e0ac8f16a7431bdc08d539f815a4b5411382fea1070ea4841539d804601d40935095a0a2111c84a50ab897242aa9a4cec50622074c9a487f4a18b0884862539b8a963fc47a851c58eb244ce3d191c481fb03f489953918b924e429ccc0f3241d4cb62de932c9f0b1a6c7c252e983164ba216ac20905a948ee066923a8eeb0e1c3ba44a989f212a22b0c6610ac14c4e2e49312a27b16f489e50898c8e4222898c5c722614e5e2e485f6a72b05149075345850a4d149c453938b8a0dce33b85df0bd217dc2fa856704fa0dcc2215391887617ea9c7c72b04a5164e3cf87a50fb63ec42c982ec8c2b185415f478f8b821e3a8e8c2110679193e1da8fa08b97193c8e842ef850a066417745578b96155a9c6c42107854e2e3d58510a6570c349958fa99f524e227a3c1e91e8e4b1a249c6990cea18cc259849302ae042c0995389850a40129b7c4fb23b1463e079918ea2830d241b0481b9d820ed440d4f5d9d26197c8a0936f10023b041428f5d043a3b2c4c053878bc6105a9c2c0d11f3d4e0e2ec8f5493bf16fc2dc89de8773178c1dc4fed82863fb2983c5bf260d4dbe185936ea6db18e414282c903a64b0418193490ea9487631d921ca2834db48f84ebba2823aea7aec16d1db63d729c0c351096a11d21d0c3a108f94dfe1cf8474a62f4c5c9974f5d85de163c2ca8f5ca6fb2a9c8ca8aa0a6f70d4423e537987564ada9bbc4cb09f214aa9bac4b90a2113b63f98ec309d94d9e21d9366a6e712b433b8f20a6e3132c297536f8cbe18dc792536d86024d5e95f8fb110123a4a9a1c5e326854ace2e38ffc9e4b0a1495986a126ae3c929b5c33d26d301dc03a82e2a6cf17247c95365831232aa9b1cf1f06794d8621d85fca6bf177c2b5535d887614c29adc27906514d6605a83fca2970b248a54f25a5663c929abc7ef0b1e3bb479c535582d637629a9c21f26a316e480550a782d2429a9a7c7531ea14d3608481388f1f0c2c3c7534b8bbe49129a4c73b05354bae29c92eaa1e3085478d43758a6e43c47a8434f86ea0d3a9a3c15f03750a7614e87f4a68b07a43aa874105794d0e2188f94a683042c09c533f8b8a17d299ec3111e4945d610c9174a5d707a4892481b90360bba88cc7f50fde1f6c7c09118a10304ac0b58f972102139a7aac3a725d53d1e7a382529d330a140b78e989dc3176c7968ee11ea94cee13c880ea6371ad4401931b1001495e04892569f2709e47c94ed18ba63b4299cc2830cb2462e2ed821f23154cde04e81728f633bb43d852f582de4bd489753358bba0e9c3e4530387564c0a999c5db24f14cc62e28ed4a65f176435a52fb8a724bea996c571227915862e9856099d70c2c10e85c119d5418683086a2a6570c34351532982de3bf48a153278b8244e2060c20d01814c9606f80bea647399c738867f1c954c862e386a88f1f087496647458e8a1e3a98fc03f007a0ad2814c67720513da629c85d703d23da298ec1e90ac14c6e3ed83b522314c6685d8f2c8f0710c43c192f0a62f3b848224f858bca3e1294ad295101d4c566fb8d6f0316336a17bc2f70b694b6621892d8a5e3172421892f0a62710c4988c3b107d5459e079813d22cd4c3e0c88c90a61b107420a4557808200fc2ab51338a7244ca3c1d1bd082d1bd637a8782a617024c0565145850219ac8a253098cde159a983c3a70f8d4c160cf8d328d4f16fc2ee86a6a60717743e3456f80a2014c2b753018a723c2a97fc3a9078d07be0e081eea2cf459c09652db8cce14e41d5836725b61b6a979c53925e538be03a8e2ea00f00ac0169006a5fb14e42ea87c6a5f717543e452f98b2a0bb297bc1810fa14bd674c875509d616443ed52f38cce1f6a2b4c5e70ce615a274cc79f0f4a1f6c7d8859305dd11fe0b783a908fe3a62977c02725dd4bc61d883eca5df00ac0be423d8146170c11e52ed81ce02aa6b0cd61198a062c6f552eb8b861f1a974c1911bd5349e6cb819d1a4d0f965538a5503d228ba1e9c3d307ca16d2973c09301554b9607380aea5c719bc2b44f5b804e) (ReplayFast.packedGroup 6 0x1b7c3798fc498c303448d8915918c14aa61c38f9ca4870e2c7ce411d823a1bcc921524f81c24aa27e2cfc5014931860c0924e981305fc07a920e97eb30240bf8bf498ab120c02c4bfd98c22ff462a540193723d744e553ff81f63fb29fec52927cd314e9f88c530afa319a9fdc99d1eba267a9fcc82b10823d74411518f827a463a0f1c5bd0616078a9fbc52126894e6609e9398a7eb0c2c35053f18b46166c2fa45498c7a15229f6c51d27cf03b49ddc16103754e2e07281baa68b056482a5117809a445a99ec15d26070e8c27152db81d20f740574a978a7e150454b4f6b81be06ea12ec20d04ba3daa954c25f2125304e047903e8ac7158c609526b8b7218f468a51df93ae05ac534518982de05b44c150dd82de43728a7c719035d303e190899a8ac7158c60751338c7a16e49f34c5198a230622bec53d0a8215f2628cc0f0ab63082616cc510a8e30b2636cc6d18a6151c6174c0398062e0c18a89d698070c2c1848a1a8f6344f43d892c097e3039c9208f08885b0e4c2164bef97e2062c0c08bee97e3300c5f850af870e483a814cf2f15b11f3629f85430f9930ce1a8847a984f168c2cd85f6982f309c2a38c32981b305c6064fcb8a7a150c8374fc7888e4b6a7e2c00d23653d9e50c8a0f0ae228527a9c5a10b5217da7a1c0d1028a062c0d74f2987463f12780cab110013bce6ef8cab045e378a778cdf71d02143c73d4ed58b324aa274ec03d007600fc6aa8cb50316377a748c845061e22ea6dfc311062a1c8a14ec29d0d41362e0958d8a8967019c03592b909c619d422684b29b6310849c58bc7876a3e24827860520ad1f2e2f18053009a0ec43e54bc58cb63a425e1c5d9056d2efe2f386730add2ebe2f1859f07fe17d2209c39d0746104a408c5c11d39125e1ce8811092e2e9601583788967013c02984b2972f4404256435b80a649aa1a7c3b106b60d3a0d1c285034505560aa914e96df42bc30793028b1f0c7491a425182d60d2a125c2510b1e092a0fac5d703e92cee185821d0bb61db22a9d1330aa52c1e2e0933c95b3170418a86a095630ed41a547d39ede3d643e94a9787360df2502c12b1f9524f63338f428a9b19a49a240b3927a2f142e380b316de24f45e2854d0f462a5c0b793ed0d53193435449418a6e16e47b387fc927b24f4502493f9e020bb249ecb3b01662dbc49dc16d0b820c2c10e87971d35161630786030c1218442c247979f621fec35243cb843e0baa1e2c3cb0b0e0f123b6cdb10eda181c8c4476d8d6e18046d8454d940a02cc5b783090eda1d64059854d16dd1db60598b6f050a2cea2b5c2850cca477a2a9c30b0b8208743ac87f902da1a8430382ec8a9b05b47e343478b763d4a137c6070d4107d69c481e91de20932059d3f115622f1c1908ad904322cec2ed854d178607a40598655050e0bfc2d485b31de62a5c40291751e561ef45d282530ac202c41b184170d5610c45e28f4d172d02ce1908ad9167615345e181e90a7219942ed8219127e24ec583828103ea18d47798a97100a200c8ba8f2b0f7a1d043ed8253049a1b2c2b082c1057a3d2c1a380b304de0e2c0a0876c83eb2ac45e38b3b160e0a041908ad90a9a2f0c0f491b903ea19942ed82190ad61d041608ef3152e20147958253033e154c6df456b86422b642ed88031de5154e3558311178915365588bc7064246e42a68b07050e0bfc2d485530ad615fe32a919b03da083c1574553952e2ac45e38b3b0a9a2c1c143893d128219548148baf02560c8456c85db1de6200c3c4866506c6111c246454d86422b642ed8ef31006154c5df85371676199414086410fb615343cd8677088e2eba2a6c553177e19042de8ab1178e0c8456c85db1de620143da81d30a9a44f41c88b3b0502200c3a08a970ab219948dc893f1276077c0f68f2905820af40fb80b30afe05043cb455395622f1c4a0893d27762c1c32a828720524b445e38ab1050e0bfc11385a90b4224f44a0865523720c842a98ed523361e6c2b58625069200bc0918110a7770c8456c85db1de620149dd826d26954eee2e28f2b0e4e2f1c1908ad9043209340ef879b0c2e1aac2a98bc5039a1704188823a9e532cec332832115b2176c10c81df1e513bce7798b3a978f0c5c5838319178a3b143f78e9706460c849dd8bc6a7e736640ce8d2895632ac49f8c323178d2ac69f88801076a059c55884e9178a0ea45cb83191d514fc67498b3a9eaf3e0474b8f569e8717547a153ef8b7e42629f6c4e9075213d45cb53eb8caa00fc01e82b2a7d3348c6c9819d1bcd3e562f08f94a7cf0c3480553b78ae21f8277cc16f07564edc3ab87a11df244ba9f2c44725e94f8e0b783ab27ca1d5c3d093e2a7cb0eac9e753e389d6184c818455d8cba0d9c2ea855ca067197481953cf8a6e4f3a9f0c1c304514f7e0b482ec8a9316e42a48f50a7bb0c5c0bb53db879e17d29ecc31706514f5e18b82fea7ab17d42fb80ef08854f4e0498f088abb15c42ae53d1847e034c11d454b8402152a859cf8121653fd60a680d91fe94f3e2de8f0aa79b0cc42fe53cb94b64f261908a24a78f09e482c4f9b829606d47cd82d0a78b3d744e153c39eba29529e0c32113194efe5338321145d4ef633189fa9e4b0c2c79253bb95b23dcc59d4e9d84323a729dbc21f260543ee1868f02a1ef1e8c403910b169543a6142812b0cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc01d803f00e20b8c5d98cae80270fdc328865507de0d4c009803b007e0c8418f83f900ba23d443c88a887f30fdc32a835300de01b4038807307f2154c39143f986420fdc32a83530b8618d41fc87ef1dda4b021fccec50d420c2c45443f780260fdc1a98a6307f209747b290b7278e245a1fcc01307ee0fbc1a9893104f2111c2fe841d276621121fbc03d00821134265847a87df477400943c38c7a419a1a9c01306a60f0c486435380260d4c1e18945120d0d4e0098353078713bc1f743538c72097432c83530fde477448785bd0d3d0d4e757825c8027298c00987e7119609747ae832111d9086e1648281053502260e9939a802724842dd8a630c72097432c85370fce005400d83a90026022425a88f10776246c2ec8bc31eca201440189430bca171c3e387b30d2e085c34085b50ae214fc49c40898c72097401e80410112246c10d9057216e1fbc4958e97089a11ec30b83531ede24e21a9c06f002e306a10dc25d007a01041d486591286193423d844521761392044c03d00820ea42ec8f651ebe250c5f3892a80270ea449085bb14c614dc12e8243006230744788955096a12e449185d908422f0c4028801100e1de43be87c7076a1b3476f83c307ee0fe4044904f09d23b74068835300964a8422586eb0436004a491c03d0082248c48b8be78c9a34224aac0150fce006c47883bb04ba24845318c1d0076005c4aa89231062308c0bd80a317ce23ba611c5c7007e01046368f8492ab3acc7648bc291e30c8412e892114c6307432c86b9100a200c40087b50f660ed48279051088a308c2b888f112a9308e31c803d008244f434084b508f6308632a864d117523c612e85e911e23d744694955a566255260ec25d124216ec5318639227d298e12e87e7124230744ad890d0c7a16ec5319120983b1f9c4868921107e028c01d803f226222dc0e98cb498370ddc84e494d864223d2490c041007e15544a587e7120e2484959894e9243439c3f78e9704ba3a4c46c47e78b923ff23a8d31308fb173c4ad803f1d8e252c850892084bb0c9423e86550c9a22fc12e896488fb0c943a8895f128a254431c806f00da00ec020807100e61f9c4899313124e0eac23e89651096444c3f78f8109d205ac43d447d80de00f4020807323ba13d423b91c908f91f9e192875112be01bc03887e712ca23a489888bf05c60b244a647e7864a25144a885bd0ea2257c31c832112020c2c9fa821d0fde3e0477687e710950976192875112be25144a8863911d20a0412e4945807e01042aa49378a6e3f6a43cc1d319611d461928041007a487c49b88790ea21a5427784f10c62212c48989650b7e41443d187f921323fe445f4721888e1c848714879808200f490f83250a0a251443c806f00da212c0dd81ab064a010401e921f126e21e400b806f026a478c4744c19890648c260bc03d0076409a608c5bf20f930360cf8d808d87145c3614bfd8c6211ea5fdc16f07523c0a5fcc4e709d2111c1d4890497df05bc22cc45909cd2fae0b6816b10b12fa60518be782da327a5f2cc7f1a9206046a04be391ea155c47e4bd58c6e479a5d9c8e511760b244ad4a978b8234524a6c03b007e155c4a8884b03a622e60518cae8f9314dc3e487251f99192e051884a8aaf192c2ab47cd8732450230cc3950e6d185603b807b129a3c222d5c199027e3c4a2b1cfd3035d116e22d846b0c65150e7a889ce8a7b26cc32a899f050218d432886470c9a273c4e989d504bb0b249a4405d80ba19444e7405d80ba275c4b88655133e18d429b864713a64dbc4d989cb05020b2432f812b088e185202ec05d0c8e274a02ec25d139619344ea8655133e18d483389c7258a017212ec651139e19344ea85b90cb219544cf825d13921764188927884bb19344ea861b0c3212a427c85e313a24a542e989c71e9a1ad202ed36705d1016e02e805b237a4ac41ee853d066a097229ecc3b019a2fa202ec05b00ba314c1a885ab0b360fa48b08c57019e2fa202ec05d04ba031c62983510c5a186c23d833982c214940dd405d84ba016c063856324b60564317853d0a86186c02e81270f9a41bc19c82ae8ac7097402d856300ba0cec3e6d1bf17ca033c61c456380b6031c92d405d8076150c2a0911680b72f7402d8be700ba034c5ea8c11018e2f6c0eccc5306a218b430d847a80bb01745f388b9152e2f740648bd5018e314c1a8853d0a7e158c3e6833b17f22f8c60e8c2118a230642418bb304be303484981d917de27e22b1c05d17ce2f542b187cd0c46186c34888b9152e3f2c40f853d0a7e2d045a38b35182e2ff22b1c7cd066a158a45cc6230c5a22e4257405d80ba2f725f3c05b018e4eec12ecbd51845016e5ee8bd500b601742948523183d017606a8c5a80b72f7406a86230c5a016c25784ad09f2501c62d405b97ba2f545f38beb00ba016c5fc852717f5017660e852718bd016e28680d301922f5402d805d18a6306c5f18c11183209741a0848318a20db438987910985306e2938c6697d72f7406a8bd51836315c28d8c5897cf2f7406480d50a7e150454b838117ce104462c48b9873622e25edc15903752f5e0ac922a97ab2fac0688c3d01962f545eb825f257a2f6a5f5c0cb280a2faa60bcc5306a230b42ad8c16a80f14fc2a0837aa80b304c61e540384be02f28acc34106d130f606b8c3c9f8b) (ReplayFast.packedGroup 6 0xfc2aa801300de005c00c8071006222dc4ad831103da0b8c47089451296074c0998d86806301bc038803105c6229c2aa88bb00de01b403880731b7e01c4009801903da01bc00b8e4b1c3e0aec0998d98806300fc2aa801300de005c00c80710c760d0c0f682e3128a0c8c018813311ea23f4462831103a6361a1a1c55500ba2594188806f00da00fc038807311d20b8c1648e0503a625144a941cf8592392a018c013003201bc00b813300e207b42aa803111ca4c9c4404031802a004c03680bd0592197c141803d007600c401f804106064b046c38cbd1c8a356c6208e1b1a3e36443aa81cf045e1f6c024808501e638ac1a186c5066a1bc48d98de48aab15548f8464b9c6232ec11a8e028aab0c742aa464385061b620fac21f03e9155e32091288aab15542ab86430cda0cac346455786021554191806f00da00ec00b801500e201cc2e7817b0aae1c8c4548be91159155e00b8555064600540bd85cf0c96155c34e803b007e2f8c47681d301462fac64945578aae0a0c10e87510e7a241a3a8c03f02da074c6de473d82da4714176464b8aaa173c19185570026206441c883f105a209c29b864105061b6441a905b0c9620c236cc65d2129192e9f188148aab01742aa85cf1225155602e9131117e155c4a8803b007e074c3258cb488fb07a449e41358b8e17842fb401b803601cc8eb85e70ce642e427d83790acd017609a805d0aaa11f445d86d903a61cf236cc05d026a2114037806d007e3a74709922b1c29155636c855480bb155401e803b22621b643b5822f1992321418c805d05320cac660405d8ea201723b5c5550db244c402e8219007e382c3b5881d065e3a723b5c03f1c160c642ab805d0bb61db441c88270ed60a0c7d587250c86195c3ff476d863200ec01f8cb5007a355400b8015030a05ec6de476b80ba209c99c883e8db300ec01f822c8aab155418091f10aaa0c0409a803d007e1b6445d8655055a3b5c47282dd11fa3d744ad46d9826a15541498e908aab04d436c85550e7b25144a747258506462a2aac1350db2155445d803f03a61c941968e028e4b00fc70546d9a3e201742ed82190aaa155c09a83190db222c45f192c105061d5c8c58f2b0cb21984126894b1042252236cc05d0bb608642aa8319007600fc02085bd0e7a1c9436c81d30f9232d41df8e0c8db3017410c85db103a22a436c823c8e7b004c00c801500ba176c10c85550b8e0c6411486970e7a1d4640e8ed911511cf62de803b007e01040e987c91c0630bc1d291e507d51c9602e82190bb622b44768fcd0db33eac3924555a26211f602e82190bb604d449088e51dd223f21b2d3db27a9017609a8013114244c4009887f026a22842ab889703a6004c09a88a1002600ec01f805d1d52222c658881880bb004c037806d002e005401f807100e60c64442805d0db10a6e18885bf0a6e074c14d8eb51d8a1fdc39383650f8d0a6e3b587f51d8904d64a2829b08fa04d4009803d0082155443f889706223b143fb87b51eca41cc4478893243e17a444e932d1131155614d855512563b143f78e971ee623622aac06f00da01c40398dbf0432176c09a806f00da01c403987fd12821fdc3da855501460efc75a87228aab1ff43f78e971ee61fdc3938135043216fc11f81d3114d0d961df823e8537004c4a28921053604d44a289210b7e176c2aa88f504320d922aac9210c7a33ac2aa8315104d155631e8ceb0ffa1fbc74b8f73118911f631e863f1255078e2ef9308826b04d44a280131242078c14dc897110a220431e88d283c725142e0803b0082176c10c81e326260a6c1b2c30b0ed90a6e7b188ee83c7241c0f188ec826b11f40388013003207b434e806f007a00ec00b801b007e0104039829b20323fec03185c9111622b44838909243e176c18881d303d204d4482837d195a36146a88dfd0e7a37fc19782c506ca46dc6ee429b802600fc02089310ea224e4762828105920c443fa87ef0e763a5c14d8f7303a6155444b4751807601043a8890c88fb248c49c83110b82004c23e890d2666222a23ecec50fde3a5c01d8041262611f45e188ce92731704009806f00da01c4039887f116e176c6df9278926318dc31f88b69257251445849238d3a018c2e488ca924300f401f8655062e3b5a48dc0411ff640644a44917850224da478c6552169234e3328f2490bf3b147f88eb48aa718f4839425d807a00ec60b8ca31a9200f401d92f68027097400992b30aa5004e00980411ff62362410c1df2031154e020801304ba154c7fd894e8aa709742e0855321ea0c2c3cb4553802601047fd894c87df011c9cc425d87de097229fc66f0d150fbe009803d00820d4e34a8625210d09761a983ef04ba0104009803d243e234c7a888e50b9e232c41083a9088e3d7c2e988dd0b8e476c20e93b287df0fbc7a892b312850fbe1f78801100e0ed43668f510a7e004c2e78041007a487c2a9882d20a220d22a9c041002600f490f8bf90c8e00ec0b5855308f612d428987e7830205fc6424553888a413c42f453f8082004c01e921f12620ed422384e7108a05ac43943f98c7a415a1fbd0b30fdd0fbe749825c86a70d4c12e86651d610d4e0098041007a487c3f78e971f02097401d88d3207a233c9899051119501760bd816d1b79004e1fb8013184219441f7894f03a619541a988450146)) (q (ReplayFast.packedGroup 6 0x1ae435d8e930c02160c34f8b4a928b201c3fc89451292252c7bd86b90d7618042c1869f1285252e40391509293201c7494945900e3a4c40386bb100e1fe42c18945228e1ae24a2c8071ede2d224a1cb371f5e2cba4a0c9ad2582274a49ec9d102da4b044d548398cde3eb419b9046841705b441c41ef841607ba49cc5c70bf50f1605187790e4e3aec1e249318b861c9c3bc80a31ddd24ae093802903a9249e15d85aa924719b43474921991e33542418cce918b02440b947e1918a1f8248dc63f20e5244e16e869289a7134c3388ff6921f0c3441a490d8c260bb23bdd0e70ef63a82484c2bb22cd241e0808172920b0a5c37c401380263ca21adc01306b524060098b748aa3004c2a845ff802617fa1dcc013077123f60098fdc91f3004c7e848f580264a72479c0131f8523be00991f891db004c8604275802609d2270c01309c123a60098fbe8767004c1d9402f802600ba040c013010123960a18c5491c31954197833311c21cba465c1e91195238619983350d2647042fe472f8e5e3b3a46eccc9045e382a46cc09f0775234e316937b18a5233e2dc86391ee1232e49e88c59eb240f2320c5370c820a043ec48bf8c5a1894314861d268122ee00983a31f6522e60a0812c916f0e4c7fa48b182da43ea456c5d71e8d22a62ea8fc6908b012c42247738ee6466a453c0d11f8916ae07d85aa8abb18e42ae48a58c7e4d221bac63d06e921ce33588728f07178c3c148a18d36431244ec153037522660a9922a8edb03d43b6425d81c6097244bc38522b1114e0709402869f114c1a7489381924e92447c6552199222e32a90c2855f195415742b58caa0ad2158c65505611ffe22687fe910b011c6d448818b9217e243fc09d02e921ce223908090b3198c854478387621e0a24fc65525a1005624091a4801f050c8c3400b840a127a003c3c100161b840528007001e0052425c1011615211606c92a8907f0c5418889b090730c34830478b99c6415a1fec447091a0ff43be878a906b05a41e548319b4e34d40ce8df6905b212441790e71081209e6d3819f1a6920860cd8cf08c1b05bc3068f788adf19dc2b7481d80ca007478448198b32167c20b481582560d9c6ce47ff80a6013c2678671095d1f260a6814b0d091e5e69b900f1b511dce00985e51e0e19bc6dd8f190caa15423b6c18724290ace32a82b28ea3125486d4723888e4c5a376c0131de91a0e80680c3017e110c04c85e5252d194e0cc812e8aab330466f867f19a90da637687730172003c1b4440586820e141ab425d880a02fa0e2c0d101b23342038c69b050e47da037c45102e901b63388647274d018e14082c90aad01766b2818b199101061c78354807f03340698c748033060400c403d828604ba01dc7591f621e8c3fd8f8709d500c62e292aa8037195419882ad056208440e281d6803300cc068923e802b00e41e0838d0fc5004e018801304fe4fac32a832b263d004e00a80410c7a16e4009803b0032220410f900b00760c2c00a401980760054185803b008200543fe87ef1dda00f43fa87b300360b0c0388013003207b431e93890cbe1d44341403d80c6004c44e938911c100ee01d80151ea2010201dc06d118a018c47c8013110a01744808071003207b402087f70f7a4b1c2b489d0803700c40318015008218f42dc806d00ba004c01e803b007e0ab4180806f1202221446288f9104e1a843fb87bd065a0cbc42c92c713a2006c47981ab1de501be018803f007a0ab4180801524d60102031c063043a00fc018803d05ba0ab41808ff904fe018c00a80410c7a4d42031c03100da195402e89010cda42d2020c06d006200fc020806300de23d2031c555002a00c401f804104ba1c8c329830b11b24e247d887fb0eda018c4a5476da45e0052391c25d002a0c2c2aa87230f2e4e22391c5c511b115560188013007e010444b86530b6e087400a830b0026220414285551ffe1fba2aacfa5002909762e0801480df1714329406d924200c200bc7f70d49005601889210aaa23f40378017026621cc00a801300da02f4391890f00760974197884502e6028c0b4876b99221cf6643819d18dd097639e8555006200f400b8015007e0ab4199884502e6097239ec55511fa0c244224723806200f401f8723065a0cc415640638aaa018a391c55500ba25941a1c5e1272d01ce335844721c900c639e855500c617240208ffb068600c402e801300de01b400c807100e607b480c831f064622944b2895312261c8c4ac473d868600c4180806f00e21cf41718323128a0174009806f00da00ec01f807100e622944af88e91096254c3b582c903a622e4489476b80ba08642aa89650b82155402e89650076010498989271d8a2dbc3fb475180ba004c45285710ad2226239ec0310aaa0c7a1a1c05d117e0d0c2aa88bb1262229c009887f00620c042e082190e7a0c8c454473d8aaa4b3445d434380ba22fc4538555117601047fd8323116222a431e878e8063155402e804100623fec1a188bf117622c4191863d114e1e3c45443438aaa01741a1831112ca0c8c18188fc8687155403185c900823fec009801900e207b480c834311ca220446c88cb11ba1c8e10c85d705350d0e0388013003207b40208ffb00ba01bc036803b007e01cc1a189531236225c19181e911ea32dc6fe822f03e90d0e01f90128063) (ReplayFast.packedGroup 6 0xaba413c8271bb136767368dd90312336a6c3cdf71cda060c6ec4d3b88d6116a681c25f1e1d34066818d3b1a0206746bd4d3b8336066467a4bef888e2fba62ccd3b1b8524764b58971130244e44b648b59a86378a410c91d18b2208445a464b8c9637da6bbcd6f1bee05fc6ec4d439ab205fc6e14cd999b217044c04d3fa17e0f5266cc97f12f225dc5ea8980998b33640c48e6a994f0a1c9cf4c9d994e327466281811b9932760c18c9c92cb0ac44b282ac990318dc8fa4b578bda104c5ab491d98b235da325c91d1a860604640458182c60b8a2b0c64b0ac216049878d3e88b7116c1518d86993b063c64e4ca79bd6329c0c48db49ac30574081919d08b5352e6b08d9d1a9535866b0818f031a32026ced2e9194d0dfe1ce837e9ad705fc6b54d8782ba41e26b5ccdf1e3a46c2604c14518112d5e1be8b569ac70bec31943b7882a0e741db44178762105a469c61b11a515062a09006876f17b420c8415076e0df26a8c03901b235426adc09d005d35461c68fe283d707ac3a34d499a3a370c0cf8d8e9a83378c68e819d1b1d34ee6f181991b1d347e01a919885af082416b4cf181b233c268ac6f70dc6496261dc04d18750b4e15d82d29a0736e4686819f1b0533ce697819d1b4133c60658d2e823b051408e4ceb8cd6340a671cb330d6d088e111902f04d5337e0a281ae99ab03cc09848e5808e2392668cdab033a34e2667c19d1a75331e0ce8c8c817302e4373914e997b012c9214cb184ce466a16bc39705ad32962518138994705140bf91b10332495263ec4e3090230363e79165233d1f8e01c87e28ddf1a6428246e18dde225a052c0d50d8e1b5c37386e1248e10840524be5994a06246d949898caa0a9431949538bde0ca246ece1d03f238b20e0c1c11e3d22fe8d180aa816f06bc7eb80b6905346ac2024825893a22fa3e8c20d03d91b9692482d08d8b12e4871464b8ac2063c3e844af8cee12ba2c5c2c903d22eca2c0c187031231f22b0cca317c9150e2a18c0d033233ca2a1cdb7181a342a006cfe7001a004437243759a3a0fcc71a4007871a001a116c64b045a23721a2c58b26350236143808d22622752138c1e313a106fe16e8b7c811b023414389b306ea275c74988011f12150c07ec5c51ff902361438cb1139e187c144837513ae26cc749880505d217144a985db10061d043de8f2b0cca2094414862704fe1e6c93889d1039a14e40f486cb0ac2170410c81bf1d460b0415e824d04a60e2c1a28989028209c404685810d8e1b1431b80fc99630a1c4d9837513ae19949d64375850e0dd4657c9c9064a32b41744375850e26cc4b8905b139604ac1458139195e0a1c4d9866b088e1a7413f83751b4e273c81c84f6995f0a1c3138caf209a2722657ccaf064a0ba2657c2870c4e3e444d984fb12e2272c05a866b02560ff41b1836725762742656c5c104320eac2ee8cad0f8e1e843fb90450c0a444a656c60f0c0647a2648c3b307d5321e185894898ff20ac185884885cf0a8478a426f861608742e0826f05cd154632285508c1b0ea4306456b9dda3a5c2b54b3b8b822cea63ac10122c5004e026801298db05040798297023516be1c993fe8b4b16942d784168003011c94680b900021b1a62fc14d1fa910a628884290a2530360cd8c0c839718cc0e585b48d030874141816d05da1d643d1868098b73e048274291804a0a4262cc129116a06640ce8cfe98af4624534400f8576003a599c6650cc2198c5994c558a1e374a628cc391bb530f62878d6a9877038404043ef830a0fba61ccc3912f205b452f4c3982de05ac4e64c2d9bce39442878e4e8397072c114829180460a42611cd7102fe37e2005c14b00153086232907e983b087479a4c1b8322063c6a64c17864205da5fcce831cf92fae142821d1d952fa66638d63031637b25f3c51b1cdd2f8e704822d1c812d261848b489767199415e445982da111c22c468f8cda0cac3474b0b843e4bf2429d1eb0b8e2c2c7fe8852907305b441c4b758bb21adc81e8f6f0cca2cca5b7c58709d120267d8880922bd2d2610e85c325ad151e2a383910b012c363d09050961747ac196813495bf2c541408aee84cb099480685b4921b05b495b84e70b2a2432531c43b20e9262e0b7909a92cb0a240eb44df836e259426f85290bfd25960dc88ef087e480a4afc1e90bae087c142825322761caa4adc63308ea0d44629495983ae0b648e849558bae4c72357c2c90cbe1a12356c6ad0d5e187c8ae49539eda07b24a8c6ed1a21253e6d083c1191d252e40c85fa929316fc4c5905087430e8423c49458b8e17842fa4943855e0a240f6494181e6485249ec0df24411f260a183890906130a340c16d05060c1495b8edb25f110a606c86850d021f24214458b8b1a162c85146e5a4a20f043724839a1620baa36dc2eb0d721aec3d1914c8a9708242a54619840e1862354c211055d0dce10c86da85d7452440386bb0d520dcc17588070bb21ae4749866312851aa617588071ede3a4c5a4437385d6201c8ab894885d7171c35482eb128a201c7b7875923d644c4180831906e6274449e8ebc86e747ac2e3883885d7251440391571ede1d6428685c7129644c432684f50d560c0418c89412566253c175837316d10bae10e816d05d5253e56f89d11d722c324a2c80722ae25144a4c7f91291253681c93929293))) (q (q (ReplayFast.packedGroup 6 0x39c5e44cbf889a45725e4cd3f25cd2d1e7248dc5031232fa30ec6590cca2d1a22ac0b322b62f2217bc69b05ed044622a828f022112b630b861d09592d1e3308b469b970c548a74cc39bd2330c6e54cef808e01146774cc38302330a2d7c50f0b5d457602a8465095939961c9805888b30a1422c4d979cca120c6cb4d3f81ce34fa5eacbd51b9d42ae0ac907888ef0f4c23b4bd59bd6359211fc1d30b7a08fa327d03317aa1f942c3864ea00b18dc8554fab9f564012138c36306ce09c288cc44722311abe31d86ae8b073cec36d43f78b06111c1fb4681861e1a028acd16d229a35da2c1c583096144fe18a913ea29f0c3c1848afa8d2312d43485147907e451a8a6c0ad273a02ba8a4c2f30c9510662f191bd11ee1062822c5390bae3a3259ac66316693a7e33589168c1308641d586090c16183c74f932e8c130eac82293170f42182478546038c064b7a1f6c43b0b920fb28a3c30f162545061878b02a27f0c3c5824b118c6e2c4431f8bd286270c4c769513b875208647b4512987522d2418484eaa2470eac1d48b4e8c5b0c143164b358cb2199459a462d8cba18b2275c60309d5446e6f78cc90302373a88bccdb1cda06446b750fb8cb2198c5b450e58aa62dda275c60f0c12184427550cd850a18f480550c797861d4c8ad50c58cb2457a2c2c30d0b09430e3d187f922b518b6223816d0c5a3e8a807c65126612dbe7768f81121924fe0b68b6f0d421fbc7c0816d09d2139c2ca8613127d164e81c8a0089d7164c2754f3d87563cf47d14427819e109c8c04fc9872e3f22316c2830c76164a311c6230c59345e089819687d302bc784904707aa0f4c2e4809507d116162c286a6983f4b844074c15850a2a5a5facbf5183d2fce5f98c14995335946f7817f1b9d308e68b8de28b07160c3524c1b9846376a5f4cc1b17d1320e8078e6c9837306c654818d190543062328e6ca16b387c8cd8e0aa16311947434dfda41217246fe4fa58bc63e942d384130bfd169e2cf85a70be91cbe32a872ea15318f47a44baf975e4e1a851c035218e1db2850c1fb040a38624adce4f01923432316c61b0c5e18b44ad509d8426075262acc551b712fe65fc8df88387070c83742f9a3720be41138111005d403680685f30be24a4a84dce4119ba08c47374e15998e385284ace6d277238fa840c25f0651097612e802724d140062d090009fb74bb4012901e999f17c47ed4cc786060c445334c77999e339a3c2cca9198e31da216c785085941fe0b68dcca0fb42dc4fa5075a0ea0c541848b708f8b1f1419e5075a506281a000d28d00021b1c375800322fd411e0749046a0c33d744c3504b8a0a3a1a823d2b1217e468a817c0d90b553f6e2f98fdaa04f275418189aea02b39b4809cdf7031e336a807cdf7031a35ba803c6630cca26e27ffc83f14353ff610880808173032c05c42d7829e0b5a7fccfe713a53fde32486271d9d3fd62da809327c13fc61858311133d3ece4ea8fb3142d3f9e31b913e9fa33f44554426f9d823e241374439887a10e40404fdd8386084488d45478406151a7edc0e925cd3f5e82887a305d52f265e48b709fab25ec4bf857112f93f4e2cf85a70bf53f469e18a66883346f405692b1012a10620c2cddb19ba06146b84fb3a78a286a5e4cfb317912e660518b989f8f3d745264fc593763d744e64ec38bc624e26ebd2c11d86455a341c0e30d0536966d293051bad22fe07488be9b5f367c6d5855b1b1935d673c8e890ab6389a6add1b525de041c6ad4cfb9aea33ec0ce8dae9f870e8c2fe4fbf859215327d9cf5d16793eae7d892869f4b013402984149a6734cc0cd8dd6882f178c20b4f87879e17ea769cf611da61a8a7c2c0b512bd3d1e8b68cda9013199440492be9abf3d1c6af418b831637e2148c29107753dc626684d124813db606585aa831735c40c58cdc9eb327cc4f789c91eba26da1b6c341070a0db27a3c18b198137c66f88d588e7b05fc39e4f29a48e34723e7c7cf06d21c0a792c71b1e853c7e09f81ae9e3b03ec2b1812e8ca703ec3294f13820e458a6f6c97f130625c47ae896e800f0354003401b865a006a45bc50f116d349e6938dec82f7027c0bd4907812e241a3b9c0510ee5194e09f8652914f062c45347bf8cce1efa783c13d2375335609e8cd49e0705649c54ef58bba448a30cc0db0c310a7631f829c9de737846c6819d1a353bbe17a81769dd34da481d42f58d360bd268ac0d51a29325e9fc884c9927051408c4c7b98f6324c64b4edf8422077276dd2a51a953b665218a41146a2cec50e41dd92ca077276bc0251e113b2e8258df89d93412c6fb4ec79bee336c0c08dd89d7b291c5118a7314b229dc18581f49d770b7419e4eb981ea35ea759c0cf01b63472757c2650fd1379606980d51c71017602e8dee8fcf40543f38de51a8d3aa610081fb1c011cf60c5873c9d43063c0c68c849d3b05140a58d5e8a87150c6ed4e919bb235bc0c28cda9d07222c0bb4e7da7e637ba735c2a9240139468d6903a99a333446fd4d638d7e358a727c0cb01a231e223fc21f08fd37c60c58cba99e733cc6f84e458cda191c199868c9c57379c6c182bb1bc1386e0bf818d1b9d3856520830b146938261d892a69c0b0c7c19e4dff8b9e0c7a649c299192537f623083ea9bd706140c38cc89bcb062c64f4dbf827e052c6c94db385ba) (ReplayFast.packedGroup 6 0x3f2c1d045a386620aba23cc06700ca06ea1eec30b152d0e866268bdd046a30ba1b8c9a913563d3c4d7400d871a0032054cf6514d901be2d1806f0bc21a6405480e7015e172497040a9815201bc2f088810152168c38780af00f201d42ff40a980de168c05680a925b6361a054c5e1254a4b7466140a781ce34fc057409195063014524406f80de168c056805b0caa024434d828705fe46f42d485b3208e14142838f11270d02462d1805b012202a405386970dde141c27b83dd0c52039c32a827b237a40fc2d28f7106e244d40928bf08153024405386971885029e02d8505015a195435585a3237a024419492db0152019428384f7014e38241a78bde812302b46c3806f8b4605dc63a80ad00b64a94447869b237a0a1c048865500de0e8495185050a0e1ccc788894a874311e41d0816312a52f7e47a8f108b4702b42d188d297930c2418a8a668b47168c05690148b4730a40bb42b3a2020aca056c0ad0b37168c2cd857d865a17da056c32f0159127690587e688ef44043f3445ba11646ac20d4455894a127444543d5875242f2056c3d50afa02b4634805b063a0c5c18084650d322f7c96d8c65184a31742878454815b016c1ea82a308ee0c74056805b0caa117c31986bf179102b6056857d08ee4a647638ced0a0d02b602d831d1fca15f402d83d505460c5c18e8655015a1afc22d863308be3b1c6ec92b11de230e24a9c48f09c502b602d86550a0a141c27b8f111d8e46f405692b1012a4e1a2d6c1410296360a1f3cfd115590f5602d85ad07ce254c34c8477063a1b041ea84f6980b296c7ae8a8692a70f9c23b805b062e0c742d6817709ee45741ea89530a0d2fd634c85e10d592f2660284f68d5b17247c385b48c5f171483745658b8a17242b285fc8bf316a42d088e90bea0e7c99845ad9aee15f69ee805a88ef0cb47a943e780b60c5c23b405b8afa0f9c31785ad00b61ab417f92dd0b46166c95285f88d5b016c19183e70afa016c179832f065a1ab48a6880f0a0d1ab62d1859b17ea4b6c2fd43e780b615f45f28bc907ce1ab460f861f20ba357a60fc69b273e0bfc2d48227217e34fc929936a97930f9c18c805a87cf016c60f857d19de1a6c96d914d07ce1ccc5e485f899df33ec5f2805b0afa33bc46280e5277642fc17f861f0c6244d246ed0a111b9357e8b680af25ca4daa683c30f148133ee02d82f1183e016c34d8cef0afa1ccc1ea4cef89ee307e02d8323183d33b62f085c9208e4b842fd4c1f80b61a6c2be8be522b2141c2e485e3183d330e2fd85c925a92f962be927b17c9326e63a8c8297e734f40ce8ce897cb016c2be82f3254a4dac81d461588e241e22bec57d0646016a2becbf317ca016c64d86150afa05640939055051e32a680082fe8c2b2fcc64d8335195218542834ca9866a2f9462191648c2b178c30a4c9b97ca2fcc4694c6d98da197c3328aaa98db294c32c8a5698ab178c2da83ff0bf52fce02d8319065e0cb46218bf298a733ec6298d07033e35f2629c19b033233b2621c507101e13da5f9cbe51d8d027e04f817497cb310c629835100b60c8c5f2850726262fca624c3152281310e02d8be518532fcc34d832305fa301694c850697e747cc27b4be597ca467480a8be585e6016a5eacc551ba923166548e1b22fe353a062c0c5273a030a40fc6f318d9188e03b807b1885056e08088c480b7056c198805a8c3705b4532457d81d62f6a2a3ccc302772f940c781831935016e0ad817700b604ec0ecc335065a158209dc15b02ee09f405785c90e660cd41968d8725b617d202dc15b065a016a049d1b709ed016e0ad827d17b61ccc5ea80551e1202bc8de8dc5004a008c2e4831f1b96407c0938cef02760574627809318a6016c614862327e215f46248c05103e151a0adc15b0c3607640bb90d30fcd056e30d832b0c36056c86881d917ab05dc469cd5f22351cce2f085e30a0d186e30d88d3063e171c39981350a0d234e30d833d01da17f230dc1d90c36234c6f48177063e2f52469c61b03b211da30dcbdb0c360cf409a831e8c37141c5ed833d063e254c30ac5c70bed11de0bb87e683b3076418f8ec30d8211dc958893888ef37fc0ecc6151d8605dc0ec8ed90d32361c3609369217e02bc1ea861b17e641746e541d98d320cf436080e5217e45b49dd81d911a611da0ecc1d907a93b6607293468c2b3c0c6e28615063e46ec19e4ec382ee141c76190d51e0603949a3889d22da494c01281d5236646f418f8dcb22ca313c6268d291b9e366481083e70126067c2f78ed89d87141c8df831f1d86203c95851bf8a0e05dc8df8d8725b63b0a8dfc33d02ee372c654815b0c2a0b8a8ddc15b05c546de989846f25e146d652c8f5d148d46ce2e7916c997b07f465e51a5a6d202ba6b3c0350072359a6afcd5f26ca36e26afc183031e327a689cd13254a357a8ced3a3222d357e6af8de69a27344c6f35199a5463a828c5c3052049386e70d81871b713a8602e8ea1195606446a751879ae20634737495b9c9e256c65550eb889a12b487584aaa2ff060c6a35167a2da3a428b2cd6f1bb2061c736515fa5b635da8aecbf7181605fc6124bdf97be3092127c5db049d2f566e58bd4a29f47c427b4e498c9a4c826f4c32f23e12dbe2f18ed50bf5115605984550fde3a5c5b7915716e52f7e605818117bd37162e7914c9793)) (q (ReplayFast.packedGroup 6 0x25fc4f789d3132e28442df85391df11bd62e088b70c6e1a7c3f78e9717863d6214dc5c105361bd47b189d88deb245c32c863720ae1fbc74b86f50d69245e4f7858b0642265a14dc9e513e616fc4658c0f141e0ea42ee8219279e0a6c3d089b109d2059c67748cb930617148ca8f93142a27144c6853903d20864892419581ee0d4c0ca89e3075227f422384e50f46201c50d89530d71065607b8353032a232a391c723079318dc1e48bc310023e2482b8c568e47254c4fd872313dd232e30185c11fce22de4bf88798fd6274a301c983143227944eb816f0c6e0c2c60843c993ce41a44ec419581ee0d4c67689df0c060f240ca87f39fce1c4618889ac8793277c1e481970fde3e0433c92790deb176c9e0467993c241444fd4635864226342ed8ce28c07323467745bb96ea3dbc4f643c993ca283c2a989fe86a74f3434941978ffa1a8431f89a8832b279450789ff0c7a20fc83940f781ee0d4c29984f9032a065c1e48315150a29dc2ec83090b8618249df43c9862a2ab20cbc19707922a1453b85d90b7628bc7c985c5154214dc5a4832114cd16ee2e1858b8bb218221e4c3c90cb218dc8638ead14d6413c2e083a9127e183c75193ca879329d454185c10bb20f247c985c5153e14dc5a4832114c90f262ec86091459065e5438aad155629e431b83ab0b7e1a8460887f70fde30bc7c08c050c1e0c847858a30832b14cc27c8195032e0c541e44197832e0f261e4865907ab0f545c4816b06961e8c403910b165110ae1a587a3100e4cba1eac16b07a90f265d5816b21ee0d2a0cbc1970473196431b8ead2595065e0cb8b8702d60d2c3d1880703b7442c5934197832e3e4c2e281a7174e05ac31e8c10832f065c0d3c16b1ec230420cbc5bf15a205ac1d485db0432180c60841958a66065427c9147062a2eb45d083a70b86162c60187a1064201c4572930117a1065627c81db07922eb45d0896312ce0e9c2e1858b02d6028c3d087a50f6a1de43938711078e065c0ca8113034e342432a865116262f3c0e9913d279e186411c43c98c6e329a0edcbd3173e162c0b58c1101461e9431a87111a2e34220d4c3a1062e222c14391b90cf20bfc8ca894a81ef0d4c0ed81770a66142c13188b70a66142c1f8850d0b76232c7e8829302d603dc43c87a3100e455c1848b8081ef05ac43c87a10f3e1e943bc87111f621fcc5c08b6b16b62de487d844701460f2429b86390fb64ecc0ca81970352069c07b811b0dea10aa465c315122e232c56e8637216e3ab449f8a5c95bb2a7c53a8553151d245e0b58efd0fe643ec5b38b5921ca2da22ddc5bb179e2f4c5568bbd170614dc31c830919d62d322ddc3150b761fbc7c0858b180a111c54945bb8ffa16ec2e18b9a916f372c18f8739918a453488d45bb8d421ff431b8bcc83b70d4c6768c5d03b633bc2dd8aad14ee2a845488a411196111c827879f122e29522ddc5fd06a633b40ed8cef18ba4b94824832d18e22cd40b590bb10f1076e62e835319da14cc28583f125864b5464681db0e7229dc5508a911482028c2dd844703a63cc465088b719651ce667690cb0e7121e62748f2d07522e4a39cd2c303b6059c299850b18e22e74808887906423d5c56e8739166e2c1489f806317692e769278f7704f2059c56e913f1cf92b762238f2d1dc21e7c5598add1d3e2ae243ccfa7179621e45ce4c7198ee2e8262ec5fd18ba0cb467d4c5d98ba0d4c676816725864b5464681db18e2232c8658b6714ea2a7c43c8a3e98e329e48a38b1118213176299850b06a631746768cef19f60c0419690110b6e31c459a8fe70b6e3e9c758909898e32c446384cfb8bfa4b944694cef850e0c5c17f92c91297252c2d1900099db14cc661c2630a153176299850b06a6098c6468c5c98e340442db86a10fde3e042c54c5d8a66330c0b3850b18e216dc7f38fa70c7e3172661cb11194f40a42c54c8da5860a1c18b894b279a0aba633c671210d0d4e1a9869598ce0ca2324c72115590d4e32483530d2a1a4c19b85fc8d2b23b434a914d11a50d4e3498f1506a531de5e7887916252a761d385bf260e4bec29b8a9c98cf09e42fe4c65824a0592324cffb0c912bfe31f863d15fd31767ab87ef15b1192618b864905ba4b244a591ca98af279485b89da8c0718143014b4b89fa13ec5a54c4da0d225da5a5c9d91f46276a571c16b1e5a0d2c27483a91709162e0b58f2d069613a41d48b8b09f22e52227cb8117722d2c86b8ae285470a8c192858b2416031468042a3889e19542c5813908be0a8a621caab14f241a454942a387421a6468086bf22c218cc15188d2985f05ac62b455f87421a6c445907883cb07942af4c29994e234a613cc771a99307e4f193b513f930168278a7897bf340c6804bdda5ca1f9a5d7cd79191a06046c04a9794862aac1648a5692b32cbc58182c91755254e32c93bc919719643318a8e8b171f9c8b0858a8e432a145488a2f14aa232c553458b9a0204dc7178138882b176c7d5417f975e105208bc17f022d127e140858a85a74d3424f40a582820b4a022c0450149167e335872086cb167c1b240b7819602da4a5c95903b523961c488e491e73b6c6c342d383f60b4a387cfc501650e861d08c668ddf10d4285852e8b3710d428543a1a7e2309c2cd92db074118a607783a311e516ce4e8830b14251696204924c8743) (ReplayFast.packedGroup 6 0xe8405346ad87421ab249fc3a117e918561d0861483970e840e5406f874201ba49bc3a118a90bde1d082f692370e8469f4913874242aa1f4c3a107d123be1d0900c91db0e844c448cb8742333a45fc3a1208d22861d08d3a91170e847fa487f87424cda43cc3a11ab51fce1d088be8fd30e849e9478f87423bba17ac3a105e91e2e1d08eae8e730e84741472187424c2a388c3a11ac1088e1d0822284cb0e8413246a187424b9a1e9c3a107a51a561d088a08d1f0e847da468387421a0a33cc3a125c1124e1d0849287730e841dc409d8742027231ac3a1252118ce1d092988c130e8444544018742100212cc3a104b1180e1d091e48b6b0e847a0410b8742042a29fc3a1234512be1d087e882070e84081448f87423c421eac3a1091d0f1e1d0887e86f70e842da434b874218ca189c0a901ee0c4c21a834b14ee146496d8f8e869703dc28c834b06f611341be88790cee32fc96d818a86f72cd41ea434b8c8e069c29f8321176e0f543904313815203dc20e8aad02d610d45d6834b0f421df4870832115c902a627780a8834f0e8434d9042815303dc28c841d015205dc189845d06f6069c0488ddb02da3d9452c41a782d608e46db87dd16b2448c5b085bf09d21e843bc83c7031e069a1bdc0a9185e05dc07b85191bb50c4e05480f71226110421f935b0dda38120edc2d318c902a607b845d08da02a425781db06f6180c51b831314d5180e7b28a83149218dc3c593c886f703dc28c8071062e30a49518f5b1d4244041bd84aa83b710740b582390c062e1c78081da8c0716fc1d484e90c121e821bec3a106f912be054841d0c0629e42df83a9095e290c9f787f70c131de405183c68c0702a40b584af1622180c5c590290695180e588816b228e3042257c3a1089a0df64458441087e0df41b9c2d905b623f2054c41d06e612bc0548447216e4ecc53a40a9815229ea257c23915c61e8c40384ae83b7076c5c344af966a3a4c9978b2c86e7310c57187a30ff20dcc5888ad886e70e8428c831706e6222c220843f06fa4b6c16c8f1b17d111b6220843f11dd117621a80f686fb0c5c0ca833d239604947fe437388be23b49518be886bb3b144d8419783d23bca07bc4ef032e277c07b81970f1e0d741be853306e627f44ea898102de3cb43d28fb117d6270a1b9c4fd0c424aec1b989db0e7227ea1b9c4fd06e618dc32e844720d22d2c4e389731d3226d21b9c9ef06e625fa1bed089032d0dce33c8a111382111c3cf8667220d0d76191819685bf26d47ae89e083534b3c4e941978d2a03dc3c7819705be14cc22e81a906ba0dcc27c89f10c06278a1b9c45d03520d7427c83210b8226342ed8fe70c1227ba1aec4f9143227cc4c189c50642232c4c6893f141e02d410c88ad142906a64f6837d13c627f41d48447209e1e843d187b506a206a44d785c31d6a28341ae91950d1e284c4c68ae10a720dca1bec9ed035217047f389e113f626b4388891a85bf14cc03689630f1e244c16f837d13c627f44e189af0cc6111c140904f0f3e24dc1318a0c86fb1e3c07b846d00da244c16f89630a7e098c2e08b330c6a200489083b50c0a413c57f42df93fe286c4f289c5136219ac22390510c7e0a043cf92f30f1224dc50a82df141d065e29983a112961a8496181670d3603dc236845d0f1e0c8417d898d0c66195c1be84f9094a128425785fd04da407c93889e70bb61adc40083b51f121fcc2e081968fe70d2c4f841978fe6065a4f3ca1b0b82279a465ca1b13ca27cc2e088ca93db27fc50d89e520d228624a5c0f708da252a4f3c9e5138a44ec50a46a181ee11bc35049df89f614ca48bc917144527660b6912892cf0c54683496380da142a3c7c78f01ee11bc5ee85fc8f1f4b5407b846f21963a821becf5b06fa1e3c285494b80da14fc2858ebf0f1d24fe8ca86770f9a49da43cc61d07a91e3e2fe924f02fd1a869e681948d1f09e42b28f9286fb0e641be91950f99065618b888e81ef03dc29981950d1e13f44f8936f13fa3e8c3d28fb11302270c5f5832313a91a3e0ca80f726de1a3c4bb897320a20ea43d087bd0a6613f44ba936f12ee25bc192896b08fa4f3c4be919512f51a3e0ca80f70a661a3c5a587a51f6226d487a8323138d1a3e0ca80f721121e3c191853309fa0c949b7868f10f218dc35088b720a21e843be935906c64aea45bc7eb05d11a3e4f786370d1d1e3e9b783230e7214cc27e8325116d1ce631b90690d4326e43c789ca8d1f279c4db807313910a8e0f487be832b03dc2998195054629dc27e936f15c61e947d8832316522fac5ad42a3832a03dc29984fd26de1a3c5488a851f460ea43d087bd0a6613f4542936f15220c9452a8a2f08fa4f3c9be4195832a03dc29984fd26de0c8c0bb83250546161652c8a4721b2288a1a9c3a10d32358a0cac0f706461a3c18a80f7064a065429984fd26de1a848ca829b06a62b7431b858520e62972350c3250e72245c2ee8219201e16fc56e86370d421fdc54e87ee922f28b48348a268e732a0452d8a250a72175c5a4468f81ee14cc9b7832302ee13f41514195832a03da1a9ca270aa628aa14dc4fd2512154c53f41958c8e0c8c347910902ee372c39c40f78a6603dc1a9819509f20a6c50d89e3142e26044f886590856180c4ea442b82de10aa301c5c30b160c844cc429b85361bd430148b793c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159c17785a514ce1c8e0bb8d008b4b179c85c86ab239a15b4037853c8acf3c3c2088566832f0cb41928323032e47c456341978ab23c141968323066a07a40cb8b8114ca3bdc5bb85a522621c8c8248af903a63772391cb772262412457c81d31b0a067468745a5864a3c3c070905b209a3f842d28944832f175c0f48331065a0c8c19a819714ce3bdc53092c70f821b3c10c86b0832f07a42ac8f05064a0cd40cb924f1e1e3f842088de11b5e1b660cc8dc085df0c941918335009e01340288bbf05de2744444885d032e2322177c331065a0c9419a86d905de1c8c429830b11cd1c8e5df82ef11be2154026804f11c60c2c4738ef711b615c466842ef977e40dc185872305de47c44514723a3e2255a177c21f050a19a40f485d70d621cb439587410f763b04160903105de21dc4378ef7258e21aa177c051009a0bbc0cf8d048db30cb4192833504da1c8c026804f0db239f4427472390aa013c19a832d009a39f236ccbbf009a013c0fa8e7d10d91b0e6bf909111d1040e0818c208277146c28b813a8d63405c19e4691809e3b32333c78f0cda19c42824643821604e2183c48d037e47745c941bf8cce2d440df830d13b506fe3338b5116460a1453681bf172218dc2e090a713b506fe2468643172a19b40df866716a22bf4183863f0b8208749668b228ccf190c1918b948c87276c3218b510fba29b2321cb230cca190c136827915961ae459182190bb617044028f2b049a077c0f48b8f20323f9c5c84643964629b424683211596176c10c85fd083a10d45c2910b200602d48ba880503be2e3c3be916f26bd12364ed8b8d091a2e4c53681ab09ee05ac3218b5102ee1c8c1978db48c870c8c246859f89ee412a2a6c283043a4f7a246c853172212345ca913115fa47cc6eb8b50891b214c5c889db06462d4459183092262123457e8b8f064a0b242a68aca8adb1b0c05445418ce2191c226834a8a233d744ce44ed864a0a421b0c32306c212344e88361091a0c940e589f9088e26fc10e8fb912f912362e38eb7065a3eb2245c21f0cce07a450243618a7244c42e3832310a6173c75b832506020a442eb81cb091a0d8424589b91f7e26921b0c85313c2170c1b0448b8a72122c4ce89b50c76190a245c54d27120b243ac848b134112364e989b3133e271c4e582810c761b620e5c3230cea416c22681ca89171e8c828436190a60d84893897e86c3214c3d087a51f620d844bf42e98f461b343c68f2d0a2614448178f9685230ba4107899b05221116107899b05d21ac47a4898f088a0c1c4c289871eba47fc4cb4445841e266c35882e920ca261a148c99910a6250a107c20f131a25ac82d8675089a072c45b89988397178434c864d0b9e44c42e3834b0a820a440e5420f85d225ac4c3828509da2644358898f0256083c4cb84b9088a436c5ff859e888b083c4cb84ed1322263c25c898712d60ba4142898d0d6205dc46c8c070b3d083e4b58987131e191c10789950a72111c095866b05d20a1435887d921d21cfc25a8444841f1ac4174898712d6263c2f3848d0c8e083c80c4445857e0b0c491420f8bce19b4095866b050a077c876873f0e861f643c684451e1a072498481ed06c6083c348848a891b261c095866b05d214dc30789930ada4b8c1b181df091a1d1487644ed89da263c4b582e90d6201cc4c344ed85d223644c6817709da266c27d8dda89db0ba44b584ed05d21edc1838985223a250e83089969277466c4a149178bc647ba46cc16d02de25aa391c30d20fd1bd67f8902687b33534673819b1a890f361ec83cd06f50da606783f306d11af631b902c8d4f05dc6ed8625a312477a209c5a70825186e28b80a88b0b02a429184d909aa17fa04dc0c3017a009c04d8b5686270c4c76545338406382a275c4d7015111b621a846c89a7134c661449d8cbe452a16fc2df138d11b627e8532878b17ec20e83c4815313c4054445d82d6186a1e4d19911890d8610f912f0c223a32054c0a901ee04ec22e83c90a323e443128617087610d42f0936f087e42e434c832520be11b42a191010272008c014802b204611ec1b085c504520dea236c98112fa25c44bb897512e625bc4b585390baa087c2df83a71d2a11f222ec3c902ed10ae7ad88d887930c8c054437d9b2e397209dc13b01ee14640548323129504ee22e80f70a3202a420e832520be0df4220936f064610ec0578177079210ac31b849d08da04ec1d58a6d14ba289c186816d09d61a9a09dc42b0c6e11b41d58fa30f42161448b9073175e1df42ee8ee7027511b65358a5b144a16fc831442b94a624ec53243c982ee12742a1437d81ee146495c80a88627424c3cb429da0be09a413241a985e60cf2054c0a90352286c07b841d09de278c1d48441087e10d44f8829d12a2285c32c89810856275435e80b527810a7621a89f10bb2307a0d4c4ef053a02a407b851903520c4c220843f086a254437a41a9862610d41e4846d12fe254c0d4431382ee260c4eb816f1bb50a7605480f70a32107421a8313089a069c1be829d0b823d8c7f389ee853b279450c89c513620b2414085bf13620d747ff88a50fee0a7450787790226194461991d4862710d420e831308da1c8a189c9e5130627cc4ff90510f421df487093c0815313bc18980a901ee14644a5c1771bb611560b5816d14cd0e861d08454814f) (ReplayFast.packedGroup 6 0x260414291c31f621fec1fd821f0eae1c9c2e0823b039a0ab448e444b86162602209c28523863ec43fd83fb03ea2a948ad8aa687f728b48ad8a2e87bb0a1485c8fe12686185c31386ab05623af470a91c31f621fec1ee81f5145a439c51743dd954a439c553401b85de0cd400d824b841611b200dc2ef11d20cc40be809b039e065c142832d066a092c037836112f20cc4177817d0136073c0cb8335065a0a144748433049601bc2f6933f20b60c8c34c801b214a3f5466c401b865a0cd477890251c2a006c0538092849710cc2f68fe10826185c5fc86ab045302cc54c81e78c6e0f720e7c2ef0662065c19a81cf06460cb475b859907f5073e2f08325039e0cd4191832d06620bbc0be809b03ce092c1148f8d057f01bc107424b84da416c142821f225e1d5c3aa8f2b0e8243cc15e824b03d22ea42f390fc84970a14136912f0eaa1d0410f87571e5643cc15e8bab0cbe05bc160824b033a05dc6d642bd9756197c0ef820d12b20af2114c4fb099614ba0f3c1e709aa08a42f681cf02fa026c142832506460cd434c844b057e2b5c5d8912f0eb21e8c893848d089e46b42e487e925e1113e2188ef0857f05bc142866b0256111c40d873f0f0e0afc871844f088e19f425c92f515b5112e19a838083cf0bbc19a81e7041602a20f3c4d5039e05f404d8285064a0c8c22581e7089d112e56d8bb1089305bc8968f2c83cf13540e7817d01360a14192826d09b212e426084bf15ae24cc497821f225e3ee43ab87590892112c79587a31ef216341d78f4522f607840f38e8a89b3135411485ed039e05f404d8285065a0c9419183350d32136456b912f0eb21e8c893848d123605dc4fe874508ca151a26cc09b0cbe05f4142812b02de3e5c223881b0f0d135619a832d04520c8c2f683fa8853016c6ed43fb8d324734053817711a60d821b2c699239a029c23281770ac20d82114c22921b60c8c19a817717bd08a6177832d06460cd41148503015214d40bb836509e60d849588c9c86cb0c8c0bb8335064a073c04d817d065a09b40b7844f06ca0fec5698ad7041e18b455943fb850a087c1fd903086cb0b4c5ef4229866a0c8c1928229064a3c3c19a87971eee0bbc297832318a108a678786990a1a140c0bb8543027204dc86d8029004601f45fc8e870bc20d94114860287f71d5c3aa8f2b0e8243cc5d18bab16060ede095849c874b372c37a420b89b2135447441cf82fa026c1428325223e083c0e4c285043e3ee4302816f1d4e40c43f787590d3e1e8c2c38f78813705f4192809b03921fac5298637143e087c105896e8217042c7ef41c98cda0bbc19886c2813709f40be82ef065a0c9419a826d039214349b781cf1572295459b821f02de111c1d28b2f251610d423691d701360eda1d2d0f307561e7439541cf8bc20e920e4c335065a0cc4177819707f60cd40be832314aa2cf40b781c90d7e270c0bb911483930cc419a82ef032e3e4403789c282fb0bbc198832d064a0c8c19a817d0392073c590885307f71aac30b85a51f21073e0e48b1b118e291455a88c304da08642e081cf163e18dc34f87f70fea1fe479587b30d9a43cc58b905b1632197425c90690851073e48081cf163a2b9c76283110e51073e33681ce839317840e48b21074b1aac8e686170ad9072613e827b03922c7c55a821926de2c642f08a4504da16141c08b170bba02d4879872d0e620e943dd8fb706222b9c106856913a20d9c9db83fb163a107499f43a5956a291458b80b51e1e34a21c0c43509fa14c20e7c6550d190726270869282fb0bbc0be8331032f19b4361417d85de0cc4196832506460cd41c089d1032e15a433985e12172159c34c93630392009401481cf00de05f468088250a7a0d2a0e7c6730bc242e42b3878f0e45065e1918a65070227440cb869d06620cb419281cf041a15a20e7ca351c2a073a1c0c5e1032e1a74198832d064a0c8c19a869904da1564782838114ca288442b885b043207a42eb86b10b82387c6f08e1d0e5a3da470a831502960b2c3dd83a50caa4b1c3658a610aea17149388f9f0c6a222c727438184fa0bbc1928323066a1b649b787a1157e04ac1c0831321b614ba1c0c32506462afc2ac82ef065a0cd435f84fd0f1e2af45ef836725de0e046cf47a18db2156478285390bc2065c177832506461a6413681e91c4e13f478787b70f411b662ac8f05032e0cb419283230db22b144e981e9062a387a36cc7c10ab23c140cb8331065a0c9419183350fb207a42eb8de11c3a0864358872d0f761b2c33f8e2321b63bcc6c6924f0db11f6655f85c10fb22af4834934315751f666408abe8f8314e42f0819705de0c9419183350d3209b482d91d91e1e01bc3d0820f0f6f15647828331066a07a470e902b1a363bcc16480b5220221e457885c500351e865628b610432170477a452f815214ba3c7c69909f616147bb81391b0e14f4085474389462082106c20d1275065e1968323032e185c3a186ab14cd1d0e19181970ce6274433a86bf0cae185c198832d064a0cd413e86ab17022b1c5b5821903d2175c09586b10e5a1d048a58afb05a60c4a0cbc2ef065a0c8c19a8743032d1d1619683351b0e029c0ec47439f221d443a1874526de02a47bb8d8713a91d1603789d48e873e442f091cd0ada16960378360832f0cd41918325065a065c4e890b90bce)) (q (ReplayFast.packedGroup 6 0x25fa006c427012e104c0068e3f2546151a006c00d01f23f3a006c00d02aa38e2006ccbb05ea356404784271c82143c0068e33211e06b46c741559c820bd46ac8427012e05548478c0d1b1d0556209848102aa146217ac0f9034a0bd46e18c750f8a08b217ace3f084e025c209897901f238c404b850f1c720d4c96d82f486a7023c213809712fe03e40d28eba85eb059c0d2822d067a427473591b91dee3852047c4130cf603e471884271c82025c4bc84b912ee023c6ac8c0d1b1e03fc6b58dc302ee423c1d08e2d052e25b2047c427012e25dc226841312f238fc2878e391c820eec88084711b1e0bd432986fd0e32041465d808f035d0bd671f84131b864a8c4258177197634741a989830a0e31b485e83f107521ba207cc427012e104c246844b1976034407c8979220225fc25c8d8f05ea194c1eed0cb1b850bd61dd80970ac503e66ac848d0602109c7208097082625e44bf84b912ee11346068d8f094a0f7464991b101f2370c0bb82f50c9a139c861898087bb112c65d80d1084e0eec04b9254811f032c68e808f07b9151e71c850f12f11236246844b884e025c20989790a1e112c71c448d9976034424684e1812e109c270806d12ed13862138097082625e42878e391b86390424084e11ab2440428ccd8f090638d4201850289c3390404b841323621bc4373850307e210248c08d1c891b390425a841324ea1382213ce41096a069420984271976308c246818f1c6202b494784e0884f38fc720841309e6370c6a181831c6202b496d8e3908be44046c791bd1a3a390404b84130a1e0e4c2d78c3909021414281866d07e2182421383bd229913ce209916318ea043c6ac818d1c6202b4270c6470ccd13662408f1c89ab1bcc38d8cde893b04fc8c1448d9976378c6f88c23031e48f4718446d88121a0a22bc32f1c61051e20981471c7203b444e444ba5b638fa0a3c32f2502370c8808d5902a606942098e310f8638b40a3876d0de21c4c099916b0052120472084a3092a38d471d804b071243540dd8f7d018e037c22590a306de497446e444b87e20dd4720927309462e92209c4131c7d0b3e38e82cf0f29104e23684131b1e013c25a844b0151104e71f84131c721464720441388ae38ec1c9848d1a3a104c6f180971c7e143405480531c6a120c3ba8fec88af115c71f448d882638fc0268457015111b671d84578a2e3902227c07f03ee0de419f87e28897146c72044139c82146c71f43ed877a0f0492b8cba87331ce49d14365880618820d6c14d012e32ec06881b10e3a3f643e48e350e321b9c1cc8349035a1204310922307e23ca20d6c0971976034462f83971c8502fe38d86f3233d025e0d280bf18b2350404b91bd109637c204bc0bf1b1e069462c8d411c82212c6ac80f320da38e40d6809707ba011c7219395040607f47018cb11c3106b61c98387071a38ec71a8e3301eb10442488620817f39040d280bf01ea440445a91631be103d605f81a501ea370c84690cb067903fe06c80d1019638e465d87af1a3903d61f680ff094638d424080bf211a0fec1b28e3b0712012c07a81ad181103d671d838901ea40221fdce2d0412390a07fc139017f0fb471d81a5004603c407f8107116a370c0cd8d1d07ba02fc20484111c7238d4287804b07f6478409b8d591c7601d405e826711ba48da1fdce3b072603fc6ac80f107f502fe0838dc3033634740d280ff116a3564078802307da38ec05f807501c638e42878393026e0fee240900887db1d4472043dd818e036405f84091c710eee09f81451b1e0d968808d58857b46f468e429b9c72370c9518e3e849b1a842e291a0849703cc2338299274108ee14b81fb1a3d08a6231845706a507d661e8d6c83e705b441c82eb0c16184c3d192b70b2a163477541b7837206dc04041e78b92178c33c880e83b7013c68041cf8bc2006c9c840f781ee14d20e3c1c709be4d8421d85a709de0fb4033806900d62fc20e3c43b09de135c29a4129843222a204dc5ef0bd63c8200dc01b2172073c04d817d065a0c9413692b923e2104c184844a8037073c0be809b050a0bbc198832d066a1afc36191f1003613ec037898103ce25fa00dc12905de006c281827b06620cb419a820b0152076c47e853482530cb48f886bf05de0cc436186c10036073c04d817d064a0c8c19a826d1c2a04a4209826d0d8607cc34c856926c6071c016802506f6140c1058a63077507ce8f88e1509f6016c209894d12da25ec9b6897e82530c8c0e7832d23e21afc17783310d86006c19285b7025213ec02d891c825305f40e7809b050a0c941918e1523861d543a086bf0d820cc419683350d3207cc09491011eee1d144b6849d12fd07ce1368e150b8a092c0fa823b045207cc9b19277005a0de2125ca2d143a4db4515423b8b8a17242f982851c2a470c3aa87410eae3cac136821f03ea08a40ef81f3049a42942ee9025057a29ac14d8a7c845315a41148285151a2a9451e866b059218ec96083031b2231047238755090a1f6a114c56904da4abc1bf89451c2a07d49918aa4832f346c15d8cf48037006c192833105de05f404d81cf032e416c1968323066a092c11d81db23e238541368229204a104c85c8403257508a6142822884770cd4177824b00360c94198817d0136073c0cb85ed065a0c8c136815d07ba01bc1b2844b04da) (ReplayFast.packedGroup 6 0x115c41b87ff089511ce05a844488af0fc420b884d0902115c2398500884b109440b44739082071c7b2882e88af105c42690690fc220bc2b890391075109e22587ff084e105c2804427882e2134213883d1ede20043e58bc7105d112e34e8417109a109c41e8f6f10023e2441687cb106617047b14427882e213402981e30bbe21042b786371e9220da212c8af03b701340ed4417977e20f434e806700ca0144026804f10460c9422281e90646205c20b81bb1de5105e4158bbf107a4dbc41b8c7f0915105605a8002882711dc76543fba0a61a921f6c66912a90f76336915287b3194408543bb897241443cf8f810f121ea4986848687733ea435143a18cd644621bfc37f0d150e161858aec86eb0dd458783850b9e2c021c2c6c915f228fc4d6816906ea2c3c7d380a3077a1a5c4ec81770ba21c8464f437595d61b2457c8285223e26b21aac51b0c350d4e25584ad089a4dcc84f42f782de449c3ad8c1c85eb03ac21b85fc83970c940e542bd8b8e1ccc326857d0d550a6e181898312e21054148428b81be2f6a125c85306c228248f9870e834f0bdc43f4155889a4e020a3c6970b8e0ee2098c54322020f62086d1310646016c0bb8c508217042c24c90da802f005c54d8325145204341918a5e821b005c54d8a4d12f204349c48fb10ff6006c00b8a9b12f204342f081350bee2a642e287fd1529005e0988a5f002e02cc0aa8a99028e0c84514414792f20c5431b814720e1055609891f314bd005e4298a990b8225e418a8155152a092c00b415582aa04c452f81a7151242a454c424b92f23fec01891cf06a207344988a6e847711a434941ad862e0a1c6d941478fde3a5c0a341558d6605520c3c5410a0905560368504828f3dcc526413182622a644bc8309149a050695f8fb10ff645c2098c8531f8e02ca086c30f062a28ec8988a98814b054c04bd10102660a2c158401190520462001c81d0006348c19580031a4631e4694833104620002001c10d000633a40278cf5014a01440cb8cd50282346c0fd86e4800705540528051009e065c68d81fb19ea05040298d2d00ca007400480ab028e0ef40c387050ed204c400180110daa0d5404b8d2b1a1a49946784187821a014402781971a3607ec67a8141244905560868051009e065c68d81fb19ea014c696800918f200cc0a38b7f0142208a0a3c385071234ac2348d30821b00840348293028e0a4c08640a580ce007c0528293094e0294149802100d20a640a3c1d51a3102960278cf500a634b469b84831a6212040288d1b00ce01ac0a381550e9a029433d84e30a2e34d20aac0531a5a34bc1c38051009e065c4068cf51a6e120c6988d1b03f6050400488451f3a343428f88d70846109446884171199051e028804f19ea014c6968d37090634c42408d1b00ce1474981867b014a1d243798f0719d2043e2328d34821b019c00f88b281ff0e4c0a786d481f3178c239409782b203940dd84ef1a6901161548dba801b46f44694001801a378c0a38d8f082600040228d49066638b472080df008e30fc7be832f17b64eec8de846d1c62356471d8cbb1bca0a5c01a82d71c8501167208e3f001a378c0a38d8f012e356409e92c3082643540bb80451c6a03e407692a327da41b49a38cbb1c763474716819501920e2412581d51c0503e60068de302ee38e407c8321240d03e60228e35070e00346f181471b1e025c6ac813d2586104c86a8177008e30fc7598333065e498c60b82fb1c5a0654718854103da2f9411d8e18812f011471a800d1bc6051c6c793f7109611bc2328e391c6638ec1ba83ed1831011671f800d1bc6051c6c7841324c6432c60b90d52586120424884a1093638c41998e3b073238b40f681431ab2386446e829705761b9466a4001801a378c22b8e41082600346f180f91ab23c0c65d8301008a38fc5ed80df02b241540c48dc308e2117c04b8e3b1c720e4c68e80c721aa051c6c78143008e05dc96483210abe1afc3e181ed0a0e38b470c88dd07e20aec0004045882600346f180f91ab23c0c65d8bdb01be347404280971c76056482a8e39072600cc0a38d8f028625e4116804501fe0aa41fd40ff801a378c209815921aa24aa07cc00d1bc6104c04b8e3b028e363c07c8e3101fe32ec0c88979021a0a5c1998e2c821b044c4b6918f1fee12e44bf40ff81f238c401a800d1bc6104c86a80971c76051c6c7804701ca3b648de8e2d052e03fc15d8e191dae07b4721869306420c9416b8ded1d66061c14d40ff81e622e440f86fe81f300341978de2812f00346f1841302c238fc0dd80e5197611946ac80970322115a04bc00d1bc60cbc0068de3028e363c0b084131efa31f40dd80e5012e38b4718822d052e24243b98e18812f00341998de2811f158c909400d811e370c0068e3b012e469c6c74097801a38ec71f84651ab203fc65d80d101f2025c05fc0bf19bd03fe8de8e3f1a3a023c6e1800d1c76069461f92a31c7239048b1810f021a055419e81ad01fe1a1c344834a835b104c1f8929b06e9055604783dc81ff023c6e192a31c72003471d8413012e39042308e33071a48cc6c784651ab2032c728848109221f3c71a40f9811e370c0068e3b1c7e11946f884f31c81023e07c80d10196023a07cce3f001a38ec23280971ad63562047c2bd19750036006808f1c8203fc213809709c2))) (q (q (ReplayFast.packedGroup 6 0x1964583422f8b52168407184ae815708bc4c08175130602ac3f78e97047608bc4c080ab0fde3bb44b790f5064225c211ec66f210d08ee1488f7312dd08be898896d23e625c4141817505360c840ba88531bd902ae05589730b7e0fe487390570d4a25ec4bf863f06023fec4b682dd04761cba055d34301563d444bd93a912fe00c43228ffb1d0e1dcc95a8f211aea25f2055c22f02ea4ea44bf84d30e66141433880aa845f3d444bd417582ea08bc27f897706c2260411e8275129225ca13ac275045d08f61b08981047a0c444b6423d845e08f44b982758036203a135c6370c9d08f60ba822f09fe25dc1b0898120a21e8c3fc90e712fe19b4478422f86c226044ba8325195a0a420bad0b912fa47644bb81750cda191c7f7837f1f1625d20bad1d912ee42e44be822f12ea0d9c73c8e891d7e05d2117c36113024d0c4b9897f23b231320bad00f1fa904d61ee9035128a05d409a400380060d52105c0030415085e001861a83c3000c29740f7800603da0dbc003036d051e00181468277000c09d41db80060dca0e8c0030b0902a600180a88327000c2754175800618a20b9c0030bf105a600182f88253000c8784123800610e208ac00310f102ae00185508103000c26f406b800622ea034c0030bfd019e001890080cb000c47e4053800623d2028c00304e9013e00188e8809b000c1d9402f800600ba021c0030101008600186ec803f000c2378123192100766d18d830a1e368200ac5070955003e1e48c828007007c00e805300a201340278333066a005428f851b0a42000c00088dd019a39ec7408e251cee369c72983f3001d005600e8015065e008418a8e6e803f11e400ec8af003e00540338065003a0134027806900d6045443d804301562454051816b0ed5010e033806900ca01ac00f811510f6010c4a3801d038e3c24094816926ce4f620b4c01509de3272094c96111d6019c026804f00d20b8c46082c918a504560ed88550042005418a91730fde3a5c2b58f7310ba0c844274043803e019c032804d009e01a403580431a0221ea021c043002a008433085d30d6e20047c4917280870054286805300a20134027804300de150c9af886c8087014c026804f03c63404436401f80ce0194026804f003e010c0dd88af1a01010e2f08021002a0c9419182ef109e215442e9245043e0a14899886a803f010c5df801500a6007c00e84fb09fa05d4191811510da21a4431885d06ce05b46e84115803a007c0ba804d009e3404021852105de17f2021c04326de014c026901b25721784010869d064a0bbc9c881288087019c03281bb09661a4495c8bbf00a6013402781150a86010c00b886d10de12e473a88630776078208ac01f003a0c8c0b940a18bc20dea010c01500ce019400f801d0042028418c91310d56049c784861f02ea0bfc0ec8f5281430084191896900420c84029805126be239c43b801500ca007478488a300a201340278957084e45d449287cb1222028c6398c89033e22bc64a402184d6085c4518021002a019400e8f0911fe0c2410f801f009a013c0b9887702d220d43ab87271e56028448887cb124a02d48798cfd18de08bc1978cf919ee0aac39e8ce081430054032801d1e12014402680a3047a31bc1228c9480430054032801d1e1223fc184881300ce014c00f8021009a01a4093831f117a0754141817310ee15846a98169034a06ec6e6819303a2326467e8dc90a1a149c28d8115014208bc05a87ed03b238da135c21722620054032801d1e12007c0b98067024e076409a8328842f00540338065003e007403482790bca3c240b9821711fe232449c8853226223ec09382e311560b243f38d5d0a4e06ea10bc015003e00740b980651e120c94033802100d2085c4b4844b10a644c40b48127118207541718c7b014611ca10bc01500a6085c33d885303c6111443b89570cca3b4210bc067002a019410b81bb009a007c00e8173009e01bc23b8543226221bc6eb8850842f013413c80510bca09ac2d082171e6611da10bc279009a01442f2826b0b42404410b8853084a249223bc8e711fe3d744ae4043809a013c02144159dca1ad20dfc663263104a65df812910c621b4427886110d2175429c82190b863cf2094cbbf0252255c4928935084e1efa094cbbf082a242c0df890308ee22342e08128882b16fc20a84a5091a224448c90451619123629c85bf0baa3cf424692eb11a91296026804f123e24b446f889b0256177405a8be11e79105620a8219112110560268415091b2254834889e88ef0c1c430812b119911ce2e7891488af09140004427884e228a225c06700ca01a4035887a888b238c42988e6884f255c0f488e6884b014c0f189570a72071c6338911126a4e0c402903c882f086482241e18f962182021c54310d1005600a884906c2214c0218319192d010e00a8849246a019c03281bb08490056021801500ce0194026804f102e06ec3cb4043902e208c029804d002a406c419804f0086078c633883d102a20da021c417002a013464b832108e634da00ac4171016014c0288043009a013c212844b107a078c2ef8c97108215bc4118837084e1434290851f0006205c09580150642367c6c68da1097612f422281e107e6033c7f9444b882e21342e98425089620cc3e5882f08ae4ed441b445780ce019427c81ba8897) (ReplayFast.packedGroup 6 0x3640698e6081e303441e48cc881bb156c70f40d381a2032c0698cc91a5210bc8b040d3989e035c06880cb1c623324694916101ba0f441ef8258800f001c73740c19bd6373a02bd2db1bd5012e0fc8e1e8057149473640078ea2001c015804b1992034c19a8e30805700ac664804b800e015c736402b84ba392c733814f04de04746e7800702a6012c72f84a3018249cc905802b01e235948568e6107660f0472c83b70786483a025c25d1c96399c0a783890066012c1678f9d0dee09bc6e7919722023592167c25d078509be940800684bb0ccc003411d800e44046b28dcf22ca37ac02bc0e51131001e1fd91e1000e0db4055400787f63ddc6f780070ea240946278dcf033634a4477833c800f0fec8f082cf1cbe0fec6f7838b06da392c0a5826f1cce03041ce8411243609748c6920b1cb23984664811d00ae001a1cec2cf1cbe09bc73380c11bde0fec1c5836d0012482c08e426f9bde392c0a582cf1cbe0fec1c5836d2466373c13781b10e321b9c1ce8d2923020fc424b439d873a488c015922884df48cc6e7839d07f637bc0cd922904de34a2167c75107f6482c73383891bde012c1fd838b06da478408ecd651cce37bc01a814d1fc6392c6f7814d036a0b3c08e43fb9bde0e2c24084950946397c88083fb1cce0e240258def029a392c6b280351cce39c4991820922a90fee24a836d1bde0fec812908f1b9e02ac0cd908d1a52008c93043fb86da125473680a904950f7681292db1cd90e2e06c80d10196398466487af1a510db688088c51e263a821a4c67b0526016a060c393069242b473040618286120c72c8e71071600cc02383dd1c620fec20292110ec21d74389836d112e15642ad857707e2387c060806087f7011c7388e590906050c1ee8e31096a0e2c01983fb0e261e4426293230af21b1c068833b1bdd0fee1ee8e31071600cc1b688970ab2156c2b8857307e2387c8aa80c18182032469443dd871600cc06982070da61b1c8aa87630e2610142b8836c879303640658e6d1cc230ac69443c39c960eee1048e70876f012c004921b1cbd0d261c4838f1cbe0d2472c43b39a2a465a1bfc2d923a20aba1b9c4ef22f10d561ae8a1a849b12642da40f987b60e7c07480f904990bd691691af09060db2137c02b2445092e137824b052109be13783251411092e1378a0913760d544e6828512f20bd41258a0300364d2c500863d06e627d433593e486e70bd41258a0304de282400d934b140216e429b8355139a25e482d8ef913d1092e1aa89cd04de28244dd897904960dcc4fa905b1f0a27a21b9d07509150d561378323141109be1b980b304de269c8ab91fd05e909be059826f139a0bd4190829106aa01c483e43559376280c0f4835486e709bc4e686b306e625e2137c2e50e1e19ec17a837f13ea198c35c826f10010d5617a80b30c6e43143e988010ae23e2482b835486ff01b40594373941226ec1bf89a705024f0433283730d72200c3a08f4b176643bc4fa437f93760b740d69285064234448cd9101052227d42828d8b06e7077c0f4901914050d9e337903486ab164c4ee42718b9a09c217cc9f10bd2284a17ac24b140d0bbe6478c79033a32aa0c2c63705ea0bbc32e84b90d0a1a7c3fa87f922321e240c282e885eb18dc3f283b51f123ef47d042ef8b7e16e44f29039141d050615f82ef02822702177c6370d461fbc77682ef21ea26ea177c4b90b82006c2fe841d07f50afe15f89fd13960c2c4e582bf13fa02ac4dc828521b90afe1b089ff2802214c4fd42bd8a4e02a215cc85306e90a3e228828f069509c61d8869482fb39bc6b8819119b904ae09591d302f904ae192812a82fb05f45b8412b826a09c40958b2084e34ae4107c4fb05f104ae5b18a67016a2dac335812b04e20ff20bed2b900ce2de40be8a671642083c5b1905b101e2dac5ad844720a21e7c3c48e9f21c62bec25a9108841f14341f882f8830b0ae47cb4135841e2b040c28abf0522288409a84b910e62ad212ac17d2021083e1078291144205dc0b593550276376a107c58f155e083c55e8185157e04d448b8abb23ba41a4563420f9442061455f83ab052205ac902879f0e82061455f8135076e2ad20c2c1851592083c5608a2109f60954148420f841e288415f8ac70a1a0af412a42cd8cea3e44898805a841f06141078ac8830b0afc563818523ba2b020c2c2bf158e0a4409a850d059a2af433d913100b628849a18f7f05ea02bc5ed817703090b3615f8ac7059a2b041778355052206ac5104355826a2f0c40386cd1dba0d52177c2bf1c922b1a166c2bf23ba2b1a15fc2bf15824dbc1b38ac8857f0bbc7a887f90d9a1fd43d98367159204d415f82cd0a7627442f48abd0a2a10742108f9515750b3609a836715920bbc7a887f7057e1fe436687b5110e220c2a5905b157a2ad40be85130a2a0b3400084bf08461cda15fc6750a1a04d433d81a5057e3e42177cac306e640e43fb87790ca22aec1b38ac90a1a1a7427b837f1b620bba1bfc44d0b7e19d425a8475219e0d449c68abd09fe2e5a1b9d3a902690d9e09a8291047228821aac4f5157504d6562832906aa2af482d8355157a2afc336806715864d0c09a8abb07862b1a1aac35521122b021aac50d07e24ae417cc06d0a050bbe82d8abc85c728d47ae8a328537038c3c5427593c60d844f2423b8c76)) (q (ReplayFast.packedGroup 6 0x14340158e67000e366400c8d6501e604f4240921b1cb2046437b86e30ece0104730902524ce4c94664808324a10106071839b24d2110c19f83bd0081015e015805700ee4092016c02b1cce00640038d99005a016473784831cbe017c0fe807780323594933893d0181015e836805680bf00b402c8481000e39bc02f8d291b320064069819f1b9e498c03b40d3803200b4737805f002e000c05fd16500ef49ec88b405f8032001c73e8c83042e005a02cc02d0056399c0038d9900323594079805d00b23fb402f83331cf9017e00c8203237a39bc06f91170a364d1a02cc05d0056399c0038d990032359409e8035008e0164725802b1cce001c6cc80191aca04f426187910f261bf43798cd5058a422a02ec02b00ba399a016c02d0056399c0038d9900323594079900900bb0e5c738402d8056399c0038d9900323594079813d008e120473784831cbe046437b802d246e486408e8e60805b001c6cc80191aca03cc09e81190df61e640158e6700be13240168def008a4c8a025c207067638c2022c33b00b900b60038d99003235940798fe9034a00ac73380071b32120c72f8e6f1cfa06642088dcf009641ea015c0071b3200646b280f3005a14340158def01a601147f4802d0056006464180031cdd01760948000808b00b40158def01a614340038d990032359409e8035008e39f40cc82031b9e493c00080451fc600ac6f780071b3206646e780771cc239bc73e8387071a397c07a8e58808b07e40ff8e1f1962382a015c02b005b39bc0168e61000e366400c8d6501e604f401a8047037608140228161240e4e2c69480cf1cda48ac0bb92c321aa03ac8f9800109ee11841de8e59071a07b470f81f90da604bc116928506b1011610281bb005a39840038d9900323594079813d006a37bc0228e7d0f0241ec10180010822046472f86f7108a07e40ff90b4808b00b473082050032011402e8c83237a34a405f817704521412022c02d1cc237bc06c8044840b00b473080071b3200646b28dcf040a37bc06c8ca2840b373c0dd802d1cc200646b28161040a02ac9c58dea840b001c6cc80191aca03cc09e8047033e34a49069169066a0ccc6648deb0822000472580d51cbe081485741bb800e366412c81610376305c6e7819f04b906ee0dd80aa84bb3dac69441bb84b200646b281bb1b9e45946f580e5067106ee12c8161005a39840dd80df04ba02fc6944259805a39840038d99003235946f780d91946373c12c8d291cfa02fc12ec177064e141212cc0071b3200646b28def01b2090c079813d0406046437b873504be099c0008e1f03f209ca101c01903fb46f402e412f806a483c7ce805b0dee497a05fc0071b3200646b280f3027a1204248812f1cbe1c0c1c38368805b00b49f38dee805b00b46e78e6d25b6332400c8d6518c20ef48a740579b9e00646b2805722c900b69f3802d0902001c6cc80191aca03cc09e8077025e1bf438c8def017e3d0c66440bfa54639b203bc0071cfa41b4737402d803202fc01681fd00ee39ba0fec3a310a646a205fd3e7001d01de83680071b3200646b280f3027a37bc73e838b007900b6737906d000e4fb46f78e7d005a39b2022c0071b32006405f8d64807b135408c402d8032359495184f719920ef44538f24803300640168e6101da07f2016c03d008a373c10180c7003203ac00080df1a52039466480332182399c1c9825907e201e41f98e5f06f200b40038d99033e01dc12e92172476090c0f68e1e84bb006410180e5199200f40228dcf018e03ac00080df1a5200cc8608e67072609641f883f31cbe188472c83c100f20de419f86eb0eca010212cc0071b3248e437581292559080e00c81fd9cda2f5c737414f8a6639c2025cd0304ce012c00040459cda006401e92631cdd00f600c8045218200f49d18655213e2f9c00c8159007a011486093a30caa427c043927b089a06ec06f8e6f02ee0e6419191f30942141c27b88192621021e2939054807b39bc00c80871b9e07f472f8e6d0942126c0038d9901f6011472c90c11cce0e3c240801902b2313c30a814f0caa23b401e848f1c161c0c1508e4b08ce031c5ed41fd9b9e011472c8341000e366407d90c11cce0e3c0a18481029e00f417a86ff0e0e1d8c3cc8357098a15c4738414f8032001c6cc819f17b6037c69440878a3639b200cc0192182399a00cc0191cb201162378e6c803337bc737838b00320eec7258e71040607f470580451c3d006625a8019029e39bc1ee80071b3200e447280171cbe499c73e40199bde3324736846508de399c72c838f04ba373c0438001003204a61038e708033001c00c8d98810f09bc736846504b24094733846f1cb20e3c6f78cc901a2053c73780071b3204fc02380ef010e120c72f840307360de409484431ce20cfc72583bd04121f8a043c26f199209746e780871bde001c6cc819901f6234c32986ff0e1205c417282be84df332412e8dcf1bde001c6cc819911a6034409f84d884bb39b42328259204a11bc72c8e671992053c7378007109634a473e825d0a0609bc055425d800e3664201927d04b909be7378e6d08ca11c40a78c4f04de397c24782e71a2201ba137c00706c64434338806e84bb0fc420192470dc2397a12cc14f000e09640a788d3049509664258e7d002d053e73782171cd904761b28e5881a7) (ReplayFast.packedGroup 6 0x72e8f989ae839305244d88853037714441ba41898312092c0a489b123ba26bc0cb89ab0ba606ec1ba81c718ce26849da89a4837747744d78637086a47744d78197037626848339377134906ee2e492d906e61e0a0cbc4a9134a08f41ba9069122e26820c4c14913621b6c0b08e49135d05a60f392f082c320047c48f511e9a26a481c89a0829f05249fd89b082930d8419289af01560a44191899f03922672097c3350bf904ae1de85cb025606940a4812b034a3b1c09791cc82934b546e28d76827b087406486d1047d04ae051812a825f0c640bb412b877a3d1c6fb402d863e00b2061c0c30bc612ba093c2dd0096049c470833c82534154800412784860c5c0138328823710742fe407380960c5c75d40279c8a40dc039832310a6009c095811b00ce0b0c16e812715de2b7c4528b54824f04bc1a38127025104be0338af5029218fc8398b64825318f483988a502922bca013c3230096214c01383011d760e92039c32300960c0475d88530749009e0948073004e046c0b7812f22861d643d184e902920ea4183412f864a214c0a48ad68253009c08d832502de047477e83cb21be2ada08ec5bf17f501ce429832500ce046c0138073023a184c142812908fe2ae2094c11d0c0e214c19280670236009c8398072823b2fbc013407380e62ca486b8ace80e701cc9948ab680e74ca4566863d00e5009e08d832300ce0c94429811d0252009c1428149025e04f20a4c66d1f2213fc107413d95162a44513863d26a504be429832500ce0c8c08d811d0252009c22c8174804f2964533802714c2154c52e412994aa287c5238a45149e087c31e85bf0ffa402c093c7ef0c26316a08ec3230096214c1808ebb1c29046e025834282330c5405540f581e6241202bcd010155012e198827b04fa015c3494045808a012a078d1471ffd038e8a48d4a80bf10f402f405d85e2017206ec17910fd035631d821a81a74dbc16640cd8c722f12064c3030a99030633481e48177000c27b40a78b6208ba04dc69b051d01fe0cc849c80c3148c15e405f81ca37f202ec2fd02d101660cb8d2280af136c26e804280a7015c34e831100a5015e590830315d9014e1c28ae6809726cc18589c2808b0c2418a8b20808342fc1f4403d8c3e2ff2016c3a5000d00ae1858fb2804f476401381cb14cd009e27f8a5b064a32b409a4011a37a37640088ec68033102c132822f080100467488011007a037c0ac832f00560cd45ed9169264a0c9413480270046088c09386550032147c0164019803200b666b81891cd100662858565213d0046748832f22020044022804b0032014c208802d0712120c06f8bdb0a1a0102029c0df1d220cbc0158333168e2f6c295840b0536168417f80190d26331433f845c8097037c0ac8bdb0a52147c7d2404581be0cbc015910100220cd45ed861f0c4e18c4489904d0c1223b419480bb008a147c5f1404580a6187c2868019069a00b41c48483008305ac9ff403d81be05645ed826722d202f40128023024e00f43138287209a0ca201ec32f0afd00b672d8189199900ae5ec8189188d006666981891cc5004664581891b29001e003801101e237ba008c007189e004469480cf019203347308cc91c6239b42f880a6802346f40038cc901aa39846278e6f081214847be8682800f00ac0168e6f0a1a001c6cc80191aca03cc09e803d0232046c149805b0d2600b401580110666409201ec02b1cce001c6cc80111cc20e4c00c8d65027a00d402386f71f3a0f0c0038d99008e00646b28035027a00ac73380111cc20e4c37b8f9d005a011481240119cde01040038d9900323594079813d002237bc73e800f00790046016850d00ae004472f839b0056399c0038d990032359409e804701da110c1de804b090212dc31083791cb20cfc227805f0fc5012e016850d01da00ac73380071b3200646b280f3027a011c02e8061268e0f0a008c057008200b4286802b1cce001c6cc80191aca03cc09e80470712120c737806100b203b40258e59002201dc1de841b08b61d8c149879300b619ec262407781da3df422140118056399c0038d9909060e2400c8d6501e604f40a480110af239c202cc0191aca001c6cc8e7d001e303202bc041000e00ac7338d9900ae397c24183f11a5200646b280590f9e39f40768e6f005a1434079813d008e01840258e59112e1dbc38986f30f22046408d83490989018601a91550cf604ba02cc02b1cce0e2472f8057880639ba020c0411cdd012e1cf8060808300b4286802b1cce313c0208383072611b47304041805a00ac0208e5f00ae3984812804b182e481a025c0df0056399c0038d99090600646b2813d006a011c6e7807707e246f4664809b00fe016473880bd004a012c363871303da03741b7404b80960f0a04dc0191aca001c6cc806107dd01de02c916880c307dc02fc3c302be010a02cc243000e366400c8d65027a00d40238e710c32097c71840578056399c0038d990a1a313c204918d08da33241cf8060808300b401580191aca001c6cc8057008201646f7902520da373c0cc8c0c80b300b402b84110a1a313c06f9267127a4c942078cc922d2373c04c8059073611b202cc0071b3200646b280f3027a011c6278e611cda016404d837b07c21f342a7814f241d01660038d990032359409e8e5907820eca020c0570822)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0398465034e010c03280e9267a0f5409041a7850e47041bf406b831601aa039d1c100e5062e10a86a8801b0034680409b831600d404d8033190a359c5fb80f90bf9062e0198035013632146b392e507c635ba04dc033013600e4665818b08d21a4c0d3409b83b2062c04d80370072079470692e507c6384a0f2c65501ce4a9415582a5217e4b9400382ff20ba41d20c5c037007207941548e0d0552062a0f2c1e51e2a01541998017237a34020f2c037006632d41548039199611bc12583331e2a3b1a04dc09b02b241542fe409b83ca00cc04d8055191e005c1778cab0332327c0d4890683cb026c0ecc017237a3c0c02a8c751a01026e01b8039013638340c5c46f1c25026e0c580330072332c04d81d9221e4444494920b1d7e24820ecc0330136069e2aa80b283170aac781833c830344046bb417f82ee11746ed417b9d4a1c347474165a23e02aa0a3c0f70d25048671e8cd7046239a2080c7970155013e0ae827b00d609f41ad820b009e05fc858801b0a110376025833501320404105806e81431a640504099813209ec0258335020201bc29a85f308764ac42f88065028e048408f817b04f60cd4025810100de026429a80650be610ec95885f1028e048408f831701ba3b1a0a3c33511e6192c19b817902ca041c04f81a6824309ec19a804b020201bc04c853500ca17c421d92b10be604840a3817b993a05e41e3414784f60cd4025810100de026429a8065024247742f8843b256217cc18f869b078e3b1a080ce870133040404c8335009607240c5404f89a213340274101866a012c0e492a51836026604c833508ca02a400b804b03922fe419a804b0392040496d8cdd1bb606046fc410182f2026419a84650152005c2328101066a012c0e48bf90be617c4054832d03b2180c0bd83cf259210ac0a384f683b30bf406e4099866a012c0e4827904fa026488083128133026419a92a5065a3a820e5c5c9258605e4080846f2322013430183ea81330cd402581c90132150c8808335065a231204cc1cb04f209f490680bd1e1e00940118099028e024c0ec41cb866a082c05441c9800601ba0bdcbf902f6180a0dfc88f052e05220cbc32f22c905c628f8e8681ef020406c8441087e008206cc0a90a69030626b80f68137119466d402f805e036404d81710182065c0ddc321024e0a420cbc4ef0496286431b91130fee1ef41908291138a06144ff8071142a1b2c81c8f6682e303040a4863f005e13d406c83550fde3e040b889ff088e3e842c886dd138905c601780d9013603040a4883f09ea0d540b88a190fea1cec31f869b0a8209fc81c8a0f10be074c1a8829f0226487a0b8c7f50e7640e4507816180c62712096c7f50f661fe432e84b90d5e0ba206cc3230135030627a809b005e0c8c50d409b81820afc22384f50136275410e80ab1f72270a060c4f5013600bc50d80c120b627c2060c4f501360eac4ea80c1138503367bc875b225503060558f790eb62faa04dc0c1013600bc65789d68137026c06089d30c6e444c3fb87f50f7a1e2401789d70156274c29e84ef049626cc36282bf09fe113419285e909260a444e8836307d903063f580aa8137012c407402f82c2030406c802f0b8240e409689ce805f40e406080d90b8204b47b180cd13d600bc4fb8f49029e18fc1808149035a4b24837880e805f1a6c3238671069e150404d828d005e089c319412d8c7a45da06cc0c101b20a4465689b7207226f431e8f511e921fbc4dc8e971ede17a44df40d982c20c844d940cd8182058406680d9052217047b189b30d36088431989b681b3176c4e0863723f60ada066c0c1019a0a447b988011f123d4488986372072282a066c161018217047fc8f6322ee3f9c31e89ef04e2282a060c4f502c2275419084f502c213bc12586db10060a440608a17019a27f42239039141a270c0938e9f0291033627a81610182285c4ea84ef04961b6c40287bd0f6a0ef4240844d0ce2270c3048149207228342de8eb50b1648c41f682f88183176c27a89d509de092c4218847018227f44e184f509de092c36d88030f6620143de80cd01b21b2c90e8a1300e2052206cc4f509de092c36d88030f6619fc81c8a0d0b7a14ec2c582f8819b1abc0a480711426033481c8a0c8183196436d88050f7a0bac3c686cd088e4eac0df8f5f0972121c1d783ad091210542898387027e03ec06c885902e21c2c3af87010dae0dac09685770181058627a8161138613bc1258e9310023b0417587a321f202aa0b0c98b0155053e33183f68293052415c8189029d05260c4899f029226c40b089a3135e3d947b189a10b7226a48e781ba831305844d18149136247cc4d781891eca26820c4c161134605244d891f3135e3d8c2dc81e482c306240b0899e831305244d881cb134a111c33190b30fde06244d081c9135e3d440f24189829226c40e589a5088e413c3d188071d2626720b0c197029226c40c491f3135e13dc1d8868f0522058489b41e5a07226a20e5c1491362065c2f489ab1ede200476083b5015606244ce90f9133e47cc27b903906e1065e0c484f1039626940cb899f029226c44d784a91356198496780aa839706240e5837510a607944d741cb829226c485b84f1135d065e0e58149136207944d28c6706ea098c4d48197119e26aa0f2c14913623d2431e82631351) (ReplayFast.packedGroup 6 0x39609180aa813f027c03c815901ca06e427140e588ca027c072846b01d6061463488a10e2208b20c2c4d708ca19b482541719bb636a40cf8d36818306840c28a18813f0ce40b893ba8073459c6bb400ba56237dc972800122c200242868e7b0a6a027c2348e7300720e340058e53054e188c2c0409f813e0302016c09f0059093604f89668483027c601402b813e00aa022c09f008908e604f845480a7027c029422f813e2f22114c09f0c91089604f8fb28277027c09d4223813e0e9210dc09f0b6503c604f80f08127027c0494217813e312210ac09f1fa1084e04f8cc6841f027c9df420b813e21d2102c09f10e1080e04f8ab283ff027c54841fd813e2a120fcc09f145d07de04f8a5483e3027c50b41e5813e2ee20edc09f1551076604f89c28397027c4fe41c3813e27520dbc09f142506ce04f89f08357027c4f141a7813e2ab20d0c09f1435065e04f8ab88317027c5a64181813e299a0bfc09f154d05ee04f831e82e7027c520416b813e29da0b1c09f16b5054604f8aa0828b027c5064143813e13da09fc09f07cd04f604f83e4824701c4743806100e23a1c265812f0151034e18b8012819f0374128816b01a61e9467f871702ee432c0d08d25034a06340d480131e2a3392008c011104101c604f84f902761434091813d0a42147c86580711e26440488b4071a19604f493f8009258605dc6d38e811a6a39ec0a180cf24f6120488b8cdb274600cc03883351cca00040fb81f903e2389209ec13d2196001a09ec3011936404a091c09f027a048c09d8da7028a027c240813d0276048c6d38dd901f6004469a850d1bee032c631813f036505166ec80fb09021434290851f1cf63a041c98fec827b027c091813b025700444134123813e04ec0c09101032d027e8ee809e82433c9c127411f9b761e6a08dc5c3082d006600c829c821b03742f1924481a741ec00840cda502469c0f0403b8d461a9430286070b1200ec17640c9864a04d205dc2870565029e1c992ac8147090446586030be60f6c7ee408f828a023a017c02f013f034c8f98177013e44c442980cc813f027c8f980a70176173c8da409f8192029c8f991310176027c171810d0592214c02d83bd10a6028c72a91a519b9043605380bb013e47cc89882e30cb2291434080c8813f027c30680ba813f03248f9810d16360ef4898885300b606ac051809e821b02ec7498801076a3a9406941018cb242f2069c5cf23e602ec064885305bd032605380bb0cb244c40a4863b075203242e18ea325660a42064c60f0c220d1205dc0d3019247cc05d89d7138a0bdc05540c98176040408680d301760ef48f98b730c9a005c89885c701ba2c241848b99027a032410e89d917821d5c2e883c4821b47cc89888530a1a05dc06986250851034e429811b06c2043405d91f30b8e178406e80d323e217ec180841d0b86028c0bd92ff0eee3e047769051121a297208dc0bb06c20406278812a819b05ac21440bb81760d842e385e101ba17da05dc5cf23ba1a7413a88532262016c8f986a6814f173c8f991f110a6029c4f083a913a60874180831d06ea0a0c06680aa814f47cc42991dd2262016c0bf409f9bf245b466e402f805e13da04cce071c2219fc70b406b80e62d0c0358b45137a214c5a08659226247cc5748681163901ae4de8073168601ac598885301a501ce0398b1d0fd6293a039ca4f06462d144de92cb0f461fe48b9406b80e62d0c04c8b45137a01ac58e87dd149d01ae0398b43137a0c540358073168602645a289bd01ba198c003831715d218fc5278eab02363eea04cc0731686009c5a086370132107404f87ab1f122b644de409f80d6009c9ba8b408133009c5a0807316863e548348b2480e7214c5a0806b09720264527406b9672293c03591dd168501ae0358b4500e6009c5a040738c6e01ac5a2807320ce2c92039c5e100e64e4204cc4471dc626f2035c06b1682319c5988663038e4ec4592406ba3ba2d0c0358637164a419c7b28f4d16622cac7b784a9167d01ce06e89bc80d7071c5a08239137900fe265850a802b170c7514013801e17f400a8125066200548808287055e037413e83210636003c32a801305fe424c02780d9007e00bc01f80bb020100fe778824a802b0a1c19882b0802705cc0e1400f8caa1aac1918013007e003c218859e801f0c8482f8013064601941698287001e0bfc00a83351ea500560038df91bb6060c080400f807e004c19186550d560a1c035800f05b6048c2cf400f807e004c19180650caa1aac007888f18ea4d1482581a903960052035d0d506fd00fe009832300ca0b4c190800f0a1a10d421f843b03b60784030905f066a06dc442916d03ee3bec6d38e3d19ae39fc7428143007e00cc7e440658b36141200ac1e11ee9004e191800f00d60a1c17f8015088210dc21e831b0026410428384f706a50056009828700d60bfc820800f002a0b641bf888f27ee4154043843506a50056009828700d60bfc820800f00ca010c1cd8433002901ae00982870caa08947a9818b02e6075c2d1401380260884053800f05fa0b6c0ca815102b20cf404c805680270a1c17f869b05b606540ac81a90c060b6c0ca811f013d003e143806b1d9e0e8c143806b0562058c15a8213008603b400980650caa1a6c27183d5049a003c080406b87460a1c32a869b02ba)) (q (ReplayFast.packedGroup 6 0x407407c8dbb07da094c0338cb707ea08cc7854021821a312c39387b5024e03f40fc82190282069c2ed814700963f0c0b285bd1d6a08fc3e385fd077e05ac21e802081fb07dc14082050416090c19080fd0302084c0a8821d257e1ec40e985bd0eae1d543da87270e763ad47e693d10aae0e4410382c70e6d008601093bb067904360938147099e0a4c086832102f504360fb82810282069c0ff8663065607e42ed86b70156201440188010f7a1d041b3817f045204f41f6810d058212143208150824f05cc0d1812703f1068e0b280170282069c121820f03e602aa0b2c4d7028f051c93a86930666191c0b280d901524dfa0b2c16503ee1a4c16e8173050205040d382c302fe02ac199806d03fe3dbc4018741176604f40a3807d026e005c0d1850908660c84195918b0301068e5fc839b06420cac0c0830506f9051e349806d03fe0084170816502fe05040d3814700d2005c21e843702d6019c7b7877f0fad0596337908482830c94191818103ee07e405581411e6e1d643d193790f4e019c82d81fe82830c8c11c40918ad2466c94f406780ce01b4048406794f6019c0a081fd06463d24543406782821a6c0fe86010c7a18fc31b8a7f14722a0c143854100ce403c543862103c62a042e981190961050652d81fd149205045439103015505061928a25149207f40a081650c7a18dc53f80671505059652d83b903f9050652d830b03f902460b2814101210596524832314b60a140b281fc82830c8c54382e503fa2924541863727963dcc4008f8915b202aa08ec8b1015500ee797803a81db223c0a440cf9a62143c69740c983f63e6a015c02b057d022e04580b6818334cc6fa409f8482073a039cf39138900ae05880c106163cec04f802b00e6047481e8f58805700ac060809f01622cec9e38290818301cc08e822480e700ac04f8141086a01ca04fc11d138a04740d08241005a030450c863720e21fbc776809e818302c410e811d034217040d189c5219a283a04fd2bf016100ae06486050182047424080b101da0c04120802b008a088c067804b1d260b740008ebb0c4e19bc1188ecf0436029404f82771e060d8c49040ed823a02c40dc802d034603b431e81a126ae07620dcc9c126ae28620d1c12701fa0a42076ca0f26ae01aa064c0c1023a02c407682910372070c0d185c1019228620dcc11d016200ac18581b881db09e408e80b103d20c040158223019e3aec3138ecf17b605647be80ed00d107a6058811d034606840e7cc151389068e9ab81d922a205be3a990708183047433d8225216e03041254073890202c4067808100960504337843f0882008419e830102f6049c14880fd0b7620047608f8900e64afc0ec40738ffa43d40394141809617f208ec0ab016204740ec8285064a1124148411d89da0504125801b0bc24e4405580b102de26d4022811c82df02ac00d80b102de02ac10f8f3503461d543a0845721d90506058850d0902073c1858140839f19b406741c3834220240ec41b9804e06840ec866501620a44093814904461c9207bd1ff0059033e478802c8193049c89c8148816302c4064824b019e06e434380f6837302c4064906b0495033e064824b0162033c0bac4d701ed033e05880c916fa092a058c0c9019e05d40e780b1138d05d60e189d30192092c4eb8263138e16fc7f340cf8386032412589c902ea275c7b28263019d05d60e189d30c6e0324125936f039e0afc83389c6816303241258325052226cc0e1825509fa475c21a8ed513a202c429c85d703d20ea411640c98192099c06740c9819205d483381c2819306e44eb825d019105d60dc89d7038618dc31e826913a503260dc89d7038603244e9826f02ea18f4134426f838616e4134c067139d05d64e480c913a6070c8fa806d057d03264e481b913ae070c13389c701921dec0ba42678372275c132c5e100364e5a0dcc1b913a6196413281b913a6070c13389c721ce1fbc74b81b922ae274a0dcc1c304de271c13489c90bc606e43f78f4d07523e047b78fa113a23ebc15f4269838609bc4e385bf04d2176435a880510021de47c4938d07f20d447fd89ce8373070c13789c707f206e44e7426f84d2099c13242698a7a195c33193a7057d099e0e1850d2072273c31e8f511e921fbc15f8e971ede27441bb802f0f0509960e189c90bb21ad44008f891ec2444a131c1c713a619649a189c9265e20141d5936705224f3c81c89ce839f073c125425da0b60afa12cc4f913dd094632a810a83cb27ec54781e504a22b5412c8b690fba0c945dd425984b2094654781e504a21fbc776890f16d23a5c89b8323177509661908ad484a345cc0f2424fa5ba4c52116c21910224e3a0cfc2f300263c5a0b1c24d0155048e0178e86819f2c540678b5d1d26048c5aa934f02c5048e0cf8b590246178c0dcc04b2489067e0b185c1019e2d7431b819f13a2174c3f882b6833f048c0b18637019e2d742f481859e920c1a091cb4f138e033c5ae81631da60c540b140cf94b2048c183818516a62c540cf8b4f0372274485c8325000604d405a80cf138d06e615180c8833f2c540c28b53004e2d6412a84fd23ae0c9421a85c51daa274409a8b55016208644564185804e2d64091830702c618dc52c8b150d8a425c8894123a6de29640a19355138d00fe9ae803f14c503ae63386ef01b1) (ReplayFast.packedGroup 6 0xb443a3874b0dfa1c7403f804f1e3e04144ad924f193d013e19a81150b5a00dc021904905260b443a7906f004a0cc41968edf00a2011c13c804501ba067402b80bd009e014c4ad82ef1a6217cc01980ff19e5015e19a80c701c203bc7cd810f019d010e028804704f2011419a81150b5a00dc10880dd065a001c13e85c500a60aec8cd8cb90066034402b8f1f270a1c6c1c186f3008625046ab815d1c460e5c7144057986e030c779405380a2011c13c8045066a04542d680dd065a001c07a805312b6015c168874b0e3a06bc0ce82ef02d600cc02792271a620e5c668405780a209e41968007003609b418881f7032e062c0ce913704320482029c27d006e04541968007249e015c1688293203e46e402940578e8e1bf403f8c0b0185014613c8045066a04542d6803706623094028805701c2016404185c50185020e070833520923c6483782931bc200940de81eb05a101660fd919b1bc1015e19a8cab0066256c02380dd022a0cb40038331066a37ec10480f51a9e013c6f99077072e3c8a025c39519a1011619a81150b5a037419880e700ae012c121826104ae096c12f804500b2023c04182bb033a022c9528dc08107002419a85ad1b1a36840fd817f1802032c0d780b70e3e020c936814d1b35023e2d6808f180214fc3f991930106340405b408f8576067461b80b701061fca025c057006e037408a832d000e0cc46098099011e466c02c804b1fd6028a025c0cb00960cd405d82bb033a388478f871b0e3a1bcc4a08d57009e0364711850f013602cc16580a68177002419a85ad1b1a07ec05d801d009e34f495282971af6340408b40bb9b4246542e28545036a354438e8d9b0ee236ac2fa83950bc615ec7908dae811f00dc60980990012015c19a81150b5a03741968007011e33d460080cb014636848ca81ef1b1a07ec05d8f9b1aa20a4c6cd835f1fb502ee19a801d009e34f495282971d721be2047c03700ae037408a8099254a0cd468080c9014633c42d580bb011e013c6a340bb99e216ac6e9833501760a4c6ea8bd51fb60ef408640c997da3db460540bb99e246542d581ef1b822f54064409981ce3b5c8374057866a04542d680370662360c0288c1301324a946dc8d0101f60454198833500ae41dc9254045865a001c190804481330cd406e8115065a001c609804f1a9e03cc4828057841237ea028c1c11c5500de0288331065a0cd401b82ad055e0a249b18057220238aa02bc32d066201441578287008a001a028c115066a00dc6ef832d000e0a5406e8148806f037408a832d000e026414a8149065a0cc4157828700360604194832d06620abc14382ad0176026406e8115000e0cd412f805700a244040ad8383006d06061968331024a0ab201bc009040200dc0a58f9f046a0bba02bc25f01ba0cb41988335055a440402b40bb81a202ec12f8c13038a4af466e40bb80620cd44ad8cf10196045404c832d000e0a5406e801b02f602ec0bfd2a51a0102ee19880bb029105ee5f6832904c222fa04cc2790132380408a8ea901ba0cb4003801b066a0ca40bd827d01a6060468c817f1b120aec0ce81f7062228ca0bfc33501a6045406e832d000e44040bf4181809230c49278f0f182623bc05e8dbd07e232d47078023124e00cc6c491851fbe384204cc32d04b61f440c191b9249e34640148331041a077c08a80070036012c04c8375052e0c446aa81db220206746c4409984da06040ce8d891fbe02620c0ca9703020b2418881f68303287486285db0301060e12d81728303086479f417b819605ec6098d1882ff355414b818882f7377c0688cb482e7006c1944115865a001c19883351bce04546898e530306063c6e38cc122024a8c232817b185a036400b411581560cc408a8cc1066a379c6098d230336371c198833502f604547898cc0822b0cc462283351bce006c0b9850d015605ec72a8751185a23bc691819b1b8e141c1ff811505fa180a08ac335066230b472a801b0a1a379c62288ef1a46066c6e38507080e05ec2f9811482e70cc419a8173015605ee6c98de727d206649278dc682e70cc41968007066a379c0688173036a08d4703871f0066006c880935b111e36ec80f8e1d005246e40bd80cd049505ee6528e4d197a395a0b9ce9d220236fa0b5cbf31a9d033e0678d0c82cb10d40f3916116dd058e80085df0d59054601180bc829f0c8c015414d87a64bb20a3c32f05fd04fe0a081a6821b05340d8842d0e3d002e093800b01d6047453a83810b7e0434033400b8156049c005813d0702019c2e0810c827b29e4743906900e22a4a005c637024e1964055910502ce361c6bb800b1d8d049e0558315065e001a075cc670cf64224075411d81ca03ae08e8aab0102135c0c980ea823b0474030812f03a10476055811d0102135c075411d83ca0c540a7410d821a18dc191936f064a02ac8fa8a5d14964cac513410da1120c8c1d5811d14c903e60d385db006207e40a081a703ee008409f81db0cb21adc401873b0e8202ac07e8173049a127c03180f881fb0c5c00785fc81f305fc9a58150806303740554021824e05040d381f70cca03f40fc85db04321adc40280211dfe077c80c813c8043049c14981630f7a3cac09380fd03f208640a081a70bb607dc2ce804b021a0a4c0b28c4b004205449a585fd0b8a3fec018817f027a))) (q (q (ReplayFast.packedGroup 6 0x3a1c0178001028600f488088f7237a1f9a026c0050002013484681091ea60bfa026c031007b000486a83351efa054c47c803d065e04cc0848ca8807b00040168333065e0292000c029000200b4029804d20aa4ff4092815f05623e0c01e83d702850136014805306660cd48008fd321aa0004016800b009a0a2c02a85c900b901567c980a10651013615889650c4e3e442e2804c80a70cbc014404d9f260ca2000c00b1d960004005832f2372014c02a93bb00b20444026805d82863692026c04d00bd01662328da480ab0004197800522fa0bfc02a805782b204a202ac44d21d60172029c32f0642037c14593bb017a014c969400180020146002800b00a205c2029c0051f0600f40a183d70bf901468de909a80030c5c1968321065e0cac00040299d96002a000c00b1d96000472a8139009604dc0148023026201ec03a81ed03aa3c24815841302920a4414c82451a31013e00281a880873c549d181a8807f010c062803e8087002c01f80550f2d00fe6fc8c1b2196461a007c2f3001d00d6002803502920a1c18b800f01a6400419982ff0562001c0008c750462337201ac291007e27ca013c0f1004e05241488035016a00fe96281b2806b348414b8ce6804f085c7cc8021861e0c54101401da6ce279200dc225002f03dc015400b802e007400d80430042002c00b801d06460744055832f0069007600b8021007e02ac013800501d6007409e80610bf9009e00b8917004d00fe002801720b2008400b80eb003a18dc0338f65004e03940c24027802e13bc01f4017802e013c0108a57004e290c76287f50e76014418080531556035403181cd253e2a8a029c04f0042295c0138a430c7e0a0476283a100da2a4a013c04f002e009c534831700a3008408c8006804f0b94027801714ae0084055830d043a45cc3f78eed0c4a3a6a00bc017217202ac0138323015a00d61178006802f005c192905b00ce00846568323004200d409a401780a20c8c00b802100a6019c192805700b216fc87383a7200a1fdc52e8a8d1616289a02cc067064a178402b800500b24e5c18340598bc2001425c826514e615749228a7080af009c191802114ca07945528a2d08fa1ee4760830b2711014e0138323000a0084407805314ca07946438a7480a7001440780510646008431b865f00a62a344e88a73050a446482b40538042001440780510bc20c8c00b80530ae217dc2e28a6114e2321c5454053800a203c010805304d60c1a029c65f004218dc00280010b7e415c35e87f70fea1fe425f84b909821ef43d986cd10ca219c3658af701ae036c28a40518bc2009c002801700422944529863700a6015c52580512066019c3f2880f1f12439c523405786462914010905b00ce00d601a80aa80a715c42fb85c500d50146010802714a617840029005272e291a027c04f002e160c010404f82320082023c2c306cd00fe0108127007d00860278021008d013e0a0832101f207e2025c137027201d40a840498a4201da023c215027d011618b800e808717849c840158752176c35d8801076a1394307860b002900ee1ae81a0806f1eb489b403587560c340b6803b256d00ce231810a8063001419e4025805e412a00ec11d03b500260ca8328800b00c400e803700360cb4198800508a600948409101111e407a002c037003a0cb41988035066a0cb4003811501ba007413c801b066200148808329037e353a002c32d000e045413c800502260a5c06e801b065a0cc40768328800b00740048005220235b2004c115003a00dc0e081fb2202355a002c0330336032c08a814b066a0cb406e801d0012010c13c8331008a351c6b8810702e6223c8208f77194a12046b48389009206d47f184c70e3e011c00282c9016a21f2024c07500fa0bf40fa8d6f0faa180a023c71d0e960b546b94045a2020072021cc2503363f0201ac1571fbe025c9d74033806e00741088115065a001c00d8331066a34345f68035064244040ee8ce9052e0f64698803312b605ec6784035822a00dc00e83351a1a2fb4196800700360cc401a9101065233a44478297203e00cc0148fdf1a6100d64ad80a319e100ce01a800905ae34e200ec03704f2010c6008051009e045402180471b1a07ec02483351b06011464780d10066300413c85ad006e037467a87971a02012c3698fe30dbe143493783bd003a014c6d583a30736368c6d7867f16d9007600e894f1b3611846d3405381de110c2f985f107fe027430182fd27c1012e13c801b06520cd40278d0100860bf402b8053009633ca029cc0101de014c6d585f1079a0e446cd40579b460e5c6d540538f2e30040258da1081a180a027c043180209e401b804f19ea014607080bd01860094317404f866a010c6c18045191e034408a85ad01ba06bc38d86df008e36340fd804900664e145ff832d000e021405b80b924de08dc1238249266a3d5420f8777100a36ac1c88f7b23aa04fa023c279233600da021c279006e466c08a804303f60824714404380a2011419a81150b5a00dc19683310086412478c8edf009e0aec65c804703323bcc9278dc0808f03440198c35008e00dc10880dd065a001c19883351e3e4e1438c871b07061b9c36f80531a36224c923926f046e17741d3822b0b2e1b3c3584053824a30ea027c037008641241498051008a0cd408a85ad01ba) (ReplayFast.packedGroup 6 0x1419092d502ca058c006400f8012003c019935b007a17f2007c00f0012067c0ae81e1007a0362007c00f001200140d480d301c605d4774400f801200cc01e803a8013002419780110fce003c00c859d003602bc02081c70e65006e03c807501d201a2007c00f065e0022007c00f0036036400e85310ea2008a00ec1c90031003e00f801122bd002600880090ac2006400e802521fe001419982b10c56003c01385fd0a42012486a89370b8a2592007c005003a0044014800f127e3a42004c019003a009487f800922da494c2e480950142009e19493672676141a012c011005a001c462401f80221f9a00ec0051ea5006e03780188023004400d813b0031006e008801908be006c0e4801f0a0e004400e91bd0125007e2ce866d08ca191c5bd834b0542040a00ec00b2202340400dcf7d0022056404380688023006c0088f030052004400d801900e245b448b850a8023002c880801080373b1c1978d9c801f050c01c4007800e002a004c8c522020022006c01501e2008410b861d0e29002600a800d0015001e002832f0036001c004927b17c5002600d8018800f0c8400d801d0032481c00a832f066600141918007001e002405f80270a4e2dba007c005001e010a00ec01d02b23c0c00d800500324354961804320aa075c74381430b9a007a00ec32106660c8c004801b0032435496181d48037005400e801b000a009402d800f801e17f2012c0050a4217f200ec015004a01c48b5801c804b005400d8333000a016c143819500ae051a00ec13b0255006e00d801906660c8c0408d110a09006e04082fb00361a6c2a0401b803606b49d18015065e47b493d817c8037435400d833306420c8c00e800903a9007647093a280370cbc9644017802a483483d80e3101e050a00ac017002a07c400d81c7035600740d08c670396111c82787a3100e3dbc11e81b68037005c00a81f1003a068400d869b005e00fc14880250246141c7d781b71ede201408d8036804b005c125801d03420bac3d1802f039614140128fd725b206aa00ac017003a068400a81b30bb200ac28382b7003220040b38ab08057005c00a81b3003a068432c800b265e2014400877d076a009401f829121c21074265812f01b1009600b81b3075600740e5850b0062481200ac017003a068400d869b004a059c00c802b0a0a00bc8ab8805006a18cc0d58015278100fe190801a806f05a40d540358036088414882270032002c00b85e9036e046c0d592f10f0646f49298742805700940b38019002e006c00e81a1086a13e400181cb005600d42d082210522176c8a88805007e05148ca81b7023600dc0d5403f802e14dc2de8e8d122e06aa01ac017003a068432c86b9002e006c34d8633035600940b3801909f2072c2239083100100ae00d821927810096002880f002e06ac1d4801d0202068200dc017003600760a78017003a416c0d9401d8016007419180b0803b005c192829103b202d49f1895f028a02440db40178056005c359801d004900c60b380188057007401593c1002e176c00e802b00620c5c0a4863f0602401c0b786b68063007400b800b00560c8414890070bb61ae44018741006a034c0188149058605d411d81e5228a270201ac017003a00ac359900706420a44002800b034a00fc00c8167240e1c5401a843516dd00fe00b86b3003a001403285fc807700142fe40378fbe1e0a00ec01d006e092c9e08c67002e44dc3d681670b8232b400c8fe704b100de01b814927824b1400b40378a1a00bc00b869b05ca1acc32a81bb011a0c84148803716be059c00c85c10a0e123c7f3878313c1005e00b801d81621fac00540178646005c00e803f142a00149a58a0f1ea21fbc776803b0162090410e80728077001412585df143200bc01d8317008a034c84a888122d900ee002934b141e05240e9812d1c2627fc33b811e803b00fc50a8017143200149a58a0f003a011c0a480f100761fd439d8160808f001407e401d8162090400e800b26520a4201fc0171432196c2ac85c1007e283c7b3808902921954023824b005e09ac2a486bd02aa27fa023c03f141e005c29c8a19003a0a442eb804b13e6245c4f283a9008d012e2eb803f141e005c29c8a190756011e40887b9258e271200ec017143218dc00e8321016209048c48c10807f170400b8a190a7218dc01f832105221a7c2eb82190fee3a3481c89e4807f005c50c8637013e02c200bc017007e285200bc9c5002e06ec0a48281000a4d2c5078047114900fe4e2801703760524140863f0cd200ec036911913fd00f62908003049e41b400191010a4220c4005400182ee0002019c177003100a6191800b26de1a640bb802d0056006432a80030d7e190c09540238022002a00cc00100320cd419790c90046494c84d401980020cbc028400198d600040f0800b0032030400580190066150a00cc019220200a200cc03d003200040309370807b00648e380008033006400081d10a61006600c802d009600040308ec900150066000803d007e14b48de864b00560a1c00c85a127ad012e190804a807f00f432a800b02163b2201ec00b1d96000412880a8800300fc000803d2202306a01fc03f0002013401e91011d0e00ac125802d0caa050c226847b07ae2fe2026c03f005a19540008c6b021500fe190804d062e00f4743802f007e)) (q (ReplayFast.packedGroup 2 0x423c849800c8007000c00482f300260bec0bc800b0002013c00280430642423c0c3800d9a4e309c010818d17d2342c20c80b5042d000e00482f30026000492780430642005a000c00f001201848658001249e17f2000c00f000600040098193001203340bc800b015211940308167184e349c0c8818d0f0a) (ReplayFast.packedGroup 1 0xa8003000a0c8c0004005800e000e0bb800880030024179801300160004001805b009e0014021832126d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28174 : (runProg 6 (evenMask 217) (s28174,get4 s28174 0) p28174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h22 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h116 h120 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s28174 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R Z4883 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2007,(R (R Z6232 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4194 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R Z5007 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z6744 u46 46),Z2189,Z2189⟩,⟨(R Z3073 u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4418,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,Z5360,Z1500,Z1500⟩,⟨(R Z2448 u109 109),(R (R Z6931 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3425⟩,⟨⟨Z654,(R (R Z4749 u78 78) u79 79),Z654,Z654⟩,⟨Z1817,Z5584,Z1817,Z1817⟩,⟨(R Z2692 u56 56),(R Z7199 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3990 u78 78) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z4923 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,(R Z6342 u116 116),Z2032,Z2032⟩,⟨(R u121 Z2935 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u22 Z242 22),Z4246,(R u22 Z242 22),(R u22 Z242 22)⟩,⟨Z1317,(R Z5045 u79 79),Z1317,Z1317⟩,⟨Z2232,Z6779,Z2232,Z2232⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u106 Z470 106),Z4542,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5429 u91 91),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2489,(R Z6989 u47 47),Z2489,Z2489⟩,Z3481⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R Z4787 u78 78),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u68 Z1859 68),Z5707,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4040 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1102 22),(R Z4950 u79 79),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u120 Z2076 120),Z6493,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2955 57),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z330,Z4312,Z330,Z330⟩,⟨(R Z1367 u31 31),Z5228,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2261,(R (R Z6838 u64 64) u128 128),Z2261,Z2261⟩,(R u95 Z3257 95)⟩,⟨⟨(R u4 Z554 4),Z4664,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),(R Z5496 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7058,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z4810 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u53 (R u22 Z2762 22) 53),(R (R Z7331 u64 64) u128 128),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4076 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u95 Z1164 95),(R Z4973 u79 79),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨(R u106 Z2173 106),(R Z6682 u116 116),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3010 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4358 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1439 96),Z5305,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2287,Z6885,Z2287,Z2287⟩,Z3375⟩,⟨⟨(R u68 Z590 68),Z4728,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,Z5539,Z1761,Z1761⟩,⟨Z2639,(R Z7133 u46 46),Z2639,Z2639⟩,Z3632⟩,⟨⟨Z922,(R Z4846 u78 78),Z922,Z922⟩,⟨Z1967,Z6033,Z1967,Z1967⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7422 u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z4888 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2012,(R Z6278 u46 46),Z2012,Z2012⟩,⟨(R u57 Z2920 57),(R Z7528 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4200,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1270 121),(R Z5022 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u47 47),Z6751,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3094,(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u22 Z1508 22),Z5402,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2452 u79 79),(R Z6942 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3443⟩,⟨⟨Z660,(R Z4770 u78 78),Z660,Z660⟩,⟨(R u4 Z1827 4),Z5661,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3995 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z4930 u79 79),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2053 u56 56),Z6362,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2940 121),(R (R (R Z7632 u64 64) u116 116) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4258,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1328,(R Z5054 u79 79),Z1328,Z1328⟩,⟨Z2236,(R Z6790 u47 47),Z2236,Z2236⟩,(R Z3205 u128 128)⟩,⟨⟨Z493,Z4593,Z493,Z493⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z5452 u91 91),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2498,(R (R Z7000 u64 64) u128 128),Z2498,Z2498⟩,Z3534⟩,⟨⟨Z760,(R Z4793 u78 78),Z760,Z760⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5745,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2745 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1148,(R (R Z4955 u79 79) u91 91),Z1148,Z1148⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6562 u116 116),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2976 121),(R Z7693 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4316 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1398,Z5234,Z1398,Z1398⟩,⟨(R Z2268 u42 42),(R (R Z6847 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3331⟩,⟨⟨(R u4 Z561 4),Z4674,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),(R Z5501 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z7072,Z2581,Z2581⟩,Z3582⟩,⟨⟨(R u65 Z851 65),(R Z4815 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u46 46),Z5852,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7355,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4088 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u95 Z1175 95),(R Z4978 u79 79),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u106 Z2177 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3014 57),(R (R Z7763 u46 46) u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4366 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5321 u91 91),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6900 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3384⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨Z1787,Z5556,Z1787,Z1787⟩,⟨(R Z2661 u116 116),(R (R Z7157 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3639⟩,⟨⟨Z935,(R Z4852 u78 78),Z935,Z935⟩,⟨Z1971,(R Z6086 u46 46),Z1971,Z1971⟩,⟨(R u117 Z2844 117),Z7448,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3963,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R Z4895 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2021,Z6302,Z2021,Z2021⟩,⟨(R u57 Z2927 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4212,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1282 u91 91),(R Z5027 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,Z6764,Z2220,Z2220⟩,(R Z3102 u116 116)⟩,⟨⟨Z436,Z4508,Z436,Z436⟩,⟨(R u22 Z1518 22),Z5416,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6948,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3458⟩,⟨⟨Z669,(R Z4777 u78 78),Z669,Z669⟩,⟨(R u4 Z1834 4),Z5677,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z7238,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3725⟩⟩,⟨⟨⟨Z35,(R Z4006 u78 78),Z35,Z35⟩,⟨(R u22 Z1090 22),(R Z4936 u79 79),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u120 Z2059 120),(R (R Z6400 u64 64) u128 128),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2944 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,Z4290,Z281,Z281⟩,⟨Z1337,Z5205,Z1337,Z1337⟩,⟨Z2240,Z6796,Z2240,Z2240⟩,Z3209⟩,⟨⟨Z517,Z4614,Z517,Z517⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5475 u91 91),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2504 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3542⟩,⟨⟨Z780,(R Z4798 u78 78),Z780,Z780⟩,⟨(R u117 Z1900 117),Z5800,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),Z7297,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4060 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1154 u31 31),(R (R Z4961 u79 79) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6602,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7726 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4328 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1415 u32 32),Z5265,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2272 106),(R (R Z6873 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3341⟩,⟨⟨(R u68 Z574 68),Z4690,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨(R Z2607 u116 116),Z7082,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3589⟩,⟨⟨(R u22 Z875 22),(R Z4821 u78 78),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1954,Z5868,Z1954,Z1954⟩,⟨Z2806,(R (R Z7382 u64 64) u128 128),Z2806,Z2806⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4113 u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u22 Z1185 22),(R Z4996 u79 79),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u106 Z2181 106),Z6717,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z3028 121),(R (R (R Z7768 u64 64) u116 116) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z387,Z4386,Z387,Z387⟩,⟨(R u95 Z1475 95),Z5329,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u106 Z2386 106),(R Z6913 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3412⟩,⟨⟨Z620,(R (R Z4737 u78 78) u79 79),Z620,Z620⟩,⟨Z1796,Z5570,Z1796,Z1796⟩,⟨Z2668,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2668,Z2668⟩,Z3645⟩,⟨⟨(R Z967 u91 91),(R Z4857 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1977,Z6110,Z1977,Z1977⟩,⟨(R u120 Z2895 120),(R (R Z7478 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z4902 u78 78),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2027,Z6322,Z2027,Z2027⟩,⟨(R u121 Z2931 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4234,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,(R Z5040 u79 79),Z1302,Z1302⟩,⟨Z2225,Z6769,Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z462 u42 42),Z4520,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1530 96),(R Z5422 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2482,(R (R Z6958 u64 64) u128 128),Z2482,Z2482⟩,Z3469⟩,⟨⟨Z706,(R Z4782 u78 78),Z706,Z706⟩,⟨(R u68 Z1848 68),Z5692,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1097 22),(R Z4941 u79 79),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u120 Z2068 120),Z6470,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2948 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z303,Z4303,Z303,Z303⟩,⟨Z1344,(R Z5220 u91 91),Z1344,Z1344⟩,⟨Z2248,(R (R Z6817 u64 64) u128 128),Z2248,Z2248⟩,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4654,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1646 96),(R Z5488 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3563⟩,⟨⟨(R u96 Z804 96),(R (R Z4804 u78 78) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1913 117),Z5814,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4066 u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1158,(R Z4967 u79 79),Z1158,Z1158⟩,⟨(R u106 Z2164 106),(R Z6662 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3000 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4346 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1431 96),Z5295,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2281 106),(R (R Z6879 u46 46) u116 116),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3355⟩,⟨⟨(R u68 Z583 68),Z4706,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1738 u42 42),Z5529,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,(R (R Z7117 u64 64) u128 128),Z2613,Z2613⟩,Z3595⟩,⟨⟨Z914,(R Z4838 u78 78),Z914,Z914⟩,⟨Z1962,(R Z6016 u46 46),Z1962,Z1962⟩,⟨(R u53 Z2820 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4118 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5001 u79 79),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 Z2185 106),(R (R Z6730 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3050 u91 91),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u1 Z396 1),Z4410,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u95 Z1484 95),Z5337,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2432,Z6918,Z2432,Z2432⟩,Z3418⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4744 u78 78) u79 79),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1813,Z5575,Z1813,Z1813⟩,⟨Z2681,(R Z7185 u47 47),Z2681,Z2681⟩,Z3675⟩,⟨⟨(R u4 Z976 4),(R Z4871 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2001 u47 47),Z6174,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R Z4884 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2008,Z6234,Z2008,Z2008⟩,⟨(R u57 Z2916 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z175,Z4197,Z175,Z175⟩,⟨(R u57 Z1242 57),(R Z5009 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6745 u47 47),Z2198,Z2198⟩,⟨(R Z3074 u64 64),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4472,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u22 Z1505 22),Z5371,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6932,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3427⟩,⟨⟨Z655,(R (R Z4750 u78 78) u79 79),Z655,Z655⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z4925 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2039,(R (R Z6346 u64 64) u128 128),Z2039,Z2039⟩,⟨(R u121 Z2936 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u22 Z248 22),Z4248,(R u22 Z248 22),(R u22 Z248 22)⟩,⟨Z1320,(R Z5046 u79 79),Z1320,Z1320⟩,⟨Z2233,Z6783,Z2233,Z2233⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u106 Z476 106),Z4546,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5445 u91 91),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2491,(R (R Z6991 u64 64) u128 128),Z2491,Z2491⟩,Z3498⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R Z4788 u78 78),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨(R u68 Z1862 68),Z5723,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3739⟩⟩,⟨⟨⟨Z88,(R Z4041 u78 78),Z88,Z88⟩,⟨Z1129,(R Z4951 u79 79),Z1129,Z1129⟩,⟨Z2078,(R (R Z6530 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u121 Z2973 121),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4313 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1394,Z5229,Z1394,Z1394⟩,⟨(R Z2264 u42 42),Z6843,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z555 4),Z4666,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1668 1),(R Z5497 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7064 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3578⟩,⟨⟨(R u65 Z843 65),(R (R Z4811 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u46 46),Z5844,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z7342 u64 64) u128 128),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4080 u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1165,(R Z4974 u79 79),Z1165,Z1165⟩,⟨(R u106 Z2174 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3011 57),(R Z7759 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4360 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1444 u91 91),Z5310,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2293,Z6887,Z2293,Z2293⟩,Z3376⟩,⟨⟨(R u68 Z592 68),Z4729,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨Z2658,(R Z7134 u47 47),Z2658,Z2658⟩,Z3633⟩,⟨⟨Z924,(R Z4847 u78 78),Z924,Z924⟩,⟨Z1968,Z6042,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7433 u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3894 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R Z4891 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2013,(R (R Z6292 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u57 Z2921 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4206,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),(R Z5023 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u47 47),(R Z6760 u46 46),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4496,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u22 Z1509 22),Z5405,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6943 u47 47),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3445⟩,⟨⟨Z663,(R Z4772 u78 78),Z663,Z663⟩,⟨(R u4 Z1828 4),Z5662,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),(R Z7224 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3996 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1084 22),(R Z4931 u79 79),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2055 u56 56),Z6370,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2941 121),Z7633,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4260,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1331,(R Z5055 u79 79),Z1331,Z1331⟩,⟨Z2237,(R (R Z6792 u64 64) u128 128),Z2237,Z2237⟩,(R Z3206 u128 128)⟩,⟨⟨Z512,Z4594,Z512,Z512⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5458 u91 91),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R Z2501 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3538⟩,⟨⟨Z762,(R Z4794 u78 78),Z762,Z762⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5750,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2747 117),(R (R (R Z7292 u64 64) u116 116) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1150 u31 31),(R (R Z4957 u79 79) u91 91),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R Z6565 u64 64) u128 128),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2977 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4322 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1403,Z5249,Z1403,Z1403⟩,⟨(R u106 Z2269 106),(R (R Z6862 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3335⟩,⟨⟨(R u4 Z563 4),Z4682,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1698 65),(R Z5506 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z7078 u46 46),Z2582,Z2582⟩,Z3583⟩,⟨⟨(R u65 Z854 65),(R Z4817 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u46 46),Z5860,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2784 117),Z7357,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4100 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R Z4991 u79 79),Z1178,Z1178⟩,⟨(R u106 Z2178 106),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3015 57),(R (R Z7764 u46 46) u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4368 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5324 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6903,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R u45 Z603 45),(R (R Z4734 u78 78) u79 79),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨(R Z2662 u116 116),(R (R Z7162 u64 64) u128 128),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3641⟩,⟨⟨Z938,(R Z4853 u78 78),Z938,Z938⟩,⟨Z1973,(R (R Z6098 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u117 Z2845 117),(R Z7449 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3966,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z4896 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2024,Z6306,Z2024,Z2024⟩,⟨(R u57 Z2928 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4218,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,(R Z5028 u79 79),Z1288,Z1288⟩,⟨Z2221,Z6765,Z2221,Z2221⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨Z440,Z4510,Z440,Z440⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6949,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3462⟩,⟨⟨(R Z675 u46 46),(R Z4778 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1836 4),Z5678,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1092 22),(R (R Z4937 u79 79) u91 91),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u120 Z2062 120),Z6418,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2945 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z289,Z4291,Z289,Z289⟩,⟨Z1338,Z5206,Z1338,Z1338⟩,⟨Z2241,Z6801,Z2241,Z2241⟩,Z3211⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4615,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5476 u91 91),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2505 u128 128),(R (R Z7031 u46 46) u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3543⟩,⟨⟨(R Z783 u32 32),(R (R Z4799 u78 78) u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u117 Z1903 117),Z5802,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z7302,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4062 u79 79) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z4963 u79 79) u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2123 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4334 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1418,Z5266,Z1418,Z1418⟩,⟨Z2274,(R Z6874 u46 46),Z2274,Z2274⟩,Z3351⟩,⟨⟨(R u68 Z577 68),Z4692,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1718,Z5525,Z1718,Z1718⟩,⟨(R Z2608 u116 116),Z7085,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3591⟩,⟨⟨(R u22 Z882 22),(R Z4823 u78 78),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1957,Z5872,Z1957,Z1957⟩,⟨(R u53 Z2817 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4114 u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4997 u79 79),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2182 106),Z6718,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3036 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4394,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1476 95),Z5331,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2388,(R Z6914 u47 47),Z2388,Z2388⟩,Z3413⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4739 u78 78) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1799,Z5571,Z1799,Z1799⟩,⟨Z2670,(R (R (R Z7172 u64 64) u116 116) u128 128),Z2670,Z2670⟩,Z3647⟩,⟨⟨(R Z968 u91 91),(R Z4858 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨(R u120 Z2901 120),(R (R Z7482 u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 (R u22 Z1030 22) 53),(R Z4903 u78 78),(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨Z2028,Z6326,Z2028,Z2028⟩,⟨(R u121 Z2932 121),Z7578,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4236,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,(R Z5041 u79 79),Z1310,Z1310⟩,⟨Z2226,Z6774,Z2226,Z2226⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z464 u42 42),Z4526,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1533,(R Z5424 u91 91),Z1533,Z1533⟩,⟨Z2484,(R (R Z6970 u64 64) u128 128),Z2484,Z2484⟩,Z3470⟩,⟨⟨Z707,(R Z4783 u78 78),Z707,Z707⟩,⟨(R u68 Z1851 68),Z5697,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4028 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1098 22),(R Z4945 u79 79),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u120 Z2070 120),(R Z6478 u46 46),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2950 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z323,Z4306,Z323,Z323⟩,⟨Z1349,Z5223,Z1349,Z1349⟩,⟨Z2250,(R (R Z6828 u64 64) u128 128),Z2250,Z2250⟩,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨Z546,Z4661,Z546,Z546⟩,⟨(R u96 Z1649 96),(R Z5491 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7050 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3566⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4806 u78 78) u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1919 u109 109),Z5815,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2759 53),Z7310,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4067 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u95 Z1160 95),(R Z4968 u79 79),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u106 Z2166 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3001 57),(R Z7750 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4348 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1432 96),Z5296,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2282 106),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3357⟩,⟨⟨(R u68 Z586 68),Z4722,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 Z1743 106),Z5530,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,Z7118,Z2623,Z2623⟩,Z3596⟩,⟨⟨(R Z915 u86 86),(R Z4840 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1963,(R Z6018 u47 47),Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4120 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5003 u79 79),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u106 Z2186 106),Z6732,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3052,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z398 1),Z4412,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1485 95),Z5338,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2433,Z6921,Z2433,Z2433⟩,Z3420⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4745 u78 78) u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1814,Z5578,Z1814,Z1814⟩,⟨(R Z2689 u56 56),(R (R Z7187 u64 64) u128 128),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3680⟩,⟨⟨(R u4 Z978 4),(R Z4873 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2002 u47 47),(R Z6218 u46 46),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R u120 Z2909 120) u128 128),(R (R (R Z7488 u64 64) u116 116) u128 128),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R Z4886 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2010,Z6254,Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z7512,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4198,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R Z5010 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R (R Z6747 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z3075 u64 64),(R (R (R Z7849 u46 46) u47 47) u116 116),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1506,Z5388,Z1506,Z1506⟩,⟨(R (R Z2450 u79 79) u109 109),Z6933,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3428⟩,⟨⟨Z657,(R Z4768 u78 78),Z657,Z657⟩,⟨(R u4 Z1822 4),Z5654,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z7202,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3993 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z4926 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2045,(R (R Z6348 u64 64) u128 128),Z2045,Z2045⟩,⟨(R u121 Z2937 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z250,Z4250,Z250,Z250⟩,⟨Z1322,(R Z5048 u79 79),Z1322,Z1322⟩,⟨Z2234,Z6788,Z2234,Z2234⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u106 Z482 106),Z4548,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5448 u91 91),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2493,(R Z6997 u46 46),Z2493,Z2493⟩,Z3527⟩,⟨⟨Z758,(R Z4790 u78 78),Z758,Z758⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R Z4952 u79 79) u91 91),Z1135,Z1135⟩,⟨Z2083,(R (R Z6532 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2974 121),Z7689,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4314 u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1396,Z5232,Z1396,Z1396⟩,⟨(R Z2266 u42 42),(R Z6844 u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3317⟩,⟨⟨(R u4 Z557 4),Z4670,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1672 1),(R Z5498 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z7065 u47 47),Z2560,Z2560⟩,Z3579⟩,⟨⟨(R u65 Z845 65),(R (R Z4812 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1946 u46 46),Z5850,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7349 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4085 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u95 Z1169 95),(R Z4976 u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u106 Z2175 106),(R (R Z6688 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3012 57),(R Z7760 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4362 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6897 u46 46),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3380⟩,⟨⟨Z595,Z4730,Z595,Z595⟩,⟨Z1773,Z5553,Z1773,Z1773⟩,⟨Z2659,(R (R Z7136 u64 64) u128 128),Z2659,Z2659⟩,Z3635⟩,⟨⟨Z926,(R Z4848 u78 78),Z926,Z926⟩,⟨Z1969,Z6054,Z1969,Z1969⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7434,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3914 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R Z4892 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2014,Z6294,Z2014,Z2014⟩,⟨(R u57 Z2922 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z188 1),Z4208,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1279 121),(R Z5024 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u47 47),(R Z6761 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4502,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1510,Z5409,Z1510,Z1510⟩,⟨Z2454,(R (R Z6945 u64 64) u128 128),Z2454,Z2454⟩,Z3451⟩,⟨⟨Z664,(R Z4773 u78 78),Z664,Z664⟩,⟨(R u4 Z1831 4),Z5673,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4002 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1087 22),(R Z4934 u79 79),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2056 u56 56),Z6374,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2942 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4266,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1335,(R Z5056 u79 79),Z1335,Z1335⟩,⟨Z2238,Z6793,Z2238,Z2238⟩,(R Z3207 u128 128)⟩,⟨⟨Z514,Z4604,Z514,Z514⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5461 u91 91),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2502,(R (R Z7021 u64 64) u128 128),Z2502,Z2502⟩,Z3539⟩,⟨⟨Z767,(R Z4796 u78 78),Z767,Z767⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5752,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2748 117),Z7294,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1151 u31 31),(R (R Z4959 u79 79) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6566 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7717 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4324 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1404,Z5252,Z1404,Z1404⟩,⟨(R u106 Z2270 106),(R Z6865 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3337⟩,⟨⟨(R u4 Z564 4),Z4683,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),(R Z5508 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z7079 u47 47),Z2585,Z2585⟩,Z3585⟩,⟨⟨Z864,(R Z4819 u78 78),Z864,Z864⟩,⟨Z1951,Z5861,Z1951,Z1951⟩,⟨(R u117 Z2785 117),(R Z7358 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4104 u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z4993 u79 79),Z1182,Z1182⟩,⟨(R u106 Z2179 106),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z3026 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4374,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1472 u61 61),(R Z5325 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6906,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3386⟩,⟨⟨(R u45 Z609 45),(R (R Z4735 u78 78) u79 79),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R Z2663 u116 116),(R (R Z7166 u64 64) u128 128),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3642⟩,⟨⟨(R Z964 u91 91),(R Z4854 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1974,(R (R Z6100 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u117 Z2846 117),(R Z7450 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3974 u78 78) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R Z4897 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2025,Z6310,Z2025,Z2025⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z208 65),Z4220,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,(R Z5036 u79 79),Z1299,Z1299⟩,⟨Z2222,Z6766,Z2222,Z2222⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨Z452,Z4512,Z452,Z452⟩,⟨(R u22 Z1520 22),(R Z5419 u91 91),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6951,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3465⟩,⟨⟨(R Z676 u46 46),(R Z4779 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1837 4),Z5679,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R Z7253 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4014 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1093 22),(R Z4938 u79 79),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u120 Z2064 120),(R (R Z6445 u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2946,(R (R Z7672 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z301,Z4294,Z301,Z301⟩,⟨Z1339,(R Z5208 u91 91),Z1339,Z1339⟩,⟨Z2242,(R (R Z6805 u64 64) u128 128),Z2242,Z2242⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z543 u91 91),Z4616,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5478 u91 91),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2506 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3548⟩,⟨⟨(R Z784 u32 32),(R (R Z4801 u78 78) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1907 117),Z5805,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z7303 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4064 u79 79) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1156,(R (R Z4964 u79 79) u91 91),Z1156,Z1156⟩,⟨(R u121 Z2125 121),(R Z6646 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4336 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1419 u32 32),Z5282,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2279 106),(R (R Z6877 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3352⟩,⟨⟨(R u68 Z580 68),Z4702,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1734 u42 42),Z5526,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2610 u116 116),(R (R Z7094 u64 64) u128 128),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3593⟩,⟨⟨(R Z911 u86 86),(R Z4824 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1959,Z5954,Z1959,Z1959⟩,⟨(R u53 Z2818 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4115 u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),(R Z4999 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2183 106),(R Z6727 u46 46),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3037 121),(R Z7824 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1479,Z5334,Z1479,Z1479⟩,⟨(R u106 Z2391 106),(R (R Z6916 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3415⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4740 u78 78) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1802,Z5572,Z1802,Z1802⟩,⟨Z2674,Z7177,Z2674,Z2674⟩,Z3651⟩,⟨⟨(R Z969 u91 91),(R Z4869 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1990,(R Z6154 u46 46),Z1990,Z1990⟩,⟨(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R Z7483 u46 46) u47 47),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3986 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z4921 u79 79),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2030,Z6330,Z2030,Z2030⟩,⟨(R u121 Z2933 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4242,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,(R Z5042 u79 79),Z1311,Z1311⟩,⟨Z2228,(R Z6775 u46 46),Z2228,Z2228⟩,Z3158⟩,⟨⟨(R Z466 u42 42),Z4530,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1539 96),(R Z5425 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2485,(R (R Z6981 u64 64) u128 128),Z2485,Z2485⟩,Z3471⟩,⟨⟨Z710,(R (R Z4784 u78 78) u91 91),Z710,Z710⟩,⟨(R u68 Z1853 68),Z5705,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R Z7275 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1100 22),(R Z4947 u79 79),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u120 Z2072 120),(R (R Z6490 u64 64) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2951 57),(R (R Z7682 u46 46) u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4308,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1363 u31 31),Z5224,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2252,Z6829,Z2252,Z2252⟩,(R (R (R Z3237 u31 31) u47 47) u61 61)⟩,⟨⟨(R u4 Z548 4),Z4662,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5492 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3570⟩,⟨⟨Z811,(R (R Z4807 u78 78) u91 91),Z811,Z811⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R u53 (R u22 Z2760 22) 53),(R (R Z7319 u64 64) u128 128),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4068 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,(R Z4970 u79 79),Z1161,Z1161⟩,⟨(R u106 Z2167 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3002 57),(R Z7751 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4350 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1433 96),Z5301,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2284 106),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3359⟩,⟨⟨(R u68 Z587 68),Z4724,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1746 106),Z5531,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2634,(R Z7124 u46 46),Z2634,Z2634⟩,Z3613⟩,⟨⟨(R Z916 u86 86),(R Z4842 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1965,(R (R Z6026 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2822 53),Z7398,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4189,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5005 u79 79),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u106 Z2187 106),Z6733,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3068,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z402 1),Z4414,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u95 Z1487 95),Z5354,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2435,Z6922,Z2435,Z2435⟩,Z3422⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4746 u78 78) u79 79),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1815,Z5579,Z1815,Z1815⟩,⟨Z2690,Z7191,Z2690,Z2690⟩,Z3684⟩,⟨⟨(R u4 Z980 4),(R Z4874 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2003 u47 47),(R Z6226 u116 116),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R u120 (R Z2910 u116 116) 120) u128 128),Z7491,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R Z4887 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2011,Z6273,Z2011,Z2011⟩,⟨(R u57 Z2918 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4199,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R Z5011 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u47 47),Z6748,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3088,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z424 65),Z4490,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨(R (R Z2451 u79 79) u109 109),Z6935,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3430⟩,⟨⟨Z658,(R (R Z4769 u78 78) u91 91),Z658,Z658⟩,⟨(R u4 Z1825 4),Z5660,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z7205,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3994 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4928 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2052,Z6350,Z2052,Z2052⟩,⟨(R u121 Z2938 121),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z258,(R Z4254 u91 91),Z258,Z258⟩,⟨Z1326,(R Z5049 u79 79),Z1326,Z1326⟩,⟨Z2235,(R Z6789 u46 46),Z2235,Z2235⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R Z487 u78 78),Z4550,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u95 Z1594 95),(R Z5451 u91 91),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2495,(R Z6998 u47 47),Z2495,Z2495⟩,Z3531⟩,⟨⟨Z759,(R Z4792 u78 78),Z759,Z759⟩,⟨(R u53 Z1874 53),Z5740,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4043 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R (R Z4954 u79 79) u91 91),Z1141,Z1141⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6556 u46 46),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7690,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z334,(R Z4315 u91 91),Z334,Z334⟩,⟨Z1397,Z5233,Z1397,Z1397⟩,⟨Z2267,(R Z6845 u47 47),Z2267,Z2267⟩,Z3321⟩,⟨⟨(R u4 Z560 4),Z4672,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u1 Z1674 1),(R Z5500 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,(R (R Z7067 u64 64) u128 128),Z2576,Z2576⟩,Z3581⟩,⟨⟨(R u65 Z849 65),(R Z4814 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u46 46),Z5851,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7352 u64 64) u128 128),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4087 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u95 Z1172 95),(R Z4977 u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u106 Z2176 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3013 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4364 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5313 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z6898 u47 47),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3382⟩,⟨⟨Z599,Z4731,Z599,Z599⟩,⟨Z1782,Z5554,Z1782,Z1782⟩,⟨(R Z2660 u116 116),(R (R Z7151 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3637⟩,⟨⟨Z928,(R Z4850 u78 78),Z928,Z928⟩,⟨Z1970,Z6078,Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3915 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z4893 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2018,Z6298,Z2018,Z2018⟩,⟨(R u57 Z2926 57),(R (R Z7556 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4210,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R Z5026 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R (R Z6763 u64 64) u128 128),Z2216,Z2216⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u22 Z1517 22),Z5415,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2472,Z6946,Z2472,Z2472⟩,Z3456⟩,⟨⟨Z666,(R Z4775 u78 78),Z666,Z666⟩,⟨(R u4 Z1833 4),Z5675,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4004 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1088 22),(R Z4935 u79 79),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2058,(R (R Z6398 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u121 Z2943 121),(R Z7649 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4270,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1336,Z5194,Z1336,Z1336⟩,⟨Z2239,Z6795,Z2239,Z2239⟩,(R Z3208 u128 128)⟩,⟨⟨Z515,Z4613,Z515,Z515⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5462 u91 91),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R Z2503 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3540⟩,⟨⟨(R Z779 u32 32),(R Z4797 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5799,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2749 117),Z7296,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4056 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1153 u31 31),(R (R Z4960 u79 79) u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6568 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2979 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4326 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨(R u106 Z2271 106),(R (R Z6868 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3339⟩,⟨⟨(R u4 Z566 4),Z4686,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1706,Z5521,Z1706,Z1706⟩,⟨Z2605,(R (R Z7081 u64 64) u128 128),Z2605,Z2605⟩,Z3586⟩,⟨⟨(R u22 Z869 22),(R Z4820 u78 78),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1952,Z5862,Z1952,Z1952⟩,⟨(R u117 Z2787 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4112 u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u22 Z1183 22),(R Z4995 u79 79),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u106 Z2180 106),Z6715,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3027 121),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4378,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5328,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u106 Z2385 106),Z6907,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3390⟩,⟨⟨(R u45 Z615 45),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1790,Z5569,Z1790,Z1790⟩,⟨Z2665,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2665,Z2665⟩,Z3644⟩,⟨⟨Z966,(R Z4856 u78 78),Z966,Z966⟩,⟨Z1976,Z6106,Z1976,Z1976⟩,⟨(R u117 Z2848 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u78 78) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z4901 u78 78),Z1023,Z1023⟩,⟨Z2026,Z6318,Z2026,Z2026⟩,⟨(R u121 Z2930 121),(R (R (R Z7566 u64 64) u116 116) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4230,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,(R Z5039 u79 79),Z1300,Z1300⟩,⟨Z2224,Z6768,Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z461,Z4518,Z461,Z461⟩,⟨(R u96 Z1527 96),(R Z5420 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2481,Z6952,Z2481,Z2481⟩,Z3467⟩,⟨⟨(R Z677 u46 46),(R Z4781 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1838 4),Z5690,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7254 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1096 22),(R Z4940 u79 79),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u120 Z2066 120),(R (R Z6448 u64 64) u128 128),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2947 57),(R Z7675 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z302,Z4302,Z302,Z302⟩,⟨Z1340,(R Z5210 u91 91),Z1340,Z1340⟩,⟨Z2247,Z6808,Z2247,Z2247⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4618,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1643 96),(R Z5479 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3550⟩,⟨⟨(R u96 Z803 96),(R (R Z4802 u78 78) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1909 117),Z5809,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R Z7304 u47 47),Z2753,Z2753⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4065 u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u95 Z1157 95),(R (R Z4965 u79 79) u91 91),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨(R u106 Z2163 106),(R Z6658 u46 46),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2999,(R (R (R Z7732 u64 64) u116 116) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),(R Z4344 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1420 u32 32),Z5283,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2280 106),(R (R Z6878 u46 46) u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3353⟩,⟨⟨(R u68 Z581 68),Z4704,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1736 u42 42),Z5527,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2611,(R (R Z7106 u64 64) u128 128),Z2611,Z2611⟩,Z3594⟩,⟨⟨(R Z913 u86 86),(R Z4825 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R (R Z7392 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4116 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1216 96),(R Z5000 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2184 106),(R Z6728 u47 47),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3039 121),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4402,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1481,Z5335,Z1481,Z1481⟩,⟨(R (R Z2398 u78 78) u109 109),Z6917,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3417⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4742 u78 78) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1808,Z5574,Z1808,Z1808⟩,⟨Z2675,(R Z7184 u46 46),Z2675,Z2675⟩,Z3671⟩,⟨⟨Z970,(R Z4870 u78 78),Z970,Z970⟩,⟨(R Z1998 u47 47),(R (R Z6168 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z4922 u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2031,(R Z6334 u46 46),Z2031,Z2031⟩,⟨(R u121 Z2934 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4244,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1313,(R Z5044 u79 79),Z1313,Z1313⟩,⟨Z2230,(R (R Z6778 u64 64) u128 128),Z2230,Z2230⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨Z469,Z4536,Z469,Z469⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5428 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2487,Z6982,Z2487,Z2487⟩,Z3472⟩,⟨⟨Z716,(R Z4785 u78 78),Z716,Z716⟩,⟨(R u68 Z1857 68),Z5706,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1101 22),(R Z4949 u79 79),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u120 Z2073 120),(R (R Z6492 u64 64) u128 128),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2953 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4310,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1364 u31 31),Z5226,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2259,(R Z6835 u46 46),Z2259,Z2259⟩,(R u95 Z3256 95)⟩,⟨⟨(R u4 Z551 4),Z4663,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1659,(R Z5494 u91 91),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7053,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3574⟩,⟨⟨Z833,(R (R Z4808 u78 78) u91 91),Z833,Z833⟩,⟨Z1931,Z5840,Z1931,Z1931⟩,⟨(R u53 Z2761 53),Z7322,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4074 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u95 Z1163 95),(R Z4972 u79 79),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u106 Z2169 106),(R Z6674 u46 46),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3003 57),(R (R Z7753 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4352 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1438 96),Z5304,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2285,(R (R (R Z6883 u64 64) u116 116) u128 128),Z2285,Z2285⟩,Z3373⟩,⟨⟨(R u68 Z589 68),Z4726,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1755 106),Z5537,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2635,(R (R Z7127 u64 64) u128 128),Z2635,Z2635⟩,Z3620⟩,⟨⟨Z917,(R Z4843 u78 78),Z917,Z917⟩,⟨Z1966,(R (R Z6028 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7410 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4190,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,(R Z5006 u79 79),Z1235,Z1235⟩,⟨(R u106 Z2188 106),Z6738,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3072,(R (R Z7843 u46 46) u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,Z5357,Z1498,Z1498⟩,⟨Z2444,(R Z6928 u46 46),Z2444,Z2444⟩,Z3424⟩,⟨⟨Z653,(R (R Z4748 u78 78) u79 79),Z653,Z653⟩,⟨Z1816,Z5580,Z1816,Z1816⟩,⟨(R Z2691 u56 56),(R Z7198 u46 46),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3686⟩,⟨⟨(R u4 Z982 4),(R Z4875 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2005,(R (R Z6229 u64 64) u128 128),Z2005,Z2005⟩,⟨(R (R u120 (R Z2911 u116 116) 120) u128 128),Z7494,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28174 ok28174)
