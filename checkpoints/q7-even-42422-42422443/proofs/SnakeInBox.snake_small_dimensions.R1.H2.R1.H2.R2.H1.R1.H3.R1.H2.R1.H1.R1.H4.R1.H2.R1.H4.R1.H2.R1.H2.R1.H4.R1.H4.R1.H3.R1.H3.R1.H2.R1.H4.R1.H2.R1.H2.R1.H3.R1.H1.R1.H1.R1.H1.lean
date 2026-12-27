import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25924 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 1135024762163855446) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 6493974567954688507918) (lf 6107537483) (lf 6107537483)) (lf 1958115)) (node (node (lf 10403029131) (lf 131948912345093) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 1022408384273760268) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226405969936) (lf 720658407778156566) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 974931)) (node (node (lf 3556941843) (lf 837765194913890350) (lf 3556941843) (lf 3556941843)) (node (lf 1098977826827436180) (lf 124805307662368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901705) (lf 7674728328156437577760) (lf 8120901705) (lf 8120901705)) (lf 14020088513050675347516)) (node (node (lf 2214813711) (lf 9298077849736501100602) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 124809469542470) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976446263456) (lf 7969849224932702535736) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211577))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1080983764853358682) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386436) (lf 7969849201842958352398) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7315693645)) (node (node (lf 11611021453) (lf 139654083960944) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 1022425976594284558) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353737) (lf 990896381692985366) (lf 132506252353737) (lf 132506252353737)) (lf 2056371)) (node (node (lf 3825410071) (lf 1080959575597547566) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675349635222) (lf 1022435873675477028) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1558312547386998810) (lf 7010591500505180471332) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3178761)) (node (node (lf 1319057) (lf 1144037463137452090) (lf 1319057) (lf 1319057)) (node (lf 6778560579) (lf 16846094424) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563847118798918) (lf 120960775290940) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 188423) (lf 139649519812615) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 8855473106447699329120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 82473304375316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114734831)) (node (node (lf 3288473613) (lf 8043618180232095678508) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 1022435872601735188) (lf 1482931) (lf 1482931)) (node (lf 1531287650886631492) (lf 87971265249306) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 16980549813)) (node (node (lf 14563942553) (lf 8043699249423435006004) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399027) (lf 1022435874480783408) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353243) (lf 6789194543922755797030) (lf 16980353243) (lf 16980353243)) (lf 3162391)) (node (node (lf 88253503491431971867082756) (lf 981896877006602316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430052551) (lf 7231862344203410636812) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 14899773508) (lf 66528037642343) (lf 66528037642343)) (lf 3359063))) (node (node (node (lf 1646727) (lf 139651667558407) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 138546787582052) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966907023) (lf 122055723286548) (lf 14966907023) (lf 14966907023)) (lf 132507192074417)) (node (node (lf 1812111379) (lf 9298167914032467279916) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1022405086678351898) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 738678303845810208) (lf 122609976533143) (lf 122609976533143)) (lf 13872496543863466164280)) (node (node (lf 10805797013) (lf 1080962874132430900) (lf 10805797013) (lf 10805797013)) (node (lf 1423171021246464044) (lf 118753900298300) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 101166881374256) (lf 53332287299617) (lf 53332287299617)) (lf 3375405)) (node (node (lf 15503515811) (lf 139651667918924) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 127552744914956) (lf 5973352521) (lf 5973352521)) (node (lf 131957033337000) (lf 15571075176) (lf 131957033337000) (lf 131957033337000)) (lf 3490145)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 15637749925) (lf 1080981566367072342) (lf 15637749925) (lf 15637749925)) (node (lf 1679563) (lf 999887087736193038) (lf 1679563) (lf 1679563)) (lf 1859787)) (node (node (lf 11476787339) (lf 9060679780) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1022431474018287628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 999887088273063958) (lf 15101206733) (lf 15101206733)) (lf 679987)) (node (node (lf 12147957909) (lf 1144016571610906670) (lf 12147957909) (lf 12147957909)) (node (lf 12819308695) (lf 124809335013408) (lf 12819308695) (lf 12819308695)) (node (lf 103972048137830297584074776) (lf 7969930276531855818784) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 139105000128732)) (node (node (lf 4228128783) (lf 963872582892437562) (lf 4228128783) (lf 4228128783)) (node (lf 12752126112) (lf 124809335406672) (lf 12752126112) (lf 12752126112)) (node (lf 811043) (lf 114361557975096) (lf 811043) (lf 811043)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 9298194960918998990938) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 7305793436785970806798) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7315497005)) (node (node (lf 1171471) (lf 17046757496) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 124809469083662) (lf 11879686313) (lf 11879686313)) (node (lf 745555) (lf 990906277297782806) (lf 745555) (lf 745555)) (lf 9224480056518695862450)) (node (node (lf 5972893717) (lf 1035923579860729902) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 1022418281623388198) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245066907) (lf 882795691481989156) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 2617548835) (lf 1144040761672384570) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 2056412) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 1802300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375437))) (node (node (node (lf 1237127) (lf 139649654775854) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1080987063925211232) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 6789122476433113088020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1958119)) (node (node (lf 5436219409) (lf 8043699245025388494892) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 1022401787874983958) (lf 1532083) (lf 1532083)) (node (lf 1531287650886516756) (lf 101165404979226) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 8121147479)) (node (node (lf 6107127819) (lf 8855401024664405458996) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550600218) (lf 15235153968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 101166210285606) (lf 16980353229) (lf 16980353229)) (lf 3359007)) (node (node (lf 774711505958748292) (lf 1008918474770874444) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503777987) (lf 7231952416195958210572) (lf 15503777987) (lf 15503777987)) (node (lf 62129454227529) (lf 14765572166) (lf 62129454227529) (lf 62129454227529)) (lf 3277145))) (node (node (node (lf 1646725) (lf 1080981565829988359) (lf 1646725) (lf 1646725)) (node (lf 25841409253391) (lf 1144046262183395430) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074081079438) (lf 990910675210141716) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507057660081)) (node (node (lf 3422773267) (lf 1144040760732860460) (lf 3422773267) (lf 3422773267)) (node (lf 93091568025196665124454420) (lf 1022431474957811738) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 91270202834976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872496542763149099064)) (node (node (lf 14832328853) (lf 1035926878395613236) (lf 14832328853) (lf 14832328853)) (node (lf 1564859) (lf 2056252) (lf 1564859) (lf 1564859)) (node (lf 123710025212121) (lf 7305793455477668479024) (lf 123710025212121) (lf 123710025212121)) (lf 3359023)) (node (node (lf 2751782949) (lf 8486484176279750525014) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 5903633721598635327502) (lf 14027399367) (lf 14027399367)) (lf 893003) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1144052858179518550) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 7969741115451901263886) (lf 1663171) (lf 1663171)) (lf 1663147)) (node (node (lf 7453250302387237781643) (lf 17046757476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 15234859020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 7969741119849947774998) (lf 16174948553) (lf 16174948553)) (lf 2007267)) (node (node (lf 5838659603) (lf 1144031964773924910) (lf 5838659603) (lf 5838659603)) (node (lf 12013854871) (lf 16845635616) (lf 12013854871) (lf 12013854871)) (node (lf 1008925627905540248) (lf 14765260832) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555359906676926)) (node (node (lf 4228046863) (lf 981886980059775034) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 16846028880) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 127555697705016) (lf 59930430971941) (lf 59930430971941)) (lf 3522875))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 33538124898341) (lf 1144046261378089050) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301381) (lf 108861181181966) (lf 121510062301381) (lf 121510062301381)) (lf 16980484301)) (node (node (lf 11745222795) (lf 139654889267324) (lf 11745222795) (lf 11745222795)) (node (lf 16174686377) (lf 1022405086275698708) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 14765178902) (lf 14430134467) (lf 14430134467)) (lf 991349)) (node (node (lf 10268893333) (lf 1144046258425298990) (lf 10268893333) (lf 10268893333)) (node (lf 1515701) (lf 1022435873809694758) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029609626) (lf 104464611000356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260685)) (node (node (lf 11208532131) (lf 1135009369001230394) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 5903597691702104670220) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 990910678028714046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244369))) (node (node (node (lf 204817) (lf 139650057429044) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 139653010096224) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966988999) (lf 999889287162134548) (lf 14966988999) (lf 14966988999)) (lf 1958063)) (node (node (lf 14026940559) (lf 1144026467081486380) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 1022425977131155478) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 999903581216161818) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2089207)) (node (node (lf 12550627475) (lf 8855419039062914973748) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 1022425979412856888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321431) (lf 990906278371524646) (lf 15101321431) (lf 15101321431)) (lf 3359011)) (node (node (lf 1368103) (lf 112158239916108) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 990896381021896716) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 14899871824) (lf 66528037642281) (lf 66528037642281)) (lf 3473755))) (node (node (node (lf 1384601) (lf 139652607549530) (lf 1384601) (lf 1384601)) (node (lf 105015240155307) (lf 1135039055815180400) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 127553281785876) (lf 1712209) (lf 1712209)) (lf 8892402629997261095088)) (node (node (lf 14161191059) (lf 139649520435244) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 124809469181978) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 101165807632416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072827)) (node (node (lf 14832377997) (lf 1144046258827952180) (lf 14832377997) (lf 14832377997)) (node (lf 2089151) (lf 1022435875420307518) (lf 2089151) (lf 2089151)) (node (lf 123710025179297) (lf 108863462883376) (lf 123710025179297) (lf 123710025179297)) (lf 3309873)) (node (node (lf 3288670245) (lf 1008923970986836054) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 999881590177972238) (lf 14564270277) (lf 14564270277)) (lf 811051) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1008926171352268890) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 101164599672846) (lf 14698504331) (lf 14698504331)) (lf 8389533805)) (node (node (lf 9887797121270329483268) (lf 139653412601863) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 1022405085873045518) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 101165136543766) (lf 132505178579145) (lf 132505178579145)) (lf 2023651)) (node (node (lf 963853893275631750) (lf 1008901982096457774) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577257623) (lf 124805576097828) (lf 16577257623) (lf 16577257623)) (node (lf 123159866572952) (lf 6789194542823244169252) (lf 123159866572952) (lf 123159866572952)) (lf 3260675)) (node (node (lf 6509830161) (lf 1144034164602519610) (lf 6509830161) (lf 6509830161)) (node (lf 13624729795) (lf 1044959922616074328) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 13153894460) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567))) (node (node (node (lf 1351813) (lf 17046757381) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 1080987063388242016) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 118756785979406) (lf 130306155323533) (lf 130306155323533)) (lf 7584211047)) (node (node (lf 2214731791) (lf 8043591158634331406380) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 1022418280415428628) (lf 3557187619) (lf 3557187619)) (node (lf 981902380672499858) (lf 7010483408616565243930) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389566517)) (node (node (lf 10805780629) (lf 8043618184630142189620) (lf 10805780629) (lf 10805780629)) (node (lf 1515673) (lf 1022418282294476848) (lf 1515673) (lf 1515673)) (node (lf 139103322218715) (lf 118758262374436) (lf 139103322218715) (lf 139103322218715)) (lf 3227925)) (node (node (lf 1351717) (lf 8486466156383682871372) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 82472767504396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 14765506622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 79791760605869320014184452) (lf 963882479503720524) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 139653412601956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730767) (lf 7010591491709087449108) (lf 16040730767) (lf 16040730767)) (lf 62129454063665)) (node (node (lf 14027071633) (lf 9298140892434703007788) (lf 14027071633) (lf 14027071633)) (node (lf 33538661834773) (lf 124809469149206) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881943) (lf 14765211674) (lf 122610110881943) (lf 122610110881943)) (lf 66528440295513)) (node (node (lf 14698373275) (lf 1008905280631341108) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 15235219512) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587355) (lf 14899527718) (lf 17114587355) (lf 17114587355)) (lf 3162407)) (node (node (lf 10847144904496058220550) (lf 9298194953222417596492) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 114358605185036) (lf 7047028807) (lf 7047028807)) (node (lf 131957033582792) (lf 14899937368) (lf 131957033582792) (lf 131957033582792)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 1135030260326170720) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 1022395190134030348) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 7969687076654419230742) (lf 62127843418129) (lf 62127843418129)) (lf 974965)) (node (node (lf 12013756563) (lf 7527109347266800336942) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 1022407286104293408) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769431) (lf 7969849211738563002400) (lf 66526963769431) (lf 66526963769431)) (lf 2072701)) (node (node (lf 120957017735308) (lf 8265060181606887161914) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114325167) (lf 1044959921273897028) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 14899609648) (lf 123709622460577) (lf 123709622460577)) (lf 3424565)) (node (node (lf 7046832169) (lf 9298167937122211463254) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 7969687072256372719630) (lf 15638143177) (lf 15638143177)) (lf 1941731) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 139652338843734) (lf 15637749927) (lf 15637749927)) (node (lf 5167996939) (lf 7010483402019495477262) (lf 5167996939) (lf 5167996939)) (lf 2056431)) (node (node (lf 11476770955) (lf 131948912345095) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 1022413881831981068) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716473473078722576) (lf 7010483406417541988374) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 974899)) (node (node (lf 3556974613) (lf 8855274920576303972398) (lf 3556974613) (lf 3556974613)) (node (lf 1098979476296204436) (lf 1022425977802244128) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901657) (lf 7969876233336327274528) (lf 8120901657) (lf 8120901657)) (lf 1711436585663037500)) (node (node (lf 4228128795) (lf 1144026468021010490) (lf 4228128795) (lf 4228128795)) (node (lf 104465954111648) (lf 1044959921408114758) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013430876934635680) (lf 990896383974686776) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227961))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 119854821310554) (lf 12550791339) (lf 12550791339)) (node (lf 12248998395249496195084) (lf 990896381156114446) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7315693613)) (node (node (lf 13758505101) (lf 17046634501) (lf 13758505101) (lf 13758505101)) (node (lf 11879702701) (lf 1022431474152505358) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353681) (lf 999903580947726358) (lf 132506252353681) (lf 132506252353681)) (lf 1859795)) (node (node (lf 5972893719) (lf 95665565499438) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287171734) (lf 1044959919126413348) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12765696388194831515674) (lf 8560118002699601379364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211529)) (node (node (lf 1843361) (lf 1080966172667314234) (lf 1843361) (lf 1843361)) (node (lf 6778593349) (lf 15235530972) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798886) (lf 122060286918716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 319495) (lf 139649520558124) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 1035951067651424352) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 7969687075554907602964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974511)) (node (node (lf 5435957261) (lf 8264979109117012951084) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1044959918052671508) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257321074708) (lf 90170288537626) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 16913440948)) (node (node (lf 14564139161) (lf 918833286741590068) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399003) (lf 124809335144496) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218701) (lf 8560081975002093977638) (lf 139103322218701) (lf 139103322218701)) (lf 3227927)) (node (node (lf 99517413499043) (lf 1144034165810479180) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503794375) (lf 7674584201973245181964) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 127556503011396) (lf 66527500755017) (lf 66527500755017)) (lf 3408215))) (node (node (node (lf 1187973) (lf 139651668041804) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 17046634596) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040845455) (lf 9932603412) (lf 16040845455) (lf 16040845455)) (lf 132507191877809)) (node (node (lf 3422724115) (lf 1144037462197927980) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 1022407285701640218) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 7969732118148251156512) (lf 135804653068439) (lf 135804653068439)) (lf 13872496543863466033208)) (node (node (lf 10805797005) (lf 98964100382772) (lf 10805797005) (lf 10805797005)) (node (lf 1423205656064114740) (lf 124809065988156) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 193520556769360) (lf 11811651632) (lf 193520556769360) (lf 193520556769360)) (lf 3440941)) (node (node (lf 15503581351) (lf 1144052857508429900) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 7969660050658608447502) (lf 7047094345) (lf 7047094345)) (lf 909421) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 9298239994716249522262) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 87970459942926) (lf 13758980291) (lf 13758980291)) (lf 1859755)) (node (node (lf 13624270987) (lf 17046470661) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1022435872064864268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 87970996813846) (lf 16174948557) (lf 16174948557)) (lf 111830139851395718072385586)) (node (node (lf 810731505810817156) (lf 1144026467215704110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416508055) (lf 124809469231136) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509769) (lf 114359947362336) (lf 123709622509769) (lf 123709622509769)) (lf 139105000063196)) (node (node (lf 1812127759) (lf 9298122885732774887482) (lf 1812127759) (lf 1812127759)) (node (lf 104465954111648) (lf 124809469624400) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892579) (lf 118759604551736) (lf 1892579) (lf 1892579)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1144040763819868250) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 8560172033800502018062) (lf 114912724082829) (lf 114912724082829)) (lf 16980517101)) (node (node (lf 3154255887) (lf 139654889177093) (lf 3154255887) (lf 3154255887)) (node (lf 11879686289) (lf 1044959917650018318) (lf 11879686289) (lf 11879686289)) (node (lf 679955) (lf 114359276273686) (lf 679955) (lf 679955)) (lf 2007157)) (node (node (lf 3825475609) (lf 1144040760867078190) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 1022421580158320678) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245001371) (lf 122056797028388) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 2885984291) (lf 1080966173204283450) (lf 2885984291) (lf 2885984291)) (node (lf 109964384813188) (lf 1859806) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777063) (lf 1818684) (lf 131407277777063) (lf 131407277777063)) (lf 3457357))) (node (node (node (lf 1368199) (lf 139650056749061) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 9298240000213807661152) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 720657308266528788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040911023)) (node (node (lf 9731956877) (lf 8855355984270085161004) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 1022405086409916438) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 855768595756974106) (lf 1761367) (lf 1761367)) (lf 7986798679)) (node (node (lf 6107389979) (lf 9298122882434240004148) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 16845766704) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1135030266232520908) (lf 11140562982) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211553)) (node (node (lf 810740302977712260) (lf 1144037464345411660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023044291) (lf 101164465455116) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 118761215164496) (lf 62129454227497) (lf 62129454227497)) (lf 3359067))) (node (node (node (lf 1253521) (lf 1080981567373705302) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 1135033558257041510) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065159822) (lf 118757188632596) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132506789224625)) (node (node (lf 10134659219) (lf 1080958476622889004) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1022435873004388378) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 96767761055776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1024123)) (node (node (lf 14832328845) (lf 1144040761269731380) (lf 14832328845) (lf 14832328845)) (node (lf 12819325103) (lf 1022424880303865918) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212113) (lf 8560172052492199690288) (lf 123710025212113) (lf 123710025212113)) (lf 3408175)) (node (node (lf 3288670247) (lf 8855419057754612645974) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 7010438366023221690382) (lf 14564270279) (lf 14564270279)) (lf 892971) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1008926170010091610) (lf 3154485291) (lf 3154485291)) (node (lf 1794251) (lf 91268994875406) (lf 1794251) (lf 1794251)) (lf 9224444023323630321834)) (node (node (lf 1155085) (lf 1080990363466727526) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1022398488803180558) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 91269531746326) (lf 16175079633) (lf 16175079633)) (lf 2007251)) (node (node (lf 10256777027746147745798) (lf 8265123225404600696878) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 1022408385884373028) (lf 12819161239) (lf 12819161239)) (node (lf 123159866687640) (lf 14899478560) (lf 123159866687640) (lf 123159866687640)) (lf 9408965512754617893054)) (node (node (lf 1288063580436086798) (lf 8855419042361449857082) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 13356277955) (lf 124809335472216) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 120959030247484) (lf 57731139018789) (lf 57731139018789)) (lf 3244349))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 139652607443034) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 990906276760911886) (lf 130306155323589) (lf 130306155323589)) (lf 16980484269)) (node (node (lf 783705509597364358) (lf 6641611587432091074604) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686353) (lf 1022407285298987028) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 14899396630) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 10805780631) (lf 139649654652974) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1044959919260631078) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 107763145932836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 11476967587) (lf 139650459959354) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 6493893502061884063756) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 999917877283455038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260753))) (node (node (node (lf 335889) (lf 139650459451397) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 1144052858850607200) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027382927) (lf 90169885884436) (lf 14027382927) (lf 14027382927)) (lf 1974385)) (node (node (lf 11879456909) (lf 9298122878036193493036) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1022431474689376278) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 104463939911706) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577781975)) (node (node (lf 14698111123) (lf 9298140896832749518900) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998013082) (lf 1022431476971077688) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202833862871) (lf 990910676418101286) (lf 140202833862871) (lf 140202833862871)) (lf 3178789)) (node (node (lf 56628003282983) (lf 139651667755084) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528773) (lf 104463000387596) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 127557308317776) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490139))) (node (node (node (lf 1646745) (lf 139652607565914) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 139654083838064) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750395977) (lf 5903651740395191353366) (lf 53331750395977) (lf 53331750395977)) (lf 1085498367919390896)) (node (node (lf 10403111059) (lf 1144052855360946220) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 1044959918455324698) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 855771894291857440) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 14832279693) (lf 139650057306164) (lf 14832279693) (lf 14832279693)) (node (lf 17114325167) (lf 124809469476926) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 114361021104176) (lf 123709890961617) (lf 123709890961617)) (lf 3195187)) (node (node (lf 3825541157) (lf 8486511197877514797142) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 82472901722126) (lf 15638012101) (lf 15638012101)) (lf 614443) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 9298167939321234718810) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 120955809005582) (lf 1679437) (lf 1679437)) (lf 7584194637)) (node (node (lf 11610988683) (lf 139653412872294) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672337) (lf 1022407284896333838) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 855766396733718550) (lf 132506252353741) (lf 132506252353741)) (lf 2023635)) (node (node (lf 1253401) (lf 9298167915131978907694) (lf 1253401) (lf 1253401)) (node (lf 855785096216887446) (lf 1022421580024102948) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1794139) (lf 8560081973902582349860) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 1297089471455625232) (lf 8855446063959214129210) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 14496325720) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 13288128572) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 1613957) (lf 837764092583575559) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 123153356193888) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 14765113358) (lf 121509793800333) (lf 121509793800333)) (lf 7584210991)) (node (node (lf 3288473615) (lf 8264952087519248678956) (lf 3288473615) (lf 3288473615)) (node (lf 3959840803) (lf 124804502355988) (lf 3959840803) (lf 3959840803)) (node (lf 5973368901) (lf 7969714100451206758426) (lf 5973368901) (lf 5973368901)) (lf 958565)) (node (node (lf 12416393365) (lf 8264979113515059462196) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 124806381404208) (lf 12416622761) (lf 12416622761)) (node (lf 15101305051) (lf 14765293604) (lf 15101305051) (lf 15101305051)) (lf 3277077)) (node (node (lf 55528357437477) (lf 963882478497087564) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 84671790792716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 14899724350) (lf 1908841) (lf 1908841)) (lf 3424597))) (node (node (node (lf 1187975) (lf 112156897542151) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 131949449314404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966939847) (lf 101165002326036) (lf 14966939847) (lf 14966939847)) (lf 13577312605488510992464)) (node (node (lf 14027202705) (lf 1144034163662995500) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 1044959918186889238) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 14899429402) (lf 119311441649815) (lf 119311441649815)) (lf 66528440295481)) (node (node (lf 120409073868947) (lf 9298167918430513791028) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860085) (lf 16845832248) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587351) (lf 127554489745446) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 10847144907794660253702) (lf 1144040762880344140) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416069) (lf 118756651761676) (lf 5436416069) (lf 5436416069)) (node (lf 131957033582760) (lf 127557845188696) (lf 131957033582760) (lf 131957033582760)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 139653010202720) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 1022398488668962828) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 990876590483390486) (lf 62128917192777) (lf 62128917192777)) (lf 958547)) (node (node (lf 14161240211) (lf 7896044228741662457902) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 1022408385615937568) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288969) (lf 990896382364074016) (lf 6510288969) (lf 6510288969)) (lf 1711436586065756268)) (node (node (lf 120956615032972) (lf 918836585276473402) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 15235317828) (lf 12819308721) (lf 12819308721)) (node (lf 8302034753247350751392) (lf 127555160834096) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473717)) (node (node (lf 7046897705) (lf 1144037465016500310) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 990876589946519566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2056429) (lf 3359083))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 1035945570093285462) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 7969714093854136991758) (lf 6107521091) (lf 6107521091)) (lf 1958091)) (node (node (lf 13624254603) (lf 131950455947364) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 1022418279878557708) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461164236816) (lf 7969714098252183502870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 811091)) (node (node (lf 10182836929063844724740) (lf 837765196256067630) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 1022431475360464928) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769417) (lf 107762877497376) (lf 66526963769417) (lf 66526963769417)) (lf 1139548161054703836)) (node (node (lf 2214780943) (lf 8265105217603160948794) (lf 2214780943) (lf 2214780943)) (node (lf 12752191664) (lf 15235334214) (lf 12752191664) (lf 12752191664)) (node (lf 827491) (lf 104465953177656) (lf 827491) (lf 827491)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 139652607279194) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 999903580410855438) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389501005)) (node (node (lf 13758734477) (lf 17046741112) (lf 13758734477) (lf 13758734477)) (node (lf 132503030849709) (lf 1022435872199081998) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 104463671476246) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859763)) (node (node (lf 2214797333) (lf 139649654489134) (lf 2214797333) (lf 2214797333)) (node (lf 1107989973884518550) (lf 15235055652) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610379350227) (lf 101166076067876) (lf 122610379350227) (lf 122610379350227)) (lf 3227913)) (node (node (lf 15100813465) (lf 102262635266106) (lf 15100813465) (lf 15100813465)) (node (lf 6778626117) (lf 1802339) (lf 6778626117) (lf 6778626117)) (node (lf 108202919607636519910162470) (lf 14496235580) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3293511))) (node (node (node (lf 581639) (lf 139649654046725) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9298194964217533874272) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 84672327663636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175194287)) (node (node (lf 3288604689) (lf 837764096744439852) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 15234924564) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650886631444) (lf 91269800181786) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 2023543)) (node (node (lf 1269787) (lf 8855355988668131672116) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 124809469362224) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 96768163708966) (lf 15101305037) (lf 15101305037)) (lf 3277079)) (node (node (lf 99517413531813) (lf 8486511192379956658252) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 90169349013516) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 990906280519008326) (lf 66527500754985) (lf 66527500754985)) (lf 3424599))) (node (node (node (lf 1253509) (lf 117656804687958) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 139654889177188) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159878) (lf 7969849205141493235732) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 132507057856721)) (node (node (lf 5570207763) (lf 1080958476085919788) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 1022408385213284378) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 90170691190816) (lf 135804116066455) (lf 135804116066455)) (lf 113643491687329514818043960)) (node (node (lf 14832378011) (lf 139650057142324) (lf 14832378011) (lf 14832378011)) (node (lf 1564735) (lf 127558583386172) (lf 1564735) (lf 1564735)) (node (lf 193520556769312) (lf 990896383437815856) (lf 193520556769312) (lf 193520556769312)) (lf 3457325)) (node (node (lf 8486285992611741450374) (lf 8265123247394833252438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 81373390077966) (lf 7047159881) (lf 7047159881)) (lf 893027) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 1144046261109653590) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 7969732108252646506510) (lf 14698520779) (lf 14698520779)) (lf 2056395)) (node (node (lf 11476885643) (lf 17046741092) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 124809469067276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 7969732112650693017622) (lf 14027432081) (lf 14027432081)) (lf 2023669)) (node (node (lf 1237015) (lf 8855401021365870575662) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 1044959918857977888) (lf 16577405079) (lf 16577405079)) (node (lf 123709622509721) (lf 118757993938976) (lf 123709622509721) (lf 123709622509721)) (lf 1148555360443678942)) (node (node (lf 4228079639) (lf 1144031965579231290) (lf 4228079639) (lf 4228079639)) (node (lf 12349472928) (lf 1044959922079203408) (lf 12349472928) (lf 12349472928)) (node (lf 1859779) (lf 14765457464) (lf 1859779) (lf 1859779)) (lf 3473723))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 1080983765390327898) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 107761669537806) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933)) (node (node (lf 3154239499) (lf 139654889250940) (lf 3154239499) (lf 3154239499)) (node (lf 16174686381) (lf 15234875406) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 990910675344359446) (lf 6107619411) (lf 6107619411)) (lf 8389599349)) (node (node (lf 5972959257) (lf 1080959576134516782) (lf 5972959257) (lf 5972959257)) (node (lf 1405189058262794264) (lf 1022425978204897318) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956933029675210) (lf 11006345252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 3422855203) (lf 9298239979323086733370) (lf 3422855203) (lf 3422855203)) (node (lf 112163408068740) (lf 2056414) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608413863) (lf 15570108476) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 1630343) (lf 139650057412660) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 1144046261780742240) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989003) (lf 87970862596116) (lf 14966989003) (lf 14966989003)) (lf 2089199)) (node (node (lf 10805715087) (lf 918828890037256236) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 1022407285433204758) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 10335256602) (lf 48934106488855) (lf 48934106488855)) (lf 17114783975)) (node (node (lf 50031738707987) (lf 1144031965176578100) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 124806918275128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195735) (lf 104464745218086) (lf 123710025195735) (lf 123710025195735)) (lf 3244321)) (node (node (lf 810742502000967812) (lf 1035940071327170636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 855760899175579660) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738633) (lf 122060556337232) (lf 66527500738633) (lf 66527500738633)) (lf 3391835))) (node (node (node (lf 1384593) (lf 139652338728967) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 139653412749414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065127054) (lf 14765162516) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1085498367919587536)) (node (node (lf 10403094675) (lf 1144046258291081260) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 124809334964250) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 828750296393383968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007707)) (node (node (lf 10805747853) (lf 1080962874669400116) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 1022431477373730878) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 107763951239216) (lf 123710025212065) (lf 123710025212065)) (lf 3457327)) (node (node (lf 3825541159) (lf 9298140915524447191126) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 7305586271203111387150) (lf 15638012103) (lf 15638012103)) (lf 909387) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 8486511200076538052698) (lf 3959791659) (lf 3959791659)) (node (lf 1663115) (lf 96766553096206) (lf 1663115) (lf 1663115)) (lf 1941613)) (node (node (lf 9887652990688889487364) (lf 139653412601861) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365801) (lf 1022399588314824718) (lf 26941189365801) (lf 26941189365801)) (node (lf 16174948497) (lf 96767089967126) (lf 16174948497) (lf 16174948497)) (lf 2007219)) (node (node (lf 14429659287) (lf 1144034163797213230) (lf 14429659287) (lf 14429659287)) (node (lf 16577454247) (lf 1022413883442593828) (lf 16577454247) (lf 16577454247)) (node (lf 119311374549144) (lf 127554087092256) (lf 119311374549144) (lf 119311374549144)) (lf 3162371)) (node (node (lf 1318945) (lf 981886981401952314) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 122060287008856) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 12751192124) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309885))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 1144052858447954010) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 114358739402766) (lf 114912724033677) (lf 114912724033677)) (lf 15906480301)) (node (node (lf 1187857) (lf 1144009974406823980) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1022408384810631188) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569923) (lf 127553416003606) (lf 14698569923) (lf 14698569923)) (lf 8389566565)) (node (node (lf 12416393367) (lf 1144052855495163950) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 15235072038) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 108862657576996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773)) (node (node (lf 12013838499) (lf 1144052856300470330) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 78074720927756) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 118760007204926) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342673))) (node (node (node (lf 598033) (lf 139650460065850) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 1080990361923141732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845521) (lf 91269397528596) (lf 16040845521) (lf 16040845521)) (lf 62129856913489)) (node (node (lf 14026940557) (lf 1144031964639707180) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579221) (lf 1022435872735952918) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 114359544709146) (lf 119311441748119) (lf 119311441748119)) (lf 2023655)) (node (node (lf 12550627467) (lf 1144034164199866420) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 1022435875017654328) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114603743) (lf 118758396592166) (lf 17114603743) (lf 17114603743)) (lf 3195173)) (node (node (lf 56628003266595) (lf 8855473095452583051340) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416071) (lf 7969876222341210996748) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 122060556402776) (lf 132506789404873) (lf 132506789404873)) (lf 3539291))) (node (node (node (lf 1646761) (lf 123154228772960) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 1144052859924349040) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 693636810013884438) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367650955440)) (node (node (lf 12013723795) (lf 6862999539014284247086) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 15234973722) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 120957016965152) (lf 6510288983) (lf 6510288983)) (lf 2056411)) (node (node (lf 87971266199692) (lf 1144052855897817140) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325179) (lf 1044959920871243838) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 118759067680816) (lf 123709890961569) (lf 123709890961569)) (lf 3277107)) (node (node (lf 7046766629) (lf 8855446079352376918102) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 5903651735997144842254) (lf 14564335817) (lf 14564335817)) (lf 109412288176133264657432618) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 1144037465284935770) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 9529950222) (lf 42336231399437) (lf 42336231399437)) (lf 7584194605)) (node (node (lf 13758472331) (lf 139654083944560) (lf 13758472331) (lf 13758472331)) (node (lf 11215841098488869093392) (lf 1022408384407977998) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 10066821142) (lf 123709085556881) (lf 123709085556881)) (lf 2023603)) (node (node (lf 1677910037) (lf 1144037462332145710) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 1022424878559035428) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1558312547387064394) (lf 96768029491236) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3514795)) (node (node (lf 1319065) (lf 1008908579166224442) (lf 1319065) (lf 1319065)) (node (lf 8338874188302428700867) (lf 15235481688) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127207) (lf 120960238354492) (lf 65427989127207) (lf 65427989127207)) (lf 3342661))) (node (node (node (lf 1105927) (lf 139649519812613) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1135030259721994336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 14899331086) (lf 130305886822541) (lf 130305886822541)) (lf 7449927727)) (node (node (lf 5435957263) (lf 1144013272941756460) (lf 5435957263) (lf 5435957263)) (node (lf 3959840787) (lf 1022421578950361108) (lf 3959840787) (lf 3959840787)) (node (lf 5973368853) (lf 990879889286758426) (lf 5973368853) (lf 5973368853)) (lf 7852564533)) (node (node (lf 14563877013) (lf 837768493448773684) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 1022424879364341808) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766861) (lf 14899511332) (lf 139103053766861) (lf 139103053766861)) (lf 3293461)) (node (node (lf 55528894308389) (lf 9298122895628379537484) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504451858438) (lf 6493974566855176880140) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454243941) (lf 108864805060676) (lf 62129454243941) (lf 62129454243941)) (lf 3473749))) (node (node (node (lf 1253511) (lf 139651667558405) (lf 1253511) (lf 1253511)) (node (lf 1062946280693858444) (lf 1135039055815114852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966939791) (lf 855765297222090772) (lf 14966939791) (lf 14966939791)) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 8855446056262632734764) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 15234940950) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 127553684439066) (lf 122609976631447) (lf 122609976631447)) (lf 66527500640313)) (node (node (lf 120409073868939) (lf 1144037462734798900) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 124807723647036) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621479638) (lf 7969822198936891752496) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227943)) (node (node (lf 15503532199) (lf 1080976068808933452) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 14765096972) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110232232) (lf 1818844) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 139653010219104) (lf 2885787659) (lf 2885787659)) (node (lf 131404458762415) (lf 1022405085738827788) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192721) (lf 999883789738131478) (lf 62128917192721) (lf 62128917192721)) (lf 958515)) (node (node (lf 7748434236364146507923) (lf 8043618181331607306286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 1022413883174158368) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120967257) (lf 999903581618815008) (lf 8120967257) (lf 8120967257)) (lf 14020088513050675347516)) (node (node (lf 120957017686156) (lf 8855355991966666555450) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819308705) (lf 1022431477910601798) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976714764448) (lf 855785088431390776) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522869)) (node (node (lf 11342766245) (lf 1035945568885309526) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 999883789201260558) (lf 1663051) (lf 1663051)) (lf 1941707) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 1144040763551432790) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 990879888481452046) (lf 6107521035) (lf 6107521035)) (lf 1958059)) (node (node (lf 10403045515) (lf 8053882887) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 124803965485068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 990879889018322966) (lf 14027432137) (lf 14027432137)) (lf 811059)) (node (node (lf 12147925139) (lf 9297996778346138517550) (lf 12147925139) (lf 12147925139)) (node (lf 12819308711) (lf 1022435873407041568) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769369) (lf 108862389141536) (lf 66526963769369) (lf 66526963769369)) (lf 139105000128748)) (node (node (lf 4228128791) (lf 8855401027962940342330) (lf 4228128791) (lf 4228128791)) (node (lf 12752191648) (lf 1022435876628267088) (lf 12752191648) (lf 12752191648)) (node (lf 843875) (lf 108863999754296) (lf 843875) (lf 843875)) (lf 3309881))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 1035947769116541018) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 104463134605326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389500973)) (node (node (lf 7527046280383705464964) (lf 17046634503) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 124809334865934) (lf 16174686383) (lf 16174686383)) (node (lf 712787) (lf 107762206408726) (lf 712787) (lf 712787)) (lf 1728691)) (node (node (lf 3825410069) (lf 8855473078959908634670) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1022413883576811558) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 855774093315112996) (lf 122610379350171) (lf 122610379350171)) (lf 3260681)) (node (node (lf 1335331) (lf 139650459795514) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 1859804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 14899970108) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342663))) (node (node (node (lf 1171591) (lf 139649654759470) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 1144040764222521440) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 6051252713483388846100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718439)) (node (node (lf 5436088337) (lf 1144016571476688940) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 16845537300) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650483863572) (lf 96767358402586) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 8121147495)) (node (node (lf 6107127827) (lf 1144026467618357300) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 1044959919931719728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 8560118003799113007142) (lf 16980386013) (lf 16980386013)) (lf 3326231)) (node (node (lf 6641602578041397330052) (lf 8855446073854818779212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036163) (lf 96766418878476) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642341) (lf 118760544075846) (lf 66528037642341) (lf 66528037642341)) (lf 3490135))) (node (node (node (lf 1384581) (lf 1035945571099918422) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 9298240003512342544486) (lf 34637904994319) (lf 34637904994319)) (node (lf 999913480043151502) (lf 104463537258516) (lf 999913480043151502) (lf 999913480043151502)) (lf 132507057856689)) (node (node (lf 1812127763) (lf 139649520271404) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 124804905009178) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 7969741125347505913888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13872496543862660726840)) (node (node (lf 10403094669) (lf 8855473082258443518004) (lf 10403094669) (lf 10403094669)) (node (lf 4228341807) (lf 1859644) (lf 4228341807) (lf 4228341807)) (node (lf 193520556703776) (lf 104465416306736) (lf 193520556703776) (lf 193520556703776)) (lf 3522861)) (node (node (lf 1384489) (lf 981902373222563926) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 5682272792713718054926) (lf 13490512069) (lf 13490512069)) (lf 1007725) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 139652339007574) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 90169483231246) (lf 13758980235) (lf 13758980235)) (lf 2056363)) (node (node (lf 13624369291) (lf 17046470663) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1044959917515800588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206729) (lf 90170020102166) (lf 15101206729) (lf 15101206729)) (lf 2056437)) (node (node (lf 5838675991) (lf 963865985822670894) (lf 5838675991) (lf 5838675991)) (node (lf 12819259543) (lf 15235022880) (lf 12819259543) (lf 12819259543)) (node (lf 123159866687688) (lf 122060555943968) (lf 123159866687688) (lf 123159866687688)) (lf 1148555360443678910)) (node (node (lf 4228079631) (lf 8265123232001670463546) (lf 4228079631) (lf 4228079631)) (node (lf 1597507) (lf 15235416144) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 14899675192) (lf 1859747) (lf 1859747)) (lf 3506491))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 26941055131661) (lf 9298239996915272777818) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 8560181040999756775438) (lf 121509793849485) (lf 121509793849485)) (lf 16175177901)) (node (node (lf 9961448974183116652550) (lf 139654889177095) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833297) (lf 16845488142) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 118757322850326) (lf 14698602707) (lf 14698602707)) (lf 8121131109)) (node (node (lf 5973155865) (lf 9298239972726016966702) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 1022431475763118118) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675162) (lf 990896382632509476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 1144046259230605370) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 112163609419908) (lf 15571116136) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407143297191) (lf 114361960628286) (lf 131407143297191) (lf 131407143297191)) (lf 3211601))) (node (node (node (lf 335877) (lf 139650056749063) (lf 335877) (lf 335877)) (node (lf 130304007577741) (lf 1135030259722158176) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415695) (lf 7010501419716539875348) (lf 14027415695) (lf 14027415695)) (lf 17114718383)) (node (node (lf 11879456911) (lf 9298077842039919706156) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 1022408384944848918) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 7969849208440028119066) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17114783959)) (node (node (lf 50031738707979) (lf 8265123228703135580212) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998078634) (lf 1022424879901212728) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321435) (lf 107763280150566) (lf 15101321435) (lf 15101321435)) (lf 3277089)) (node (node (lf 810742502202318980) (lf 1080976068271964236) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 9395732492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 14765654096) (lf 66527500738601) (lf 66527500738601)) (lf 3440987))) (node (node (node (lf 1646737) (lf 139652339130454) (lf 1646737) (lf 1646737)) (node (lf 91277957880799342247591950) (lf 1144052859253260390) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978770662473870) (lf 14899380244) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1085498367919587504)) (node (node (lf 12013707411) (lf 1135001672419835948) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 138003474497562) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 7969822190140798730272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007675)) (node (node (lf 14832378005) (lf 9298239976024551850036) (lf 14832378005) (lf 14832378005)) (node (lf 1564847) (lf 972881979761164350) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 8560181059691454447664) (lf 123710025179345) (lf 123710025179345)) (lf 3211569)) (node (node (lf 7046766631) (lf 1144034166481567830) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 990874390923231246) (lf 14027399365) (lf 14027399365)) (lf 811083) (lf 3539301)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 8855446081551400173658) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 7969822180245194080270) (lf 14698504387) (lf 14698504387)) (lf 7584194661)) (node (node (lf 9887797105876965343236) (lf 139653412855910) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189365777) (lf 1022401787338113038) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556937) (lf 7969822184643240591382) (lf 123709085556937) (lf 123709085556937)) (lf 2056439)) (node (node (lf 14429642899) (lf 8855446057362144362542) (lf 14429642899) (lf 14429642899)) (node (lf 16577454231) (lf 1022418281489170468) (lf 16577454231) (lf 16577454231)) (node (lf 1008925627905540248) (lf 91270471270436) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227907)) (node (node (lf 6509830169) (lf 9298140900131284402234) (lf 6509830169) (lf 6509830169)) (node (lf 14161584323) (lf 124809469689944) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 120959432949820) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 1035951066443448416) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 990910674807488526) (lf 121510062301325) (lf 121510062301325)) (lf 1957999)) (node (node (lf 1140973581) (lf 7896017206044386557996) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 1022413882368851988) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 720660606801412122) (lf 14698569875) (lf 14698569875)) (lf 1024117)) (node (node (lf 14563877015) (lf 7896044232040197341236) (lf 14563877015) (lf 14563877015)) (node (lf 1515689) (lf 16845684774) (lf 1515689) (lf 1515689)) (node (lf 123709890977997) (lf 990910676283883556) (lf 123709890977997) (lf 123709890977997)) (lf 3195157)) (node (node (lf 8338730055520019054755) (lf 8043744298613848326220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664485213765386246) (lf 666609714691473420) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076843046387410583718) (lf 1044956072580546622) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375445))) (node (node (node (lf 335897) (lf 139650459451399) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 1135033558256894052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988943) (lf 96766955749396) (lf 14966988943) (lf 14966988943)) (lf 62129856913457)) (node (node (lf 11879587985) (lf 981879284820557868) (lf 11879587985) (lf 11879587985)) (node (lf 33538661834789) (lf 124809334931478) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610110881991) (lf 118757591285786) (lf 122610110881991) (lf 122610110881991)) (lf 2023639)) (node (node (lf 14698111115) (lf 8855446060660679245876) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 1044959920468590648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 14765309990) (lf 14967070935) (lf 14967070935)) (lf 3260709)) (node (node (lf 10846892702916925472774) (lf 1035940072535146572) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 8560172032700990390284) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 14765719640) (lf 132506789404841) (lf 132506789404841)) (lf 3318163))) (node (node (node (lf 7379454317793767374980) (lf 123154362990688) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 139654889177208) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 7010456384819777716246) (lf 62128917192781) (lf 62128917192781)) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 1144013273075974190) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 16845586458) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901719) (lf 10737909792) (lf 8120901719) (lf 8120901719)) (lf 2056379)) (node (node (lf 120957017735316) (lf 8043699252721969889338) (lf 120957017735316) (lf 120957017735316)) (node (lf 140200551866543) (lf 1022431477776384068) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890896033) (lf 14765391920) (lf 123709890896033) (lf 123709890896033)) (lf 3375413)) (node (node (lf 3825606697) (lf 1008923972329013334) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 7010456380421731205134) (lf 15638077641) (lf 15638077641)) (lf 1958125) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1035947767908565082) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 7674701296663068655630) (lf 44535388872717) (lf 44535388872717)) (lf 8389501029)) (node (node (lf 112711552835723) (lf 139654083772423) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 1022413881966198798) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 7969849206241004863510) (lf 132505178579089) (lf 132505178579089)) (lf 2056403)) (node (node (lf 2214797335) (lf 1035923578652753966) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270038) (lf 1022431475628900388) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1558312547387064346) (lf 828752495416639524) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3383707)) (node (node (lf 15100813465) (lf 9298167921729048674362) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 14496522328) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 13959299132) (lf 57731273252903) (lf 57731273252903)) (lf 3162439))) (node (node (node (lf 122887) (lf 139649520541740) (lf 122887) (lf 122887)) (node (lf 90673421184014633310388236) (lf 139653009932384) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629901) (lf 127552879132686) (lf 130306960629901) (lf 130306960629901)) (lf 16175194343)) (node (node (lf 2214731789) (lf 7896044227642150830124) (lf 2214731789) (lf 2214731789)) (node (lf 11289668610479358230546) (lf 1022431474555158548) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5973254165) (lf 999887088541499418) (lf 5973254165) (lf 5973254165)) (lf 958517)) (node (node (lf 12416458905) (lf 1144016572013559860) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 1022431476434206768) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 127554355527716) (lf 14832853197) (lf 14832853197)) (lf 3326229)) (node (node (lf 55528894341157) (lf 1144031966787190860) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497987) (lf 87970325725196) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755045) (lf 14765555780) (lf 66527500755045) (lf 66527500755045)) (lf 3490133))) (node (node (node (lf 1384583) (lf 139651668025420) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 139654083772516) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 120956211658772) (lf 16040845511) (lf 16040845511)) (lf 13577312605488510795824)) (node (node (lf 1543675923) (lf 1008900882584829996) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 16845553686) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 6789140497428692369440) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164312)) (node (node (lf 981886983751221386) (lf 1035926877187637300) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570810925) (lf 124808529051708) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 8560118009296671146032) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 11745419427) (lf 1144046260438564940) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 14899314700) (lf 7047028805) (lf 7047028805)) (node (lf 128108541313192) (lf 15571058792) (lf 128108541313192) (lf 128108541313192)) (lf 3473761))) (node (node (node (lf 9597722763) (lf 126452897726564) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 1022407284762116108) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396644407632368042000) (lf 84672461881366) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 974947)) (node (node (lf 1220629) (lf 8264979110216524578862) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1022418281220735008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 104464342564896) (lf 6510288921) (lf 6510288921)) (lf 1711436586065756220)) (node (node (lf 2214813719) (lf 918836586618650682) (lf 2214813719) (lf 2214813719)) (node (lf 12819243169) (lf 1022435875957178438) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714698912) (lf 12348522552) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178809)) (node (node (lf 11879653543) (lf 117655798054998) (lf 11879653543) (lf 11879653543)) (node (lf 5167996995) (lf 84671925010446) (lf 5167996995) (lf 5167996995)) (lf 1941675) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p25924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38663798e1883cb012c0f243cf809a0f3a387c6f30e1d1c36379870c8e271bcc38945db8de6176a0e4c039039114c637a85308a5f1bd429743578dee0d5a29ac6f50a6914b637a852c8a671bd429947098de21c220dbc58f036d0e762c6839c8b73162c2dc411980920462059c0470165029e01a80a6821700dc08545b78b1616da2dac58b0b6916ce2c585b28b63162c2d841c78072071a0e7c039039d072e01c81ca839b00e40e643a980760ea21d6c03b07590eae01d83aa875f00ec1d743518dee0d421a9c6f706a50d5637b83549bf31bac6fc470b8de21c2a383c6f10e0d1c1637887049dd71bac7754e8d8dd63a32745c6f51d15396e0258e5a9dfb08e411a8bc48e2b1c540084efb87aa120a77cc0b30112022c3094ef780b204143968722998b3314674818118253bd63058229044e1aa4779c4b1096600aa778ccf71b3e15846d24eef8c1618240488e4e9ddb05f40bb8081014d3bae37686ef132d3ba631181bf04793a363768a34855f0abc7464d4d984e09946a64ee78c8610242354ee58092012c1924cbd997a321c0c58c069d6b190c24586729d1b190c75a471f8dd61c7a415ce8d10553b8e0938e349ce31ad430f86eb1ce13b8635a861f0dfb1bac37e4edf8ef61d9640587649dbb34b463182e11afd1bfe37586fe9bef085c6fb4edb8c86124c33947898a4e057a38fc71f0f113b66156825c9daf0b943f5c7eb10161dea76ac7e9103e1d8a769c6070ce5385670a868a9da315442c04769906e1da2767c1e916653afe75f80588133016475f80989d9b19043874ecb8c86124c3364ec98c7e16ca71dce3b08413b1e32282a70cdd3b1640587ea8e4b205c39280588907120c758ceb100b13ace02c8eb30381203e3f4881f105d1dbe09a807684eb09d40f24741904a1d0239bc82d101e1a2a396c8270e6d0a86396876f0541230e1ad88c29d8722f41ad88c69d83016404a8ebf9d721c8a75ec74d0335128e25180769d771af4408c81f10221a2a399c8250e653ae6413872c9d6f050406b80769d6b12543394eb380061c8a758c725102e1ec2757c88d112201da756c0d100ed3aae0a180769d530acc15880769d4f08541ae83489d4b37b435b85e90df53a8e192831d01e604d408c4ea19d1614cc30984b7096a087c10d802a8f231e443cc87d49c1f1bcc36686470e1d1f2e70787ca869f0d3c38747c5903e1f1274fc0db00ed3a763cc87909d370a8c14647f790161fda74bce9712e53a6627a8dd89d2f17ec2fb86d106e21c3a74ac7db0ac93a4e70888289d231004747c6ef02961482746c82d0fb53a2e30486a30a653a2620986129ca71bdc11182c91ca53a1e31587069d0b122c2344e838812110272cc3f300ed37a637b8de706aa37a416782d11cb1382e37b87090e161a5470547278e4e01626f3c6f70c22089c1148de69d031d343c1c8170f051e1e3eb87869cff12b42684e7d8b5a177a73dc62d0cd90d3e34e834e9cf3191433947fd8ffa17d273bc62f1ceb104c7314e738a721c24349852c9caf1bdc35382cf05a2395c29a471b8e3620aa38fc71f1ce320a437e4e6f8dee088c1b583529cdb088c3094e6b880237b2734c635014a0962733c8370f95383637b815d0832383437b822902ba0d52732c3cd1bc51c4632087108fc30da437b82c906a11c7638e87e08a2713d4268450f85260e0a277c50f00e6144a274c4ef0d3613a2731c6430c25398620a8411005516a62c385a89cbf162c32483cd0da616e272ec6250e071adc3814e5b8b16163c0f241a5834a0ce41c347fb8e3e1fec2fa47d38e3a1f4a3e6c82d0f99396620c8e57882e00aa72ac40f081600aa729c36b069d39462de85a29c9f16342c7802a8f57202c3d54e4d8a8618c43854e4b8cba3926415882d1009388e31a8e229c7f0b2471f47f5903e1fd2723c21704d93916109829904d9390e3038603069d39062fa87d110161ff271fc6070c060da41a74e3d814a096a212c51d084a38ee3e588370f5138e63e5883710511db6405876c9c6f03ac0854e35865a01643c2872790021c9a719c2cd0d5203dc18f45ab809616ac13c81e4860700e40fe81b103950be617c8695060503be07880ef0d51013e029804f00f60252718c2c3069d38be36b81189c5b0b0418f4de38daa378a715c037027601da2d7c58b0b5e184a714c1b10391389e025821904360792712c1ff03fa0952711c6f7043a184a710c6490812184a70fc52b0c25387610c86351c371034309476f904e1dba3aac04d07da01da005c37b19d5000e41387548003002c001800100b20edc390879f904a1e7a24bc49700ed1c0637587890f1e1c7c38e88290fa6147c290867b0bd21c0270cc64f06e61c3a70bc3f700ed17962f285eb0d160d1470ac811103e1e2a709c06b0a21384641b87889c1f20dc3ec4e0d8d4e14d26f2cde50a6937d62c286bd0c4637d2705c5ff069d38263e584a9074a1c7c3db84c09c0f13d42b14e058dae1aa2701c6f5081a14ca700c14b069937fe0ce81c500ed37f637a84af0aae104c2964dfb8dea12bc2ab84130a6937e635c862706be1bf26fbc2b7068937d60df85989be70b246f8c6f7069d37be0a582170a3e1a241a64ded8dda12a428e4deb8dda052c1a44de98a661a9c1aa4de78a66379625a84b70055378e2c5864b03c616e22edc6d10e2517662ec80750bb5) (q (ReplayFast.packedGroup 6 0x28c280bc6490c2540561ce802aa027062c60150118e3a1592807c6ad0dfd3c9e35b8f26a01b0b247cc500b89ea1592804c6211f9d401e398873aa00b100421350039dea37c2800c0f302313fde10b8dea9fe33f6c7f885471fed3ffe31987069fef15247fb4ffd85920da46f84ffb8c921b4c1e685b09ff306fc35e85969fef29344ef8a5f09521aec7a084fd14e53fc67ed8ff11fee26bc0a58fd09fef0b241b48ff586a23fce0a28fd09fe33f6c3e9883314ea1adc37d861f14bd3fbe1ad87fe9fdb0da47f5c331070d0d3e1b68fa3069e1c1a7f4c6d11c313f9e36388109fcb1b04383480186ce085c4004fe386ce085c3ea8e9d10013f860bf8e7e9fbf086412c4fdd832a0e0a7edc6d11fb30dc47d54fd782960d2a3f3c1b10fcd3f563688faa9fa706fc1724e4386ea0b243688e429197189446548e58c3e189c4724fd18952147a7e7c3a50b313f3632685da9f9712242048f7b8c923dea7e4c07f00553f1e31386fa9f730dac7dc4fc585460e227e1c4f709a13f0627b84c09f7f189479448cb8c4e232a7dec2c306a13eee2f985209f73088c7184fb78d721bfa7dac0a50c6a3ece10c82a304b1327e0bf8183193d3ec639588289f5f1a143f44fad80ea01c428c4fab8c9a1c3a289c4a70a253ea63568f109f4f184412c4fa58e020d1a1a7c5f70bfe0d3a7d1c68d0d2a390e721870e9f4319343894f9f80d612927cec2c305f93e6e209852c9f330db41a84f4b894e3d2a7cbc72d0e4138367068e5706a13e5603585189f271adc7888e391cd53e462068f749f1f05647c34f8d842a0adc1a54f8b894e13027c4c21d1be13e1e206853f0a650b563da87bb1022131416a86e29d633ac42404f858e361bea7c1c61f0d6a1bea7c0c0a508913dfe10e8e309efb070c12a4efb881a3bea7bdc3cd08c93de636686470e193dde1b58f229eeb18d405284469ee71afc4084f71874a188435d84a709821ef43db8ec50f6616542678f6f8b760ec42d84f6d8fa6147a7b5c5bb09e61b7a7b4c64b0b613d9e0da81c69ecb05646f44f638f7e20ca7b0c62109ea1aec2538f5f874a130421087ab0f793c7635784ad09ee3d022a1c5431e393d7632386cd07d60fe42d84f5b8c8e1b347acc5b90b623d5e10185e09eab05fc6524f5381e638ba7a8c4bf18dd3d3e0d185809e9b1adc7884f4b89ee133a7a4c81308d13d1e3e088189e8b0fe46e34f439a1a341c2668c8a9e830e9471e4f3f810e02ca79ec71b10353cee0a185189e731abc2df86e09e6f08741aa4f3589ea3a5678f8e949e671ab427e8f1f10361b8a798c7710e453cbe79485209e5b345468686dd19e10a7e3918771053d3cae2df88378c4220da71ece3d1cd520b64168de09e5338e437e4f278c4e1bf2792c5450b053c8e1118df09e4314fc2204f1f8f9a1c6c405474182261d0438c4f1d8c621c1278dc7cb0ac93c6629f8dd69e2f165478ac4c11e271efc3f64f118c4a1bea787c6cf1c313b662098ed89e1b1ab4785c6251e0638e437d4f09882614e42964f0789fa158a782c5490c621c2a781c4ad0802147277dc5370a593be632685550e193b6629d852c9d4f0b542624ea59816061c5f94ea38d9e156c4134ea1840a073a739c20d0bb9391615582a900ed38f62608e018f6a1f3a6fbc6b109fa1b7a6f7c4010a4137962a684af0a5920de1d28594904b085c1a640ab81562092233c60508cd20b66c786dd1bb1209e326870c904b1c5438c481f89ee1b7a40ec0451df502660168098902f1bd475044258dda109240ac3671bdd204e0238ef8901b3b94751480b8dd63a922f3c6f51bc917962f385e490131bd4739434f8de60d3a400c6ef1c011ffe3778df68ffb18bc76c4275809609d23fcc6ef1d4d1fc631d8e448fcf18d471e400b86fa002a2d3c5870b4d16962c385a486931bbc1a445958b0a1652082c02f020916862c385a0838300c40e043a780660e9a04ac02d0129025e01680968227010408940af807e02ba0ecc04303b1075e02181d683b7010c0ed43b9808a0ee21ddc04507750ede02283b6877b01141de45a38b0e168a3dcc82d0f711f8e41687e68e5720dc39541af906e06ba3e0c8370fe11ece41b87c08e9320dc3a44011900200423abc8010ead1cc640087308f4720043d94717902e1c5a3cdc8170f351d7640b875c8e87205c3a14739902e1ce23ccc8170f451df63cc877c8ecf1e643b347c78fc61f1a3dfc7e30f7d1eb63f187ac8fd3202c3fe47d7901620223ddc81f10391de640f87788f6b207c3dd479d903e1fa23cbc7970f391e9e3cb87b48f2b1e5c3d347758fae1fe23b9c7d70f291dc63eb87708ebf1f5c3af4729904e1ca238ac8250e291d6641287588d172054345475190261a2a395c80d0d1517d63ff85f4857f1dd415f47298ee60afa0d7c751035d016639580588e471ca402c47218e46016238cc72100b1004638c80108e2f1c5c0084f01874a188435d84270126096c77fc1b90b31394631c85871ca10d163778344869b1bbc1a643478dde0d1a1a5c6ef06951bee37586fa8a431bb4290451d8dda147228fc6ed0a3d148e37685228b2f16142cb45998b0a1662157c62f055d3b363798ecc9d93162c7644ee789163b9a75ac62d1d691c4637987109d0f1bc47434e2f809238ba2d5c1ff0b5538de01b8e369c9b1bc47264e318dee38c2714c1fd1c51) (ReplayFast.packedGroup 6 0x1da175c2f305d61aa2827ceb9209d0e561ca83a8a2970bac0e542f5841e177a176c10b05da0bd435440858c9216ca041c083010a184a8a4c4d92281451e1fa813709b214428a2c3f3075543360fe90cca2870e442cf83b8a28304dc800510f889e1164309427f8ca2443a139c27304fe184a215c0d508560214053513f81c20b84082513d80520f240f2513b83da0caa89cc3f30bc144de09b84d9023144d602191338e461e1c195513180860f642cf8723225f1d7c0ec512d8756009c085512b8052072a894c4dd01ee0462709c06f1c25449e0f280210165385e06d8e16a24b133456d4e259c4a09d418f5123810e393a890caeb0ac22ba288ec60b22392d362b08b5495672acc58b8b4d05c62ae288fc0b91545447612d8abb04b1446e32c8b0495632ac40948b06a2330b7c0938104a22f0fd428c49d58b1627541d289dd13af16f44eb49d58b8e16fc1d289d49d9f1a443834b798b16258e4af89630b8225825bbcb7716f20f6c5c64b1396263b3c591511585c6408a889c12d024a2b02888c0cb221f01fc059510d807200d412d510b8e4e1b743c2832ea08301ec04a4abb8b1e4102520ca4112d12ace8858abb05ba2aca885c2df05c22c62589c1f503de2c4a5bbc3e307be2dda759c1a91d65442605f80c71511441e39287210e5e413e396904ea20b10ec1d651038c02182423242f185e228e2880cb8d0ac22e6287fc043007e2a7287ed0fd168e07ac59950fd83f207bc59350fb9582158455f4b6b82860fac28c4abd957a12fc5b54a418b7a25b251cc58f170128de51c8a370b8e290251cc5bf0b8228e287cce110eed2d3e5a98b4f083e2a12568c04500822b4287bc6990d4613b422884eaa1eb2ebc5ce86dd16b143ce1fc85dea1e32e242b08b92a1df08240e550ed8a3e38042624f178c420e9478b50eb96f612fc5ce50e9895a147a873c58d07551dd63ba8722a1cb2e745c78561161d438e21883ef0751436e01b90daa1c30fbc1d550df87de035421a84a4a1bb2c5c2c98b4ea0c703548314f319e620a725cbc30305112e0610381ca95b32e045cb84cd15b1436e07680811c9d39f60ab8153005503e607c815e910f0fb473e431180820c445f9428d8bee17fc14643118086304c0228c3106220c2c60c90db21ae30e486e83ed07ce30fc4438c2ca1bb010c6098045186243646168e7d187e221e4438c0f097e0bdc5f250db808a30c486d90d71871436e8678be5008a30c425f8c2d07ce011486c8c309cfb080c73e48878dba164c44350d987260eaa188c04518620c4486bc13709b643561f5851489cb104c235431989be139435443118086304c0228c31155e2ab418c84df09ca0c42869c74b07371cb408243199872010c609804518620c642d68c3f06260c2c7078c190dba229a18cc043182601146188aaf155a0e6c1898319061638cc08c439b80e60f3c1cd8319062143467178310a19f04c471b50cd8362071a817c4ad205d432e16486d5063d0b3e16782271be1432631a825aa10b1abc8424de982b214fc6f450c7819a3cfa862c6690cc6184a72bc6a71cad430e30882270452179a84cc3a521314306156866ea17f103429650bd840e073a85dc4fd1d2942e63158fe49f7f3efc78146779d5219d633b85f70ce942de316849b0cd9379e099811886af1a9c29285291bce0d5a85ace390a4542ce37d8f3d0dbd427e84f865a8f831f0441450b190621f5c32d4e578a6a106472b50af895e139a856c3cd0da6139a75ec7251d7942ae2e386dea1530b742cb4e218b1638827a8cdc11ea23762853d0830b2d42962a68efaa147420c36f50a1873e3c5a25ec6df1e8e1682173c7790f76204417384bd0dc5427e3dd8806a13b3b142cb509b9d8a1f4284cc59508421eb43f650978412073a84ac3f3075d424e37986d121230b04354508f842a0d12846c6d50d51422e2448e82a113153427348058fc62012843c5c70b2e420c37050858b8e1652841c7e310354206163810705f941fe12e82590386087c015507d8b7a165283dc6b920f30d6c37e50778b3e377a83ac6b70df5413607b80f50d51192e3258288889741ac38c4443826e413221fc44b0bfa110a217c43f085e184a839c00f074d41c6167822706a941be082832b0f0e1cf2836c7b108fd41ae3ac81d704be02ca834c5ff0c22111a3a3c5730ce511b63ca874688cf119c23647138c8e1c4a833c5611bb1419606d84a4a0c710dc2524f918a7e3e42830c5f70c0a111a6f0c6591bc1392e30c8e4aa0bf0f64392505d8daa192c0f185b2a0b717f43088254a0b318cc82bc6c10e091a7621584390c250c8e0f9803100820484393431b86461a7418d50558812111a81cc0cb2071414e07c86a8a0a315cc28840ef8412009407782f70395413e08280070129413626d8118a0970c3418286a886230c4435450498e5e0252823c1b3039141160d481d8815f01e405750438d4a1a641905041840a072a725ce4b0df540fe7309016a07b081c0e4503b8d6e1bfa72cc03b1cb140e603f80a6a06f102481ac5451ee940ce3e38822a06313d451d502f8d9213e4267502d8e562062815c80f0b2940a61f08b8ca04f03f401550258a8a1102811c1a90381408612581c8a03f00ec01a84449fe33fc429387e09c0b1bdc1648e04a03b129c395501b894e131280cc64903c216e27f8cff11c86))) (q (q (ReplayFast.packedGroup 6 0x486e253921aa4b3129c7e15257881a111a120c241106140d620690348967045c25980fc9fcf161c7f346d98f6a1adc3758585106e0e9440886d909813bd636b8ef4a4ab19242d852538212417a928c119063d2dc61f18724957b2af45b8524f824e131291bc3a5246d4936025804d0b71430e31c90c2a497051428f4eff874a3bfc17c524983620792923c6390b821b1c2d1524588e23dd2921c0e1020949060178033098d48fe3d8879b074d48f62e086c70dc1487e2c3921ea477051491d51d58596475291dc4130a9e14c291cc225044200aa789cf130b3148de263900501fe024c0ba4655874a1aec2c284010c363b143d587e9106e195421047fb8ff6200a91ac6230b2948ce05290691cd148c671482f8a45f12bc354522d859a00aa40fc6b1103d48ae403865ca3db1ac48f64fc1894e3f028efc6b123bd3a263288e88a4530e94842522783c60c728eed05d23ba378a82bc63120ad207e364881ea44b01cc03885e084831d941204805900a196a911c09301fe05ea8e0d1c11bdd48862f78810a43f1b2c408521d83a20c9c18e510d8a8a02940cf910ca3bf161c36391de8cff12a431d82170dde186c6f792030cfe1a1c2f8521b89ee13122f8c6ef0f9e1f544088e9d0be20d32173c6b105cd486674e8800833f067c08491fca4071004901510d8c6a181c83090c9221a071424b52178aaa3e8290ac5fd0c22096a25cc4b902bd484e01c803504a548460af80ed02f9176e32783790bb5483e051809d01653f0e3648fc2a41b122482a520b804e057a07dc0fb02bd386e3168e1aa413034c053520785f2481610281c8a40739046f752018386096a8ffc1c505f147f62a280a502f9430e2e0865c9caf430c72b8354a3f729c452eca5d0b7e299a535c5c714d510f634d8534885b10b421e8612a3ef1aec1d291f71bdd3c0676287ab1e01421e30b9086a3f3185c2e39085100a19728fbd09b0b3147d63028440a3e71aec30b85c709520e9420085952136148a8f8c63b0cb947be0be80d31dd91e7e3cf8058a3db1b2427b86e2a3d704f40854201840207928f4c5bd14dd479e4028ff89e93181c30586111e91479609b81188c97078c32551e3a0661b7a7a3c6c70c7217042d18f470dc1478621f84470076395225cc0230971477e37684a90e6d477610783ed0bc1476e156862f0ce53df610d8f7ca3b33b143eb8597046a19728ebc1350231475611081df036d14be30f86b50b2d106629d8417882e39f42978531096e10640154417896a105c29651d3881a02948e8c635089112761618f36892f127424b51cfa39e1a9c296505b85f2416c12981670a65473e298852d0d2612d417d81c31cf94736321854f08d537ce10e8df2a06f122481b50a5895e42928e5c4011e5d202638585fd101147261af8213053237e4251cee90ece20d2250c4a1094546c683d8e931fdd423e15b8359211d40fe2c5903ea0071bdc801513183de44c2176c13b05d941be093906e9deb1bdc77a44258802109240ac6ef102946b609791b0a34f0f948d34f8b8d6e3e2a846ce5b211938f62548e3c9e831aec7a05143841a46b2147c331051d44fe093913ea22b0f7c8a14f3983d244522c4c6c71e7106be2c481aea38f0fc428a514b840e452a8a3c13120bd44e62b79146a23b082489c502383d2408a842c617210943662fc911ca0331b5480c40af816e02ba810c2052041232e30c88ca91cb18644724f098a9e3c2213ac1ff04e909fe065827e862300fc18843e787ce43628e2c3f121cd1c4e36687129c5300e4714519386ea37ca163c2c723250a961528fdea3873a7441a86fea3831e441a551bf8daa16e28dec3f90a313aae1058eaaa3770ea401180a6a37308140e351b787ee19ac10685e0a36b0fd428a51b38ca23cfa8d8c6dd065916de36985b6a35f01040918724a35b199c8d5c24d056946a63288468a34f07ec8d2c12f0e49468e3178670a343033c79f519f8c0e1844237519d9d7245c28cdc5f70c0e095270bc20d1c2d4666047808d0c25465e06d820d0cd60ad28cac0d90949464e162802aa323190c204862d0c25056e2f3815b0055463e312840108411b3e3678ecca0af152482b518d82aa0544727518b84e646260678812a30f13f437191858d0213028c1ce490cbd0a3e16082fa850f0a3c30382868ff7161c31c87fa9d2f1c2438586c11d2d460671886c10bfe1c12146c21905460a3412c517f85920da47c4517b826645ec08c84b70a5945f64188ec50b3141f630b907ca2f704cc8bcd129200214ca8bbc3311c5945d634a831ea2e7186483d47c99c5e44a435445098e4e1f2428450539d72455207dc0fb20a545c603c80b7012d45be1248612a2db06a40eb516b80660f6c393516987d601da8b3c0451d791e7e3d3847e8f2b1e5402c43bd8e321e7c1de51658836025a8b1c07b22ad45861f5814109ae15c4288515f8e5e025c20d83a89d7f01ec0618ebf22ad199633285e084bb15d40a0851884a7094c2ff825c88db044c23683baa2bb1b542ef508d804a0794166908ca1a71584869819a876f0e441db47a182860fe428a439b87361e828adc39307ce0ea28acc3f10a21455e061841f012d455603d8096a2a71b3c2ad8fa0a2a30f541db514f841e01da826d04d023145363a5819aa0bf03ac08c42f3808a417a00ac015003201da009c013002e) (ReplayFast.packedGroup 6 0x12a47ed82e7142a293437786b1147a39946f78a471396415c4c28fb512ba238c15b83591fce4a9251ec7d51d3a1f443fb87cf0dde28f4522895d056e3f9c523864b11c608541ac8fd6948b0b04198831c947b07440f19247148d28563158fe50e16257451f85410a9228744e5814b0c4247dc0dc81bf11c60ab450a817104a517c60a586ef100217c43c592210a45286e32286f50c5a48e23fcc35d0ff23c9a1bac14b1bd61e3c74e87d3106a0dd250ac2ad07110dd637e85e90a410b9e1ba82e714a517466fe81651bf50b9e173836905ce0dd42e886b11429285e29f8dfc942b0d944d0895d06de1ffc48e49f98c0e09622e8c3750ba227e41734a138a7e42fa4fcc3650d6226841b7891d042e27e44fd8a151e2223744e588e30a7e02948e98a3f073e187c9388a13149a3b142e38821103d28564fd84f7094e0b4c358882f10521ed43dd8e1123da207c0fd84c520de0384071834c93f30cc43588a3f0c3e27e437d4a138b3242140dc87fd149927e62578a3f10623b142ab84130a5a14d429f81691dfe272a4fac82f0f6a13124c7cffb1ed642b2173c5d106ea0b9c4e389a085cf0dd417389fb09de1bac35889f512ba0d6c15b86ff131e20ba4fac4f7094e1bac35882d3147e3e0c41787b50f76263c26291ed103e0af44e2c5cf20dd21e60fd906e85cf1ac41ba887912ba0d6c37f8829105e0adc2e886eb138a238c6fe853f139618948d8891d0546192c52385870d8e0b9c193838493e718bc12c49c59c220adc1ad8215251a0d2a43cc6d70ba20dd435882c106620c7451f861f1f0620c4762887911c637f429f89cb24523f3c52681b924b61ff243cc22d10f237ea4c7c6c909ee129c35887bb243e204440f8a4716de16ec1b3905d1239261610b8215123a3ed44714879a46205841c345d18ba20da443c491b8b7e3fe243cc5d106ea28741648f890d62238c31383510df6051470a45d186ea26841ba8a1d02963f443e988331f0628fa1bac98f0ba20dd43688ecd149645fc470861d10f20b2477291931ca640341678e3f0452246c0a8802b0c760a644c289f9101a271489e89e50b62255c2dd922a931f17444e3898e93cb394c16781e4938f05643f0498f8ba20dd43688ecd131e0b243588e53201a0b3c71f814502a220344e281e5138e186437d882f1052255c7338fd113c9271e50b89f51fa2255c3e749c580e20cdc928499b92ae20ba4c7c5d1130b0dd48a945d186e217443688fa092af1b2427b84a70f8a1eec2678f6f103d253e8678174922f170472549138a7e474a46ec35d1e4d17461b885d08fff0d6c3ff45d191ba3bac3588a1322a613bc7fb89570ba2286c4cf895b13f212a415b84f70d92192c48d8367122620022e8c6b1129e12a478f87c31036245c30c86fb105e20a43da8e671bda3f442f7898509ee1b247e185d123d9245e48b8fb51335253e27786b1131e285c4f2894f0c32129c27b86c906b60adc83d8b611f61255e50991531fee255c50d899f12b6292c4fc8a45056e17048ef881b103d255e8a98a131fee237477586b10c9a255c2548f1f0f861fcc40d89c5122e186495386fb105e20a43da8e671bda3f442f7898509ee1b247e185d1903e131416a80e70ba241ba4e2c21905463ed414481d11336491c4f98f0d1389266e4fa8f0d138d255e358898f142e279450a894f0c32129c3648587056e3ec483d464b84320a8c32549179336255c48b835b02961c041ff4a138da2454c7fb9177021a284c25490330d62292c4fc8a3d09ee1b247e185c723c540ce2548f1f0f863f0c4f889851f06385671c8fd09427285c4f28a13094e13dc36485c709a240cc40f48dd9fee417c1b891531fd213bc77586b111ba286c4cf895b123627e425482b706ce200427b86c912272dbc70a48dd8d62237430c891309523c7c37d881b105e20a43da8e670a3a3f442f7898509ee1b2440f91ed098a0b542e892a981c241ba4c2c14b13094a9e35891ed247a27ca952c78b1fad4a8e7088fd6a54305dc0be808102bd244e4c789132362253a46ec8dd1336255c48b862723630d9c8d8505f9d46417a94fc0d703fe0ad282fc33105821b441b8831d2462042482f9176a53b239437d529b8d224a6671482fa9fef1b44201c3711d990ffe1b38ff68577100c1ff82baa45b0b2c916529781a23cfa94ad095075e0fbc33847158c421c5282cc54120b11fe674987f8a52713dc6ec5291807200dc180528f8a8237f27d0c5591f414a360a28dfa8e2b0c9c1d286b10f3a1ed47e7883703721b7417c80ff09910aee15e82bb0e2a1d4c0e0528ba12a0ebc1f7866ca51331b46eb84bf1b7d4a1e321848b0ce1470e0fe81e48fff470c3ff4e6d8c8a39b2942cda51b3212fc6315283814a05e2940d19902bd49fe0ac8fbca4fb15642ed4e1d8de6193c70e527b9872061465752798ab2209a93bc53f20aa15649078ee6a473103429f8f871d1612d425b92390c254156316848b20a949d63c88fd099f7308c650818519f549ce2458409088949c624584091ee949be1f783aea4db024c1294f1b9e363f42935c7f7248d3c8e90a844886ef0ddc79152698582042419a82fca4cf1b24932d02d103d498e1f883aea4c3052c33f525f89fa1ac491485c724be3b1434088210dbd497e35883a51e2a48a23e5c7cb1cd54976129925b82e60be27a0c4a91e81)) (q (ReplayFast.packedGroup 6 0xb4c35586951f263c7c3ed8f07018e065c3cd88291e7a399c96f8fd1259e05147cc479b9f2612a481d8fc710160d843e787930f6a1ce43cd84c5098204141ed90729e7b12a441788290f6a399c2608ded07b61204202923e9db33cf47a6437986f20b9c76c89251fbb1a3477c4ed986de0de496a82e69c3b14dc70147978a9e3b621bcc379124a0de427e92db0d56296496f8a5f06de0cc4153879710661c747ee85648f2f3d347e3879686f34b6c355868d1c3a247c2ed83791fee45dc52a810d0c321bec41787c524b2156c4fe52e189b213ba96fc6c70c3217048594e1da5b61aac34a868d06620dc47fb831d03a21f044908ff70d564b6c34a83710d1a0cc418e81d10f82220444186c709fa0b4c70e87db1036491e2b285631bee1b8c09580c70b8617148994e1d8d561a4438d8f1f1e9a4a745108e1d139d1f0630c92470f821bea96ed17f24614b6e3608a6525b31a347ec52d7819a02ca96ac1a31fd54b4e1f38468a5a31a4c77dc54f1df529862e085bd14c11dd60df909a846708cc21345d38eea174a84dce6b21364022967cfdb13514b360c48c3aa597155496052c983be088414452c7855a27ca962c82b0acd03ee8cc80fa8f3f03243cf52c38aa2451a960c3711f99453e1fb914ea57f30f40c28cb2a57b15043854e938d621864749881e9d6707a47594d6d9aea315c25f8d6ca577341468684bf18994ae646a90a511b54ade204848b088139ee24586431cf51dc6297880f1f050a763b8829ca55f18b495752b588021fa294dc35d1b51246e311891aa4e71a9494d4e6d8dee39b270dc6f51c35473624991cca35b07ec8d6464b86de192a804c6bb2011452e3169272906f1aec41b4ff98c463fe20dac1b52295112e021844a85ab1acc16a5135806244d2959c5bb0b7e16c453752b18b7616fc2d88a68a50301b42f04ed78c463fe40df8ed6a0c3068c2a280a50c6a47f40bc80ed250137fe1568dfe8817126c223843f20c2102c8a290b6a55f126c33952ad86b223ca7cdc5591f354aae102838ca54f3e844f6528f8b8216fc4b044d3808a0104269528d8df6186452f52838952129c4f7525da4ba3e0a6ffce690c0e37fa841c5bf1c02420c6fb525d8b7e49727cac06f1f2949c61d7839ca13f18e42e0909ea4cf18e432d5265842a470292ecf3d1bed496e0528252a13f427c6fb479793a6239c7da89248e7f1e5c39f8104a4a7052c8e0502d8b0a40b485552519e0a251a922c54723fd47e636991f8a473151c385522b8c8611a290fc4770c36197a467c61b119d486e20484489d131bd474452038346479a8ffc6c10e1147d62a38da2a1571abc855500d8d5e4032879c62d09360fe41f891f5216d3b6e2498581071a3b6c33a85fd1ef6083c87951e78926479a404c6331fc914e629c8808a3b3126c8ec428b8c220a2a8f3c53b23cd47e61e684f0a3cf153c2bf51d3a3a6050c2be51e388ba184a8efc1a307114766316895ca3a715f48da857ea32709141268612a2a305848ff8076a27b068c1c650f981da47aa85fc2ad0c5e3b6a1e2c5d50da618fc1e285b0a1530c9c149838c9f9715447e550a3813a103c22350858a7637f229ec6310a7a1c2a7e7c1b91ed703fc17c449f855a39a4303849e887b1564209843d24f137fe31682ad093e3f3c33743458e3e0d1224fc62f055a19bc8ed83f7014a127c7b587fd1bfe0e3283dc6b1074a39e282fc6330e15416e38490598d1a49e2819d25d20b540362e391d89f9f0ab40528e690ffa3f0e10d90ee9f6314fc9414f898d62486a74dc64f1d353e1630c86fa9c83161c31e8e409f03082c7154f6f80d60ad27b5c33d06763aa403b849f0ce53cae2c28fb11f053bfe1e3839c9dd7146427647958f2a4542772c5411b453a4e7c2881a9d0f05147c348dd842a0d7446e8e93068939e62e390a3210938063588f2a9bd71ac425392669b67162c2ec8bae947f3b547744a158daa49524fdc293064e0e2a4d0c2b7042a06fc1a590f905d125761538e78923b0b24198816905f91a2e2628e010a390d0608b802a85cf3f6c17386b106820d941b4836f134224743778217142a28742a08a3f0b0a368c52685c70c2e36cc4ae82b71bd627ec25384f70d921cdc345872b10363a743f286e521520d126f5cfdb06820da44d082e706de24741b28a15251e28726d9c63b147e415c82c89cb11c60e9414c91f89b4718ac3854a15842e1bbc358814b142a293431d867f1396415c2a4895d056e28fc40085850b8e185c3c68ec50fae1fa47fc865b07fa49144714a15829618ac3858fe50a9225744e582b71fc637ba1a0cfdb10f621f4173834113420b248bf89c71eee1f847fe88e3143a24740a282110bfe1bb450a8e871dea1c1452684ef13f615742a4861d0c7613dc4e58b9524052856360895d147e188c0df8a1496df0a645b0c63b0b8e479c32e4a159e0a47dc4e543419fb60b9c35886ef142a29341a08a3f0b0a171c5b089fb094e1b245b7895d056e49925b7c2c106621b0482c82fd05f6494c714831a96c30b9c9478340947b0d2c4c2ce110fc90d067ed86ef0d622874254814b130a13bc4fd855d09ee1b246d18b951b660d047b68750930b3f6c50e814b05ce285452686b1130a24741b3867f1396415c2a484090c62257415b8a3f1002171c30b878d1d8a3fe484288e3073e3e024c2c6d70296) (ReplayFast.packedGroup 6 0x45c7304a558d8229dc201c09f0d1a100a510c36d1d9927fe24d8f2493cb122c20486430c5a1a54349914b088205cc0b5920f0a8a11a42ae84e1078e409a4c8c48b0812190c7738465241e0f9c8a544e58826190c348868f0ba237f42ab8dfb02d20cc417c838d055a481c8d081b3218a13924c7cdfd1bf605a448bc33105f11e6e253879a914f12a41d284c68f3713d4260470f8d221a3c8c846cb8eae1e12341c1ff0d1e0be4918824d03623ed41228e2103c9169630b83a5080239ac23b8e3a8a6b1924349868d0aa242b41e6850b1eb1089677c822486eb20ac805433d8d221a3c3468331148a0e0c17c919324610bde4158e06813f4b6404f42eb86e21c3a112d2791431056e7c1826c813f09b43608a77013e26cc0ad8a3314e6185c2d4815d828a1f820adc09f13661a4c7c7826d13c20e943608a77013e26cc53988a9114a1a4c3468f4d106220bc76287b5106e16ec2de8a6d082619242d885b31ff60f245078f8b09ea29442a7853502ba07840ad409f84da29cc3608a770d26027c4f083a5044a28cc7a68831105e3b143da88370b7616f45368ffb141e3e2c27a879714a108960a588e4813f1b0453b809f06ba23c41368a730c2e22a4452822514660aee0a585a8844b029434986910d1e1a344898f8705d63e4204fc26d14e61b0453b88a9114e229445182d30d561a4c348868f0d1a027c499863b06ce085c1ba8a33044a23c415d89e112263e1c7c880a505d70bdc1f782eb067a1e6a15dc6eb0c2e161444586fd068a172c4188ec50fd20aec80442258d5629cc04f893306ce1b0453b821706ea28cc13686170d2608944f083a50dfa0d14418882f0d123b143da84c706623f3c804422586ce3e1c0a287f8813f1aac13686c114ee185c1548a6d0b7a222c4f0863911522294349868d0dfa20c44148ec50fee38442ca852f073e06e41b79177148a47540e88e510b4a1a0c36583b1141e045c72a839d0056089448b821511e2027c864491786963f5c0a28f871465222e41b880f0df921e62de9266904f15146d4480b895248da15ec331228248c4190426d84da298c1b8868d057a3e8451142bda5b609b45318ff714b618641b882d30d561a3437d88291cce454c90b89ff14763cd481882bc8ed7399c708881485ef14fc0528f9112260fbc3b5817d05ee04243cdce4504a51dae0ce81a122a11cfe41787bb10621fdc36386ab0d2a1a342d1921d0dc1178e3228e1a8b871aac349898e8ab70d9471843a7828a2392154c33106de223a136c26d05520e9c7bc440587da08242f043a7874e0b9c2aa82a8874f09b4154864725b61a341d384050ab2156c4f38957105e3fdc83a86191441127e30c9074880b0aa47bc826c874f13f496d82d30d5642ec1d388291cce0af21d3d2db04da0aa427e8f1f0fb6158c85d81950ed612a416986ab0d1a41d440585e30c321f3c3da84c5024a1e6c7fb929d0c960dc41988a4512420e0c0e883670b850d36052914a857b12a478f880b1fa239ac28e87db105e10142b187b5098213141ed80e1024a1cfc1d342a9904e09b496d836906de269c49282a9028a052c51286931f0e274c7a6864911150aa6355882706d2269c96d836506de249410b833105a61fe415482e7057a3d344e9849f25190af627e882f10521ed43dd8e11069a1a2434182bd098a37dc43c86e285534b6c4d387f911ce224444686930552274c472879714490aa60d186930d221a3c886819f23fa418417b903520660aa424b48e59bde38e47a6488f8d2a1a34913488b8d1a20bc4148e671c22255c40a8a031bf62892440c4a90df620a4733851e904f09b43468881104e3ef41988a451fd6058496e4827904e269a440c891111a09b43468a4525aa3fac0ee82e7033a068427e80771b6a0fe47fd84ee904f0d9c52281e312491f9e1b2927e86f300bc01984c884db09b41b483788b53385483a437984da1a34522833113ca07fc1c2426d84da296413689a725b609b42d486ab06f21a34522833103a218f43e08a5f070a0a4c15688e71f8e20c43b683671c8d170e1498e468b5309b496d82d30b860b9c3f38a2514b2223c44585a8893f2234448849f11cd1f9e2e182e709fa4b6c13686ab14b2223444889a725be297c3f38dff0a7e4a6c47347e78d564b6c27e86c71116223c16989d31f5220bc41987bb0e3a491a2e1c5c30b8b1a4c3cb45c384da0de496d86ab134e289410b8a590c7a170c19881a3071a0a4c156891714bd170e1b288e706ba0dd2136c68d04da3be417345a98d8e13f47998f1f0fb6206c6fb85c50b86143e2b285630256031c899426d84da13f496d837904be1aac346850f06e229147fb8f3d1e9a41d494e89cf0c2a02943f38f7d04a607140f2450f832a0de4413826d0a1e18f4363821709fa4b6c12f82d30d561a341b88a4506623fdc0e888831102239483a8831105e1db43fb87bb0b52168c37183d90b8a04ac19587850e4e02e4062826e91cb189447289cf07061f9e15481e51c4e1f9a287cff714a909b61bc8827042e13f496d868d0c3218ec83a883110660dc452283310eda1c740e88565032a143c1b3826c904f13f496d86ab104e264496f8f99259d264627e92db13223e66355868d06da3b347bf929d1e7b404441949919fee268a413cf3d104e3e642ac89909f330db47d148278d1a209a79ec4fd25b6)))) (q (q (ReplayFast.packedGroup 6 0x3a61d284a90c3e3d344728831105e3b143d587b50db2463c80288a7098203a406181291ded0f0e15e826d04de187c04185bf0d5612ac4ed83a50b8a291c83a882f0f6a1eec1e145c584da020c2df84ab0b8a28aa255c4ab0b8a0af404f826f0b76020c1368ffb1f1627ba272c62f218112ae13782bd013e020c136861f05ce41d441786ab0f760e943da83c38e2a461a15ec2bd04da09bc04185bf0b8e16ec34683c3095629a45188a4d1f0620bc3e2864925623fec1d8902f141912ae2dd8e7a878716ec1e18a550786020c13685c70b7609bc2728ffb14190f0e13680830b7e171c70d8a68857b020c13685bf0b8e0f0c53484ab093614dc81a82bc89571a4c509826d04de187c04185bf0786291c83a88330e3a20bc3dd87b51c3a18fc2e38a690c5a225444c840d0b9e173416986ab0ac611c40638e270a4e11041cf91870982132409584ab1ded18fe041826d0b7e0f0c137861f25a2291c70e8f3d20e90f0e34685bb24aa09bc041826d0b8e1a4c1f383c30c7d1a0e3648f4a8c7f16ec7c78f87122626bc0a288ed20ba24c41b387f887870f9c341426f81061b041378e1d05ce1a3413687e707ce0ec42e38a750b7616fc53783c3146a020c3608e1d0c7e09b43468ffb14221b243418f7113c51a0e209862d09163c821e1c68d1d9218fc360808304da1aac2548ffb142240bc1e187c30f66027c3dc88190c5a122c26291ed0ce203fc1938682890714ec6f243c389ee1b247b8426f8d1a1b04041826d0b8e29d42dd85bf14de3b244ab867503fe0a4c31f866d0bfa476c47981d10fce0f9c35582a7056624d410985c714ea16fc537863f0b7642dc4f183a50c42157c2e785cd136e1f943f687690f5a09bc2108427018622ac45688af1162120c1e1811b00ed26de10985c714ea16fc537863f0b7642dc4f183a50c4240244db87bd0f561db41378e07084d09be2f6840104de28d405491cc936f0e947fd8fc11421255e13686c10106171c2498a748fcf16fc2e38a7514de18fc959471390361c6c83a44e58dd6129c04186c904da0b4c3558f831e5620bc3da87bb1f12207c8f680e31389056e6f4881a813f020c13686c10d26156c4f1809f138613944df84f70d920aa4485815b13be0cc42e390ab0e2620820adc63f0ab613944df826d0d82278c30f80830d1a255c0ad44e58ab6027c4e1808304da1b044f1861f0d260cc4154890b09ca277c2e38713106241d2389c63b0c3e3b143eb852f0cba06e414982992066234204fc55b013e260c36089e304da3e0c0a58e1489cb0aa4272400589fa3e0c41787b506f220cc38e87bb10623b1430f8df70b2a14bc3748681074607cc262850f000a41ba2adc3711c1d027e360809f13c60db4707409f86d2027a2a9c5c70c760a64725409f8aa6027c4df8e3124fe3ef41138fc71385027e2a9885f10c61a4c04f8ffb215a47e41fc81371ef2146204fc553013e020c3608f7f10be3fec2ab855113860b9c70e854b217636c40ca8f95237a04f4776455384da154c1b68f831052399c2ad8fd08aa70db4323809f010609b4360868d0e263e0c417895724fe26dc2a98e1d0a9636c47ae84d714423d6a2adc1451f79027e1b2808304da1a343f3855b0c8e3e0c417882912ae399c04f81451fa2454c4db455b86ca156c3088fbd1f72217c431808d02a23e640154fc78952217c43180830d561a5434984f70d923f1c3da87c50982133c718815502a20e7c1d8861120293f1e3e78ff49f730d941138e309f471e5c1734f998c921a4c34683c9073a42542d84f8b89ee3d8a7bcc6930a6a124c5364f63874a3d347b18f8a897b16fc25e4f359d020caa799d2291e4b203c7a64ee78c86119211ec243018208f2740c5cf03e614ba71dc39f2049387627e82e69bd31c6c7c14a558c7e42da4c7c3c708c9245e349868d2111170e2a885c28f3704ac0cd8e810655102e2a884e6857b068c34a86930d1a18b470e90a5081627fc0b382bc88070ab41a6c33122790d267fd92ce82b720bc83a409f86ca3ef2041c15b10623b1404f8403010623c452a826d0c3e1aac321834909160ab48d185bb0b2a0e7c1a64349813e190c0ad88310f563b14201808311e22954136861f13c20e948048837037216ec15691a30ffa11c4049842881072954136861f20ea027c201879b13c218b41368a550c3e1a4434788310eca263c1cf9191091610248a582110882024c0b98083048606e448b408388061e6c4f0898f073e027c3168de922961a44347864301060d2445488a514aa0d744d98fb920e227944c84de9869238ea60dc4f520350d264c7839f10523844733809f08061e6c4f0862d14aa1a4c7738a33081a051445488a51bd214fc50989b3088211241ae82150692115c0b18c1b031233d2773c1450c5a14841fe848b2296391e0b584409c77100c3cd89e11c4f1a4c7c3498f88061aac52a88311d8a09b430f85950b76027c3cd8e7b13c11e6e201826d074a389c52a86ab1f263d345198831105e3b143da90090f3606e44c78a0e9c4f1aac136809f14aa100c5288e272406278451986430926476c4788e6b074a187c3e887d31d8a1eac4199009200a08ec37e4e278806294404f8e1ba3b2126c31686910d1e464475a82b31e9215141f3908a9c0f08ec6cc42338be608ca6ffc1452445056e0ad8a5494db47e41e68f7b2032) (q (ReplayFast.packedGroup 6 0x29bc1d886c70c7216843f987f50fee1f8c40388212452165c32e865b0b1207cc3cf40b1828e004436080b1146a12a4746826d02b629d430b88ab01d2020c2c286ab02922844364881f1bd641ec73c88211032278c1cf83a31d8a1fdc3eb87b30a8a102424490372116165c2688f4b087e23cc2fb81ad021e0ec404e80a3037611a49078de314de18e4728865d0536112a0a4c1470d82056c0088a75010609b435585510a6a29bc3638639097a41ec73c83b113c60e7c2a284090912422c2fb8464828f004436080b1146a22ac457815b14ea03a4041826d05a61aac1738e1d057a278c0a3881f1bee28443638a6f0d821a4c34684090c920f347fd8e650b723d64037848707f211a42768f3f0626335c7de814b1369051e25486171042206c4118ec50fae1f343dc871d0b2a165c28e851f098a158c2b283a30bda038423e81970cba04140f88f968163020c05881471c3a11aa0a3d2d1016309b4360801101d2020c355869313c60af47d1401184da3e0c136861f02b603a404182d30d5620c441788331d8a1eec38e852f0b2a207c01883a3002202c444f8147149a38743748e810a1d02c604180b10d020044111826d0c3e03a435588311d8a16541d1852f006220bc3dd881f1052399c3da815b0d1a05242f686370c760d0415f82e71c3a1ba40c98e8108d612ec25589ef0816148a25dcded145512ae1e68ffb0b72080c2f0848707f2372c6e3847d077911ae50b84ef1e310afe3498efb0c7617b415f8523081617b429181450c76052c7e5892b1cde26a2205c9110296394c4c642bf857e27ba0a4c08301621a0400880e9105e1eec40f87b510621f5c762815b04da0b4c35583410292226443681930a6a38720a4c61f0cba196c064852f03e216541d1803104de1c943d8847f09fa052437443418a06493c37442bfa14a14d451541938d1a011444c886d079a3fec3248f451eb1052630f865d0cb6032429781f1057e1652058c011044609b430f80e90d5620c47628595074614bc0188083105e1eec40f87d704de1b7c3708df71c3a140c74081490162392c32d80c908fe064c3d8886d0e490afe8b587851e69064e23f87b11f9622643924149810620bc3dd86ab01d21b7c70e8011103e056c50685c314d102c60ad88311d8a09b407486ab0022020c41787bb0dbe387427982230a5e06e440f81470c76056c0588a0705522442058c63b0c6e1a4c346853508121544244889b112e24ac232846b09d647541e380b10681051e506853514d10046111826d0c3e03a435588311d8a16541d0852f0062020c41787bb103e20a473386eb02b60b4c36381d70dbe0b9c25d8f2b035a064c2f68639113e28348528a310a4605240a5814700220afa0c9c6ab04da020c41787bb01d220c4762861f0d8e165436f850309e6075c17383a3103e1f5c3fb815b0d261a342d083b10326196c2058a0c8327020c36380e910621fdc2d083b10b4620bc3dd86ab0dbe13cc1368ec50b123a0429788290e920b4c349868d226a02f406480c71c962834276873f021a0d940c9422384da187c07486ab10623b142ca83a30a5e20bc3dd87d70fee09bc0ad808305a6277c04f89db0d8e18e472885890dbe197432d81e90a06032489a415b81d209b4255826f04da12ac1118083013e276c0eb815b05cd075e363925c82b7020c11181d704da12ac074815b210a26fa0adc15b103d075e25586eb044603a4041826d05a61aac349868d1f0620c441788291d8a1fdc3dd8e67106e14bc40f809f138626fc4ed84a90d8e16247f3925d0dbe3a040d682e709e6154427383b10b42169c2f6863d03ae148c3ad814b028e1ca2255c22301d209b4360869513c620dc3f28e67095614dc51a8def1d2205141aa89b48a6f088c360808301d209b44f188371d8a208440f8a110d560af4173853707ce498c48b453781061aac13680e90d82088c4f182bd05ce20dc7628821103e28442a683a51b8112ae36080830d5609b4074822313c60af417388371d8a208440f8a110c2212ac2418a348957088c360826d01d2278c1e1c8370fca399c73542bd906e3b1441084fd1bee1a0478b42238916088c1e1839f0e1e184415e43c381d209b435585c50916020c1e18e1d05ce088c074826d0d821aac7c888f3246a1fb476287bf104246146fb43c384461c3c30886070c5a03a4041826d0d821aac24d90a50a6e111c1e18a11255e207c123882111e63b1491a43c3a14a146c074808304da1aac349861f0b2a1e74762882f10423b8440f8f8f1f2226341ae92b8844703a413686c10d56088c51a861f09561b041118a350e1e184431680e9010609b4355839f0786126c81245c58c3e12ae8158f828447122c38786110c5a03a4041826d0d56088c30f83c309563e0a111ce1b0d8222ac45788b10c5a1c3c308848b203e12a4074808304da1aac1738e1d0b8a14747e885e9029626d41148223044e264485089e48b8b12a430882d30f9e399c3da87bb0fb2131426086e901fe0e7c1d183270a1e111417c81e7014a411a255c8311d8a38ec2ca43c39c3a0b9c30f9075106220bc76287b50f7614bc6fb86e903721a041938f6b09890af63168f2084df3c9441b40e984da0af4355808304de0f0c255809f05a6173c2e685bb09523d347c5882f0f6a49040748ffb10d912ae2e785bf0b9a0b4c4ed8899112a) (ReplayFast.packedGroup 6 0x3c42297cc3b19620614688450f80c2017428844d38c86013402384091d09134632386cd2499133e02e80610a2912ee32185fd089a19b2255c3eb07ea119224ec6c72105108e024804d09e109ce1398812881701348b44405881210d41c98468858729cc1618a2d07fb1564960436d826a4002161ca7305863c1420589dd1d46282427a8f4114b50b0e53882c312da10144758a73093a0d6c4d5821d06da37c41a986a5028a0ff42118520893b12744d5821d06da37c41a986a5028a0ff42558520893b1ae415b814b1f4a1c041b38fd7125a17ac7da91cb13b91016161896d14e229cc6fc88291c22399c1af8405135608540dd4405893a24b41b98df91052399c2028e6e893b37e44148e111cce29cc25d8815093a26aa25dce111cce454c1b688151355127650484ad02ba147a161ca71093a23ac31384bb13560b0c539836d06a205142d444bb94e21274475835d042a052c38084230375127625d8145093a052c4d544bb897629c21fec3fd080227743268e22897712ec52d86b51101102e0a38a7306e2102a25ec5551f9912ee30f8a5a895738e481d446b84160ad2225c00503860a3a205c6d10815108e3e98833084510a60c08c2488473e0c52d440ba42e29ca202c14502b228b428f84ad22a628221dcc3e9079d08961ac8e96828f29440a386d1044909b634d85290e1906b62a091fe828f051c528414989523dca0a3c1ad149e052431889c908023a8c0a341498772101446f414793ee12b413687d3028e05244ce4405835a293c96c8ffe87730ee40d68a4f028e267410a8fe512b20adc1ac840b080a4a940a3899d0dde193475189f7095a204436282ea881706b452784011e0a2722202c26d0fa61a1428e43b9835a293c3558706835b051c4ce81ad077225641ad82b704da1f4c0a58405105238447dd8fd6880b051c4ce81ad077225641ad8fb6835b237c3138147133a0d7410a814b04da1f4c0a3899d081606b21dcc3b9080a2722205ce9d106a1c0a202c26d0fa6051c748899c877329442028a1912263e441f783ab07720e5c7434405828e26740a58a5104da1f4c1dc891308090ee613687d307720fbc7c884059fa228621dcc0050756439c1cb9092873710a42f4842286f3162c2ef433d9e9a203c80442a9855a02c41b7816d070509b61548a4f106609b2154ca51055229243f68147133a1bbc78289c91476186c41b85850b7a290c3668e19067a246410b863b0be90dde1b888090da20014198929914890d0630c86fc867b100411242bf86ba1bf2154cff714a109b67c18a3a828f051c3f04241993a061460e414794a20d3c527836d0482051c0b4826d06da0b3c8bf800505860c0417e833b0391051e167814722fe237c6c9823b047234bc9028d6484830d3c527836d028e45fc46f824105520d7c4ac82c3123a2f440b3833105f90aa66c9816b179909068bf88df069e293c313836d0d1a1a540028ecd06ee37c44ac8a49123208441af8df90532090214dc41b0a9509b651d82cf028e45fc46f8959039a0d7c0df8d26828f0d9443b8875028e256400282c31c62294436883311dea45dc8a38f9c828f29440a38a4f22fe237c1b2915313ee0b243688fa1143237e425688291cce492c1a84147869e2942071c6f5245d027e70e8a5109ea283a041c005007200dc17f40119c5216e420285b2800b0b4c355826d0106001436484a709ee051c37680110c3e3e0c7958831105e3b143da87c50f760afc26084c50dc61b7c1d080e3024e16fc25384cf07360ee2008c1470106001427b86c90d56004436f88190f660aa473f401184da020c2df85bb028e001478e809f1cf6020c13685c700221b042ad8a5c828f051c82c8010828f051c04180050022191c346899b04da3e0c041800509ee1b24008826d0d820a6c3d9881921563fdc517429b800a020c34680111df20b9c36482a90a25051e041800504da1b0435582d3028e0b9c19e829b14510cf6002814701060b9c27b84a70d9209b42df8df710321ecc26882a9821a004434682a586e245da04fc6c1013e276214dc4a70d9213dc30f8f83106220bc4198ec50f6a1f143dd871d057e0de4269881f23da173c2874223983232640c28cf083af010c759400580220dc434680110106001490b82e6800b00447fb81d70abe0a6c152833d09de020c27e826d05a61aac34682230c3e3e0c418882f10663b143da871d057e0de41988a4522ee451c96e80050b8e173c434890d130e143c1b38d8084470044360868d254d075e14d82a5067a020c13686c10d1a088c52282a903a20d0436385bf03ae37dc505926b10410d06008868d1f4227a219ed15300210afe1d185cd0b290a961b88010853700441b882a5010609b416986ab053613f425487b509820e8c2628f411f0642ec78f8829024a1f6c7338f071fa2031c07081050e761e8c24085c700090a6e04184fd09521aac15287b5098a03fc1368f4100221b043269153137a102414d8f1b032a0cf214dc14505350a96008826d0d821f3c4178fd11f0605148a9829b82963ef44c542239fee00420ddc14b035b3f5c344851e832f06e492d41938c6a3c8a0adc4ad0293052c29141479fba0042074c451073902c631782a480231b040088083016213dc50885030a0213cc0a3855f04da056c53a8617115622bc07486ab0d261a342a890ad09ce))) (q (q (ReplayFast.packedGroup 6 0x79c5bd8985112a065418590e50b16163c0f2830701522dec0588b1b030e2b32058c58f039202c42dc899c80af015c87e8acf02fe2b940c28187153a23ac595405780ae014c0f3858f06162ad45408b1314720724169822d136d18fe445800100ae014c0f3808316f6261444a80a90b1e4404561889714720724169822d0c7e2a3c4dbd04f229923ae06788ea912f02a4589830706162dd40c38ada91170004041898501520bc45898169061627bc1788b13061607d4566817f15c51c365cc81f5164100060008b9c8b670cc4867400196f6261444a80a9032a4394000447fa0a61c82000cb7b0b1a27944c28b7b112a225c0418a410e1a02a4096832716f6225401d858d21ce0eb4030843b2212222c39080591d721e9c23f8b7d15124554574809722e2000455184cd0b662b4a445c02f006200b45168a7a8e1b28641858ad08c7f2dec4c2858d2209020e5bd89850b1a020c31f870d220a2a3a386cb7b130a020c31f80a9112a16341d6843b15162a2454286dd0ac215140a340838d32182c35285f90b16163c0f3870d03f207ec0fa81ef16722c5c59481cb0392237c025892d01063892386c1e70b1e2d5c0fb81ed03e62d1c5998b23009624b40e588df0eb6020e0b480828c7f222c0548a1316f6261444a88970c7e02a405f802d16f60f9c8b38b828c7f2dec4c288950c7e222c05480bf005a284c44b83e722ce2d4231fc88b015202fc0168a1316f626142c6870d136e2b041d683e708362dfc179872f0c7d26de36e814716f616342a283ac8e1b222c054809314262dec4c28895112e0f9c38686dd0b72051a386c70d16fd222e0548a1316f6261444a8897220226dc87d888b16aa1c341f38b7e8e1b07ec05480bf005a2dec02282f30e5e00b4390872d0b1e163487383ad00ea106c04b8099000e08b408281c90e19222e0548b7b130a225488080bf005a1a64509803b0d46162c2b08b530dba07ec4ec8a4116fa0bcc39784f5138a439c551806100ea16cc4f484ed11162812520c3e716f527660548b7b130a225405f912113b20f9c5be49d980f600b42c682f30e5e27624dbc0a9017e00b45098b7b130a22542c683ad07ce106c0b4912100f6025c39789b705e62dfc2b08b7c936f26dc0fd8b4c947707e40f881f716460bc45ab4a37841e396231fc09722e201ec552863f15d528b653f82f1150926de0fd81f516a60bc458f487f8b16171c2e0887e92db01244b6498596f616348a28b7b136e2612514c12d023e2b5250cc04500862cb24c2c0a921e2065430085f90b06051c3368985175d284e0968a0f82562d52504c1e71cb62c4a4fbc0c7223d27be579817f15b527a634c86a50b16163c0f28283063d27765cc91251705259e2c58b7913d2227c2e3896693b345941d640a981522c3c5bd91c516f61ad45bd89d9155a27745d549e98b1629045bc49dd8b1a11845d3816502de05c44ee89e588360eb24eec897170a2e3c5ce8baf15222bd45628045005a030c8aa81290e5e1c948d381f916b20e045a449d9936e2dea4e4c6010bf2162c2ec88110ce502a65bd89b716f602a4300860925a527162c683ad1712106c21d9171151119ae2c5866a937b0f5c8d249b787de439a335c66b1ce51ad62c691448d0b2ebc3428b8e8b8b1ad42e249ab826640021e7c3eb079d26a634c86a300920134276499d930a051a4cdc0471f9126162c58a3692db03ac727495981d644da31fc0470c7d0ee62c5858d0771255e75c9040925b07fc13b8e5a923b01ec06080949233206c36f4917824e07cc170832a921b01e404a48eb84f63cfa3d9c0e10f65239606f811d02250026004809491bf1a9434882fd157522ae1e8881116ed1ece09281048d8302e40628a9e8b4f18042fc87b30b4e1b0433745a78bf23b1c4ae82030b4d227e2df85bd0585226644c817f03022a5232ec65d1c920d0244ccacb03162a6231fc0370b1e163404380ed00550d1610a834481071a942c7869101060bec17e90210c7d1fde3fb89b5255a25d2445c88b16f922064408b02912f225c1f283e3170d225e8148b98912b1634871488b971a167c597488195f6167c586487590ea2eba43bc61f0d6a45f47c14509899a142243acb350b3e2e12436cbaf16f6164c59247f38d761fca36cc6d91681170e52f85c312e10d5630586a506a921a67fc8985211d20de1fc8810857b1aec15e4821841e169a408c20d06f1203e2c79204900f2c7c53f841f16391fde761835f06ba24fa3faca8716ba107c5af45b98b1a439c1d685450b711fce30f888a8fcf43ac56247e395922a5c0c28ae08fb3080c0f247cd83fe396a3d9c58b0b1e0ac415381e48f3f19ac1c6479d9652167c5a843cf8b16163426d83ce8f0b1b7471a476991e216fc4744355a31a0d523adc6990d4a162c2c7831f04ea410a3a4d1e914c91cfe2fc8ece8e530b8483747158d4a1a4417e470f806207cc75e46898b1e1634344470d85c22c82370c0c50f351b6655b84bf16791b365928b49046e2a42360c2031cb501b6037806d0bb91aae23b88e28d1339f474546858cb22d2231fc0eb1ddd173e586911b15f9170e0df88ec8b7318242fc858d07de111c1d645b381e6448a1c5c36f0715169e1fb83788b4725cc4b285bf12d516862ff86070cdd16561fa8eac85cf0b9c0a345379a22375c2b08dce8a6b189435685c12162) (ReplayFast.packedGroup 6 0x2124302805b00be3dd442182b5053235da01ec8550c92226c32188a10ca2212441c887d08ee09a46fe886f009a012c01e8047009232a46a88dc51866043c08881d503a60ecc1da80ad015509a642a86431142186c43e84770c92226c32888490c6e011c026804b10e61bb42008d511b8a30cc2cf82690ff6196a42ac047009a215423384690812104c431855d10e6217c7c988b090bf1c1402e804d0092018434686931dd521562fb85fd08d121360c4818717e1211e18786a8907f118c8f142ff800a0bfa3cac005219d1dbe09a912920951d4e11c891c8e3300d48a7447f805a11fa33dcbcb17c21b745ed451187b600cc063812b0e4113fe01680b70e31132605f80c717b1130e7ea855c8947011427f84f50f29103e05f9154874f1b2427c90aa85f7001417d43918252031c869429f9c3a0b9c27a898880d3059407989ab218e021c7298dfd02bd019e264867b0985019601a80490edd018e35b8f2e8077008c20790a321c2112201ac29f006900e62fb860704b500de35c8f84806b00ec01c85111fb622b444e803510aa45cc1c88fdb108e00d442a803b0a2222b44148e1106ce3fba01ac0391fb6227428888ad0c3200ec35c8391108e18ec01b803510f6018c41f889710be3c4423b918280c714444568391108e472444640378722211c1498299242620fa01ac5111fb622b41c8884700760194031806700d200d442f8897107e0d7c1098df909463aba01acfdb0a2222b401b803503461d4c0ba83a710e100ee01d8fd9109900ee368884c807322547fb803500721ff4288803b115a20fc1af888d037e34a48a5899c912b3fdc42645119fb61442175c6d105d51c3635e8fd28a231444782885e8a2326dc42688a5111a00e401d841b0a22227444a883f037e2674699451188361444031806700d2194c2e385e1094a1c324dbc8a50a222234031806700d242e482b85e1094a227442f85c70e1926761d2885e933734745e3823b1ac5261616e82df18a5225e01a8039043a432244ac03500721ff2445cff31cdd1d7e35b86251e5239aa3a9c037006a068c29d817c8a23151c2884741874a06fc1ac8d288a2300dc01a85108e3f01043a0470d806a00ec5f08dc3083e374a370c1bf0ee11b662c28eba8d833a3c2f981ba8d6b18948e5466b8316322231fccdf05c633b22dcccb92026320a1c8ce531fd2215414f884d0b721ad41c8883f0c7e3c142a0888d10be1dd4438463f842a213415b88a5115a37e441488331c221c741a581450cd606540d1863e8d6b00dc01a817d00ca00ec03486b51b2e369c25f8da10ae2146235ac03718bd19ae01b803502e918fe43d85dd9c3a15922dcc29f072221341ac883e8af318642d4456f8d8e17046fb4511834605f21a2c627068913c62a3870889d73fe41ac8a3e891f3b6440f4347856e1afc312834681c71b5c00282c101c511b61d28df4868f0d6c38f834687230a8c909429f800a0b0494841a984060fb42d685dc833319641f1829e816b07fc1bf831a815307dc37040a78c424262028c08300a2029c565817115ad029e0288083014e05b40b98b08814f014404180a702c605ac58440a780a2020c35186a501fa015405386a30d4a03f402881710152062c57640a982e2015455340a791322b8202ac0350b1e16344cd4051810600041cf8a910182029c0288afd168605bc36c40518eb62a4405b808300a224b41c08a9880a31d6c05480b1014e43dc1dc808300a201540298001016a0e045838afb11022c0c1c884cd077611b43d2800d225d02d63ad808307022b2a054c0a91521029e54880c3171e06a454880c1016e2a7c22980b502820fd40538198835302d41c0875a83331a64351845709e2144205aca91016e020c54c845701062c2a053ca910106029c05485790ade2c2a054c0c3171d029e34c86a3014e154427540a79522020c05380a9033206a405a8acb0aee2b5a0d4cb070aee2e4a0ccc001073e18242fc84490aee2c3a05ac0c1016e020c000858b016a2a6457e8b03016224b4266888113720e944fe40b58aee2e9a054c0a71522030c04186010c122c145c4856d08c9029e54880b701860ee455184611715020e04180bf017229e488484571519020e04180c7016a02a44fb804700fe24b45af8b2f0332029c574828d03062db2053c58f20422c7c000839f0c1217e486d8abf1e7208b472380a68333031c054858f0106408458f89f7125a2cbc0d4807f00a602d48358752815302e405485b90106163c8108a9b006a1804304846f033244e405c80a9154a000425f8a9302e62a9a0ccc0b91542000404180b11556164c34c86a3152a18fc1fa848f154a13b4266819913e118fe05c8a950002020c0588aab0b2602d42c5863f154a43dc26689fd10ca167c54e81ff097e1d6c03b813b152518fe05c80010106014c05a863f153a44542cf87a50ebe411231fc04b1d561d6a2dcc0b90152114455440a9815205ac22b8ba2815301fc22b80a8851b09ec05940a9810602d40548af081630fdc33540a9830602cc13d8b728107031436080c7167e115c5a2405787aa1c9a000cb7b238a2dec35a858b0b1e020c00081e700ae2e6438681f903de07245a08b31204224b4183828d03c9015e5bd89850b1a4414000863f03de222c0418b7b130a225405480b1165e158402b40b18152000431f81f50106)) (q (ReplayFast.packedGroup 6 0x2d266608c0b0316322a5a2cc35030a32aa5a1c0b918692d0605f80b91765145e1fc85168cbb1864356865c967f3354685817f19552aa601f8bec846f08dc5544b3d817603045d84b39996a061461f4b3187ca442a596c0d5094914463968510965718b495b4867899a219a590c14122b12c761ed8ebe96371bcc37a855c8c1b17e430484448c07180c3068464908f433c002884685df001417786a8962f2c5c58d81f903d6351a58dcb171a8207bc6af4b1783da07ec0fb8d42962735240f58d6094930b7c1718d2081f7184c29580fa8e1f04ac38749fb826e102a3b9c1fb16e10d8692183430e7a1dcc1b0486985922922369c6d309d9217e2e3886889d70adc1ac84eb13f6217a585cc77197206145fb4b099612063c0c1818d17d12c262dc818102fe2faa423c4d5108d19ae581866b02fe2fc2581ccbf0cd63022578cdcf17ba107c6df499b83e607dc68e464f93363bf43274aed87de1292575c0d308d52ba6002858b0daa424238cc13f01b21c62571cfd11c723c9a56dc1b3038d2b5e00f80b2938b00bc8834395836216ac02583f31c52464c4e283948cd706043354ad180e23dba567c1bf1dd23b548044acd821a32f40bf818517f52b262b08cd4958333c46c585611b112afe204864908d12ade0a592751fad2ad635d8e091bdd2ab635d86bf12c91fae8338dd08b2f1aec2cb470d8e1a1fac6fa4aab84762aa62c988e6954f01bc03a82b4954b00cc018802d17812a7e63e818517f9019e1d287ed0f7e019a50ec281089e184a501c36711ed246e6938d7d05c23172473cfdb11cd072616281c88f9707dc75e46e582ca33aa008c5f7002105260a483690fc20cc43729180829305241a78965069e05249288149069e3ff42ff89c712aa45fc45e86230fc2051471f841b1bde0e9445687cb0fa225c43d5928b1c0e401241cc1c906764aaa3e5c9c7069e05244aa91f312e51b960b488948d57387478d46818f963c1a2d8c8ed0d56234216bc863114211dc43e4149a2fe271c1a78a9f154a05245128a33037e0d3c4e38a250d7a21cc2a38549143a270c27e82d70d024a0c7fe8e3f06d21f842ff8611044e08a40a8816500560e1c32d8327251620e451841498952052216bc3a51e2a40220a4c6ed154a2a7c16989c7069e3ff471f87e10c22089c1148145039a151c0a481bf115a1b9443189e102a2387401582d713b6147c36a87d11d8a3fe42dd83c90b611b962a48a9e85af188c0df85850d7e1b1c2df891b0dca1f943f6872b0f7e3a9a0a4c54914c6387444881450d7e274c0a881691bde00ac3e78e3d073e196c501855d09de1b2416b8b9502912a9654f834f11e22a942a388e2954b0d3c47389c711b6157c2a488d1154738747a04a9f86d2382a49cc62316dd201644f880520f910662a78418917301cc7cf42db977e341420f8d0a85b322e41ae893885af0b6416b82db18c10b6662882d91a551b6615b86d8872f0fcc1cb83aa8e5303843944a9d81be446254dca1504e9045e2578557022d29560ac8a54952b012c0d8841695270b0417d419983f20662547c12f22652a3620090b51e212a2e3218a898c5619b2528c1fd249119961fb84a48b2b1b54324924d1cbe0f347fd81e10406045c34f89f7082a3dec23783f701a2199440941179ff6397c10181e1079a1b54324924d14a2139c8fc8117026e27542ca846e8dcb1abc85386e4950b1524051906894ff0a648f84a7b8dda4ad253cc0a5242a3dd2539c02d00662f5c5e486dd17a929c669f8d350b3e345a536c0d305690a2e14591a894bb00c401986bd0b31296e1748edf04851d5e79c82e30eae1cec1da496d85be41ba01ac03512d9165601a859486ab00d41aa4689806a1a22205c0350815295601a8e0c94a300d45364677806a19da527c0351cad293601a922c949300d477a4a1b806a286a20cc0350831291e01a91ee892f00d424b4417806a105a250c0350941290e01a91ce858f00d41634a41806a3aaa51fc0351ec928e601a8e7c945b00d470b4357806a0d5a509c03520fd281601a903e93fb00d480149f7806a3bca4f8c0351dd927a601a8eee93cb00d47224817806a205a4ecc0351d51275601a8e60938b00d472a49bd806a393a2f3c0350bcd1d5601a8754805700d40154077806a01da4dcc239046a2f0a327cbcf046e34b2323c64f0c8e07924dbc03507ea3a7a4d0cea503220624645499d8aa23b6a4c4c6232019015e022805682931bb40a4491d808a26f22a9c6ad0aa5075e01881d6846717ac11948718c1e21c2275c21509d50afe31382be914f1aec45347c18d5a1f0242ac35910a922b631091f6876b04741da48a581c244621dbc3d3076d0a36067828c913b07a48b642a58da20a921bbc2c106ed196e2588efe86e70dcc32d44b3859a12ca44bc00524d122560028f9c851f0014147488d800a4202180c00506010bf600282fc8d870014361468f800a43ba176c68f0d221a4c34682ec8be30d9c2f8487b8d8e427a438c5ff1e91217e35e8ed690ab1af44d047ff8d721ffa32ac6ed0ca920e635790868ff72754000465b84323a6a207c03507f2083475b43b581be0412134d12921a10756002830280af031c02b41d3883e103a088cd131b76062461e40f7864a0c7407b91d6821f18c471040ad9962062c61d40ab83022fba01ec03d10c6215432188a10ca2) (ReplayFast.packedGroup 6 0x1b6209806d0a62115c0bb9147159901b605588b902a601b46ee845702322682074c413082e28e429480e880db02ac0db836f00d909960978b3080db054c20288b90232104c160833115260bf40b3826508ae01b2132c52d152a1a6c190406d87d22cf4160800505a61bd4294845115d21aa418a806d162e027c2f1926f0972099453988a2897324cc485892b093a2492132caa909720994899812b024232122f1cc1119220614673426596ea09945fb44b9982e09946ae444189fa13d448744059172178c0858b2d02f906de0db841306622a4c52181c30a52114451c828524e106de05588b902a6042c0be8b2d1bba055c20986f50a52115414282511472293410d81b70c260c1c127838c87d32a9c832439d8b460e741f4818519de0b7467143e9981a0b7460b439d992e0b7464640ab947e02aa142c3ef07d20e72055c4b9015618b492b80a3050a286c20686f50ead0a1605584b90c5a495c051840d08821bd43ab82a7080a314451c83f3050a14ac1c14757a32218b422083e710e112e624580ab897205e40bb87572072451c05547578c86104c3178816897312e429b438b854e0e2a25cc4b902a61d5c248849513e204ec715833b02151d5e25c84910eae225c4ec838c8eaf368c3fb8cb88a570ce419b80768973054c37a8cbd1906328425c852b18f2086c51c82ad0c5e190c338822d252a0e741e483ed110e177c038820920021ff40b3809f18d232b46a987571a6d32f60a9841318fe124410d8417147212e422892709973027c6d04cb787aa44ca36cc6ef0db132a627a8f40994b0ec4341406d80da19922f1c06f00e6042c4f844058442178a142c64308261bd4245862d0882495c14284049943368467a85611b39320e6418d0e990f06cc9024c839b9a15846ea4c7f8dea39da63dcc090322322263cc62f1cc531de2fe86050ce5272630085f9139219b2617c45715992fde5fb83df07a630ba611c3f907ea19c25f7cbef030e06146114bef994206245f74c738c8611ba630c3f907ea19d25eac3f117a92e0e00083df07a62e0a3ffc3670ffd317e023804d08cd07860f0802a8d1712a43454c5d9b9241dc6ab4c518c5a4a1a625c9af06ce24c24f7c9ef161909f60c18dba84e309c413e861284cf353413182671825309e6138c4b031a063c5f94c4b97fe064463f4c27984e32940c58cd29607060c6d74a9f9bf6152a335c66b153e2c0a624caf702fe2b7a623c299118d30ae95f8d129853319c622818d188130066dc8cb1032230ea53fc01f23d51a9e3568e4a8077027401d40f78d4e03da335c1450cd513fe30e8a7e816b0cdc05a41fd83fa13fa32dc4110cb5202e310880a97f71abc816447f817e11fa0ccc0c9033114d631c853497eb30ec688818119b127d66748c93030a304a381c7030d6e27d2181cc6f17ea363a0f8c30303e12fde61583d918512fd61708d3c93a337446f08d788dcf1b1436386c91ed2281a216c6e713a10a161cf8001050a0a0421645f78bee17fc1444bf1840a2faa5f6c02f1dc52fae0e481ce97d3344c4ebccdb02fe32ca4e8c9d713a102f605e80c918292f9e0d184ee943b28744094b4183e607b468b4b3d967a2d025f0c40100c52f5e092812b18b52f561fa843e97a30ad41c44241848233da5e6c54509dd2ce659c8d14979332540c38d66978702e405f8bb4897314a425c4bbd971605f25a2cb451a1522665de8d7a8fc722643f14b3d818a2cf25e0c11f025632625decd450b3e35c25d9cc3519aa062c65545f1895a17c2056c0ad19b12ec65d88cc11916063467f4bb19762334c0c38c7e9763060c7aa427388ba09ca5ccc181184d2d266e78d770cb2377a566cacd16912d561fa84a4959b2b345ff818518fd2b360c0817f17e5191e5aa8cc68157191c56680ab19792e566438191180d2e4e20984090a952e360178ebc9717149c2a542f985f205cc30642f98bf2182422041c985fa072417c4b798d4a1a8c5bc42c7858e0bf2554c04115512dee03a8b7a971301bc035851496f701c428a4647959a31ea27fc1b10c8d07c627f81f11a3207d46af49f98812474212dc5f90c16096a4e6c5f90c16096248cc5fd1f4d1cde2fb89f88dd31acc39b89188dcf171c2e089cc888f18d422346798dce19e43744b478b0a161c52c40158c2e1abc85390aa80270054009815e93ab2754234425184a245ba477c8ef06b62312535cb2315862bcc3948b568c7f18fc6238c4905ba312a467c6190c3a233a530c61921622cea52bca6114d6295a59dc6b906812c560108b7a9553011455444ff83e213fa2e7c6530b1617642e74b0b8046482a541c00104a62a0c59d8b4715562c522dccb0b0b712df61158b7b804a057a5bcc0fd13792c260c68cb68b7316e45848bf5032231ca5bbc17f030e33420f8c1f903e207dc1818d22815f00fc03c802d0e4a02bc397829901292dd65ba8d6b07a635ba5bac3df07b235a227fc4ff06070c0c58b44ff83e607ec68d40af815e13fa5b9d06b0efd2dc602581ff00ed18fe31f82df05c233825b7c4611ae12db660a8cc7031632525aecceb182a061464a4b5599d605fc64a49a19342309c67f818519492d4e09381291b152cc60fd8b3096a331e40c38cce9687030c0638bbe8e67031c5a140af8e6602ba585cb09161606240c38be6969b081410582f896832d0460080b71779))))) (q (q (q (ReplayFast.packedGroup 6 0x26f41788a83147617e430086710192157c1c486850612220e1ee8a2913de2bec3fd88828fcf00041cf87e6937b18042fc858b0ce61762387c001073e020c02c88070e1e2d3a3e6c66d156914462a2817302d614423a7c86505f914462af858b0b1e1d3c81087cd207226f41c3827521fe14424dec55f2072163c81087e315620f7418590ff0f4700040198b0f15961e8a3e6c58f2042034c1ee86010b16026c8ed82a3137a176450487cd15622b5c87f8b0f0f4f000401987a381063af23a7cae707121d3c81c83090fc51d3e04d830916f1121621689ce80b3016457c819b0e9e1e8c2428b1e80b3000401980591d7a1e9c2428b0495cf18042fc858b0ce6176434290f505850d161ae834495b32b6442c4a8780022c642c98b6488ff11fc0fd81ef165111fe5ab81ed16650f7e0008b65150e2b9c1ef847e95eb00045af8a8703a62b9a575c2f102e62b5612d8aab80022d9c5d78a9115562c92148c6010c1640e41488aea93732d9c56282e3164908de35282fb1506433c11b89b90cb227ba2c6c58f0b1a152c51c81749573219412b4a1985e2095a496c0010066020c0928ebc8d9b04940958ab88a2300045878b8f164a2b1457a8b5903e6144489f42578c1617e412b8001073e1b3201fc03f125a2862569d12102fe433c569856115a92cd612d8bf9000108de0008a87163208dc5b248658b1e40f2064c083160a032457e4859800221641d28864960f2dd40004afb800200cc3908ebd1d722c14570916314f92be657c81e915f52b2e59281e916692a86580812d16c528a65148aca941f2fdc5078b06807f011401f8aa087bb00041ed83dd170d2ac68898ab097f32be45808a7d15562c325fbc12f025a2bfa565cb0702462b2a58fcb2f03d22c7a145c65105152fbe030805b09492fae277806c97b338b4549831b0daa470a5dbc3e5235d1b3643686cd11cd2e8e2ab9146904318042fc88210cdd0246030805f06f100d60488034904320843394b978c5a2e5622e864308ae462c3394b7d9b5e15846da4b1b824204ac6454abf96362df22f0c5d9015617843aa83f7157d2c4e37a8e1e9147228c589445588aa06240c18bfe96ff31040c28be496fb39d42ae48e191c20c7a0bbc48d02ed2dde18d90cb03c92c266db8db10dba360a1b0c36116ee2c2464046a18d42335a333c6610cce46625bbc187030631d25bac3d307ba2dfa5a8c02907512cf62ef806f07da21c2598c58b0dea104c80b4b2d8dae0c82564c2531f86096255acdb31566259a44acbc3112a2efa135cc471211099e1338d671a8a09ac60a469d8d3a2f6a554c5ff1da52a6e0fd81f51a3d16b62d687d895330b4407e41d785ba075a54ac0df0e3d29ce5398d0907ba3402539c3e107b6340a52bc3f504b916562c585949493292462782dd18b1290e10d89f6923f17042e3891e943706fc3118242937707ec899499f808e0134639495b93be2ad452f41e18daa285404283c903c1217e3da8f8889d7217c2e3836509d500562e38014927713dc83d490f94ae47ea374c6ad0dbd0bfe15b86e883fb07f417f46b58d721ad2470c2010649230e2e38ff88cef170432e46058c86317c25d84ab0ced12ee2fe86050cd910e625d922a82af055c21c8cfc917700bc7cb88a4914707b40fb8d44912b2f0c05b8c0a910f06cc347460d80020e7c3064805805e00b45db47eb89ea1faa046c08d16f91fae27e89ba8eaf2b840c78a98886710cc65d8cf9031a3212163c89516160b1a350cac919811a765df856117b11a5e10c8b968d131fac68945e384122faa11cc0c103ee08e2206c40d0bc633e213ec27d1a25178e2068cbb031e3012150c2a119b5113e22786690cc6462a150cd7917be31bc6d585e31b1d08e611c82a10ea5178e45290070ea5055e21c81568a6311948d984668a530b0417e44b784c607ac7984429896e060c21444b799a206245fe4439887212da25cc2a7234112de5bb8c7c896b17fc3038670820b04a408244559982302c0c78cfe8873060c0bf8ca28867327c5a8440d881a333c0c08c20881b060c0c48bf8880b36ec0c38cb280db1014036855d17451016344806c875f3094651818519f90e765f78b9519f50d866798c9b02fe332a179c36105e60d7c461436192b624ec1ae88ba85e723841ac899e80eb0ebc1d68075225501b603682e6858b46c49674271a3262fc2115c24b17e1088611d8360836f07ec1794177890e14aa09dc13b186d055e65f818d1911054e34b86a1063d04ee6198561180d03a601d815e80db01b42ae8ddc815701bc940406d80da14da051c1e306350276002909080db02ac03680e91c0605dc0bc84b70146027409d810b0676121c03b409d9c0612dc0bc809d096a00ac21c80a302ee10347d886f5071a0e1c1388aa715a208ac08540e981d2115c6ee40e980da02ac37a81b701b6054c1058ddd08aa121c715817d21be029434e80e904422baa0a9cddd080a05f40db80db00da02ac243815702a608ae162810905f6081403b4153890e00a40be81530756042c4898ad11d4247520abc06d080a06dc51f80e90866103422a86f50c2611440be914702ae46dc1c38271153636a411591bf23262a4c04f839d1bb5105e3469174880b055c0368a3f0156437c0b380e900520b1c0528f050fee36a20dbc06d091a121c0db43e98c7220120dbc52b0719) (q (ReplayFast.packedGroup 6 0x260c30c814b00c6251c96a8331019244f41b789e102d205cc149890b19ae2eec660863b1992140428180bf13761a9a031c14b0d6e0adc1ad86fd00c620a42f992a284171bdc29d85471d1a15147298ffd22fe3fb41b487e11c7e08442ff822704520e241c3814502a20f7c015820b056a036c7a78ff1119e3f443e988330b1a278c4a38df911a116362008f930b4e163453783c913a9169e49a88f7116a0d7c3af43498b7617041a4458f8d1a38622c6c5870c7a17d22c5c21710021a1c53d45119e7e30aa274c2ad071900060008b12899f000433344a380022afa242c001172d113e000844e85df0004177447f800231fa04ec001013909c6000827088ab000450e4273800209ca128c00104a1114e000884681f7000407d439580020e52134c00104d110e6000876e886f000441f442f8002464a071c00101c510a6000918a8847000473643fb800246621efc00123110f760008e88879f00048c843b98002443a1bcc0010f910d5600090c48633000418c43018002434217cc001085d03be00080ee85e3000470242918002204a13ac0011c650976000861284b7000435442598c4e189446842578002190c2ff8611172a11a212ac4e91ea642ba11cc0011ea641320f8c6cb122d074e20086190dd63e145468faf1061073631c8a2b140e3c0c4ed41778b0e170417f40fda0ba4b3a07bc5c70ee1034e0698429197e063c60440d3885233f2064c3310a5102c61b28454813f10e423340918abe027a041c69b01ed016635d880a80ab0f542514051805e2c7201fc55f0d5500d641c81cc806707cc3944001974e0004019805d00c2146400089a90122013402580490b162e7456e887510ce2e12019c001009a012434c86a30a8a00cc21184cf15b100ce2a280010122013402480610ad215ac4e489a9006621644ee887f0ff62222019c9a901220134024858b10d62214449889f13b900065d58059000200cc0b781710702237c12d80b1155500ce02c8001006a00cc0b9816901622b5455d888d01a500ce01a805911be1c5400080b104aa02c42c7858b070e09d423f88df15661c542288b83007e18040b5843700aa020c22b896709ca482400f9137141e43d44b48033110100d602c800101622bac02c837b00021cfc064803500a205dc2c640518c0202c42c7902102d610dc11c84e500a1000602c86010d4a17e4000816f0702237c17e8ab306fe03f43368967175d03f635286990b1617642d3831c800317e4348870700b200d4000839f03a6096407e817302d20be40f88abb101e042444689e50a9627a4000839f0aae118427783fa83e300041cf803500b20d540e980fd05f205a40b9825903e22a7c27741f184b62cd435282fb04ae2d9454d81f084af2b4c17940fd84b2237c38a825680ab1a8c35280fd00aa1f8a041cb65161a2d5c5918ac315e6020c36681f31175096641b90e505cd074e1aa8059006a074c57586010bf219b411c8331157508e65d78001073e1a942c5886d060226e44b141d380020e7c45586990c02162c41b85d91022439432983ed007e476c1bd85a7101e074c0b98239148a0bca11ccb01010608e212bc6010bf21f3212ad0d91555032606d83f514810166064816f00b20e32069c45713d10166064817300b22862064c7e70c0217e406480d31846097211bc1271175034e30585f902e209642c585d904ae1a942c7874f039903261c680c90fce00d40698865139a026c0b592e116f1034e2fc860b04aa2aac2fc86010cde0e24069868507ea418a069c37105861a94180858b14d226e49478bae819300d43f383f91f5a0de2019c0830fc60004019839f0b160c4c535913321ba1e744af4051a07200041cf8051157901662c585d9104218042fc879f0ce501463ab818303122a5a01ac0510192034c05885730aee157c304860b0b16163c0b9816900b2283c1c3827508fe2c3c11b83b908a600d487b4237960e00fc3d34059816201620e9cab10f45034e02885770192034c410838c81a715dc2c585d902e628641c640c980a215cc3f34051819218343008051000217e42c580d3106e19b45d78b8f15221fec20f848481a7032430080510aea182c2fc858b0e8e176412c8ab9071903260b980510bf21804352858f0192408441b83010cda2ad402886010bf203242c790210d4a0c0441b866d16ce034c000839f115615d42af820b06f6050c205803f0a8a05ac0e98fc520721f8c185829083a72c9430085f90cda282456282e3125a259c58640c980a215a42ba8389071a15140b580c920720c2433540c981362de41e7910280a3068c28887e702d20324028823700b30bc456a405187ba157c300858b0bb220442c0865323b6169c1f6880f007e016450792c30e1e014457c8afa80b320441f6803f0b1618042ec91db101e169c32983dd0abe16cc0288a2915f62be40418001073e2bec02c819b100e1d2c0f48eb915022b940e98b2e84730f74000839f0fea2a8402c42378b024b0c3ad41f1966a00041cf87f515422a1c42d83de81931f9c1aa81690a2215142a3855f137a273c0648a7d16022b842e78afd04722bfa064ca0f0c1617e412c80c907ba066c3a58eb915ea07c49398b1715f6010c5408b270ea62b920f8ca0f0bf21804338860b04b203241ee858b0b1e433c0e681f113de220c57d890f12ce08dc1ad883a939f) (ReplayFast.packedGroup 6 0x14c39e878700d60fd41fb8d75235a35ea035c1330092002c6b980d900ee331c029873d0f0e026462b806b1aea00cc8d68d1d041235ea035c13300d61462029c09918ae22946b1400b80a6026462b8195001635846b1811f198e229439e878700e1014e04c811f0266315c6b180c90fc20e141858cc71ace068409384b3009214ac1e88d45008600bc5a58d79031e44dc21c8c151aea04a409a8d1d05c607a492187350e761d640298726826b2e0401081b3016617dc21b4127998e359c03581191af2063c2618c1515ae3fa42fb83dd257a08643fb411f82ca35da038c127064e0b7c1c28071065502f612987370d2d02660b78d7680a735145a58053097602f412f85f708c222740ed84371a3a221c44c406b834633ac014cd77032a01ac323802902d62f1a014c06b192a06543238b5d1af205a462b8bc91ac6149c191830108ae35cc09a86130082047c0148d7b0cea07bc75e87270e760ed416982e31a3a081c04c8b15170102661698ff108ee026411681ce805301ac64a81950c8e2d746bc816918ae037c6b1832308ae35cc2718d751ada0e4416982e31a3a451401490ee89c7050c2b491bc83df07bc1838d44864735840ca806b0c8e2d741808c951af2115c6b98135010e184c0238041023e35dc0b4852718ae0b1c6b18a9d0e760c8c3938d1d114607ec0d890ef1af50c06017802d18ae059c5e3413587aa2dba035cd790c1635d40ca806b0ac235cc22b8c150312359c184838c80d7182c6ba806b09ba138c2708d71026a315c017860d07ae011408f83011d79183606380b91ae6115c60a430180d613743068b4b0c4e3584451899b03aa04541804627832a0c241c441359696027486740718626228a035c06b1ae6115c3058d7500d635cc03891470c1a046409a8d6118ae00bc08f8311182a02e40c48d670626228c89982df1ac501c61eb84511ae101ae8a3860d023204d43058d75023e15841f0863d004601ac1888c150312359c18988a30c4d01ae6ba83e10ac204d46b0914700d601c4039811f016611846b88de3008a189c0fd85df1af518f6306811900d6012431e8d67030606246638c15010e46cc79f92c9005518f63058d7507c215843068119026a451c08f83131a8a228c0218627818e2e3462b460d8c1635d4024811f032a03ac0798c57198e00bc0c08183182a359c309845708c235cc6b8856106120c4c17388a30b06082c329881c8c17047c305860d1af2359c6b09149226e331c07583130302315c6a288a3182a010c309845708c235cc6b883d51176358a309c0c708ae35ca306c60b0612359a305c183198e45246bc411f969604b4095811f024a35d46b08c9518ae0bb60759147061a0c1417684d504b518260ca8b450ac249ea302c1ed03de3642168c2d102a23cda300ce6b0f9e1ed484d82e3114d17e643188730786224221ec4f5149509b6326843d04da3e6a2fac35b06ba22ca22dc45b085d173e34482e685b3173c16c835f06b623022e7c99711b20d644a9442d800a21a47fe43a79ff615721a7d14701910bfe31c867685d70bac7ed89e085d7169c36484a70a8e0b9c27a84ef0a820bac1528823074e3f6c4e942eb93860d3c1bb837117362e7c4bb89411c1e10b417f42a589ea15aa0f0ca15009a07820fec2a50da20dc41758a4505820cc48a381fc8b4f3f6c4df42a986620aa406445a3842a0adc1ac8ab682ef1b1c0bb456b8fa61c743e390e91fc21592286c33117b1142e1c089a0810b1b5404244bb817a030c8888bc6895712ac44f89270b8e24a2255c923123e248216ac493006a0b54768838b8a1614344ec42d5933a00d20abc6ad2165034e1fc84bb095500d601a8ff7258215a41054035806a082c5c48b7b01a60da48bf8e5317a1034e01a820b071615a429d854501a645045c481570a0507364d7806312e1055e58591410d6e13cc1b78fc5070e0e2446587a10526417437d882f10521eec73385a7058630ac0438277149a203436281cc81a700d4105838b0ae615a42a28b8901a6055c16a866a82af44440598a7f02e9034e1b78fc501a6055c81c914702e90b565c490d723ca2b5c233427d84fa336a0e6c7b50d6e1bac5a381cd2506392c26085a3085a0e9416a8a62871715a4198888d019247940b48be8806b124c1c580350b010e2e2b9838b171215a42b591410a0515ae2b985690a8a15ac5f4813723ca145400f85cf18c115ae09e856a8b9f0ab4904817487170e2c15387a10ce916ce1c388eb0719169e279832702861e8437190d50dcd15ae28a83f90c09144633a87a10719140e2888be884af1a5418e40358aa2082c12b8331069a13a41c582b30a522a4c0b49147006a00840598acc84af151c2a2820b0ad6140c32191db0b4e0da412b45a784b21fdc3af898300c6251a281c5450a76082c2b5864323b6140c2d9836906de169a2d9c5450a7615ac32191db0a06095c2d382a70711095e37b8ffd0bfe095c55481a51d960ac415987548b4f26644aa91b11229163624985511e9d140e3138625119108460a583670cfd082e96585470a76082c51a853b041628c42a289c314663ccc512420b841614ec2a38e8d0a8a084453a89e3136a12a40a58e910f9e1f5474e8a770d62140c7f58975056e20047f3893514de192c3fb926511e5140e1b2836f0cfe24d2108c20b0a8a3e4c430885d13be))) (q (q (ReplayFast.packedGroup 6 0x240a163c42511f6241478288f91e3a2402084c1091206139c48381578c32241421288fb09ee1b240ab85c71201042622081a309ce241c21284ab11f215144ff849b0c5a150c5c48b7b21e61444851804705ae02cc08482c717e912ae482842511f613dc2554543888214ec0d1842513fe2e245bd90f30a1b225c02344e788820014482842511f61b2485c85431206240449d88f889573d8c48044418882155448444418882241c21288fb120a377401a8575252511561b88710888310942a3804d23ea068c2be91d30af62dec536838c884b3a8c484437586ea127a1b9c61b08ee21ea10dc21b240105de32a87bd114d01de011801f013601da053c6bb1e261302026c80922fe0134053817706e618cc15781cf20bd0efe4b2925f128d0dce05381770c664af451941cf8a921504512925f138505de82f854902ee029c0268633055e26cc1c889e1056e186c23b84a91d2210943ea80931d3a20047d9893282ef18cc0bb9239088201320bbc4a90dda029c02686332472387482f8549128e260c15b817713b6192c0e7814b121649d441242eba42205e2053d05f009a0efc05382eb0c360b9c23b887b24be15041b9804d077e110617383e988ee1a021b9c55b143d0bae2a482ea814f15240268391014e0bae75182ea814f15041df82e7009a029c1b98994814f1afc0268541077e0b9c1f483bf05ce013423b86530c661104053858f0e0d11060268fff0d1a3eac1b2926087d311dc30d865314460e941f4855b144d0efe2a3905e814f100449180a7003216ec2558ffb08810dce2d289a4809b18cc02682afa4720b9a050c6930d1a0efc273404d809a0ab47ff8da30142181c10d85a107921a3c15784d106e61ff2050c2ad258e02840b8838d09a2190c1e4c4e507ee476a1b9c17107190af619981c515250a2e2af8aa2813b1b5c04e404d9e0a3f6c52f89df06e628c416186330a820af424e85bb14d22cc43248413142a086c02683c905150dce161917f08aa3c1428686b10abe3874254863302963f443e787d51d3a0ddc1b983711c1e16dc15b89451e8225822dbc6ed1fce2004493450d8abe38744be8f41134511568bf845520ae3ed44d7814b1fa225c449887d5056e486222ac2c322fe26bc2af8e1d0296256a068c0d108a910b61988a4506361b5c8a342399ca6001437b8ffd0fc20da42168897044e08e428645b58aa204d221bc137081d004e00984368647004c191442d802610b216ac01305a90e2e009838a8417004c1054035802600d2295c0130e31143e00989d489fb004c5f542c780260b1a269c0131f0101b6009806c89a3004c29544a580264782250c01314a910660098418892f004c51b440f802626da1eec013081d0ea60098a4e86d7004c43443578026125a17bc01309410b5e0098a408537004c51f428b802628e212ec0131459071e009835680ef004c509407180263962030c0131409017e00989fc80bb004c4fb405b80262792026c013102d012e00989d88093004c2f3402b802600aa023c01300ed006e6578c8b0ac232aa00bc64104b9004e0098016803318841ee40179fb621f400b8019051621ba00cc0170032017400d91bd1bad006e43e84fd11510066026804b0b6e317444d40178032006c458801708e20174026804b008e017c448861f1f0620c43eb829b10c6134c4508879113619242f085b4803b0484038401b803221cc43e801708e20134025801d00c2006c2a4886317de0ea4200862b1fca224455683a51ec2029c6a78dbd10de167c72f889a8037006c02f905f23fe210c0e38851112206fc69d4019802e017400c801d00c201242ab805b09160b5c458862b0a823f941d4850f02164a2216bc01700b6122c43180490aae21bc43e847105ee3d3202dc0490aae005c02d8061094a14fc437887d051713d42878dd68093104c43e801700b601844cf84a5142e21bc2878e98802f3f6c2688017114100f60b780c8802f3f6c2688013007a0134025804700920b5c00b8165184e0dfc1454017808e012461589a1159a0dac00b42d7807a317c2ed804d00b6011c4248871007a01240b28c2717660dfc16b800b1cd20a6442145db808e01244d08acd06d2005a009c049008e068c615854f008e01240d189a100be01740308acd00b60da400944d1808e01349158413013e16ec269805f00c217e426885de802f006400b87888b2b397c2ae457b82f243e40be42138426390225dc56b1065114e05289f8886f18d412e821f14850f7625484011ebd0e467ed897286e71bcc1b98219086e176a191c20b0af50c0618b8453228d081e09580c50f9507be5be8cfe83d333fc5cc8cd283af00f44ea41cf93060d9c48541b3825e08d40eb41359cca1652093c62517c1047e17187b281cf0e5c177409982d230ea038c1ed0e3d01ae1f0812f0e4500a63ca8174801700a46758099005233ac005806b16da3254663818d1ace0df46b080e718ae01c45e391111ac60a0c16f88a320dd01c662b802919d6002c0358c95198e06346b3837d1ac2039c6b182df20de315c0148ceb001601ac64a8cc7031a359c1be8d611ac62a7439d8731133607ec0278d7b045a178a035cd7700521b92029c13d228e03ac8678e2f09aa0272005c11f0132002c6b980531ac201c41fa806a80e3002c6b980d9009214aa035c3ef1ad9014e663800b1ae6) (ReplayFast.packedGroup 6 0xbc1f080c3024f049c021838106fa002c32784b71b29049e76e8a8f1afd046619d92ab05f5043e32988b8820710d41f780d52375009e8a280270729040603f828c81cf0fcc54980e70412457207ec3f520a1039608e802f00820f5c28440ab98ca310c0c78be2814f2ee45da8185177d028e03e80150c5a028c24d85450812483484583e72456257488840a380fa005431686430916028c05282ad159219c2051c07d002a146c0558f050fee028c418882f10521d943da8e671c2212a428f851d0be603941cf914b0126052c053893e81cb12a428e85f3155a130470e81bb136502ae24584090c5a1bdc21183cf132215740728871150a02aa072c6f7079e08a4113805d091618b41f383c709c23a0c8a5802b02e605ac54c40ab8dee0f3c361836a814f286c46340a38fee3b844ba89b50b4623ca00ac0a30d86005405580a700fa039407e89b5121226cc31d85c70aa61a9c3b888c70526065a07ed17f01fa29dc47891c9126503f62e38ffd06d603f449c88f31d26235207ec9351d262442072c0a30156029c4d78a75058645fc47686e11bf216ec44f882f14d21f147fd8a15194a2832051c0150156029c0518149135d028e0268617029224244d988c704d62d8200ac0e5029201f407286310156029c02688c7037e26bc37892391366387400a86c706de4b3c82e86d523ba028c7329225111e09d408c40e58156029c03e8e53136a26bc7da88c70dc216ec2de80fc8157029c49f8149014e24fc055897112ea127c4148e67111502ae053893f11ee45fc45e8971029225d42a98390814f01f405380ab12e222f407286310a92393415789730b8e040447b84ff0ed6200a080c9730952052c01f851f032a1f3c27e87bb1cca15bc4b540e5917a085430b833f155a1fdc4ba86fd1052399c70881ba8157029c05585a311d902ae053807d0156393403e8617067e2ab43fb8101056e106c10a92a301c902ae05380ab0c2e168c080c06311e5039610a81bf0c2e0adc3f287610eee39c452e8ff9047a0ba445785c90b96040c0a740ab80fa0adc05384a9155a161437680e50e5601f405385a30de223c436486c711aa23a473280ab021d03963f287610a9218c425480e506b208546fa8a1b073e024c90d40e590321edc3f2861711e2171c70e85970cf20b8426240a7809a0cfc03e80e51f6a029a072ca750c3e0732053c14b009a12a40538975126a0adc4008f6d0f1d029e30b82ba80fb040403e82d1043a013407284010952029c2dd81ab05923cdc0a281551bde1f440938f010c5e07843a48a7480fb03940d584a90202013403e89b51cd6049e1d286bd0fa21f3c3e98ec50f6a20cc80484c705c63972072c07d130645fc080407d8202029c0d586bd029a1644093882900fa013483c89e280fb049c41487b70f52029c0a68593035606f42c88031056e040411686bd080205742549005114e07d4260842101860b8c1f280e50e423ae4820809500fa4702072c04d115d038607280e10a450536093810103561f94804814c82bb0d6c72e414d829a01344f1414d86b639c2093c1ab0202049c7338e90824f01344f1861f00c5040605381ab0d7a1614376812709520404430885d11a2260c31181bf056e0d6410a8233047e3ba411e824303f2053c0ae809702061cbc17488550eba1dec3bb814d1d8a38443958599211e0e8438b81af04c6076a11fc359056e06fc25486bd0ec61de436c82e50db627820a7c21506b20adc0df862309521af4392872f029e08fc12187630ef21b6417286db17d9076e2ce81da847f057404b414f842a0d6415b81bf0c461af442a8a5b029e025a119c5cd13c105761ac807b080e0d4a080c1ab0eea049c1d286210802029c0d586bd107a21040ae87f7020223ca0aec1ab014e057447885bb0b8e23b43158eca82bb16ec3ba88e302ba32a446a41278356049c0a487751f2623ca0aecffb0ed101660df846d115a1fb40a287ad0f7e0162093c1ab11a205740a489e306be2b8a080c6fd024e20c44178ec50f561ed48048427231e07d40de807b07c6030c76040a78786029c30b81ab0d7a04043f288291ff2234402686fb13c504061e181ab0202260c0a489e30dc245fc46841019c2212a435e85850dda0adc39589e10d8e1b244ed89bf1cca200448540a7814e0f0c4ef81010356278c37090bf11a104068fa89de814f0f0c0538e1d13c1029e1e189cb10ba218425481ab0d7a029c4f18f830ee2171474a8f1f105e06f41d187db0f6a158c26280c702063ac2053c85d10c212a435e804d11a2188c0df8ff9014e1f943f687ef07460e84733871d0f7e1d9c28e84c50be6101c08181010aca158c06384811d621ec43d787171d720ae40d7915703d608fa0d5c1ab128d07d625483a5114e04a426041ab8c420e94200884b109e161473583c31e82426c3e887cf0fa616ec0fa83e50f561ed44198421200a229c23880c302521c8400181ab14f6195431b897115123e0c4ba41ab835608cc0e043538952085415b834b0f1e1f4c29142c786363d4c18e40ab9cbe3fec1e68f570156121c43842a5845205541a9426d8b7e17044d141ad8a8209b20abc1ad120e12ac0ab88f8835b042416381ad11f9055e484810920ae241c0ab8ff71205042608488fd07fa2422084c90911ea109447d8905021223fc36482c7120e0a947fb8833006e)) (q (ReplayFast.packedGroup 6 0x5940a480d1054e18ac02580971d42035c1ee86610522033470e80ab1b1634e40198cd681a3035c099804d01a208343aa85d91bc60ad2068c1a306fe0e0406282e700d215040b280a9009a3a8406883a701e903461bf8381018a02a40d1804d1d420b9c0348165025e05240b8804501a2047494f827701ea4b8406681271992063c60c4127824e0d0c967826d18e200cc69f40d183460dfc1c080c505ce01a42a080a9009a3a8486b813f105a034209fc4e10ab90476054804d1d4204bc08e92e101e904be6338d851a6200cc669411d819a19ec08e8c5b1a4a33245a982e30441047608e812799ba1b7466b411d86864b3c1368a71006631c207accdb18de363c0198d3c81a30c0c1c840699e0a01340548e0b0e121c2c6d18615008a01a494f81e3019a03440728359134e26bc92f898281cb0efc4b840d191d216c443d88ec819b0e444d9835911e1031609980eb02de47fc08540a9969a02a2061c277184d02a640481c8812f1244545407b9492246a034c68d04ad0156052825314f2064c1f7805a80a311640684027804e011467b815d1b5501160138045193a014460e80b7031603145e740519b5601a40138bcf0186049a013c027183a011464e8241031603d466640279b5601446d2812f012e01442308d9b08ae367c7788da902ca03340288da5008a327426680a918c604740178ccd02e22f3c072805507e636b454a8197004d0156072809700a236940548c63008a327409f802f00f605341c78054827f079c013813f008d053601791af22bd039602880a92509025e0288da50356366c1eb80a918c6025c0228c9d023a00bc0728cf702fe333412081871b2a23ac0058199152903966d4814d0356366c0288da50152318c6d49285008a32746d5856d1c3a03940c6802706fa36520d5c0511b4a02a404b8da9250a456c20d84311b3e0f848368045193a02a4631874311c9065e0fc81f4812f01446d284f7028e01446d28045193a13346cd80a9250a209c8ad405180a206bc67b80970abe011464e80a918c604740178041048205fc0c38ccd1b2a23ac00581991d7a06bc02281ab1b3e36ac12083d5032d06be0d18050833307ac0fb8d4b060e35fa065d11102e901460dd8d9f008a3274054805119ee09040bf8187199a36ac6ca88eb0016066470980cb02fa06f40d78daa837b07e40fb81bd1b5906be26b8d9b07aa132c67b80c7008a32740548c63023a00bc54a4199808a327467b81871b2a09040bf8ccd11d6002c6d580c70152318c08e802f1e7e11841418d9b1a960f540f580570e760ed416981af04be002c0228c9d0152318c08e802f008206647988dad045a425c32741bd89c635fa028cda90376367c0228c9d0152318c08e802f008205940b88ccd179e06340618dab1b2a45841bf837d1b36002c6bf83d503ee1c9c0288745099623920ddc3f50a3205040d5c045037609020aac1a305cd02a6054816f1b5104be1f08126818b058c66640a99b5233dc0228c9d02d205fc6664097818e367c06280bf0172358c5e78c1d091206f2022cdab015201142b892e080a301445908d98808b011404b8155179d049e22b8d9e808b01145e78097815201a60b88da8808b01a46d280451b3613840e69147005a35fc6d2812f250a06ac230802722b63074390807588364672022c127199a01ec01680691afe369409780a9026644a45b4804507ae076c48e87270e5e1cec04b841b03c2318c942913f248634b4169807483c307848a341db80d235fc0ed8027250901a6054837d1b2a01a460e8127031e33320fac3811ac5049e05480f582ca36a2034c0a901ea01a42b68da880d302a41858d4b1bce033456b8651228e318c184806908ba2da421c8005026644a41c084c3066e002c144853303d6086456d817109de049c6d240f5815201a40668b6908721a5409984d909c236946cd838106fa01140058d9506a236a40b7817118c62014094845722a6367c94284971b5a19d40cc865904be312a054c0a91b52157c0fa80f50a4e081e261814f86e2157207accf7015203d47788ccd0302053a07ac0a90abe4b82054c1f519ee08f40548d9b08c202a46cd80f51b4a073467b81f502ba0c448a3823281eb02a46cd9149199a33dc0c08461183902a667b8b69008a08fc09b9149199a2564631802f043a35fc0c08183226e44a460e8d95004a007c07a831704b60a34005820701520f6476e868f1b59087611f9149199a087467b423f83ea451c6d283d719ee01140fa815d046608f61b68ccd043b060c10e423398c600bc67b8da5025a4a1475e80279afe07cc01341f589b207d41198226804f009c69642339de236a41198431250908ce9379284844f1544173421d861236520fac4dd16d2078604e90ce83b704c40758b6903da07cc6a58d2d03aa09a20e6c3e108a2367a0ded03916d2091c12783b88377115c6d541af82d636a2013cd7f16d207b40fb81fb1a96358c0138dac83570114188819788c2366a0aac0c3016e05520aec0c7017205566cf814f88ae30720a6c1651999049e696812901fe2f3c0a68d9f029e049c1f28dad0a563b746bf832b0efe1e043ac8003113a408c12f822d232e193a0a7cd2d01fe02dc0608c1d1ac60e0476e8d7f22761dfc3c087590e5a227489f825f218e3332093c043025203fc0178126829b2f3c021812901fe) (ReplayFast.packedGroup 6 0x5440a6802b078e11ba0c9c36f1f8905ee32d802a802b0cc400a41778ad2082a0a4c6c9095a48840ad41478d660adc2f840558c6a02940bc817b033a00dc0d080552466246422483ef008e07148964105880a344a072c3f701b2011a070ce67095a056c2f7872a81bf0af40cf8635014a0d5c10d84a4813b100406f407d827a016a033c781065d01361258205085629b46438354807b135404e4007800e412200cc653064500561b78052802300f403e865300223f6c0a48019009a269c92f801505ce03844cc404d809a3f6c0a48011007a08540728067144a259415b835924a503960268fdb002201f4329803d08360064082819301c9041617380e18a9e14e2026c04d1fb6052400880190d6201f401e88c7117a239c02c86ef056e161492f922905ce1f9429c854d11aa1b2480e407d80223f6c01e814900321ac403e89af12e201344768359042a0adc0aa8a5f0b86150423687e50fde38443b3877d0696286c6ff82e880fb3f6c0088149009a3b9402c8067134e03845124067814625540c9899880b3239c05188da80233f6c01e8019000a42e400884f114be03241988a931c3a0162008d245007a006417383e9007a49141738477009a186c85c80051fb6006492f887b039e2964382833115261b54008405981fe06e4033403d829200f402c8f0506ee01344a1819712f5016601e89d3007a016403e804d20ae239c070c5a312c901f629e8a2480b300f40a489a6807b052401e8fdb1e0a260a01ecf05007a3f6c4e1805913be42e403e4059809a00f47ed88d11386016400c86af029603844a380c90952387407f90ec80b33f6c8fa8058807b150482d8ee5007a016602680191c9a068c92288d113be13ac4a3403d8a8200f429e805881c30adc461821506b228f202ccdfd0b4d00f62a091ff00321b2477286ef1c3a129c78289df128e0adc5fd40199e0a01340d58019007a05dc1c880e100b20b0c3158643251604140138359119a180447341059382235c3a08a2280b301340bb8391003206ac02c819311ad01660bb83910032064c7828059028e013408288cc82ef05dc0d58377146505de782817706ee27820bbc059028e42e416185a506ee298a01ecf05009a06ac00c817702de009c0cc803d07220d64466860111ad00f601e81768333239c1ac80c9072105de0d58f0500b2051c00c804d1b460b0c0138225119a235c082c5a511cd016602c804d0032151c0cc40e19d4242f41c640598032151c74b82b70356013402c88e714460854112925280b3151c74b81a323ea06ac0268f05074a016446b8f410c0213cc6cb926f023901661d280190a8e3a5c15b81a3042a089456790a90e1900660d58149009a3c144ca88c512fe269400c81470a8e068c02c8e96803305244d286bb1e0a25fc02688c50c520e940d5899508021be484d81bf004e0e441b18231047642e43c9900505861ce43d4847702ee399c00c80e1020906ae0a48541257a1c242fe86930a5a06ac2ab8f0909de0a7c6eb41999e0a066446641ab809a06ac0d688f0835715040ccc225004d065e473819386b2009a08cc11905ed063609e806c83170ccc19a8046816302c40f4415d830a303a0aaca310146297a0a9c28704fe0a220a6c087252e263c015413f99623444297818711d636e2097c62d0889049e4998915121624447868934813f04f402583f90562103c159840b013d005e3798016823b082c2c1407d80fa274a084d1a102f103d610a835d02961c04360834b0fa619f441982be81e3052c80787011052399c36040e78ae615dc10540df82b61f443ea8e9d0b150126292804881af4254937867481a30d6c01340cd8c860a42062c0df12d9030e1b2805280cf019c80440b581ce14a2057c37b0a15025e231809680271a7c009405380a60e12055cc2f17d102a605d80ae812f033c1394069977a05d2030c4a30cd5014e01b8386808b29940518a34806f3f6c0348061006e02d41bf83810636014c0b2804504ee3002022c37f0702011401b80b5009e0184034805302ca03d2029c04f0636054c02280d7184e09dc89380b30c9210541388053018a04ba034c061033a0dfc1c08037016a0c6c0a9841702c2042c07880c3211901861bf803707020c6c0648e2d051e058436a80c314a1014e068816518520b7c1718d24809f0b3c7298b76806f04cc06b838106fe00dc027888d051e14a46f38205085a011c02982b5078a2942029c13301ae0e04027828f040a011c1e8837f0a5210b40b7816d05a609dc188806117ba36345d48ddf187600b40fd8053016e2a3c6eb406186fe013c1c08529085a09e413b828f036204cc06b8205034622340b7825d0eaa075a027c0a9006f04cc151838106fe00dc446828f058214a42258e2f048a093418e816f14a22ea40304037855a0a8c0aa80ab008a01a404b838106fe0a4c116804f018a312c0668109136a18ec30c803710621f5c90f865f130611c47c88999002a269a027cd851b72334c0b7817118ce2f4c45282df25521cec398804e8157011404b838106fe05840b280c901560a8c07acdb9018a034663682df1b1903361b3835b12690316501893e8157058406480a9808a01a43fb80978266035c1c0837f059e1f847298df3059226ac7a9831d03fe2dc494f83c503c901a61c080c501521bc4099804503460dfc02682e700d2)))) (q (q (ReplayFast.packedGroup 6 0xe42001c22d0052009c01b802311d600cc0098c8b19ca048401882dd03e60cac3c0872d0006408c6748039153a050201cc8eb006e302c1888039016e059c5df4039855a00a41bd803722660f4402d813d1a1a03641eb81a91a0d004e019802311d60ab41168029004e0dc401b812b011203b41478167021647ac90a8039178605a4039801303361d2c3a68eb90f0601b416e81f3065501b6607890d1789004e2af8ddd0a6e01b483284510dae004c27640898066008c475822d0052009c01b812b01120b740f9832b0f02000c0e0800d20de0502044c15d191d00ce01188eb062208b4014802706f600dc1478313219e2d04019812b0112303c62980b9005e0b7c899879b07a213ec02d81371a71022616e832b0f021cb40018092806733946748c4d0c7e07c48114023851e0ab415582a3045a00a4013803700662b3488880b30046007c04490c9075a2a94065810b23d605e4039811b041641940758c8b19ca34346858a73008207cc70e8b431c6903ae26480eb05ba07cc195879b0f021a744ab86a081d7323c0bf8cc28067433c1898033025626145a0832b0f021cb4001809318a6229466140938382408c006911918a900ce6268cc100663392014c37b00522f2c01b8cf1020230640c08cc906f600a45e5816b1b1900a61bd803719e200b404980bf005204646c780eb006e0dec1b88cf1023204b4189814f1a9103ae8a480eb02e9053e021855f19e22b046c58d8d1b1e115c2288c191b0e06041eb8cc90a4e1574265811504ba3644302859f077903ae1878b5b026203ac6c7879506f100a61bd80370052046664c8cf1044605fc4758cc880530dec013803719e202fc096819b0e963ae40a7823b1a4a08b40498b5b06d206440c482e706f62d6c0758131061e009c01b8cf1017e053c11d8d25040a024c0d6817900c200a4105811906f23d3a0d6d14716b604c40b481ad09ba07820c4c529049246e40c48174832304dc1808529049246e4030818982fa14ec58a412d96b604b45eb8bc10602362a0a7d041012a332403c88eb183105065bf8c4c82730a7c605412584fa46841c4411f9342452405840d999e234341328d1481a7190c24880d30d11031e09c88bf06b622da05ec22502720d640de409b9b7630f40c88cb280df068c0a0806f01b20fd47d6804680df13bc03781a109a101be19886d7066e026c01b80c706fa01bc1f585d110e23ff405e84d509b20c145d680e504b502f68a980271ff61b5c05e832505960b340da811f2222094c120411fa2a6143c133919b084a17d410640bd8402449c58a8c2681370df478783311ca6009c0d084d104820fc401b80bd043205b40b1809b02a612cc0ef817a818f083c0d0826280ff086c03f828711e101fe10d82a3001601fc5318fb5080627841618f4d04de20c432c87ab04ed01fe144821a807718d4052803b05d501d60ac81ba80af16cc29b86890a4e015c5ed8d0d1b96157c1888c390c1206246da8309158201d46e384e1029d01d66868125018e157c1ea80750626355203ac0ff005e07b4390807500d1015e29b816b1a1a049407f802f1b961a243508183030236d461c807f2222047c146846105061cec0058dc71aaa07ac02b411f9742343435085370abe31ac0ba811f222209fc69c828105f2097c1289038853f30e42b08c3485270a3c198888d0a8a037c71482c1210a0d3c190869b1df50126024828e82134444084429186be0d64119414d8aa20532144c0d107210a1e1ae802684f31b445104277874a0cf41cd81b924d909d6072836a835734449668db8831b260c0c692cb12f106360c6897f1d46169c1fe89771fee06ac4be40e984720cc44468999152606e40e4802704e60d7446d8a25067a270c02a863501d109ce0e4802704e609d446d835d0fc2266213ac27304ea1f8401381c913320d6c4aa827714621adc13c82930546245431d8e4b144a171c519427986620e3213bc027039226641ad8955066213a2139c02702d209ca13ac16f004e09ce06481c912aa0d6c1af899922fe236a138c4d3055a27c2136c3cb0da509a609e840e84c70fe40a18046824f300c60f8561184100460088126808b00440224069802201a212fc0111725095e008843c849f004416c424980220bca123c0111715090e00888ee848300443fb423f80223a3211ec01114c908ce00889b08463004452542258022262a110c01113d9087e008896e843b0044529421b802229da106c011126907de0088a1083eb00444da41e9802229ba0f2c0111415078e008892e83b700444f141d7802229d20e7c01111e5073600889ac8393004451a41c5802228ba0e1c01114cd06fe0088974837b00444a541bb8022152a0c6c011130104e600888d2825f004450040e580221b0a030ce3702e9012606480490c8a18bc7fb86070946018415691470e6e44440b3866a80c305b401b89f28093071406480490272476c07284e480930aa4156833101923fdc03089f31232183c0dd84b5016a04bc024818d0a2e01b2024c011043e183c0e181c502d2152c0248ae9167906ee0e2849509221432030c2a901920d3c7fb862f0492059c8888060835f0c248a38528831b04e40c641ad8afa103c2bf41ab8d5a1b2427c84bb1f09028e0518964833f16ec50a4199873200aa0cbc56d02ed05367298ffd0fc238fc16786110452) (q (ReplayFast.packedGroup 6 0x7b4686831106e20dec0108d110a4e05ac016889502d234547968c4d07ca2fb2010c0370042344200ec01d189900862af83690006009c1bd803702d605dc0b482ad0311003601b80270052000400183130622001c004837106f604ac05c8181004200bc07f82df001a00c413281ed198a35646ad80f306d20c3c18b803302be4a8401684cf02ed00ce293822b02f900b658a855d0d1e137412d400d8172335c014800300020c4c6aa81ed1bb2009c16f80ff005e04ac102837106f600dc294906f22661e6c195800d07a2015c3bf845101b61d646e3804703b204541d9894c8043001c0c08021188a31bc1b48003040a0dec2948c6d0a4e2c540e54021800e06040148037004e000418983110012008466d81691bb90086000801d826244a40f0400996222cdc09580b9030207b457b8bad22922e840188ac702d22ea2003c36f006e000c6058aaf000e007401480010626304c0f6812b062208140138009060210dc0078be5186a30c401782df196d002601b8c0b155e00740f6812b0622081461c803317ca04c40108bb5005a010406d9197056a011c0048c3f0ca60f44618859f0131010661c8c0b062230d409c83e11d79008601b8aaf009a05cc09d858305cd007644a804d0e65003e26d8443069e00948dc4007805200dc605812b062200040018205004e08b4155824b112a2ed41898c1303da001c61889fb187200245f282df138a413c280806680132abc8a384df03c1001e014800300020c4c60981ed04962ed401b8895055a08b4605812b004e001c5f282df062227141ec83d3187e447461640078006092c5da802d006e22541168029181604ac557831100020c0409883131872304c1eb81ed00123af461f825d0271000600182050052009c01b8b1b000208b415182ab0496093412280210082140c0078185003a025c0038895159a029c59c802d03f601ac0d88a51018a0504076806d18620f6471a91330dba0b4c8f58c3880db16bc047819880d707ec0168041163627d40628141001230c40358c3907ca1e12035c13d0815002601681b722621cbc004401d955e23ac62440078042003c0c2803700020aac151850300060914126824b045a00a458d8027012e225456680a700d627d40f680c5028201b40398c39186207b4016804107ae133400e8725000d01ae0d8831503aa16ac1b480fa801f00dc00082ab0546140c0108003049a092c1168029163608140138b11177e025c0168895181601e404a872f0f321ce43a18a9d189a01ac68a806d1a1a01f4089800f00e6341c1eb891d077607b42cd8a5119d101f65888f4300e7117c22d406d87f201f2035c04103f61dcc5db8d0b04d23432010c0371916000c000824b177202fc0168adf049a0aac151822d00522c6c0138503012e0c445f98079012a1cbc75c87830e96066c01081b1192607b40364021804e00a401b80030002093456f82ab0546140c04b8acd04962ee41168c8b017e2fcc03c80950e5e1ce4039802100d600ac208842e80e703740769119188101ae01b80291636322c001800104962ee405f822d049a2b7c15582a30a06025c5f98079012a3ae43a5819b0e5e1e0c188802d00d6009a010c03700522c6c64580030002092c5dc80bf045a093456f82ab0546140c04b8bf300f2025475c874b03361cbc3c18acd062200b4013802107f601ae035806d8e4a0f4402d832b065a0b7c2828c41027a32ba035c1fb03da32d42d58c928003000c1b78089005200040358c9303da010c01b8c8b00da2ee405f802d16362fcc03987211d7a3ae4049917081331b742e940938836157c5668c2b048e32c2039c00106de000c1bd8037012632ac8cb8cb500e60f946574073812632ac102826900e614a456d409395be0f8c1ed8cb5194e02d484b407381b630ac56f8205056a01cc655844d06a9022606780b300424812035ce29000500060018e29005200040f6803713ea00a400081ed06de07ec6ad8003040a00dc06782b52286024a000c03700522c6c0018ea105a60cac3c3920500420dec5f8808900820dbc0368205030a026415a80b3013e000444a80a7187219a4016806b1689026601b80cf01322b32049cb37019a27d2000c08900820dbc036803700522c6c01380c501262254000879b030a029c0a0802d013e44cc61c813907ca465c59c400185660dbc001820506e20dec01b82d323722b6c8668f6706d22cb42818acd0282128c58a809f02d2160c331800081270acc475817f15ee0332044c36f00da00dc0148b1b0006022404980cf006e3a84714920505a633a401081a716e60caa049c1ed1c5233a2044c037177e00b4588800300520dec44a8089012607ec0f68d1519d206c486683150b5a16ac29480ef0a1d024e01b8bbf005a22540448d0b0082000c0148027018a31340498d15016e0f541ed8d071a0a0e4c8a240b7805a44cc1699096812700dc6858bbf181601e444a802d000600a41bd85bb07c61dcc71a91330e5e3cb4169917122ae027c8dc841b1a0a2a9c5a840898082000c1028029004e0dec01b80db232e0ad468a81fb018a313404f8d0d1e5a0f9471a407387a20f841f18047195e2ce409e85e280db0404036816b006e04fa036c0371599000e013800306e20da41478240807323ac080894e806704ac018c02f05be44cc27d879a80470a441c840138486) (ReplayFast.packedGroup 6 0x1d2050cffd0bfe38fc1b280131ca61bdc1ef838880bf071c26e855c8027000c72983651c86004c06182cf0fc23ff43088229138e06840a8855d09a200ac1e0805d050a21c2009ce5306ca030c03782cf054a068496b809b05921f8418684d102a226ac02f80a10055000e0d18003014e394c1b2827d019e160494b80b922fe004c03940cf819e0d9405380b91ca60492067c365014e09f48a084d501ca0bc2001c3650005008636b802111c101ce1b6900100e60e0a053c365000645fc0d18e5306ca1f848ef91a1003e027c06d80a6813f047c04f40cd969200c2065c52f20022fd2062c1a30826120c29d854f23a6007a030c14b0af1015e0308057008d02fe004803081730ebc4268c7a816f344465881871b7102d60e782990419023610c808c816708642fb81531fbd00be004805100d5000e01780028013002400140a78ca611aa024c0490005027e329811c813342fc001409581ae000a049c3c90005023e63b8002811b11fc001408b98c2000a044cc510005021e32991948107194c5aa407d8ca62bb203ccb2b000501ce3298ad080db194c332406ba55e000a034d0550005019e8ed800280cb194c86f40639d6a000a030c5d70005015e2ea800280a3190c001404d8c5e000a025c62d0005010624a8002807b1244001403b8916000a01cc493000500d63398002806719c400140318cea000a017c00923bd00b62a280de804312c4136400f86ba1c0a001c0210006003c016828711d900b60078021000600b41988a930372297c7c18877067a20a41cf89df1cce38447da891312622054518402d8042003c00180d112e1000e010800f005a45fc11c897111da37e44148e6700061f847f98a30805b26bc010c2c31d460dc47e680210abe13bc007802d005e00cc07880308067003c1ad81fd129100c62ac89ea805f1b44721800f00421adc01787b90e363c7c60d900f01fe0d6c064855912a100b672186d10042157c2778987005a00be364855f1c3a1f0c3ed881b0a26158c2b291ed021a06142388195030e0c9c21981271b620c7c043852701f100b60078f1f0ab2264a014c1a3003d008601092cb05cd0086017802d001e00a45188021141a0b9c35b81a3047226bc0a58f9321d2277c3e9803b10664a72017c02902a900b6007802105ce065c07380350aea3d3a014c003004228341738029001e0a4c06489df01fe3d34417885f058500a64d78021141a129c00786b712e20d6c15b802f005224c47f78e9d005a20d42f286fc805326bc4b8802f05ce14ec01489df056e003c7da88dd11d900be017802105ce0d94625808303be1062017c79705cd00b636482c28053003c173923b068d008601082e7004b068c198801e80433a8c0108971001e0b9c7518023002626ba011c14b00c60d6c15b85eb0bd20d2c3c8852080433a8c17390851461007e1c6800100a500765f483091b1d005e08f811080270da40a6400f83ae3a8c0eb800f03c6079416186c907fa071472181cd028e07f410f400f83ae003c10f836f03ca12f4161825704621b243598e43039a1bbc15b927d038a12b407088190dbe16ec82e81c30b0e15ac3a8400f83fa075a006c0ff1f110026007803700120b9c0068013091614da009c0010012003c15382b10566122c029825f1cf60ce43aa8497245644448a5400d801e003473d40098026003c1598001006e014c004849b0a8a160c87982d68013005c007803705ce13bc27e853f0aba1a2424c8008802f003c15682a7000200dc22a92770c5a102400b86f31d9a1a340298439090a09e404685b8801f3fdc00e800f054e083448a8f931215007600782a7055a3fdc4e3820d116a0a1c484400f803e007417380010d9e0ab401b8021001e37ec03a82471b563fac120400f895e1bd400082ad006e291c007844f03c20e72010c00100a60b9c1598037037609c4248800f806e0ab45238537013e40e4007401d8002007c36782ad056200dc1c5801d00960bdc1e285830a760b5411f81db039e07240f484010c52084c735401f800200dc013801f0926479c01082ad054e00dc52385830212027a010c053097a00d41988044803f00dc277801f09fa06ec17382ad05660004029802101a612840c582408043000401b84ef003e13f40dd82e701220a9c123802100d24444206402185ce02442778ba30865007e17382b3000200dc22a80530ab206ec29b849104e1007600081a480270e2c2c6400f897205e2006c2b105660004131805280130a9c0008037024a0ac4159805300ca02ba003c0230025000e14d81591fe20ea2000c00700020a3408088eb00060c4c1028029004e00dc004800d16222cdc57b8bad174207b40168457158e2e448a38561044d003601b837b00060814000800711d60404146827b061e002418b808b019e003400281af05fa0bbc18c81152252003c028844f2355003e773811d0b9d003601b80010072001a004c01f019e10dc09b89fb226e4794301803d00c1001e001800106260814014802706f600dc18880070012003421b830f06020bf400780f32292110c233400f8002000c1028437003a46e40078025226e119a00ec003006e092c0ba400d805200dc00680010626009c18880070012344c0008029006e0c4c67481ed004e0084660801d005b0b7c954402180020c5c1878369005200dc001831319d2))) (q (q (ReplayFast.packedGroup 6 0x1b40ca80650acd01b600f8389061202ac59f40658a7e1f6c38d849f01da052c04e4037828a000401b80b108ae2c0c6854047828a000c00e80ef05ce11c423b8005008e002c000803717623fac97090cf03de05d40c1843b2575011e1738477000a14fc32c8047064e01540a580ec80ab027424f882f0f76015433c80d0808f0b9c00f8195008e052c04e849f10661c742b280559c3a0342023c53f01d9007600180ef00ca00742ab8055004e011c00f806d09b2050c8de91171692000405b406d85ce14dc6eb8e1d090e12340c58006808f0194173819d034200dc00580471b9e033423d847d237a375c0368071087e05b4944406d8412080c1078d3b1aae06cc6c64047806e002c0d0819d1752007403280ef090e114422b9117008e37241888c3b1bae079c05d83d700da3364056818f09ba07846dc8c6d06fa08dc6c6406d806e002c0b1816117ba31b409480a880ab1024052844700aa114c2438b0b0755007600e8dd701220b9a032c0ef00da0194103841305ce001423b8dcf021e115c8bc80cb02c602b2032c06d05ce001423b80ef0aae373c06a806508ae020c6df8dd700fa14bc5fa80f30102000c0af407d82da12fc636406d85ce001423b861b01de03c40ca81a1006e002c04384cb0ba203846e78ba517ba159c228845700da01f406087df1b9230ec6ef8dbf03f2195c20e83b70fd21e94130822f0539021e078803700160684173800508ee03bc00e8207082645ec6e78bdd1bae32c422b808700da048c61d83d11bbe07e405440f185ce001423b8dcf01de115c0d580fd0a5d03be6ee80f101de0b9c0dd80f901ea03ec2188f5102de09f45f480fd8612007a07dc689033a068401b816f13a20a8424b8f5081f32eb407780fd01f6295c07c40fd9f2a097c0b2801f02862dac88b853081f72fa40ba82ed003d03e60ce8037237a274207ac1650d12007c243848d09a103c6173853f000a11dc6e8810f01e237ec0b491171ea2456c12a40f185ce00740488dd881df03bc6898ddd003e05ac13e830913ad03be0b88ddc80673f6c01940b59fb602d203fcfdb00fd03a67ed80e881db3f6c13940a39fb6028a02ccfdb00b100467ed8010808b3f6c02240eb9fb61652073cfdb04d502467ed809081c73f6c12040e19fb608fa06fcfdb118d03767ed823c81b73f6c49540d99fb6211206bcfdb1319034e7ed893281a33f6c4d940cf9fb623da063cfdb1331030e7ed8856817f3f6c42940bd9fb6255205ccfdb122902be7ed8a2a814f3f6c10d40a19fb6083204fcfdb03ed02767ed81f481373f6c0f440979fb6073a046cfdb0391022e7ed81be80f73f6c4b540779fb624fa03acfdb11e101ce7ed88da80df3f6c4d340619fb6249202fcfdb144901767ed896480a73f6c27e404fa58a3ea2026c0bd018e0d7c1ae8936803b2f9c00f801d02861e848da80be803b050c02780fd09de2f348e38569000a00740b5804c803b013c277806f0ad20c9c00e827c809f0cc40a1804f0a2a000c5ea80a51fb60904013404f828614541f891b509de1e8402780011691013e0028af100de15fc04f90391f8a4442026cdc117be107c6e84049a06e0012015cfdb001a00ac0fb8049000a11dc30d85630fba1f143dd821b10f61a0c40f81e90762067a024c4f503ed00ae002800d08ee3f6c01581c90d02086a015c00d1fb6001408b81e906e6086a006cfdb043a003c06281c90c76083431c81e90bda07d473281f70296056c1b7800c801f3f6c10e80050056003a019c36f006500ae06281c903ea3a443e88ec50aa204d40f4821b1c0208f2007cfdb03ee07d4002861b00560dbc007402b9fb607d4002802b018a3f6c0fb81f5000a0724200814b02b600363e787b51fb600cc064800d043500ce3ea8e9d03ea06fc01981cf04823e32019c1a31f8900ae0fb861b001f0834062809d039100160028fdb03b5001600180052596003c0128946801f0634062802313850016001818d1fb6272c002800f005603444a3402b8662038c00f85a7032a0dd2007c0611385001600289c3031a278400789470ffe242c015808d11a100ae4e586ad06b61bfc419871d1052384415b8f8d068a060c2ee400f9396038c06485a700921fac07f88d104b2129c00740058012063428d814b01ea234402689e101e20d6c4a3800500ee3df406480490582041c0dd86d700ba096c0af8aee804300e401840198aa2006200bc01f01163cea009c0090065000e3f086f700263ff471f85ff0c22000c21480af002d000e1b491df1ffa17fc00983690dee000c0828389012e2682001c01306d2014c19c82c91eee054415289c71c864b5c001855d0135005e1b4831b03fe013a009c0f3002604cc4d5800382c20da40d182a503423ff40b282cf005601743088369059e0b247bb823922fe000c00b828509a2011c28c82c703ba43343ec807b16120e4200bc3c710e1004e1b4917f1ca63ff413a807280073ff411487e106ca0b3c16480130006394c72180a100be02e44e381510aba00ac00b802080bf01d41b282cf1ffa08a43f080f300560e4c02f407586ca394c009917f0fc201cc16780f31ffa08a40bd407380e60db403a405f9ffa028402f919e80eb00241c1405f86ca0b3c7fe82290fc203cc01580a10c2238fc8bf80130006390c37b805f138e15741e384690cb6040c0f0817d0862) (ReplayFast.packedGroup 5 0x4006853f0096014401d8079072e004a006c001011a003417380a71c3a1ac400484a901ba011414580c9051e001407f81b90112131434585bb0f7a17a484e400d800200241a680448003003430c80010006003c00880d101a646c401283908023003c001800d00021ab40088331051e22340dc8019005a03dc002806100de0844011401980320074011c0c501d1007614781b9029600741b287f901ee239a00cc28f0372000c07b806e80230034001800f0c3200442e3801880230004006800f00220314356800301c60d044148e110056197431d8157019e008c05c402b8006038c007800d01ce00ac01183ff019d00ae039829901710066030805d236201ba008c0010092003c001800d0c32000420d8019005600dc01f80c50b6a004201fc6ad0c3218ec02340378d5a000c06285b5006d0066116800f0006003430c8001007e010c38985c10d8e068c37484f3091e14d406b84710031010e02185c10c721ab402a80d9019e0d6c59d8a6105fe20bc23c847503d63cc43dd83292479015631c86ad0c32011e8d88217008e031405e40478296074a01fc7c1001900ae06d82c500f5003e001800d0002068c1b7800f0d5a00ac3258fb5054602cc002838303a20c9c198830b1e8e01ec967835b06c2051406286b5015d00de0638f0b01ad00ae0008003001e0dbc006801d01c61adc1a088311d8a00ac03b80df118601ba015c0010006003c006836f003a1adc071834110623b140628059005600ce05180bc8057230c011805e801f01fc068400d8002157c053800f0006003404e8fb50dde025c10a836f003a022c07186b3056e0314046814b1fae12a4019878b1fce052404d8e65013d0076064802b051d003e050863b0002157c00e917f206e003a00ec01d011a028404b80b500061874053809d06ce00dc3c6876d0fae1fc427f90c303a216ec042809a806f18ec1ff80dd13121f4440a402b9c5210b200ec0c50003007407782e7006e000430c907510661c744148e670056001423b8def0ac601f4076402b8a7e16a40764001806e00740388003004e03bc173802b032a007c00083270c36011a015c02b014e14fc01f80ec800300dc00e80710006009c07782e7003e0c9c0008477008f001429f8207008e03b4071808b03260adc7e88fe30141011e119834900a9000600f8339003a01c40018027008e000401580e3013a3ed402d80a1090e0d9c6d74047803e000c00e80ef05ce0e24183802b0a7e029c075887b013500de00e800301de011c01b8065000a186c0369075005501b601b814505ce20cc38e8567032a01b203ec557012101c6064833102de007a032c14505ce)) (q (ReplayFast.packedGroup 4 0xe0058001000a002c000800f0b7600e4062805100ce003400182d30022001c786824e80231fcc02f86b91f7d00160178004801f000400480030002002c007803900a201ac047800b000a03142dd82d300220134009875f0fe6279a009c12f07860882008c00b000200e402885510b6a11941f682f50051003e00580010131002e0008009001a0b9c0288063000a18940078195001600440098471006216ec13788e68027013c03a40118002065403384710ace20ac83a400b801a0a1c0008011001e000c0d0819d032a00340048063000a0b9c0ab800100160a5414b80d1018602fc7d4804f105e20cc23884730f761c7401885650b76015c0378507259e1b84899858880230034143822d0022009c0008471001e000c0ca800900c6001400682e7002a013c0034011800200240058003006216ec013835f046a1dc400a893c801f00041738051003e003c008803d01263bc4198800301c50046000801f0022010426840118002003c00f800900c6001402882e70a6e00d434480670bf6091c07280950d4210e400d8acd02fe40e416d400f8002002400b400d81ba004404d800d018a029c00782e7093a0012008c001001a03140538e1d001e014400286d5022e027c3648f7101b9003e006800f1f0e000429f8a17018a01a40b18052801f) (ReplayFast.packedGroup 1 0xb0002000c0628032800300041a6800a8003000400440038002002c00180090041))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25924 : (runProg 6 (evenMask 217) (s25924,get4 s25924 0) p25924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h91 h94 h96 h103 h106 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25924 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),(R Z5805 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z6934,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u65 Z206 65),(R Z4677 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,Z5978,Z1169,Z1169⟩,⟨(R Z2053 u39 39),(R Z7192 u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u42 Z450 42),(R Z5229 u114 114),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1339 u94 94),(R Z6310 u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2256 42),Z7462,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u15 Z707 15),Z5530,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),(R Z6642 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2505 u128 128),Z7700,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z5824 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u46 46),Z7004,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u78 Z268 78),(R Z4720 u63 63),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1208 u32 32),Z6074,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2073,(R Z7261 u46 46),Z2073,Z2073⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z554 4),(R Z5299 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),Z6382,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7513,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3351⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5571 u63 63),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u42 Z1720 42),(R (R Z6688 u64 64) u128 128),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2634,(R (R Z7759 u46 46) u94 94),Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4187 u63 63),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,Z5843,Z1100,Z1100⟩,⟨Z1971,(R (R Z7052 u64 64) u128 128),Z1971,Z1971⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z346 4),Z5107,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6150,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z7306 u64 64) u128 128),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z590 68),Z5355,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1448,Z6474,Z1448,Z1448⟩,⟨(R u78 Z2384 78),Z7567,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3422⟩,⟨⟨Z885,(R Z5684 u124 124),Z885,Z885⟩,⟨(R u103 Z1796 103),Z6798,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2671,Z2671⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4511 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,(R (R Z5860 u114 114) u124 124),Z1132,Z1132⟩,⟨(R u103 Z2021 103),(R (R Z7134 u47 47) u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2892⟩,⟨⟨(R u1 Z392 1),Z5176,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z6234,Z1302,Z1302⟩,⟨Z2233,(R Z7401 u94 94),Z2233,Z2233⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z679 78),(R Z5404 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6549 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,(R (R Z7642 u64 64) u128 128),Z2472,Z2472⟩,Z3527⟩,⟨⟨(R u91 Z958 91),(R (R Z5706 u63 63) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1836 4),(R (R Z6883 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R Z5811 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6943 u47 47),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4684 u114 114) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,Z6006,Z1177,Z1177⟩,⟨(R u103 Z2058 103),(R Z7199 u47 47),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z478 78),(R Z5234 u63 63),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1373 91),(R Z6334 u46 46),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2267,Z7474,Z2267,Z2267⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u15 Z713 15),(R Z5556 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6658 u46 46),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7722 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z5830,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),Z7009,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2763 53)⟩,⟨⟨Z281,(R (R Z4728 u63 63) u124 124),Z281,Z281⟩,⟨(R u96 Z1219 96),(R Z6090 u47 47),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7279 u46 46),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z561 4),(R Z5304 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,Z6406,Z1410,Z1410⟩,⟨Z2334,(R Z7523 u94 94),Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u1 Z814 1),(R Z5580 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z2639,Z2639⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4252 u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z5847 u124 124),Z1108,Z1108⟩,⟨Z1975,Z7071,Z1975,Z1975⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u4 Z353 4),Z5130,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6170,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z7352 u64 64) u128 128),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u15 Z614 15),Z5386,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1471,(R (R Z6490 u64 64) u128 128),Z1471,Z1471⟩,⟨(R u78 Z2394 78),(R (R Z7587 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3460⟩,⟨⟨(R Z913 u114 114),(R Z5690 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z1803 103),Z6831,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2678,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2678,Z2678⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4607,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1141,(R Z5865 u63 63),Z1141,Z1141⟩,⟨(R u103 Z2026 103),(R Z7163 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2901⟩,⟨⟨(R u1 Z404 1),(R Z5186 u63 63),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1313,Z6270,Z1313,Z1313⟩,⟨Z2237,(R (R Z7422 u64 64) u128 128),Z2237,Z2237⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z685 78),(R Z5409 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2481,Z7660,Z2481,Z2481⟩,Z3536⟩,⟨⟨(R u4 Z973 4),Z5791,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z6902,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2724 53),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5816 u63 63),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6966,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2751 117)⟩,⟨⟨Z225,(R (R Z4692 u63 63) u114 114),Z225,Z225⟩,⟨Z1181,(R (R Z6026 u64 64) u128 128),Z1181,Z1181⟩,⟨(R u103 Z2062 103),Z7222,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z506 15),(R Z5284 u63 63),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1381 91),(R (R Z6348 u64 64) u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2290 u106 106),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u15 Z722 15),(R Z5560 u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),(R (R Z6672 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,(R (R Z7732 u64 64) u128 128),Z2573,Z2573⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1081,(R Z5834 u63 63),Z1081,Z1081⟩,⟨Z1961,(R (R Z7021 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2787 117)⟩,⟨⟨(R u103 Z323 103),(R Z4732 u63 63),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1226 96),Z6110,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2123 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u68 Z574 68),(R Z5309 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6430,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2345,(R (R Z7538 u64 64) u128 128),Z2345,Z2345⟩,Z3376⟩,⟨⟨(R u65 Z840 65),(R Z5584 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6716,Z1765,Z1765⟩,⟨Z2660,(R Z7787 u46 46),Z2660,Z2660⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4312 u63 63),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,(R (R Z5851 u63 63) u124 124),Z1121,Z1121⟩,⟨(R u103 Z2008 103),(R Z7092 u47 47),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u68 Z367 68),(R Z5137 u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z6206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),(R Z7367 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z631 78),Z5393,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),Z6506,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u103 Z2432 103),(R Z7619 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3477⟩,⟨⟨Z917,(R (R Z5695 u114 114) u124 124),Z917,Z917⟩,⟨Z1818,(R Z6852 u46 46),Z1818,Z1818⟩,⟨Z2684,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2684,Z2684⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4646 u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1157,(R Z5869 u124 124),Z1157,Z1157⟩,⟨Z2030,(R (R Z7172 u64 64) u128 128),Z2030,Z2030⟩,Z2908⟩,⟨⟨(R u65 Z422 65),(R (R Z5191 u63 63) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z6282 u47 47),Z1328,Z1328⟩,⟨Z2241,(R (R Z7443 u64 64) u128 128),Z2241,Z2241⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z693 78),(R Z5414 u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6582,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2487,(R (R Z7672 u64 64) u128 128),Z2487,Z2487⟩,Z3550⟩,⟨⟨(R u4 Z982 4),(R Z5796 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z6914 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2732 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z5820 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R (R Z6991 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2755 53)⟩,⟨⟨(R Z254 u14 14),(R Z4707 u63 63),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1186,Z6042,Z1186,Z1186⟩,⟨Z2068,(R (R Z7247 u64 64) u128 128),Z2068,Z2068⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z541 u79 79),(R Z5295 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),(R Z6362 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7501,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3323⟩,⟨⟨(R u15 Z767 15),(R Z5565 u63 63),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1698 65),Z6682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2585,Z2585⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3970 u63 63),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R Z5839 u114 114),Z1090,Z1090⟩,⟨Z1966,(R (R Z7030 u64 64) u128 128),Z1966,Z1966⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z339 4),Z5080,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z6126,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u106 106),Z7298,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z583 68),Z5332,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6450,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2377,(R (R Z7560 u64 64) u128 128),Z2377,Z2377⟩,Z3415⟩,⟨⟨Z864,Z5675,Z864,Z864⟩,⟨(R Z1788 u39 39),(R (R Z6763 u64 64) u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2665,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4480,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),(R (R Z5856 u63 63) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2013 103),Z7119,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2878⟩,⟨⟨(R u68 Z378 68),Z5170,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1294,(R Z6222 u47 47),Z1294,Z1294⟩,⟨Z2222,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2222,Z2222⟩,Z3060⟩,⟨⟨(R u78 Z635 78),(R Z5400 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1505,(R (R Z6530 u64 64) u128 128),Z1505,Z1505⟩,⟨(R u103 Z2441 103),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3498⟩,⟨⟨(R Z941 u27 27),Z5700,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1828 4),(R (R Z6873 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2713 u114 114) u124 124),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4666,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,Z5954,Z1162,Z1162⟩,⟨Z2046,Z7183,Z2046,Z2046⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z430 65),Z5223,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1335 u94 94),Z6294,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2248,Z7456,Z2248,Z2248⟩,Z3158⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5525,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u91 Z1597 91),Z6622,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2498,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2498,Z2498⟩,Z3566⟩,⟨⟨(R u4 Z989 4),Z5800,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z6927,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2738 117),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R (R Z5806 u63 63) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1881 53),Z6937,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z207 65),(R Z4679 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,Z5982,Z1172,Z1172⟩,⟨(R Z2055 u39 39),Z7193,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u42 Z456 42),Z5231,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1340 u94 94),Z6322,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2258 42),Z7463,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u15 Z708 15),(R Z5531 u63 63),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6646,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2506 u128 128),(R Z7701 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z5825 u114 114) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1946 u46 46),(R Z7005 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u78 Z269 78),(R (R Z4725 u63 63) u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1210 96),Z6078,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2076,(R Z7262 u47 47),Z2076,Z2076⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z5300 u114 114) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1392 91),Z6394,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2320 u46 46),Z7520,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3352⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5573 u114 114),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u42 Z1726 42),(R (R Z6690 u46 46) u47 47),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2635,(R (R Z7760 u47 47) u94 94),Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4188 u63 63),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R Z5844 u124 124),Z1101,Z1101⟩,⟨Z1972,Z7063,Z1972,Z1972⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u4 Z347 4),Z5108,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z6162,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z7319 u64 64) u128 128),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R (R (R Z2998 u106 106) u114 114) u124 124)⟩,⟨⟨(R u68 Z592 68),(R Z5357 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1450,(R Z6478 u46 46),Z1450,Z1450⟩,⟨Z2388,Z7576,Z2388,Z2388⟩,Z3425⟩,⟨⟨Z895,(R Z5686 u63 63),Z895,Z895⟩,⟨(R u103 Z1797 103),Z6800,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2674,(R (R Z7817 u64 64) u128 128),Z2674,Z2674⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4512 u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R (R (R Z5861 u63 63) u114 114) u124 124),Z1134,Z1134⟩,⟨(R u103 Z2023 103),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2895⟩,⟨⟨(R u1 Z395 1),(R Z5177 u63 63),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1305,Z6238,Z1305,Z1305⟩,⟨Z2234,Z7406,Z2234,Z2234⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z680 78),(R (R Z5405 u114 114) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z6550 u94 94),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7651 u64 64) u94 94) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3530⟩,⟨⟨(R u91 Z961 91),(R Z5707 u63 63),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1837 4),Z6896,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2721 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z5812,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R (R Z6945 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4689 u63 63) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,Z6010,Z1178,Z1178⟩,⟨(R u103 Z2059 103),(R (R Z7201 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z490 u106 106),(R Z5257 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1375 91),(R Z6338 u47 47),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2273,(R (R Z7478 u64 64) u128 128),Z2273,Z2273⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u15 Z716 15),Z5557,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6662 u47 47),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7726 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z5831 u63 63),Z1070,Z1070⟩,⟨Z1954,Z7014,Z1954,Z1954⟩,(R u117 Z2781 117)⟩,⟨⟨(R u15 Z289 15),(R Z4729 u63 63),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1222 96),Z6094,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z7282 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z2946⟩,⟨⟨(R u4 Z563 4),(R Z5306 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6414,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2336,(R (R Z7528 u47 47) u94 94),Z2336,Z2336⟩,Z3359⟩,⟨⟨(R u1 Z817 1),(R Z5581 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2646,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z2646,Z2646⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4309 u63 63),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,Z5848,Z1114,Z1114⟩,⟨Z1976,(R Z7072 u94 94),Z1976,Z1976⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z361 68),Z5134,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6174,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,(R Z7353 u94 94),Z2189,Z2189⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z615 15),Z5388,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1472,(R (R Z6492 u64 64) u128 128),Z1472,Z1472⟩,⟨(R Z2395 u106 106),(R (R (R Z7596 u64 64) u94 94) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3470⟩,⟨⟨(R Z914 u114 114),(R Z5692 u63 63),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1805,(R (R Z6838 u64 64) u128 128),Z1805,Z1805⟩,⟨Z2679,(R (R Z7836 u64 64) u128 128),Z2679,Z2679⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4608,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R Z5866 u124 124),Z1146,Z1146⟩,⟨(R u103 Z2027 103),(R (R Z7166 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2904⟩,⟨⟨(R u65 Z415 65),(R Z5187 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z6274,Z1316,Z1316⟩,⟨Z2238,(R (R Z7433 u64 64) u128 128),Z2238,Z2238⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z687 78),(R Z5411 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1581 96),Z6570,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2482,Z7665,Z2482,Z2482⟩,Z3538⟩,⟨⟨(R u4 Z976 4),Z5792,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z6908,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2725 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z5817 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z6970 u64 64) u128 128),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2752 117)⟩,⟨⟨Z228,Z4696,Z228,Z228⟩,⟨Z1182,Z6030,Z1182,Z1182⟩,⟨(R u103 Z2064 103),(R (R Z7226 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z517 u27 27),Z5285,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1384 91),Z6350,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3263⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5562,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1689 65),(R Z6674 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R (R Z7737 u46 46) u94 94),Z2576,Z2576⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R (R Z5836 u63 63) u124 124),Z1082,Z1082⟩,⟨Z1962,(R Z7023 u46 46),Z1962,Z1962⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z328 u79 79),Z5057,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1228 96),Z6114,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z5311 u63 63) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1422 91),Z6442,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2346,(R (R Z7545 u64 64) u128 128),Z2346,Z2346⟩,Z3382⟩,⟨⟨(R u65 Z843 65),(R (R Z5585 u63 63) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6719,Z1773,Z1773⟩,⟨Z2661,(R Z7788 u47 47),Z2661,Z2661⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4417 u63 63),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),(R Z5852 u63 63),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2010 103),(R (R Z7094 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2859⟩,⟨⟨(R u68 Z372 68),Z5163,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z6210,Z1288,Z1288⟩,⟨Z2213,(R (R Z7369 u64 64) u128 128),Z2213,Z2213⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z632 78),Z5395,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u94 94),Z6510,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2433,(R Z7623 u46 46),Z2433,Z2433⟩,Z3488⟩,⟨⟨Z924,(R (R Z5697 u63 63) u114 114),Z924,Z924⟩,⟨(R u4 Z1822 4),(R (R Z6855 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2691,(R (R Z7842 u64 64) u128 128),Z2691,Z2691⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4648 u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R (R Z5870 u63 63) u124 124),Z1158,Z1158⟩,⟨Z2041,Z7173,Z2041,Z2041⟩,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5192 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,Z6286,Z1329,Z1329⟩,⟨Z2242,(R Z7444 u94 94),Z2242,Z2242⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z696 78),(R (R Z5416 u63 63) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1588 96),(R Z6590 u47 47),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2491,(R (R Z7677 u64 64) u128 128),Z2491,Z2491⟩,Z3555⟩,⟨⟨(R u4 Z984 4),Z5797,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R (R Z6916 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2735 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5821,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R (R Z6997 u46 46) u94 94),Z1924,Z1924⟩,(R u53 Z2756 53)⟩,⟨⟨(R u78 Z262 78),(R Z4708 u63 63),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1198,Z6046,Z1198,Z1198⟩,⟨Z2070,(R Z7248 u94 94),Z2070,Z2070⟩,(R u121 Z2937 121)⟩,⟨⟨Z546,Z5296,Z546,Z546⟩,⟨(R u91 Z1388 91),Z6366,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2295,Z7510,Z2295,Z2295⟩,Z3331⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5568,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z6685 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4135,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R (R Z5840 u114 114) u124 124),Z1093,Z1093⟩,⟨Z1968,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1968,Z1968⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z340 4),Z5081,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R Z6130 u94 94),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2138 42),Z7302,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z586 68),Z5333,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R Z6454 u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2378 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3417⟩,⟨⟨Z877,(R Z5677 u124 124),Z877,Z877⟩,⟨Z1789,(R (R Z6778 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2666,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2666,Z2666⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4491 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),(R (R Z5857 u114 114) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2014 103),(R (R Z7127 u64 64) u128 128),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z5171 u63 63),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1296,Z6226,Z1296,Z1296⟩,⟨Z2224,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2224,Z2224⟩,Z3061⟩,⟨⟨Z644,Z5401,Z644,Z644⟩,⟨Z1507,(R (R Z6532 u64 64) u128 128),Z1507,Z1507⟩,⟨(R u103 Z2444 103),(R (R Z7632 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3500⟩,⟨⟨(R Z942 u27 27),(R Z5701 u63 63),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1831 4),(R (R Z6877 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2714 u114 114) u124 124),(R (R Z7848 u64 64) u128 128),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4670 u63 63),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,Z5958,Z1163,Z1163⟩,⟨Z2047,(R Z7184 u46 46),Z2047,Z2047⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z431 65),Z5226,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),Z6298,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2253 42),(R Z7457 u46 46),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5526 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1637 96),(R (R Z6626 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2502,(R (R Z7687 u64 64) u128 128),Z2502,Z2502⟩,Z3568⟩,⟨⟨(R u4 Z990 4),(R Z5801 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,(R Z6928 u46 46),Z1865,Z1865⟩,(R u117 Z2739 117),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z5808 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z6941,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z208 65),(R Z4680 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,Z5986,Z1175,Z1175⟩,⟨Z2056,Z7197,Z2056,Z2056⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z461 u14 14),(R Z5232 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1370 91),Z6326,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2259,(R (R Z7467 u64 64) u128 128),Z2259,Z2259⟩,(R Z3205 u128 128)⟩,⟨⟨(R u15 Z710 15),Z5552,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z6650 u64 64) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7704 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R (R Z5827 u63 63) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),(R Z7006 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u78 Z274 78),(R (R Z4726 u63 63) u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1212,Z6082,Z1212,Z1212⟩,⟨Z2082,(R (R Z7264 u64 64) u128 128),Z2082,Z2082⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z5302 u63 63) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1393 91),(R (R Z6398 u64 64) u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2322,(R (R Z7521 u64 64) u128 128),Z2322,Z2322⟩,Z3353⟩,⟨⟨(R u96 Z803 96),(R (R Z5574 u114 114) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u42 Z1729 42),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2636,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2636,Z2636⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4249 u63 63),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,Z5845,Z1103,Z1103⟩,⟨Z1973,(R (R Z7067 u64 64) u128 128),Z1973,Z1973⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z351 4),(R Z5112 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R (R Z6166 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z7331 u64 64) u128 128),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,Z2999⟩,⟨⟨Z599,Z5359,Z599,Z599⟩,⟨Z1469,(R Z6482 u47 47),Z1469,Z1469⟩,⟨(R u78 Z2389 78),(R (R Z7577 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3427⟩,⟨⟨Z901,Z5688,Z901,Z901⟩,⟨Z1799,(R (R Z6805 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2675,(R Z7819 u46 46),Z2675,Z2675⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4600 u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R (R Z5862 u63 63) u114 114),Z1135,Z1135⟩,⟨(R u103 Z2024 103),Z7140,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2897⟩,⟨⟨(R u1 Z396 1),(R Z5179 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1310,Z6242,Z1310,Z1310⟩,⟨Z2235,(R (R Z7410 u64 64) u128 128),Z2235,Z2235⟩,Z3076⟩,⟨⟨(R u78 Z682 78),(R (R Z5407 u63 63) u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1553,(R Z6562 u94 94),Z1553,Z1553⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7656 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3531⟩,⟨⟨Z966,Z5789,Z966,Z966⟩,⟨(R u4 Z1838 4),(R (R Z6900 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2722 53),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z5813 u63 63),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),Z6954,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4690 u63 63) u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R Z6018 u47 47),Z1179,Z1179⟩,⟨(R u103 Z2060 103),Z7210,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2930 121)⟩,⟨⟨Z493,Z5281,Z493,Z493⟩,⟨(R u91 Z1377 91),Z6342,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2275,(R (R Z7482 u64 64) u128 128),Z2275,Z2275⟩,(R Z3258 u128 128)⟩,⟨⟨(R u15 Z717 15),(R Z5558 u63 63),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6666,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R Z5832 u124 124),Z1076,Z1076⟩,⟨Z1957,(R (R Z7015 u64 64) u128 128),Z1957,Z1957⟩,(R u117 Z2782 117)⟩,⟨⟨(R u15 Z295 15),(R Z4730 u63 63),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1223 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2095 57),(R Z7283 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z564 4),(R Z5307 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6422,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2342,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2342,Z2342⟩,Z3373⟩,⟨⟨(R u1 Z819 1),Z5582,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2649,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4310 u63 63),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R Z5849 u63 63),Z1115,Z1115⟩,⟨(R u103 Z2005 103),(R (R Z7081 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u68 Z365 68),(R Z5135 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6178,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2198,Z2198⟩,(R u121 Z3036 121)⟩,⟨⟨Z618,(R Z5389 u63 63),Z618,Z618⟩,⟨Z1473,(R Z6494 u94 94),Z1473,Z1473⟩,⟨Z2428,(R (R Z7604 u64 64) u128 128),Z2428,Z2428⟩,Z3471⟩,⟨⟨(R Z915 u114 114),(R Z5693 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z1808 103),(R Z6839 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2680,(R (R Z7837 u46 46) u47 47),Z2680,Z2680⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4619 u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R (R Z5867 u63 63) u124 124),Z1151,Z1151⟩,⟨(R u103 Z2028 103),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z5189 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z6278 u46 46),Z1317,Z1317⟩,⟨Z2239,(R Z7434 u94 94),Z2239,Z2239⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z689 78),(R Z5412 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1583 96),Z6578,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2484,(R (R Z7666 u64 64) u128 128),Z2484,Z2484⟩,Z3540⟩,⟨⟨(R u4 Z978 4),Z5794,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z6910,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2728 53),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z5818,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z6981 u64 64) u128 128),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2753⟩,⟨⟨(R Z249 u14 14),(R Z4705 u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1183,Z6034,Z1183,Z1183⟩,⟨(R u103 Z2066 103),(R (R Z7237 u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z529 91),(R Z5291 u63 63),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1385 91),Z6354,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7488 u64 64) u128 128),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3317⟩,⟨⟨Z758,(R Z5563 u124 124),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z6677 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2581,Z2581⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R Z5837 u63 63),Z1087,Z1087⟩,⟨Z1963,(R (R Z7026 u64 64) u128 128),Z1963,Z1963⟩,(R u117 Z2789 117)⟩,⟨⟨Z334,(R Z5072 u63 63),Z334,Z334⟩,⟨Z1231,Z6118,Z1231,Z1231⟩,⟨(R u121 Z2126 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z580 68),(R Z5312 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),(R (R Z6446 u64 64) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2347,(R (R Z7551 u64 64) u128 128),Z2347,Z2347⟩,Z3412⟩,⟨⟨(R u65 Z845 65),(R Z5586 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R (R Z6730 u64 64) u128 128),Z1779,Z1779⟩,⟨Z2662,(R (R Z7790 u64 64) u128 128),Z2662,Z2662⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4418 u63 63),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),(R Z5853 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2011 103),(R (R Z7106 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2865⟩,⟨⟨(R u68 Z373 68),(R Z5164 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1291,Z6214,Z1291,Z1291⟩,⟨Z2219,(R (R Z7387 u64 64) u128 128),Z2219,Z2219⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z633 78),(R Z5396 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1498 u94 94),Z6514,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2435 103),(R (R Z7626 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3489⟩,⟨⟨Z930,Z5698,Z930,Z930⟩,⟨(R u4 Z1825 4),Z6858,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,(R (R Z7843 u46 46) u47 47),Z2698,Z2698⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4662 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R Z5871 u63 63),Z1160,Z1160⟩,⟨Z2042,(R Z7178 u94 94),Z2042,Z2042⟩,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z427 65),Z5194,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,(R (R Z6290 u64 64) u128 128),Z1330,Z1330⟩,⟨(R u42 Z2243 42),(R (R Z7449 u46 46) u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5417 u63 63),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u91 Z1592 91),Z6594,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2493,(R (R Z7681 u64 64) u128 128),Z2493,Z2493⟩,Z3559⟩,⟨⟨(R u4 Z986 4),Z5798,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z6917,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2736 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z5822 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,(R (R (R Z7000 u64 64) u94 94) u128 128),Z1931,Z1931⟩,(R u53 Z2757 53)⟩,⟨⟨(R u78 Z263 78),(R Z4718 u63 63),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1203 u32 32),Z6050,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2071,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2071,Z2071⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z548 4),(R Z5297 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),Z6370,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7511 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3337⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5569 u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1706,(R (R Z6686 u64 64) u128 128),Z1706,Z1706⟩,⟨Z2622,(R (R Z7755 u46 46) u94 94),Z2622,Z2622⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z4185 u63 63),Z88,Z88⟩,⟨Z1098,(R Z5841 u114 114),Z1098,Z1098⟩,⟨Z1969,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1969,Z1969⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z341 4),(R Z5087 u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),Z6134,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2140 42),(R Z7303 u46 46),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z587 68),(R Z5334 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1432 96),Z6462,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2382,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2382,Z2382⟩,Z3418⟩,⟨⟨Z879,Z5678,Z879,Z879⟩,⟨(R Z1790 u39 39),Z6781,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2667,(R (R Z7802 u64 64) u128 128),Z2667,Z2667⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4509 u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),(R Z5858 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2018 103),(R Z7128 u94 94),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R Z2881 u64 64)⟩,⟨⟨Z387,Z5174,Z387,Z387⟩,⟨Z1299,(R (R Z6230 u64 64) u128 128),Z1299,Z1299⟩,⟨Z2228,(R (R Z7397 u64 64) u128 128),Z2228,Z2228⟩,Z3072⟩,⟨⟨Z645,(R Z5402 u63 63),Z645,Z645⟩,⟨Z1509,(R Z6538 u94 94),Z1509,Z1509⟩,⟨(R Z2450 u79 79),Z7638,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3501⟩,⟨⟨(R u91 Z952 91),(R Z5702 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1833 4),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u114 114),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4672 u63 63),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1164,Z5970,Z1164,Z1164⟩,⟨Z2050,(R Z7185 u47 47),Z2050,Z2050⟩,(R u57 Z2918 57)⟩,⟨⟨Z436,Z5227,Z436,Z436⟩,⟨(R Z1337 u94 94),Z6302,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2254 42),(R Z7458 u47 47),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5528,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1638 96),Z6630,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2503 u128 128),(R Z7688 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3570⟩,⟨⟨(R u68 Z999 68),(R Z5802 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z6929 u47 47),Z1871,Z1871⟩,(R u117 Z2740 117),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z5810 u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),(R Z6942 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4683 u114 114) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R Z5990 u94 94),Z1176,Z1176⟩,⟨(R u103 Z2057 103),(R Z7198 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z472 78),Z5233,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1372 91),Z6330,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2261,(R (R Z7473 u64 64) u128 128),Z2261,Z2261⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u15 Z711 15),Z5555,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6654,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7717 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z5829 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R (R Z7008 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2762 53)⟩,⟨⟨Z277,(R (R Z4727 u63 63) u124 124),Z277,Z277⟩,⟨(R u96 Z1217 96),(R Z6086 u46 46),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7271 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z560 4),Z5303,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z6402,Z1394,Z1394⟩,⟨Z2325,(R Z7522 u94 94),Z2325,Z2325⟩,Z3355⟩,⟨⟨Z811,(R (R Z5576 u63 63) u114 114),Z811,Z811⟩,⟨Z1735,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1735,Z1735⟩,⟨Z2637,(R (R (R Z7763 u46 46) u47 47) u94 94),Z2637,Z2637⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4250 u63 63),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R Z5846 u63 63),Z1105,Z1105⟩,⟨Z1974,Z7068,Z1974,Z1974⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z352 4),(R Z5114 u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z6168 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u42 Z2161 42) u46 46),(R (R Z7342 u64 64) u128 128),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u15 Z612 15),(R Z5362 u63 63),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1470,Z6486,Z1470,Z1470⟩,⟨(R u78 Z2390 78),Z7586,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3430⟩,⟨⟨Z911,Z5689,Z911,Z911⟩,⟨(R u103 Z1802 103),(R (R Z6828 u64 64) u128 128),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2677,(R (R Z7826 u64 64) u128 128),Z2677,Z2677⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4604,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,Z5864,Z1137,Z1137⟩,⟨(R u103 Z2025 103),(R (R Z7144 u64 64) u128 128),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2898⟩,⟨⟨(R u1 Z398 1),(R (R Z5182 u63 63) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,(R Z6254 u94 94),Z1311,Z1311⟩,⟨Z2236,Z7418,Z2236,Z2236⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z683 78),Z5408,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1567 15),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7659 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3534⟩,⟨⟨Z970,(R Z5790 u114 114),Z970,Z970⟩,⟨(R u68 Z1848 68),Z6901,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2723 53),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R (R Z5815 u63 63) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R (R Z6958 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z4691 u63 63) u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,Z6022,Z1180,Z1180⟩,⟨(R u103 Z2061 103),(R (R Z7214 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u15 Z500 15),(R Z5282 u124 124),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1379 91),(R (R Z6346 u64 64) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7483 u46 46) u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u15 Z719 15),Z5559,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1659,(R (R Z6670 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,Z5833,Z1079,Z1079⟩,⟨Z1959,Z7020,Z1959,Z1959⟩,(R u117 Z2783 117)⟩,⟨⟨(R Z304 u39 39),(R Z4731 u63 63),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1224,(R (R Z6100 u64 64) u128 128),Z1224,Z1224⟩,⟨(R u121 Z2121 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z566 4),Z5308,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),Z6426,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2344,(R Z7535 u46 46),Z2344,Z2344⟩,Z3375⟩,⟨⟨Z833,(R Z5583 u63 63),Z833,Z833⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z6710 u64 64) u128 128),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2658,(R (R Z7786 u64 64) u128 128),Z2658,Z2658⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4311 u63 63),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1118,(R Z5850 u124 124),Z1118,Z1118⟩,⟨(R u103 Z2007 103),Z7086,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z366 68),Z5136,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z6182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z7365,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3037 121)⟩,⟨⟨Z619,Z5390,Z619,Z619⟩,⟨(R Z1495 u94 94),Z6502,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2429 103),(R (R Z7611 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3472⟩,⟨⟨(R Z916 u114 114),(R Z5694 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1815,(R (R (R Z6847 u64 64) u94 94) u128 128),Z1815,Z1815⟩,⟨Z2681,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2681,Z2681⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4620 u63 63),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1152,(R Z5868 u63 63),Z1152,Z1152⟩,⟨(R u103 Z2029 103),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z5190 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z6280 u46 46),Z1322,Z1322⟩,⟨Z2240,Z7439,Z2240,Z2240⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z691 78),Z5413,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6581,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2485,Z7671,Z2485,Z2485⟩,Z3546⟩,⟨⟨(R u4 Z980 4),(R Z5795 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z6913 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2731 53),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z5819,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6987,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2754 53)⟩,⟨⟨(R Z250 u14 14),(R Z4706 u63 63),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1185,Z6038,Z1185,Z1185⟩,⟨Z2067,Z7243,Z2067,Z2067⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z535 91),Z5294,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),Z6358,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2293 u124 124),(R (R Z7500 u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3321⟩,⟨⟨(R u15 Z765 15),Z5564,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1694 65),(R Z6678 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R (R Z7744 u46 46) u94 94),Z2582,Z2582⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R Z5838 u114 114),Z1088,Z1088⟩,⟨Z1965,(R Z7027 u46 46),Z1965,Z1965⟩,Z2806⟩,⟨⟨(R u4 Z335 4),Z5079,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z6122,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z7297 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z581 68),Z5331,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z6448 u64 64) u128 128),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2376,(R Z7557 u46 46),Z2376,Z2376⟩,Z3413⟩,⟨⟨Z859,Z5672,Z859,Z859⟩,⟨(R Z1787 u39 39),(R Z6738 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2663,(R Z7792 u46 46),Z2663,Z2663⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4419 u63 63),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R Z5855 u114 114),Z1125,Z1125⟩,⟨(R u103 Z2012 103),(R (R Z7117 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2866⟩,⟨⟨(R u68 Z377 68),(R Z5169 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1293,(R Z6218 u46 46),Z1293,Z1293⟩,⟨Z2220,(R (R Z7391 u64 64) u128 128),Z2220,Z2220⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z634 78),Z5399,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,Z6526,Z1499,Z1499⟩,⟨(R u103 Z2438 103),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3493⟩,⟨⟨(R Z938 u27 27),(R Z5699 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),Z6861,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2699,Z2699⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4664 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R (R Z5872 u63 63) u124 124),Z1161,Z1161⟩,⟨Z2044,Z7179,Z2044,Z2044⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5207 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,(R (R Z6292 u64 64) u128 128),Z1334,Z1334⟩,⟨(R u42 Z2245 42),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5524,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1594,Z6606,Z1594,Z1594⟩,⟨Z2495,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2495,Z2495⟩,Z3563⟩,⟨⟨(R u4 Z987 4),(R Z5799 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6923,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2737 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z5823 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z7003,Z1937,Z1937⟩,(R u53 Z2758 53)⟩,⟨⟨Z264,(R Z4719 u63 63),Z264,Z264⟩,⟨(R Z1207 u32 32),Z6054,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,Z7260,Z2072,Z2072⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z551 4),(R Z5298 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1390 91),Z6378,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7512 u94 94),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3341⟩,⟨⟨(R u78 Z797 78),Z5570,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1712,(R (R Z6687 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2623,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2623,Z2623⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4186 u63 63),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R (R Z5842 u63 63) u114 114),Z1099,Z1099⟩,⟨Z1970,(R (R Z7036 u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z345 4),Z5106,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1256 u27 27),Z6146,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u42 Z2151 42),(R Z7304 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u68 Z589 68),(R Z5339 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z6470,Z1447,Z1447⟩,⟨(R u78 Z2383 78),(R (R Z7566 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3420⟩,⟨⟨Z882,(R Z5679 u63 63),Z882,Z882⟩,⟨Z1793,(R (R Z6792 u64 64) u128 128),Z1793,Z1793⟩,⟨Z2668,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2668,Z2668⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4510 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R (R Z5859 u63 63) u114 114),Z1129,Z1129⟩,⟨(R u103 Z2020 103),(R (R Z7133 u46 46) u94 94),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z5175 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z6232 u64 64) u128 128),Z1300,Z1300⟩,⟨Z2230,Z7400,Z2230,Z2230⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z651 u79 79),(R Z5403 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1518,(R Z6546 u94 94),Z1518,Z1518⟩,⟨Z2454,Z7641,Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u91 Z954 91),(R Z5704 u63 63),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4676 u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z5974,Z1165,Z1165⟩,⟨(R Z2052 u39 39),(R (R Z7187 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z2920 57)⟩,⟨⟨Z440,Z5228,Z440,Z440⟩,⟨Z1338,Z6306,Z1338,Z1338⟩,⟨(R u42 Z2255 42),(R (R Z7460 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u15 Z706 15),(R Z5529 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1640 96),Z6634,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2504 u128 128),(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3581⟩,⟨⟨(R u68 Z1002 68),(R (R Z5804 u114 114) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1877 53),(R (R Z6931 u64 64) u128 128),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2741 117),Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25924 ok25924)
