import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27922 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 999900283352317988) (lf 90117)) (node (lf 3825541159) (lf 125352782102556) (lf 3825541159) (lf 3825541159)) (node (lf 101553310987325458780586000) (lf 123151745450042) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111225344864161882050265136) (lf 1044959922079203408) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1006739467) (lf 12080685108) (lf 114361826410556) (lf 1006739467)) (node (lf 33538930286629) (lf 125352782102572) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1080987063388209236) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 103363488743436) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 963883579015348302) (lf 14161207443) (lf 14161207443)) (node (lf 12685090993) (lf 125356405981236) (lf 12685090993) (lf 12685090993)) (node (lf 1013430876934635680) (lf 1022408384407977998) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293461) (lf 7674566191972782178324) (lf 3293461) (lf 3293461))) (node (node (lf 10805797007) (lf 98961684070428) (lf 10805797007) (lf 10805797007)) (node (lf 614467) (lf 113263388508236) (lf 614467) (lf 614467)) (node (lf 893003) (lf 1022408385884373028) (lf 893003) (lf 893003)) (node (lf 3490127) (lf 90170288537626) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335435) (lf 3506559) (lf 6789194543922755797030) (lf 1335435)) (node (lf 15637815465) (lf 98959939239980) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579089) (lf 1135032458745249850) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 127558584352872) (lf 958547) (lf 958547))) (node (node (lf 42334217805837) (lf 1135006071204577332) (lf 127556503011396) (lf 42334217805837)) (node (lf 134702591025301) (lf 98964502642734) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 1080981566769725526) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521933528) (lf 6124994650483552600078) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10256777027746147745798) (lf 1026938371845161046) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926090784102505085681668) (lf 7896125296833490157620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 1130511268542185492) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 8560136008302017871892) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 16107044892) (lf 1826967) (lf 1826967)) (node (lf 121510062301387) (lf 15301640276) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958091) (lf 1022425978204897318) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 122060555894810) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 125353251864604) (lf 999900284157624368) (lf 319495)) (node (lf 90671650296583557193433100) (lf 15033172012) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933972254741) (lf 1008918475173527628) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 999880490532110348) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 16912523388) (lf 15571058792) (lf 1187857)) (node (lf 12416622745) (lf 927853678659469358) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 9298240003512342544486) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703836) (lf 7674638246268285353998) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5973155865) (lf 1135032459483644004) (lf 5973155865) (lf 5973155865)) (node (lf 118211393151171) (lf 1080962874132299828) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076843046387410583718) (lf 1022435872735952918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375413) (lf 5903651740395191353366) (lf 3375413) (lf 3375413))) (node (node (lf 1843361) (lf 1008918473160097820) (lf 1843361) (lf 1843361)) (node (lf 8707854109071898132620) (lf 126459138850916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 1044959919931719728) (lf 8389501005) (lf 8389501005)) (node (lf 3424613) (lf 999895885037305888) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1187975) (lf 1105964) (lf 127555160834096) (lf 1187975)) (node (lf 11216124826914660876304) (lf 8456192044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653084887) (lf 9298122896727891165262) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 8560009903114404757516) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 123154362794042) (lf 11879456909) (lf 11879456909)) (node (lf 68723570860085) (lf 1135024762163740718) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556703776) (lf 1022418279878557708) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 127552879132686) (lf 3211529) (lf 3211529))) (node (node (lf 3959644171) (lf 113254932512796) (lf 3959644171) (lf 3959644171)) (node (lf 7047094345) (lf 9298239976024551850036) (lf 7047094345) (lf 7047094345)) (node (lf 136904835916005) (lf 1044959918455324698) (lf 136904835916005) (lf 136904835916005)) (node (lf 3350935) (lf 999906879482658838) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 126450682986524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297862) (lf 112155823800378) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 16845865020) (lf 7449927727) (lf 7449927727)) (node (lf 3285391) (lf 999913477223612448) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 990895283120865316) (lf 548875)) (node (lf 7046766629) (lf 1117024657037197340) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573325) (lf 138546787287098) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 120960775381080) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2885804043) (lf 98965106671668) (lf 127555966140476) (lf 2885804043)) (node (lf 93091568025198314593337380) (lf 1135039055815114796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 125352782102612) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 999907978323214348) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1135020364117164039) (lf 1220629) (lf 1220629)) (node (lf 103366442483872) (lf 12080627764) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892579) (lf 1022435872199081998) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 87970862596116) (lf 3227927) (lf 3227927))) (node (node (lf 1319063) (lf 1080962874132037660) (lf 1319063) (lf 1319063)) (node (lf 13758980235) (lf 131955086458956) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 1130506871569350692) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 6789194537325686030362) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 98959536390149) (lf 999900283486535718) (lf 1597603)) (node (lf 3959808043) (lf 963869282075574316) (lf 3959808043) (lf 3959808043)) (node (lf 8265082710607389065360) (lf 131949851967546) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 16846225512) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098436) (lf 1089594) (lf 14899789894) (lf 81000834017453136398098436)) (node (lf 9002857885867424759956) (lf 15033172014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930329) (lf 1026943868799320160) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531562716496056) (lf 999883789201260558) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429642899) (lf 1117010363385823239) (lf 14429642899) (lf 14429642899)) (node (lf 918844288368394372) (lf 9150503893848021368884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 120956211978260) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 990900779605344276) (lf 3375405) (lf 3375405))) (node (node (lf 53328528777241) (lf 112155286781980) (lf 53328528777241) (lf 53328528777241)) (node (lf 121509793849485) (lf 125358687682646) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 138003608813606) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 6789140497428692369440) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 131948911755271) (lf 999902483180912688) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 16643981356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308434414017740820) (lf 1026932873683042380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 6493929530858903093260) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 1032199) (lf 5435957263) (lf 5435957263)) (node (lf 16711622825) (lf 113255335444526) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 1135033558391292006) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 7305739393590442262542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877015) (lf 1135039055815114757) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 8412679166894570913844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 1044959918186889238) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 6789122477532624715798) (lf 3522869) (lf 3522869))) (node (node (lf 3422855203) (lf 113255335444508) (lf 3422855203) (lf 3422855203)) (node (lf 44535523106831) (lf 15301853284) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 1022425979412856888) (lf 16980517101) (lf 16980517101)) (node (lf 3359079) (lf 990893083829141536) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1187973) (lf 5637505029) (lf 999907981276004408) (lf 1187973)) (node (lf 1466419) (lf 1135020364117164076) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 9298185947122674466894) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 999889286625263628) (lf 16980582645) (lf 16980582645))) (node (node (lf 14027202705) (lf 131948912001031) (lf 14027202705) (lf 14027202705)) (node (lf 33538661785629) (lf 1135033558256893998) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212113) (lf 1022431474018287628) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326217) (lf 82473304375316) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477275) (lf 131948911886364) (lf 33537319477275) (lf 33537319477275)) (node (lf 14564270279) (lf 1135006070600597556) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803301) (lf 1022413883174158368) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162439) (lf 118757322850326) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 8456405020) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 1080976068271767610) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1044959921273897028) (lf 16175194343) (lf 16175194343)) (node (lf 3457393) (lf 14765260832) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 990899681167441956) (lf 1138821)) (node (lf 11342766245) (lf 136347898544156) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595529) (lf 1080981565829988410) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587536) (lf 1044959922616074328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624254603) (lf 98964972666932) (lf 7969930296323065118788) (lf 13624254603)) (node (lf 101716973740197) (lf 12080021550) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 131949851967572) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 118756651761676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83418980732527781374738436) (lf 125351037140999) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13624713411) (lf 963869282075623476) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1044959917650018318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375389) (lf 999890386673778708) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 475164) (lf 1826977) (lf 1826977)) (node (lf 1679437) (lf 117661569302606) (lf 1679437) (lf 1679437)) (node (lf 13355938164704931299370) (lf 1022435873675477028) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3490133) (lf 7305739400187512029210) (lf 3490133) (lf 3490133)))) (node (node (node (lf 303109) (lf 1105948) (lf 999906880556400678) (lf 303109)) (node (lf 26941055131661) (lf 1116991671687872556) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609772716176) (lf 9150512914241415659596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13651122103079349665842) (lf 5682263784414951669772) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112159649513604) (lf 1089620) (lf 14765654096) (lf 112159649513604)) (node (lf 1515577) (lf 16912449582) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 9150621013826612281444) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 208915598835820) (lf 7969714093854136991758) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214797335) (lf 1035953267547095140) (lf 2214797335) (lf 2214797335)) (node (lf 1026932878649892996) (lf 8486430114392524308532) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 1044959918052671508) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 114359142055956) (lf 3522861) (lf 3522861))) (node (node (lf 1297089471455658008) (lf 123151745237020) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 121510062301325) (lf 138552827412566) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1022418282294476848) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 90170691190816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 204807) (lf 138547525812252) (lf 108863462883376) (lf 204807)) (node (lf 11142328842871013457958) (lf 113254932627500) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12618104419557713788998) (lf 1135019264740130892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056518695862450) (lf 6493947545257412608012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 112159246352442) (lf 3288604689) (lf 3288604689)) (node (lf 1414163272303001642) (lf 1135020364117164078) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15101321431) (lf 1022395190134030348) (lf 15101321431) (lf 15101321431)) (node (lf 25636626542) (lf 107761669537806) (lf 25636626542) (lf 25636626542))) (node (node (lf 12416458905) (lf 131950456062064) (lf 12416458905) (lf 12416458905)) (node (lf 4899528773) (lf 8412724202890844700724) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 1022418280818081818) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 90170020102166) (lf 3277113) (lf 3277113))) (node (node (lf 11476983971) (lf 1035941170838618140) (lf 11476983971) (lf 11476983971)) (node (lf 122609573945547) (lf 15436071014) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484301) (lf 124809469427768) (lf 16980484301) (lf 16980484301)) (node (lf 3309929) (lf 999902482107170848) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253521) (lf 138547525812268) (lf 118759604551736) (lf 1253521)) (node (lf 3959840803) (lf 136347495596076) (lf 3959840803) (lf 3959840803)) (node (lf 122609976533143) (lf 1080977168723214414) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 96766418878476) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127763) (lf 138547525812282) (lf 1812127763) (lf 1812127763)) (node (lf 16980091061) (lf 136347898544174) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 124809469067276) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 7674539170375017906196) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 376860) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012101) (lf 14362001466) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 1022431475360464928) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342663) (lf 127553416003606) (lf 3342663) (lf 3342663))) (node (node (lf 92370185240710) (lf 117656200593436) (lf 92370185240710) (lf 92370185240710)) (node (lf 62127843434573) (lf 113255335444538) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1022435875957178438) (lf 1974385) (lf 1974385)) (node (lf 3424627) (lf 999890387747520548) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 999913477492047908) (lf 1204359)) (node (lf 11879653541) (lf 112155286683692) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556937) (lf 1080987063388209210) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 127558584336488) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11476885643) (lf 1080962874132037637) (lf 114362363281476) (lf 11476885643)) (node (lf 103916265447589) (lf 963869282075574318) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297584074776) (lf 1026938371241181270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775325369) (lf 14899314700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810731505810817156) (lf 138547525812308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8338874188302428700867) (lf 1116991671687921716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1022405086275698708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178785) (lf 999900282278576148) (lf 3178785) (lf 3178785))) (node (node (lf 14966546575) (lf 14362001436) (lf 14966546575) (lf 14966546575)) (node (lf 12248998395249496195084) (lf 136353267253326) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941707) (lf 16845668388) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 990895282449776666) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1351813) (lf 113258757996572) (lf 122060555993126) (lf 1351813)) (node (lf 26941055082509) (lf 13690830892) (lf 26941055082509) (lf 26941055082509)) (node (lf 712787) (lf 8486466156383682871372) (lf 712787) (lf 712787)) (node (lf 2007251) (lf 6936642381429482881036) (lf 2007251) (lf 2007251))) (node (node (lf 9961593089371192508422) (lf 15436144742) (lf 14899937368) (lf 9961593089371192508422)) (node (lf 11511308765289616048152) (lf 117653516009518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 23220338714) (lf 1080989263351119972) (lf 23220338714) (lf 23220338714)) (node (lf 1711436585663037500) (lf 999889286759481358) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825410069) (lf 1080989263955099748) (lf 3825410069) (lf 3825410069)) (node (lf 98531217785703672605851654) (lf 963869282075836468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1022405086409916438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 14765162516) (lf 3244337) (lf 3244337))) (node (node (lf 1319065) (lf 138546787074076) (lf 1319065) (lf 1319065)) (node (lf 130306960629901) (lf 131956428636256) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 124809335144496) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 91270202834976) (lf 3490145) (lf 3490145)))) (node (node (node (lf 335889) (lf 98964972404780) (lf 118759067680816) (lf 335889)) (node (lf 62125695688721) (lf 125351036928044) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110882003) (lf 8412679181188222074958) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131093) (lf 6493974566855176880140) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715087) (lf 5637619717) (lf 10805715087) (lf 10805715087)) (node (lf 1414162721943142426) (lf 136347495596078) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 1022401787203895308) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 118756785979406) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 98959536521244) (lf 1269787) (lf 1269787)) (node (lf 5436416069) (lf 9298185932829023305780) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 1022435873004388378) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 96767089967126) (lf 3440955) (lf 3440955))) (node (node (lf 55528894341157) (lf 113258154016796) (lf 55528894341157) (lf 55528894341157)) (node (lf 131406606508239) (lf 138555109113976) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211023) (lf 1022435875286089788) (lf 7584211023) (lf 7584211023)) (node (lf 3441003) (lf 999906880153747488) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1646745) (lf 1105966) (lf 14899675192) (lf 1646745)) (node (lf 12148170899) (lf 117656200593452) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 1080981565829988436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 7231970430594467725324) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 112159112200268) (lf 12013707411) (lf 12013707411)) (node (lf 1548449) (lf 113261777895476) (lf 1548449) (lf 1548449)) (node (lf 8302034753247350751392) (lf 15234859020) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293455) (lf 6051252713483388846100) (lf 3293455) (lf 3293455))) (node (node (lf 10478020867438799962124) (lf 138546786975772) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663051) (lf 16107044922) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 138003608764448) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490125) (lf 999887088541499418) (lf 3490125) (lf 3490125))) (node (node (lf 126455045701766) (lf 123153758814236) (lf 126455045701766) (lf 126455045701766)) (node (lf 62127843434513) (lf 1117005965339246650) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 16845946950) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375481) (lf 999895885305741348) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 8560118002699601379364) (lf 90119)) (node (lf 7046766631) (lf 1080990361923141660) (lf 7046766631) (lf 7046766631)) (node (lf 101553901283135817486237712) (lf 125351037141050) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 13959454800) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812045835) (lf 12080701492) (lf 118759872987196) (lf 1812045835)) (node (lf 33538930286613) (lf 1080990361923141676) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348821) (lf 1135030259721961556) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7674728317161321299980) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1117005965339246597) (lf 12013756563) (lf 12013756563)) (node (lf 12685090977) (lf 126455917625396) (lf 12685090977) (lf 12685090977)) (node (lf 827491) (lf 1022413881966198798) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 990879888884105236) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 1008905279020367900) (lf 1319067) (lf 1319067)) (node (lf 614411) (lf 13690896460) (lf 614411) (lf 614411)) (node (lf 892971) (lf 1022413883442593828) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 6789149501329412243482) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 3539327) (lf 999895885439959078) (lf 1597579)) (node (lf 15637881001) (lf 918833285130780716) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353737) (lf 125352782102586) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 1859806) (lf 958515) (lf 958515))) (node (node (lf 80999653353768227677749252) (lf 98964502642693) (lf 114362497499206) (lf 80999653353768227677749252)) (node (lf 103915996881045) (lf 475182) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 1117010363788755030) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933496) (lf 7305586271203111387150) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1252047977019793414) (lf 1035945571099918422) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 97926681079912863791333380) (lf 8265060178308352278580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 1022425976996937748) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227943) (lf 103364025614356) (lf 3227943) (lf 3227943))) (node (node (lf 1826959) (lf 16643981340) (lf 1826959) (lf 1826959)) (node (lf 114912724082829) (lf 16107044948) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 1022431475763118118) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 14765211674) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 125353386082332) (lf 8560118009296671146032) (lf 581639)) (node (lf 90673421238059478307651620) (lf 15301640236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486623812) (lf 8486529206778466173004) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 8559955859918876213260) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 16912539772) (lf 15571075176) (lf 1140973581)) (node (lf 16711622837) (lf 963882476215304238) (lf 16711622837) (lf 16711622837)) (node (lf 138553499295948) (lf 1080990362862747750) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703804) (lf 7969786151448175050766) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 1080990363466727526) (lf 10268893333) (lf 10268893333)) (node (lf 127008023109831) (lf 1116991671688134708) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 124809334931478) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 6493947550754970746902) (lf 3424565) (lf 3424565))) (node (node (lf 15100813465) (lf 1080976068271767580) (lf 15100813465) (lf 15100813465)) (node (lf 8707854107422429315212) (lf 131956697071716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 15235153968) (lf 8389500973) (lf 8389500973)) (node (lf 3457381) (lf 96767761055776) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253511) (lf 8925954092) (lf 990895284463042616) (lf 1253511)) (node (lf 16174686377) (lf 963882476215304236) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 963883578411368526) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564565) (lf 87970325725196) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940557) (lf 125353251864634) (lf 14026940557) (lf 14026940557)) (node (lf 33539064438813) (lf 117656200593454) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401054597152) (lf 1022420478901846028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913))) (node (node (lf 10403070090) (lf 5637505052) (lf 10403070090) (lf 10403070090)) (node (lf 7047159881) (lf 1080962875072053300) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 15234973722) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 990900779739562006) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 131948912214044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8191291231262545068174) (lf 963882476215304250) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 1022425980218163268) (lf 8523735119) (lf 8523735119)) (node (lf 3375473) (lf 114359947362336) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 999902482375606308) (lf 286739)) (node (lf 3825606697) (lf 1135039055815114780) (lf 3825606697) (lf 3825606697)) (node (lf 132505178595533) (lf 8456405050) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 124809335472216) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9597722763) (lf 918833288956182580) (lf 990900782826569796) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 131949851967532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 1080990361923141716) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440164409) (lf 108861046964236) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 46731190542357) (lf 1135020364855738446) (lf 46731190542357) (lf 46731190542357)) (node (lf 1597507) (lf 918833285130829876) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 124809334865934) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 6936714443421567451156) (lf 3277079) (lf 3277079))) (node (node (lf 14966595735) (lf 1116991671687872540) (lf 14966595735) (lf 14966595735)) (node (lf 13893198019) (lf 138552156323916) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 1130511269615927332) (lf 811083) (lf 811083)) (node (lf 3391829) (lf 999895884634652698) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 98964972404764) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 1008905279020367916) (lf 3959775243) (lf 3959775243)) (node (lf 8855378520966094717072) (lf 136347898544186) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 5903597691702104670220) (lf 811091) (lf 811091))) (node (node (lf 112709673787531) (lf 1105978) (lf 127556637229126) (lf 112709673787531)) (node (lf 9002839869819446395028) (lf 15301640238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 1035951068054077536) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121530463204868280) (lf 84671925010446) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 963853893275631750) (lf 1117010364392734806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8412634141899923931268) (lf 918833288486420532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 124809334915092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 999907978860085268) (lf 3440941) (lf 3440941))) (node (node (lf 53328528777233) (lf 113254932627484) (lf 53328528777233) (lf 53328528777233)) (node (lf 121510062301381) (lf 126458199326806) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 6936714450018637217824) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 136348368306204) (lf 103365904662576) (lf 1630343)) (node (lf 26941189349415) (lf 16912449580) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308436063486509076) (lf 1035940072937799756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859795) (lf 999881590043754508) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1106046) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 963883575726948398) (lf 16711622809) (lf 16711622809)) (node (lf 16913244364) (lf 9298276037806919712880) (lf 16913244364) (lf 16913244364)) (node (lf 210015244697710) (lf 101164599672846) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10805780629) (lf 1135039055815114759) (lf 10805780629) (lf 10805780629)) (node (lf 8486466157489772093574) (lf 9150548929844295155764) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498665) (lf 15234940950) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178809) (lf 7969714098252183502870) (lf 3178809) (lf 3178809))) (node (node (lf 11208532131) (lf 963883575726948380) (lf 11208532131) (lf 11208532131)) (node (lf 12322920481182758551622) (lf 131956831289446) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177933) (lf 1022431476971077688) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 999900283083882528) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1253509) (lf 8926167084) (lf 999913478834225208) (lf 1253509)) (node (lf 3959857203) (lf 117653516222508) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 9150621001731984375886) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 90169349013516) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 131950455947322) (lf 1204243) (lf 1204243)) (node (lf 68723570810925) (lf 126452293746734) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 1022435872064864268) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195149) (lf 5903651739295679725588) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 136347495268380) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638012103) (lf 13690830906) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 1022418281220735008) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211591) (lf 122060555862038) (lf 3211591) (lf 3211591))) (node (node (lf 56628003282983) (lf 1026938369496236060) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092016033906830) (lf 1117004865827602490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 15235317828) (lf 16175194319) (lf 16175194319)) (node (lf 3482023) (lf 1044957170078908448) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 999906880422182948) (lf 1204357)) (node (lf 11879653543) (lf 138546921832476) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353743) (lf 1117010363385823290) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587504) (lf 14496325720) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403045515) (lf 1026919680013271092) (lf 990906280384790596) (lf 10403045515)) (node (lf 101716973740181) (lf 98959939239982) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769369) (lf 1135043453861691476) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466033208) (lf 122060555780108) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83418980840614172431630340) (lf 126452763508820) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14161584323) (lf 1008905279020417076) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 15234875406) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440925) (lf 91269397528596) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 13690830876) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 124809335046180) (lf 1958125) (lf 1958125)) (node (lf 3539285) (lf 990893083426488346) (lf 3539285) (lf 3539285)))) (node (node (node (lf 565253) (lf 8925954076) (lf 999907980068044838) (lf 565253)) (node (lf 24741897609229) (lf 1135006070465789996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 5903624713299868942348) (lf 2023669) (lf 2023669))) (node (node (lf 112159850864772) (lf 15033491552) (lf 14899871824) (lf 112159850864772)) (node (lf 66524279119913) (lf 1032238) (lf 66524279119913) (lf 66524279119913)) (node (lf 9150593986187843141784) (lf 9298194966416557129828) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711436585663037500) (lf 990879888481452046) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825410071) (lf 1035953267681312868) (lf 3825410071) (lf 3825410071)) (node (lf 1630279) (lf 8855364995867386429492) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 15234924564) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 999917874464882708) (lf 3457327) (lf 3457327))) (node (node (lf 1297089471455658000) (lf 125351036928028) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 130306155323533) (lf 14362329174) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 1022420481317765168) (lf 7584194661) (lf 7584194661)) (node (lf 3375457) (lf 6789149504627947126816) (lf 3375457) (lf 3375457)))) (node (node (node (lf 335879) (lf 8455946245) (lf 990906279042613296) (lf 335879)) (node (lf 1450033) (lf 5637619756) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 963883575726997582) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 6936669403027247153164) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 113254932627461) (lf 5436088337) (lf 5436088337)) (node (lf 1414163272303001626) (lf 113258154016814) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101321423) (lf 666609717308719116) (lf 15101321423) (lf 15101321423)) (node (lf 210015244697710) (lf 108861181181966) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14563942553) (lf 138546921832453) (lf 14563942553) (lf 14563942553)) (node (lf 5436416071) (lf 8855446060660679245876) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 1022420479841370138) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 7231916392896497319958) (lf 3309881) (lf 3309881))) (node (node (lf 12013854883) (lf 1080977167783411740) (lf 12013854883) (lf 12013854883)) (node (lf 122609573945543) (lf 136355548954736) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 1044959920468590648) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 8560136014899087638560) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1384593) (lf 8926511148) (lf 122060556140600) (lf 1384593)) (node (lf 3959840787) (lf 8456405036) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 1117005965742243918) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 990893082486964236) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422773267) (lf 8456192005) (lf 3422773267) (lf 3422773267)) (node (lf 16912982196) (lf 138546921832494) (lf 16912982196) (lf 16912982196)) (node (lf 123709890961569) (lf 138003608600588) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 990876590349172756) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477269) (lf 113254932529180) (lf 33537319477269) (lf 33537319477269)) (node (lf 14564335817) (lf 15033172026) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579048063144) (lf 1022435873407041568) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375437) (lf 6493974574551758274586) (lf 3375437) (lf 3375437))) (node (node (lf 1035920284480454790) (lf 1026943867054456860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 963883575726948410) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 124809469542470) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473779) (lf 91270471270436) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 114360215797796) (lf 1335431)) (node (lf 12416524453) (lf 5637521452) (lf 12416524453) (lf 12416524453)) (node (lf 132505178579145) (lf 1135030259721961530) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 1802339) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13624369291) (lf 1080962875541815348) (lf 8560262135479863541828) (lf 13624369291)) (node (lf 103916265447573) (lf 1080962874132037678) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048137830297449857048) (lf 9150621006130030886998) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905641238745) (lf 127552744914956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 98966046916740) (lf 8926511188) (lf 98966046916740) (lf 98966046916740)) (node (lf 1613893) (lf 1135006070465839156) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022407285298987028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 101165002326036) (lf 3211553) (lf 3211553))) (node (node (lf 1826971) (lf 15033171996) (lf 1826971) (lf 1826971)) (node (lf 12249124497688531386380) (lf 138552290541646) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941675) (lf 1022413883576811558) (lf 1941675) (lf 1941675)) (node (lf 3473751) (lf 103364428267546) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1613957) (lf 5637373957) (lf 14765309990) (lf 1613957)) (node (lf 33538393350157) (lf 13825065004) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134467) (lf 9150548943038434689100) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723237347941498886) (lf 16107217008) (lf 127557845188696) (lf 81605370723237347941498886)) (node (lf 1405189058262794264) (lf 131948912001070) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 23220273178) (lf 9298276031209849946212) (lf 23220273178) (lf 23220273178)) (node (lf 1711436585663037500) (lf 90169483231246) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5972893717) (lf 1117018060839911524) (lf 5972893717) (lf 5972893717)) (node (lf 98531217821732469624815622) (lf 1008905279020630068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 1022418280549646358) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 1044957169273602068) (lf 3260721) (lf 3260721))) (node (node (lf 15100813465) (lf 8456192028) (lf 15100813465) (lf 15100813465)) (node (lf 8707854109071898132676) (lf 136354475212896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 138003474677808) (lf 8389501029) (lf 8389501029)) (node (lf 3514795) (lf 7674638256163890004000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 98965106622508) (lf 122060556075056) (lf 598033)) (node (lf 62125695672361) (lf 131948912001068) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 8486466157483194499150) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 6936696424625011425292) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 8926167098) (lf 11879456911) (lf 11879456911)) (node (lf 1548349) (lf 138546787287086) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 1022405085738827788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 122060555796494) (lf 3514795) (lf 3514795))) (node (node (lf 1946378259) (lf 360476) (lf 1946378259) (lf 1946378259)) (node (lf 5973286981) (lf 1026919679543509044) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205487591464) (lf 124809334964250) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473723) (lf 999900282412793878) (lf 3473723) (lf 3473723))) (node (node (lf 88253503491431971867082756) (lf 117653516222492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609573945487) (lf 16644030584) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584210991) (lf 124809335242812) (lf 7584210991) (lf 7584210991)) (node (lf 3457387) (lf 107762877497376) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1646761) (lf 3892690949) (lf 8560172059089269456956) (lf 1646761)) (node (lf 98968060313746) (lf 123153758814252) (lf 98968060313746) (lf 98968060313746)) (node (lf 9076770979996205891734) (lf 1117010363385823316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 990895281510252556) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1035940073407561804) (lf 14161191059) (lf 14161191059)) (node (lf 1515697) (lf 12080283700) (lf 1515697) (lf 1515697)) (node (lf 1013431976714764448) (lf 16845471756) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326223) (lf 6493974571253223391252) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 12080021532) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5302231115) (lf 16643981370) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 1044959918857977888) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408207) (lf 87971265249306) (lf 3408207) (lf 3408207))) (node (node (lf 1384489) (lf 1035953265466703900) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1135020364117164090) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 1022435876628267088) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408249) (lf 8560081973902582349860) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 101166076067876) (lf 155659)) (node (lf 3288670245) (lf 1117019159478976540) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 131948912214074) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074449) (lf 15235416144) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5033271307) (lf 98959939239941) (lf 14765490236) (lf 5033271307)) (node (lf 31339638464533) (lf 1117019159478976556) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 1035953265466703956) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 999906878811570188) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1117005965339246599) (lf 14161240211) (lf 14161240211)) (node (lf 12685025441) (lf 131953475846196) (lf 12685025441) (lf 12685025441)) (node (lf 843875) (lf 1022425976594284558) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 999887088138846228) (lf 3162391) (lf 3162391))) (node (node (lf 14966595739) (lf 1026919677798285340) (lf 14966595739) (lf 14966595739)) (node (lf 13893214411) (lf 117661435084876) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 1022418281489170468) (lf 909411) (lf 909411)) (node (lf 3244369) (lf 999890387076431898) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 8925708295) (lf 8560081975002093977638) (lf 1335443)) (node (lf 3154485291) (lf 927840484519739436) (lf 3154485291) (lf 3154485291)) (node (lf 132506252353681) (lf 1135033558256894010) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 2056414) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 98964502642695) (lf 999917877820325958) (lf 81000833945388945089052676)) (node (lf 6936804533563976614036) (lf 688174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043033) (lf 1135024762298269782) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 82472901722126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118207768879251) (lf 1080981567373705302) (lf 118207768879251) (lf 118207768879251)) (node (lf 97926681115941660810297348) (lf 8412634130898297126964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 1022431474555158548) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260711) (lf 999906879348441108) (lf 3260711) (lf 3260711))) (node (node (lf 999887088542466190) (lf 16912449564) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 121509793849541) (lf 16912449620) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859787) (lf 1022435873809694758) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 14899429402) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171591) (lf 126452897726492) (lf 101166881374256) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 15435874348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544182333624451366932) (lf 9150611993433217990732) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056419) (lf 81373255860236) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 1032197) (lf 2214731791) (lf 2214731791)) (node (lf 136901614280873) (lf 1135019264605519918) (lf 136901614280873) (lf 136901614280873)) (node (lf 15034196172) (lf 9298276032309361573990) (lf 15034196172) (lf 15034196172)) (node (lf 1139548161054572732) (lf 990888684574605326) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805780631) (lf 1135033558861054054) (lf 10805780631) (lf 10805780631)) (node (lf 7896134315035445444742) (lf 1135006070466052148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 138003474464790) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 6789095455934860443670) (lf 3473717) (lf 3473717))) (node (node (lf 15100813457) (lf 1117004865827602460) (lf 15100813457) (lf 15100813457)) (node (lf 8707854109071898083468) (lf 136354743648356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 16845766704) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 6936804522011184791584) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384583) (lf 112159112134700) (lf 103366441533496) (lf 1384583)) (node (lf 16174686353) (lf 1117004865827602476) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 8486529207877977800782) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 6936714439023520940044) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 125353386082362) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860077) (lf 1117018059967332398) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401054597152) (lf 1130511268005314572) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260681) (lf 6789077440436839301140) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 125351036813340) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 9298276004821570879540) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 1022407286104293408) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 999907978994302998) (lf 3260741) (lf 3260741))) (node (node (lf 1026919682161262724) (lf 136347495596060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781587041621250719886) (lf 1008918473160097850) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735087) (lf 1022431477776384068) (lf 8523735087) (lf 8523735087)) (node (lf 3408241) (lf 118757993938976) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 8560136017098110894116) (lf 548883)) (node (lf 7046832169) (lf 131949851967516) (lf 7046832169) (lf 7046832169)) (node (lf 114912858316945) (lf 1008923970718318650) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 122060287008856) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403029131) (lf 927840488210939956) (lf 999907982081310788) (lf 10403029131)) (node (lf 93091568025196665124454420) (lf 136347898544172) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426865737) (lf 126452293746772) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 999913475881435148) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46732801187861) (lf 117653516222471) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 927840484519788596) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 124809469083662) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 90169885884436) (lf 3293463) (lf 3293463))) (node (node (lf 1319055) (lf 1135006070465789980) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 13691240524) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1022425978070679588) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 96767358402586) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106501) (lf 98965106622492) (lf 101166210285606) (lf 106501)) (node (lf 11476942986) (lf 1026919677798285356) (lf 11476942986) (lf 11476942986)) (node (lf 8855446076609906966672) (lf 138546921832506) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 6493893502061884063756) (lf 811059) (lf 811059))) (node (node (lf 79174300680324) (lf 13691297868) (lf 999917878491414608) (lf 79174300680324)) (node (lf 9002857884217955877012) (lf 16107044910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 1080987064327864416) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 6493974567954688507918) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1135024762163740679) (lf 1253401) (lf 1253401)) (node (lf 1026930679425286276) (lf 927840484922605620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 124809469132820) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457325) (lf 108861583835156) (lf 3457325) (lf 3457325))) (node (node (lf 1297054836503805968) (lf 5637619740) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 114912724033677) (lf 131955757547606) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 15235072038) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 7231862355198526914592) (lf 3490139) (lf 3490139)))) (node (node (node (lf 57349) (lf 136347495137287) (lf 107763951239216) (lf 57349)) (node (lf 26941189349391) (lf 1032236) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 1080976069211586636) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 82472767504396) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 112159112134714) (lf 3288473613) (lf 3288473613)) (node (lf 1116994424494424216) (lf 1080977167783411758) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 138553499295948) (lf 1135039055949430896) (lf 138553499295948) (lf 138553499295948)) (node (lf 210015244697710) (lf 103363622961166) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12416393365) (lf 131949851967493) (lf 12416393365) (lf 12416393365)) (node (lf 8486466157489704943750) (lf 9298122882434240004148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 16845553686) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 999887088273063958) (lf 3211577) (lf 3211577))) (node (node (lf 11476967587) (lf 1008919572671741980) (lf 11476967587) (lf 11476967587)) (node (lf 12322920481182758551566) (lf 136354877866086) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 1022435875017654328) (lf 16980484325) (lf 16980484325)) (node (lf 3457383) (lf 101165807632416) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384581) (lf 125353251864620) (lf 114361557975096) (lf 1384581)) (node (lf 3557187619) (lf 123151745450028) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 1035941172449427534) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 7674638245168773726220) (lf 16712114357) (lf 16712114357))) (node (node (lf 1543675923) (lf 136348502523962) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810909) (lf 1135039055815114798) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025179345) (lf 124809334849548) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244301) (lf 6493947549655459119124) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025429) (lf 138546786959388) (lf 33537051025429) (lf 33537051025429)) (node (lf 14027399365) (lf 13825065018) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803273) (lf 1022420480244023328) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 14765178902) (lf 3260743) (lf 3260743))) (node (node (lf 10846892702916925472774) (lf 1117010363385823260) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1712209) (lf 1135019264605519930) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 16845930564) (lf 16040911055) (lf 16040911055)) (node (lf 3359091) (lf 14899478560) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 107763145932836) (lf 1335429)) (node (lf 12416524455) (lf 98959536537644) (lf 12416524455) (lf 12416524455)) (node (lf 123709085573265) (lf 117656200593466) (lf 123709085573265) (lf 123709085573265)) (node (lf 8892402629997261095088) (lf 15235481688) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476787339) (lf 1026919677798285319) (lf 999913479639531588) (lf 11476787339)) (node (lf 103915996995749) (lf 927840484519739438) (lf 103915996995749) (lf 103915996995749)) (node (lf 103971162662587912732344344) (lf 136347898544212) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496542763149099064) (lf 14765096972) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 810731505810817156) (lf 136347495596039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624729795) (lf 1026919677798334516) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 16845488142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 96766955749396) (lf 3490077) (lf 3490077))) (node (node (lf 14966546583) (lf 13825064988) (lf 14966546583) (lf 14966546583)) (node (lf 44535388872717) (lf 125358150811726) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 1044959919126413348) (lf 1941731) (lf 1941731)) (node (lf 3359063) (lf 999900282681229338) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155205) (lf 9060171804) (lf 114360350015526) (lf 1155205)) (node (lf 33538124898317) (lf 98964502642732) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 1117004865827668044) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 6051198665889813790732) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 15301910628) (lf 127557308317776) (lf 1171471)) (node (lf 66524279119897) (lf 113254932627502) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 1035953267077333092) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 208915598835772) (lf 999887087736193038) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 5972893719) (lf 1080989263820882020) (lf 5972893719) (lf 5972893719)) (node (lf 56630687948871) (lf 9150512901047276126260) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 16845537300) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178801) (lf 118757188632596) (lf 3178801) (lf 3178801))) (node (node (lf 1297089471455625232) (lf 131948912001052) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 121509793800333) (lf 125359358771296) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 1130506872374657072) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 7969741125347505913888) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598023) (lf 8455946247) (lf 999913478297354288) (lf 598023)) (node (lf 62125695688749) (lf 117653516009516) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 1117005965339295822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 990876589812301836) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 113254932627463) (lf 5436219409) (lf 5436219409)) (node (lf 1414163272302936090) (lf 117653516222510) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14967038159) (lf 1022398488668962828) (lf 14967038159) (lf 14967038159)) (node (lf 3195139) (lf 114358739402766) (lf 3195139) (lf 3195139))) (node (node (lf 14564139161) (lf 138547391611004) (lf 14564139161) (lf 14564139161)) (node (lf 5973286983) (lf 1008905281033994292) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642313) (lf 1022425977399590938) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 7674638250666331865110) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 1117005965339246620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131405666967751) (lf 138554572243056) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 15235219512) (lf 7584211047) (lf 7584211047)) (node (lf 3359083) (lf 103364830920736) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646737) (lf 9060728876) (lf 14765457464) (lf 1646737)) (node (lf 11289668610479358230546) (lf 1117010363385823276) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9076798002144061571270) (lf 1135020364251758670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 999900281741705228) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 8456192007) (lf 10134659219) (lf 10134659219)) (node (lf 1548473) (lf 12080070708) (lf 1548473) (lf 1548473)) (node (lf 123709890896033) (lf 1044959917515800588) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 999883789603913748) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477261) (lf 5637521436) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638077641) (lf 15301640250) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 124809335013408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440973) (lf 6936696432321592819738) (lf 3440973) (lf 3440973))) (node (node (lf 1035920284480454790) (lf 1080987063388209180) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 1026933971449659450) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 1044959921408114758) (lf 62129856913457) (lf 62129856913457)) (node (lf 3506547) (lf 6789194542823244169252) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 14765293604) (lf 1597575)) (node (lf 15637749925) (lf 8456093740) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353741) (lf 123153758814266) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 1859804) (lf 974965) (lf 974965))) (node (node (lf 7453250302387237781643) (lf 1080962874132037639) (lf 118760409858116) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 1116991671687872558) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 1035945570495938646) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641107641) (lf 999880490666328078) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98966248267908) (lf 1008923970718318599) (lf 98966248267908) (lf 98966248267908)) (node (lf 55531042054213) (lf 98964502691892) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 1022418280415428628) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244321) (lf 7674692292762348781588) (lf 3244321) (lf 3244321))) (node (node (lf 1237135) (lf 15301640220) (lf 1237135) (lf 1237135)) (node (lf 12249124496039062568972) (lf 13825458254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958115) (lf 1022418281623388198) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 114359544709146) (lf 3178841) (lf 3178841)))) (node (node (node (lf 122887) (lf 9060384796) (lf 14899527718) (lf 122887)) (node (lf 59926672416781) (lf 688172) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 7674512144379207122956) (lf 2056439) (lf 2056439))) (node (node (lf 13892722831) (lf 16644087928) (lf 127558248792168) (lf 13892722831)) (node (lf 11511308765289616048152) (lf 138546787074094) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 190221015138330) (lf 1117018060370149476) (lf 190221015138330) (lf 190221015138330)) (node (lf 139104664395965) (lf 7305658328797149446158) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3825475609) (lf 1117018059967332359) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821735768226848774) (lf 1026919677798547508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 1022425977131155478) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 14899380244) (lf 3309873) (lf 3309873))) (node (node (lf 1319057) (lf 927853678659469340) (lf 1319057) (lf 1319057)) (node (lf 8117504253868195217548) (lf 138553498501216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 124809469362224) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 7969786161343779700768) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598057) (lf 360453) (lf 14765391920) (lf 598057)) (node (lf 11215841098488869093392) (lf 136347495383084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 8855401038958056620110) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7674566187574735667212) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 9060384826) (lf 14026940559) (lf 14026940559)) (node (lf 33539064504365) (lf 8456405038) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556769360) (lf 1022407284762116108) (lf 193520556769360) (lf 193520556769360)) (node (lf 3383707) (lf 14765113358) (lf 3383707) (lf 3383707))) (node (node (lf 3959660571) (lf 3892674588) (lf 3959660571) (lf 3959660571)) (node (lf 7047028805) (lf 9298194940028278063156) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 124809469181978) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506491) (lf 990895282181341206) (lf 3506491) (lf 3506491))) (node (node (lf 125906229469349) (lf 123151745450012) (lf 125906229469349) (lf 125906229469349)) (node (lf 122609439695047) (lf 16912466044) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 1044959920737026108) (lf 8523735143) (lf 8523735143)) (node (lf 3506539) (lf 7674737335355692335136) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7379454317793767374980) (lf 117656804573230) (lf 107764756545596) (lf 7379454317793767374980)) (node (lf 1482805) (lf 1080989262411497516) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 117656200593492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 999902480764993548) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1135019265209892940) (lf 10403111059) (lf 10403111059)) (node (lf 1515681) (lf 117659824472116) (lf 1515681) (lf 1515681)) (node (lf 1013431976714698912) (lf 1022398488803180558) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195157) (lf 6789122476433113088020) (lf 3195157) (lf 3195157))) (node (node (lf 10478020867438799912972) (lf 98959939239964) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 630859) (lf 16912449594) (lf 630859) (lf 630859)) (node (lf 909421) (lf 15235022880) (lf 909421) (lf 909421)) (node (lf 3440975) (lf 6936714446720102334490) (lf 3440975) (lf 3440975))) (node (node (lf 2751782949) (lf 1080989262411497500) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 113258154016826) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 124809335406672) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3424633) (lf 96768029491236) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286731) (lf 3219847) (lf 7231970443788607258660) (lf 286731)) (node (lf 3825541157) (lf 126452293746716) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461164236816) (lf 136347495596090) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192074417) (lf 16846028880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812062219) (lf 98964972453940) (lf 14899707964) (lf 1812062219)) (node (lf 33538661720085) (lf 126452293746732) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 1080989262411497556) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 990900779068473356) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1135020364721520718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416589985) (lf 136351522422836) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 1022431474152505358) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 8560009907512451268628) (lf 3211543) (lf 3211543))) (node (node (lf 10805764239) (lf 1035926877187244060) (lf 10805764239) (lf 10805764239)) (node (lf 13758980291) (lf 125358016593996) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 1022420480512458788) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 91269800181786) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 136348368306183) (lf 96768163708966) (lf 1597587)) (node (lf 3959791659) (lf 98961684070444) (lf 3959791659) (lf 3959791659)) (node (lf 8855446076609906966728) (lf 1135039055815114810) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 15571116136) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 475141) (lf 14765572166) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 14362001454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930377) (lf 8486529217773582450784) (lf 136904298930377) (lf 136904298930377)) (node (lf 9187586568371679461560) (lf 6789095451536813932558) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429659287) (lf 1117010363385823237) (lf 14429659287) (lf 14429659287)) (node (lf 125907840344261) (lf 8855355988668131672116) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022435872601735188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 1032220) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 1032276) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 124809469280294) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 127553684439066) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 131948911755269) (lf 990895283926171696) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 16107044908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486623764) (lf 9298185946023162839116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 5903633720499123699724) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 1089662) (lf 3288473615) (lf 3288473615)) (node (lf 136901614280857) (lf 112158642372654) (lf 136901614280857) (lf 136901614280857)) (node (lf 16913268957) (lf 1117019159881777254) (lf 16913268957) (lf 16913268957)) (node (lf 1139548160517701820) (lf 96766553096206) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416393367) (lf 1135033558256893959) (lf 12416393367) (lf 12416393367)) (node (lf 8486430125394151096454) (lf 98964502904884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 124809469149206) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506485) (lf 84672461881366) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 112158642372636) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 138553766936676) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 1022420481854636088) (lf 16175177957) (lf 16175177957)) (node (lf 3539301) (lf 7969822190140798730272) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646727) (lf 113258623778860) (lf 999906881764360248) (lf 1646727)) (node (lf 131953274978448) (lf 112158642372652) (lf 131953274978448) (lf 131953274978448)) (node (lf 119311441649815) (lf 9150611994532729618510) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 7231862344203410636812) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027071633) (lf 131948912001029) (lf 14027071633) (lf 14027071633)) (node (lf 68723570860061) (lf 125352782102574) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025212121) (lf 1022425976460066828) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 999881590580625428) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 126450682658844) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027399367) (lf 1116991672091082804) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 1022408385615937568) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 114359276273686) (lf 3342661) (lf 3342661))) (node (node (lf 1026919682362613892) (lf 138546787287068) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8781650092566125297806) (lf 1026932871938015290) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 124809335308356) (lf 7449731119) (lf 7449731119)) (node (lf 3441009) (lf 122060555943968) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 103365099356196) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1135043453861691420) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573321) (lf 1026938369496236090) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506789224625) (lf 124809469689944) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476770955) (lf 98961684070405) (lf 108864805060676) (lf 11476770955)) (node (lf 103916265447603) (lf 138546921832492) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426865689) (lf 1117024657037197396) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 114358605185036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83417800140907063963435012) (lf 123151745449991) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13356277955) (lf 98961684119604) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 138003608616974) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 6789149498030877360148) (lf 3326231) (lf 3326231))) (node (node (lf 14966595727) (lf 98964502642716) (lf 14966595727) (lf 14966595727)) (node (lf 927853687049044106) (lf 13825114190) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 1022431475628900388) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 7231952423892539605018) (lf 3473749) (lf 3473749)))) (node (node (node (lf 172037) (lf 1089564) (lf 103365233573926) (lf 172037)) (node (lf 26941055131685) (lf 1080962874132037676) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906933904) (lf 7896134317226884448332) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 679987) (lf 990869992742436876) (lf 679987) (lf 679987))) (node (node (lf 918813498284261508) (lf 13825531982) (lf 8560262142076933308496) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 16643981358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570648) (lf 1117015861346893920) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 7674566188674247294990) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 1117015860944044039) (lf 1677910037) (lf 1677910037)) (node (lf 1026932878448541828) (lf 7896134304032744914996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 138003608666132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506477) (lf 999913476418306068) (lf 3506477) (lf 3506477))) (node (node (lf 10625756950164750401552) (lf 117653516009500) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306960662733) (lf 136353804124246) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 16845684774) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 999889287967440928) (lf 3539291) (lf 3539291)))) (node (node (node (lf 139271) (lf 136348502523932) (lf 999907980739133488) (lf 139271)) (node (lf 26941189316623) (lf 112155286781996) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1117004866230616140) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 5903651734897633214476) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 112155286781959) (lf 5435957261) (lf 5435957261)) (node (lf 32439015923739) (lf 1117005965339246638) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162959) (lf 1135043453995942008) (lf 123710025162959) (lf 123710025162959)) (node (lf 25636626550) (lf 999906878945787918) (lf 25636626550) (lf 25636626550))) (node (node (lf 14563877013) (lf 131949851967495) (lf 14563877013) (lf 14563877013)) (node (lf 1646665) (lf 963869284760207412) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 1022405086678351898) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227961) (lf 87970996813846) (lf 3227961) (lf 3227961))) (node (node (lf 12013838499) (lf 1026933971449659420) (lf 12013838499) (lf 12013838499)) (node (lf 12322920480632667160590) (lf 138553901154406) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676941) (lf 138003474743352) (lf 15906676941) (lf 15906676941)) (node (lf 3228009) (lf 7674692299359418548256) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1646725) (lf 138547391594540) (lf 999917876880801848) (lf 1646725)) (node (lf 3557187603) (lf 131948912214060) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068487) (lf 9298239990318203011150) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 999895883695128588) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 138547391594554) (lf 1812111379) (lf 1812111379)) (node (lf 68723570745373) (lf 131949851967534) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025113761) (lf 122055186735116) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326221) (lf 6936669407425293664276) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025421) (lf 8456077340) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270277) (lf 688186) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803241) (lf 1022425977802244128) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 14899396630) (lf 3293511) (lf 3293511))) (node (node (lf 10847144904496058220550) (lf 1135024762163740700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412365) (lf 112158642372666) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436235982) (lf 1022431477910601798) (lf 131957436235982) (lf 131957436235982)) (node (lf 3391859) (lf 127554087092256) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 999907979933827108) (lf 1138823)) (node (lf 15637749927) (lf 376876) (lf 15637749927) (lf 15637749927)) (node (lf 132505178595473) (lf 1026943867054456890) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919390896) (lf 16846094424) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13624270987) (lf 1026919680147488820) (lf 8560226106682844512324) (lf 13624270987)) (node (lf 103915996995733) (lf 98961684070446) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048106303450790821912) (lf 8486529212276024311894) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775456473) (lf 1044957168736731148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83572884127876) (lf 138547391594580) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161600707) (lf 1080962874132086836) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1022401787740766228) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 990893083023835156) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 688156) (lf 1269903) (lf 1269903)) (node (lf 12249124497688531386436) (lf 131955220676686) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056429) (lf 15235055652) (lf 2056429) (lf 2056429)) (node (lf 3408215) (lf 7674692296060883664922) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1220741) (lf 112159246352412) (lf 118758396592166) (lf 1220741)) (node (lf 33538393350181) (lf 475180) (lf 33538393350181) (lf 33538393350181)) (node (lf 696403) (lf 112158642438220) (lf 696403) (lf 696403)) (node (lf 2007267) (lf 6493920523659648335884) (lf 2007267) (lf 2007267))) (node (node (lf 9961448974183116652550) (lf 15436128358) (lf 14765719640) (lf 9961448974183116652550)) (node (lf 1405154423310975000) (lf 5637619758) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 23220338762) (lf 9298240002412830916708) (lf 23220338762) (lf 23220338762)) (node (lf 208915598770236) (lf 87970459942926) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 2214797333) (lf 1080989262411497479) (lf 2214797333) (lf 2214797333)) (node (lf 98530627489893313900199942) (lf 927840487741177908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1022401787874983958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 122060555845652) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164750401552) (lf 136347495383068) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130305886822541) (lf 126458870415456) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 1022431476434206768) (lf 7584194637) (lf 7584194637)) (node (lf 3473761) (lf 999890387479085088) (lf 3473761) (lf 3473761)))) (node (node (node (lf 204817) (lf 9060728860) (lf 114361021104176) (lf 204817)) (node (lf 62125695688745) (lf 123151745237036) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419007622332438) (lf 113258154065998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 84671790792716) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 113258757996602) (lf 9731956877) (lf 9731956877)) (node (lf 11584825526706189451290) (lf 131948912214062) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160269340878) (lf 1022399588180606988) (lf 123160269340878) (lf 123160269340878)) (node (lf 3416479) (lf 999917874062229518) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576596) (lf 3087368220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7047028807) (lf 8855464075059188760628) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 1022431474957811738) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 999895884366217238) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 1135020364117164060) (lf 1351717) (lf 1351717)) (node (lf 114912858267791) (lf 16107159664) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 16845832248) (lf 8523751535) (lf 8523751535)) (node (lf 3391851) (lf 990899680899006496) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384601) (lf 1089582) (lf 1044957171689521208) (lf 1384601)) (node (lf 12148170915) (lf 1135024762163740716) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 1026938369496236116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 101164465455116) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 9060728890) (lf 10403094675) (lf 10403094675)) (node (lf 1548465) (lf 112162266251316) (lf 1548465) (lf 1548465)) (node (lf 123709622460577) (lf 9396051980) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260687) (lf 84672327663636) (lf 3260687) (lf 3260687))) (node (node (lf 33537050976269) (lf 117653515911196) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638143177) (lf 15435874362) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 124809469231136) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457357) (lf 7674566195271317061658) (lf 3457357) (lf 3457357))) (node (node (lf 126455112851590) (lf 1135030259721961500) (lf 126455112851590) (lf 126455112851590)) (node (lf 53331750412305) (lf 1080977167783411770) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856716849) (lf 15235334214) (lf 62129856716849) (lf 62129856716849)) (node (lf 3252619) (lf 990888686051000356) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 14899511332) (lf 1204363)) (node (lf 12416589993) (lf 12080021548) (lf 12416589993) (lf 12416589993)) (node (lf 123709085556881) (lf 1117018059967332410) (lf 123709085556881) (lf 123709085556881)) (node (lf 958563) (lf 2056412) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 1116991671687872519) (lf 14765555780) (lf 1155085)) (node (lf 134702591025317) (lf 1135006070465789998) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930391) (lf 9298239994716249522262) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 81373390077966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1252013892092182534) (lf 1026938369496236039) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 55531042086981) (lf 918833285667848244) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 1022420479438716948) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277089) (lf 999902481301864468) (lf 3277089) (lf 3277089))) (node (node (lf 14966513807) (lf 15435874332) (lf 14966513807) (lf 14966513807)) (node (lf 12249124497688531337228) (lf 15033172052) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056431) (lf 1022424878693253158) (lf 2056431) (lf 2056431)) (node (lf 3211609) (lf 118757591285786) (lf 3211609) (lf 3211609)))) (node (node (node (lf 188423) (lf 117656804573212) (lf 990893084902883376) (lf 188423)) (node (lf 33538124849165) (lf 14362001452) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369477) (lf 963882478899740748) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 990873291277369356) (lf 2023651) (lf 2023651))) (node (node (lf 927820697673220230) (lf 16912449541) (lf 1818844) (lf 927820697673220230)) (node (lf 12416622761) (lf 8456192046) (lf 12416622761) (lf 12416622761)) (node (lf 190221015138330) (lf 1135032458879664228) (lf 190221015138330) (lf 190221015138330)) (node (lf 139104127525053) (lf 91268994875406) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5972959257) (lf 1135032459349426276) (lf 5972959257) (lf 5972959257)) (node (lf 127008023060679) (lf 1035926877187506228) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 1022431474689376278) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162419) (lf 127553281785876) (lf 3162419) (lf 3162419))) (node (node (lf 15100813457) (lf 963882476215304220) (lf 15100813457) (lf 15100813457)) (node (lf 8707800064226900869260) (lf 15033417824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 138003608895536) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 990888685782564896) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869320014184452) (lf 1089580) (lf 14899609648) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 138546787074092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 9150548944137946316878) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 999887087601975308) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715085) (lf 117656804573242) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504349) (lf 1117010363385823278) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556769312) (lf 1022408384273760268) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178761) (lf 14899331086) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 112155286667292) (lf 3959644179) (lf 3959644179)) (node (lf 5973352521) (lf 1035926878798266420) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 138003608715290) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 103364159832086) (lf 3522875) (lf 3522875))) (node (node (lf 810740302977712260) (lf 125351037141020) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 122609439662223) (lf 927853678659469370) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 15235252284) (lf 7449927759) (lf 7449927759)) (node (lf 3539307) (lf 990900780410650656) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1138699) (lf 9060728878) (lf 108864268189756) (lf 1138699)) (node (lf 33538930286643) (lf 1135032458745249836) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 1026943867054456916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 8560136003903971360780) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 112159112544332) (lf 12013723795) (lf 12013723795)) (node (lf 1450145) (lf 123157382692916) (lf 1450145) (lf 1450145)) (node (lf 1013431976446263456) (lf 1022407284896333838) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277077) (lf 6936696429023057936404) (lf 3277077) (lf 3277077))) (node (node (lf 10805797015) (lf 927840484519739420) (lf 10805797015) (lf 10805797015)) (node (lf 647243) (lf 1032250) (lf 647243) (lf 647243)) (node (lf 893027) (lf 16845635616) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 999889287564787738) (lf 3457359) (lf 3457359))) (node (node (lf 3288670247) (lf 1117018059967332380) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192777) (lf 117653516222522) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 124809469624400) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3449251) (lf 990893084097576996) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p27922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36bc2958df8882f225c322863d0b3e18d48f884170ad2184c308851f0d46148410f80e9007601f400d821f0586077a20bc8970b3e259420b821f0ade184a44bc63d0b3e18d42b686110ee70dcc350441792ca47c48ec841723b637841328772882f25948f891d90b3e185c3098563082e3784161889714b22c5244bc2e114591dce16187732226238c17088928ee723941708896882f0fb465f8c21127e2504659807d0586177420b842116b231a46238a7f03ce0dfc2e2822705ba36243b982391b6925968f891d90c7a18d4351856f0ada25928edc93f128247424b2cde123b6259416e82e114fd476e2cf88e511c6476c8f9807c92cb19242cf8635145a0aa401b8965128201f48e891f38c2e039c184496585ca0b9c4b24a2d945a2d628f8d1d90c9218f431a91e90ad2378416586a51bae053c1548d3505062d6458a8a2d85ca28b28f4c63d0c6a1a840aa86a294b30bac52c51d98c6a18f48ec86a30ada1a948f491f1093e479a8f8c4ad23df387c2738e24a3db1bac4038706a3d713c426351e98c6a18f48ec86a50952479e2638e1ea3cb0c6c22151e3884247862618e1ea3bf135c71251dd8f12111a8edc8e511c647428ecc2c305e51b9624d805f0dca1e8a8ebc6e30fee1e12390c7f70e41475606e807ca3a7055403e47ad8cfe10e425c87ad0f761d7441082d50b121b4a8e8c26504c601f28e7c22705ca0b528e6c1330282114a8e5d0c90cbe160435844bf85aa459425f41db840a076a8b2c75f0ec61eba87fd0ff0f491e663ff8798885b10b43eb47d58b2217f48b287d4a393175c33f90cea38f03a403e511982ba44628e2c7630ebd1f363f587cca3870d0c29e51c1902e1d548dfc6cd237b18a416851bba20e20228dcc80d0f69454e2829152a2e70cd429647b98f7245ca361c5c90d8546de050831f0739463e20583e48faf1e9c3eb918ea36b0dfc8d9c439096d1c7e38f91b18dca017a8d7c71d0e9f1fdc3a747538f621d4a8d6c43908a51b7636e8728a357172c30851a9a29a1b2a8d3c7db0b2146960508e988daf1b5c40551a387e2180a8d0c2ef1461453640b881b0dba1b5c40487a7229a467e2c086b6a33b0df4864516186fa17048b051858f7245cc3d286cb0dba18748c2519b90321e928b9c4bb0972161c8b9515b8bc61b423dcc81710361b7436b88090f4e456a36dc6db0f71450602f91410579456e25d84b90b02188435844af899242fa255c5c322b511f62558079095d11de23e864108ed46663589157232f19f42ee86cc8a63141429851958a1217b41a186870a851aee32f86baa327085c1088520a323142428681f2a31f12dc31585908ee70e6c8a587730c56463636e87d50b21462e26884fea3131ae42c8880910321f528c3c6db0f59461640486b0a30717048c0d17d0d6245fe40486dd0f4a205c876517d86fe178c30e86210d9645ee8ba84b6a2f320343d351778d9645d621687a6a2ab455440e51738c4e1b2a8b8c50b0a1a00aa8b7c67f0d951dde3f58776a2db13042e886c6a2d7197435951698bfe202c40687e4a2cf43143f1516590321f8a8b1c65d0d61458640d86d70f4e205c36e88090d62188425b515f8bae1b328aec5070cde1734290515b8d6e456640486dd102e1b2a8abd147102d45563ff87caa197432c2c85153866a14c23cdc7cd0fd61e6a8a8c5910f561fac3ed50f9a1f21b4a8a7c15d21f5453625b86210d69452e25b839b0f4a20643b951498f4a451e40c88088e671fac39951458576450e02f91418ea21b963f086e4a27f0c3c1a342af807208440e581e2854b0a9431d82aea27b012410981f0a27704dc077810f03621bf489cc8070e3503ee06581ac81f303ec07c8650a26f00dc336811ca26b116423086509fbb0d541af8fdca24f14dc1b59126a267072c0f0431580960c541c2834487bb0f7418a8344a26317b4897c3850b5d449e0249126a25b012410a807c822b03dc08a512b84160ada894c0f7029a0452893c1f500520d22892c36707a610ba891c04b06d601f2890cfef0bf63f8a056c0350159447e1088049039607d2001c049042607da000c0090006000402f83370dbe1da64028768a23b106403e511b8dba202435c511985ae445e31784bc8db3076417486d8a22b1ab42e6866f0d85444e16482cb00f915fe2bf86b910121b743aa87ed05a21634318457f8afe160c31882d122231fc43ff8758a21f03d408d46d9863e198c05085030a321f0436c872b0eea443686d858f0739442e03884aca2131de42c886db0fb9441e40c8754a20b0b64881d0e10d99440687384dca1ff20643d9442d8dae206a213c42700ea10b287ec3ef09c11d5e3ab875d0dae1b6c40d87ad0d96161c25d50db8b8a436a87dc5e504521b4487cd0e105a9435628186650b7e435287bc437021a111a87ac5d1098943ce3d28437063e1b743c48442a1e3141c28f50ef8e121fdc37a50ed8bc60dfc3658627096d43ae171822705a943a61b786a0a1cf43143d950e58cd21b1635686c4a1c719842e182eb0d65438640d90df901a1d5a86ec2d30c521b3a86dc0a1048d436613582d0a1af1ab436150d583b21462869c3ef09b943463d287a70dba1b5c404881b0d6215f436550cf8d9a43362c8881b219720343eb50c9886e12da863c30f06ca19ac19650c59032205a2b9c6db104115c62b8807b0ae5) (q (ReplayFast.packedGroup 6 0xcaa194c03b06510cbe01d832e865b00ec196433180760cc2291c5070a45149e28385268d931ab436446c78d5a1b1a360c6ad0d81105e2e384169c0f01248c84df98076431a6f6c23b046e39aa6ebc5bb0cba46626e2c68f10171fec406880b0d6136fe7238ee302d63d02437c651020e02723c0c43b087a00aa2d3cfd52102136c841409d8b4e0272369c13b006621ba04ec5a5013a45c21e8c3d109d210a22b9c5e3079a1b4c2b987809b6b18dc31f86a09b5f16fc0ec82429b531a142f585090ac6470a6ccc04b08ed362e1bd83ef07991aae0c681a309fd0c5e09384a50d0a11dc23c8367062e0d1a354c6a90c661aaa457c4a7115d36260b281711ca935fe2f5838507cd35e625284769abf3cdc0b88e929a9b3ebc78282851f9534d67978e9d07923caa433c5eb0816185a208c5eb0ada1044308486385860a923afc75f0ec6219a255c5dd09551f5e86287bc8eab230401d8417006e00e4431866d05861f5c152826905b6217c2e188a9044e0b443aa8819101245ac45a4d21a2361f224b2d1b91015218e4608d2112ca221c17588628dbb1b743aa4d2f8c7211743524d21910200ec20b8661115222d443b89550b7621ca687c5030f7a1d0428b82890a8a0ac43514cfb8cba16ec35946b98a121ae2396c7eb0e5933ce8078f23050a4192672c37f21912d760b58d4e95d33dcc77d816b1cb12b462f5841307d1255611490d8871f0e841c749459e1205ac73146b98ac61a0c35c493f9f063c3c0b28fb292373c2448bce6302d63dea489c5eb0826185a483c56311ff17a430948fd83b23ff247dc439097123e635988dba28e47023bfc7eb0efd225e43c8e5b02d63dd243cc16502e2394a439d11b0ea921be2208ae88faf00dc01c87d690d709ec32848679046465a3e1c2890e8b1f0c3f5874490cb1f043ff872a8fb7168c30b47cba22218c23d2c1d91b0d1df60fe8daa8de32b4402f46e38bd6104c30846b98bd214fa2d5c7a510321ecc26e451f8d0a127c35044178a0e105a24dc7cb0ffe1df220bc66b0ad2147a001c003127e158c20b849b0c1e16ac20586b90dc61bc443947d785860aaa371c5bb0de2460443346b992aa23bc4a2886f120e089c33e85dd0b7e0dfc3eb880d10361b4a2d5c5630a061b8c2de85ab12aa23bc4a2886f06fa089c2ee85910fb61fac3d5837d2192245a2d5c5bd0a8a140c32e85ab0d711bc601a80390de11e9e3f587c28de337146cc823919f51b8e47f88fb119a23f4432863d8cfa177417284aa8937000c01a803b127e158c2a284170a0616a41df849b0b76197431e86b991b621ac47c891b12260b9411385dd06fa462231ec8ad0b5719742dd8037006a00e401d85030c9218d418f851519ca34846c587c10ffe203c35c82db047e0a1c15688588937140c4aa88ef128a23f433e85dd0b7a0df44378227219d10b626984fe880b1fdc371805e83e710140ead1d700bd000e67986350c7a225c49f856f0b3e1e9c30b8417085a21e45ae85630a8a143c32486450b5617c43448e071afe034c24d869f04ca01f42528149029e34d401786f11bf20d4c68781e703e6000c0ea4d0f8cba16ec28182ab0552075c16d85170f431acc3c1c7c10ffe203a378cd35005e034c1a48029061e37b41ac81f39a9a00fc6eb813d03e636bc10091448937381c31a863d16ba35fc06986890d4a385c1af813f09b610143c287830fee20143d086f1093612642268d0f0692009c1878ded088234d40a681169a1f37e4021844f1a9a051c03e80e101b633ec68a8081017133ce1e38417085a1e9c43c859f0c2e225c31e863504ca474488986a5094a12a48ef4b5d945a03943524b598f3a1c164028704915f12a403e40e582a2039243cc5bb10f11fbe40687ef0c6121e62d480450b3e012c1f288af2302232a3d3c93f112e21e431e86350f4e1a94307887d22252bce5ac870890fb385c6e286470c7a011c02280490096353468a8daf1bf211ec127844f10f92ba657481110f3f1e7c37ec8070df92ba61ad849a95a329643704ac58e3a06da3d3c7a710f310948f146f984be02dc39e87b10df11e9e307856f0f4e13b45ae80451a1e2b1443c8dbe958b01246d447a7a3c2102c3d380450092371468a8daf10f3093c43c4a7f81da04823d3c07d094a477a216c93f0ac615bc20b88970b3e29fc30b842d0c7a18d435288c316ba1e9c6c480dd00fa04b42528153029e2b141ed8e24958b037405f842909ae01fc0458093072236fc6af8d791a5e33cc0688165005e029440bc1ad0dd744e437547a789022bcc57485dd0cfa1b4c40b881b103220343c487a715b6198c21b8443096e0c7c1bf8ac508162b426c4c8c303ee36bc68a824f1b892d7625488a1884a01f2216c93f0b3e29fc30b85630ade105c44b82c30596143c0f3842d11e221c46c488a0885b143c0f3807d0842292c2df8db51b122da45ae867d0859362616e81d905ea36226dacb1b03b23662216c22717ba2e2c2ee86d306fa10b2634c6650fe31ffc3f88630988f1c64610c8050de12d663fb871c94ff225c31e863514fe1a9416588c323a11e6e34084510f3614b253fd1ef23cd296640386ea945b054c072c0e500f924fe20b88970b3e184c308893f007200ec7148d990a2237b24b2c2e505c2216249fc0e90c6a18f4351821f23d219142cf807d225a012c29f88b91c52) (ReplayFast.packedGroup 6 0x34c0648eaca55b0d7c7004da59be236942958e108abb1b843d8855ca5574aac5b3866719294aae32c865b168d1e063c084788fef0d943fb52a98f822072953c6d121ce1382952c14f02394a8e8ab86b6a543120c086929f886a111a94ec0df01654a6e37e8706a533035c05952978bca1b3294ac10d05154a4e10491b0a523195435a528f85de470632f91c0a4db16f4936528d86fa0e72945c6770d9d4a263138587096d4a1e41088130da21b3c2be861d0d6148862409220a50b075c18d8526a50701c408b52818bda1a1c1a1853ca4ff07643328516a4fb1b3c2c4862905b149ee1708954a4f3456c5fb52778cbe1ad293ac6690d4949ce33882f121ad49c62dd85c314f949be21b84b8a4db0c7c28c526b8f16206a934c4372455499e24f9254a4cb1024931c385246317b491852618b9e497e33990f08a8319ac2a0525d8b1612da92dc08b005549662e186b08f5b05743d652578d06493a92ac685249d481e330920688a712142295253890a110a928c5c12385493e33682c30d49434686887b8a49b1a1c29f47fd8bce1ff2925c2ed0cc21ad2924c6550cbe323a923d19b09751c7e38f81aca48b01ec03b84b4a487459425d52418b1a47ea63cc439086e31e291fc21503ed2a2691f82ed05d22a2291fcb6105de28ba91ed149097548ee0388430a40310d490052398cbe44fc8a4919ca46f09ac16b440386c2083c0eac1d5080548ae33b922aa2c716ec8b15235811e02b2919cba3244710dc91145418d061502918c34307c148be1898328a45b10e433f922b8caa434425b85810b0e456435852298cce1fc2911c65f2372434425b881b2445489e16186a2a44b431425b92238b0e1b2a910c5450d41487e2a283330a7915062b08540a42f461c25c45418a7a15042c98efb242e07c290ed1570d65486e0e781dea4331e4440952178396148290ac30f0689484e3bb878ea423195c21c84851e8146462609190a41f1fc4906c7a9096d482632e9208a417085c0f852098b7644ca903c2ed0d65481632f913ea4070c843b0805ea403121422851ff8b9a19bc36051fd86d20dac35043278b9e0c9c87851fba30e18c28c9c5cd23253d0618f8f40a3f31b5c3fd51f786f6431a8fac41509fd47ce0138346a3e3088c2ba51efa2f212da8f4c4510f321ea239ec73d0dc1478e0a68118a3c307643f651df81f204628edc6e10e7a097a8ecc549103316f440c4f419e8246728ebc4092397130427e51c3a2921aca8e0c5c30d6546e68bc86d72395469e09091998e0a1b528c9c66f21e146462e886c0a31313cc354517388120e141f0480d901a291a8b6c51522d7110c3c887c4a28f1314360513f8b821ac289dd1490d6944a61149128a27319542e090d922674524358512985ce1acc893d1bb05a9446e3bf87aaa233174486b5111891242e2887c48b09b943e622f84b2a1b310e4864c37d096d431e11482e723113ece10c81e69f0719a43514f75844215d27b9c37f096d3d062218d2f8f1a1ea2687c65909161a3a53fc6e10e7a098243cc5450a29206618f8514901b0b945bc480789121a3a402c22905b11ffe10c81de8ffb08943ee43e38b420f8a3fbc30f06911fd61be87dc8fe7121434747ed8cca343a37cc0c70df10c5e03183168f3714143cd47eb86fa44623f4c16522751f86340917287a30e841e847df8c8234ba3e7c17310f11f2601f8a7e81cb087c07241db8062076a28ac5030a29043e017810e8a5b1414296432380660c8a190c03306410c960198324814f00b405340a3805a028a052c02d014902a601680a8824300fc0904123807e048a08fc03f023d044e0178112816f00f405b40bb807a02ea05cc03d017107be02081ee83db01040f64111805e044219cc04306710cee021833a866f010c19b433d80860cf2297c5050a5d1e2e406878a8f7f20343df473f90321cfa3ddc8190f911e5640c87948ecb1f843b247258fc21c9239dc7e10e751bde3f086f68edb1f843b647638fee1f3a391c7f70e451c263fb87088e931d8c3a447318ec61cc238bc7630e2d1e463dd87908ef31eec3bc47158f761c523eec7eb234d1f4e3f587e88f831ffc3fe47438ffe1d0a3c6c7ff0f191d9e3ff87c08ec31d843b347d18ec21f4a3c3c7610f0d1dc63b087708f631ec43e8473d8f621cf2393c7b10e4d003e403800e84eb201413a46318fea18c23ecc7f30c611cfe3f686308b231f7c2c846e98fba1642373c7d90b2109d639f827480bf1ba402f46e18dce017a36fc6e100bd1b5636f805e801f1b540074f2b8bca057411490f88a2f140c28b45198a06146236cc5c50db135fe2058d7e90cf172c43340038d5a000a361c6ad0d853c3e07080ac9df7141c8c94e9d809644fa72dc6ad22d939562f1916e87bb012c1ee4e53842244ca723c037225138a610b9126822b00dc08a4e25811a02b20f8c04903e107d602481f483f301240fc434980960d221a6c04b06990d1e0258346868b012c1a2434b80960d2a0fbc04903ed078601c81e0816300d405843198a160c6208dc0370235045e01b8116817f011405f45438a12150a70bc037221d04ae023812a815f00d405740b3806a02ca08cc0370231047601b811c8a43141c29045258a0e14922a0c5090a8114fe284853e8a7b142429e41df8072077a0f3c03903cd078e01c81e283cb00e40f2432b8076))) (q (q (ReplayFast.packedGroup 6 0x38c214453b8c7e18dc1ba87728a7318fc31b91fc8a4b086c0f142898cca1444144451d9be6383c2278d4688e703dc046917088e3141c284807900ee15d2236c7af238a0b4a157c37f09750a4e33786c8842b175c0a3c6770d99013601f804d1d4905160e9827a8203052496b405586d212c2027c30f065901360218ed300aa013c0208ebf00863b4c0268e291dc2040476c814500f201ec1b2812b1da2009407e80f503ea3aac74f821508822454486868d09123b2c4879305038209f43f48eb6828b040476c80431da6010475f8e291dc20a4c09581450286051c74f8ecb0d521a3448a89290882120c7688edd125e0c3c90a832909a60eac27f4293809e010c7698027004a03d41a48e9f042a0a4c339832d1da2110448a89110d1a1444765829f1d750a4e02780411d7e4c14765868d122a227c22082851da23aec28e832c842b010c76980411d7e14e4319866d1bf219ac9ba8ed11d76110428889108203010c76980411d7e38a4770804f02920da409584b101ea19b46fc869d0cd63a7c7688ecb055e3aec14285111129013e0208ebf00863b4c68a8d13009e052423383690256009c07f853b0691013e0218ed300aa010475f8101042a085c3548ecb1db23b843468915009e3adc49481c109062472080cd131a2a010c76980411d7e013c75b814508da3b2c080812b004a03fc29d81f48203010475f814500863b4c68a8d130202074c0fa817f26f20cfc7559305037a0c0c149912d1d9a3a7c0b6882488db013c75b81bd009e3adc0a280411d7e010c7698d151a2611b40fa802503a60404095446d9db2010475f80431da6011c68a8d130a6e14ec9bc8ee101fe1a340958827067e01f2080c46d08e61942027c04f00863b4c02ac4711dbd014e38d86fd021d013e76c80411d7e010c76985250a5214dc29d9379009e3b82028c71d0369013e6898d1501fe4b340208ebf00863b4c027805100aa014c0808ecb0d1a2454095807902863a7c0da84410e3a3b443b1830f0ab2143c1964101828e4c14095827902021942292ced900823afc0218ed30fee3b449bf911f1c523aec2928ee10a22244448f848512794dfe714937f028e1aa29bfc12b1c520094354937d842a07d248eced900823afc0218ed3123a243c242892f26f21fdc76884411d3e4dee07a814302554de629b853b0d414b360208ebf00863b4c26d8ed51dbe0d9c9668471004e00a4095807703e14dde0e581dea57710e495d537583c60abc10e853ea6e7150c905853ca64b149c10e90f09ccb3df4732816b1e1504560a78114a093195c992500b9cfa402c11c904881d3038407483bea637122c306c6772636137a304c60d0c1216ba9b8c619060e1aa29b7d11300fa15bc354536d899613f2918c385081648c29b5c1d9203d4da610d81e6a6cf11fc0a484b4a6cb17a42b18610a6c71fe43495251a4a2436290ed21d0d954d8621c9358a6bf4d7c35484a70952186e8e886198c36164c30c535f884a13b421191130d514d762e5841d0c211f8628287e0a6b719a436153598d6245247b945ab8b563dca87fd0ff221d47e68fc868e8f771eec404535790221f4c2fe535586861a1c23a4ac5880a2b129a9c25306114d462a8868ea2631424898534f903a1f04347534da18a465a9a5d3230a2d4d26991868e8fcf1a443e087e6a68f157c2f48610a68b06ec9a1c4a109fd4d068c687288fb31f743ec533fa5521b328fac1bf23e94cf63d387aa8ef31de43e250e986620dc4874533b843a079a99cc37106614cde7b99335a30e204c35b533385621204352479b866a1e6a998c2f10d894cbe11382d0a65b17449394957844e255a8b3c5d70cee15448b386cca657134c27e53298c860a9a993c5b50d6d286e2da86b70d620bbc32f8a1a8f7f1efc3f252bda57a2072992c5510a294c8e3df87faa643151c28a531f8b6a1ac298ec66105c21aca98dd0e70d95459e8b385fca633197c35853178ade1d5403e5315884e10c406e83eaa6271a6c34b8650824b009400f81250f014c4609580ff820203fc328530f8116035c05646fb8ee21bea986c441261703b408943c58b2616841df43bd878a16641de43a987720ea42d74701821e0adc3a98700a6130d44186811125e20c82983c14b022d4c160a38215059944be19683290b9e44ba981c0250042058a980c29d02314bfe27886168e1f1dc438743e988820c3419043e387c60fa297ec4db21711bbe19087610ddd4bee1d88430a5f3038c21752f7823e002c0f652f586d60d2a979c5930b420f02978c7610e054bbe0a984b2a18717ec86152ed80f601cc21752eba54a045c25a866d01f145a62da9168a5d30d5c20243b38ce21b221d1c3a3076616ba973c207006200fc09991b0a5cb088c1bb869f0af54b8e1eb80bea5c3008c05752df8f9a1f62081c1030ca14b760768110839f073c0f152db89e212b296cc21103e14b5e233812aa5ab113425652d381ee045a968c69f05994b3e077816b02214b361e9847106894b2e04680ae838f071c0f752c9810202e405286f394b21bca963c10f2536048205dc081017546fe8629107237d4b1696287dd0eb6207c8df52c58c4a18b4961c6cd2583438416852bf8432078a8b4d1690d614af63e08690a57719ec2448450a57309ac53052b78e7e1fe295ac0f1023d4ace06380c51f754ac604380b8a55f) (ReplayFast.packedGroup 6 0x1214349543b829e0462a1cc0e31c4950de2a38cc8996b153465a5435886e12f2992d3250af243c2290d43300f60dc40ef85208fdf10dc3f754338a4e4c940ef54318cee19fc63d542f8b9617ac1c28d7f07c24c3c02783be8b230df42c887dd238a1eac3f5517ba2de10e48bd542d9d023e6ca15c08d01611b2626086c8a65318cc99454298f4e1f4c28b82370bfd02f605e83e2a84f1514a12c2530c3150862dd865d0a2d48f61be923d22c5447620f911ca57b154495e8214a83f195c32e8c92a77330140ae89e2a22f179411487dd0eb61eac88b82d8a7670954112934104891f9e3f385fe963f0df458f531d85d6089412a90e31b5e1cc440a48a18846228293dd31d237649ea997c26b05ba4cba98bc56d262d125e09d8496a7630d449d8410582660412380c1390e01452e1be914a824b01ac0924f418cc63d029d4c139275109260668248a593030c96443e986aa0fa2986c13526194d162689344a3eb134c8fa4469829211a2968c22325a14eb61b893aca7030dbc9d9534789ee4ee2824c5b320914c060a693008fc3177c3f052d98b8e4d1a05dc0c301754ace10c81e0a55f0324959527181aa4aba8b6c5b524e11f2609787c886cb031c12f916d0e69013601e804c809f0d94027521581ae4e0274ec36f1251165e1b292148007165c0014e5386ca3a72641c0391ca5320613c92d8864f15ac1934c7f82ba12ea536c5810b62160ca108c7f14da170c2dc8c83190219bc361927305b62cec60089dd04d60574a0f5423a30e12eaa10c5bf14d9507e25d941da2ca0b5a970c3770969474e10f91d286574b84195541b86ea183ca0cc2210af511a6234812a8543053415053f786524fdc196541786be035436a541581c602ca364c5d10d91504e1b383d306950a86150829ea82300fc09a8404a4bf077c92f81e0a81f19ac290540da7ca045aa05c0e11c49026e07183b12595026604d80990b5d50260738430a5b309dc01541cb83964b62a03c0dd085150162f583850b9616baa01c37b072d50063138442a7ff19a48c853fd8c72190435247df88ee1a143ef8474a7f70d9c1a353e7a56203c49f342938b9a0a4a990c5630d5142b62d9932089c7439c27142d385be0b4a852c0df1c493b5e76b90ad0792429296ec12f25b91e8e8d887a309310c4619493d906220f82082c2b92796047a081c10502054fe604080c301494fde2e78520a7eb00cc1ac91b0a25b44b405253f386d201f29ddc167005a034c09893ba8d331a6434e80f8a7e3010c562479f86ce0f5c1a2449782221e7c24b433d867a1dc402f538d81c64e329f7c4f302a612d29f6c12127d71c3c19d53e984fa044a9f3d0ef023d4f9600f80aca5a30554968405380a606ba9f1c16b27a54f861b8832ca7bf0dac1a453dd876a02ba9edc1550d3e0ddc258511fa23e06b29ecc30f06ca0ca29ebc36f09594f56067839501494f4e04180a4a7a30d4c19b53cf844601f29e6c2bb27971d4c38653c98b320faa9e3c081018602e29e2c5690b8e184a9e1c0f727414ba602192e8a783004c00c807ca77f004400b807ca26f44dc08b429f81f2045a148c29f052219429dec07100ea12d29ddc03f0e3d4ee61b980e708514ede00280a4a76b046489bd13701f14ece1da8328a763010c1869202a75f023c04885aea75b146c19553ab84224dda6a9c02f1aa54ea60778285021d092611c80a6848309042c18248a74f01049d2c6e10ea60ada0f7c72703dd4e8e01180bea743053c08b510b80ea442a028c0d100a14e7e2e583c2a73b0d941ef921485430a8444a47cf8f9e38c40b48e3899c7338c0ba816919b14e6e2278d48a2e3024c8b853999ab2136c6ab45ab886e16aa9cbc4db1b99371e68d8d851b8e0a1c68e5395818a341a413c441104d4e2e68c813b1ae537a61ca80cf0151379609780ed023d36566f28de906b238023bed38b0efa36529c9c13f026e349a6a9d1b10dfe0442671cd5302ce338a95fc5070a1a4afa9c8c14f0969361e06a80c71a0d050e0a180f5022d346e6c38d1f0502346a6c3c283050a361a9c7c0dd01164e361d880aea71708241018d809bcb0d841ae8de4a7134e240b981691a2d4e2668f81651aa54e1e06580d319d14e161da832e9b8305cc6e0429d853a14929c1ce0109b638429c0c08b017d37060ba8cd49b37366c6e081ff1b55366e10682031b35247e1b4891ea6ff37fc26d8e0ea6f3349c26d8d24a6eb059407786d2a60b243471351678b66459a486c5070a12243297dc4f50d814b5e0a5811c8e2b1c543ae52cd82422d6424a4df981ee046a486c90d1bf247f62a6855113f545b661080b6a25b1bac0d7511f8e321c1408f45258a0e14342924ecba20e1d0237cc041049e1be275fc131024134f6021803f1a793aee0688a7e9d4b18fc32585090a1611ec23c83d3068d38a67138e150d1a37526fcc5070a12280c2a489fc9be70b5c2c784bc9a2b141c286821d03c533b66978446941316f418f916c927b37ac2208e14925f057447d49298a0e142c19647b18f621b8248fc5090a16117c1a4491d94b2028a48ace151c0a136c6be491187560db41954473806e11ca487cd951a620a146e9490d8a0e142444fc9ff1412151c5024895829a0472413c5070a12278c4f0854713bd20961b680e3075a10c23f4cced02e234aa3b9c0e325f5014620280508ec7)) (q (ReplayFast.packedGroup 6 0x17641fa85fcaa93173493955478eb20b5aaa2c31b0a8a464aaa1d5130c314ade28192b726a14b1e07692c6aa8308a41684ccb8b6e332aa35c5d907ea51aaa92c6872a4954fe31590c8aa7b0fd4301553b8bae17f2a2ac5e328a954e61f684dca59b04d496643f987f20f2a169c15d05a554de28185bd2a6b179411487dca6ab13549aa5285a50a436aa99c2270b721f729a8c65726a150a632b9428aa630b8c4c2532b88264caaa63d4c729b954be0238127114154b632b85bd0a2d54ae1bf8c7e945f54ac51782df12d154ae16e82e3131154a624484dcaa4f1724489516787fa459aa26c15d289954961a1847ea35717ac8d555238bc62ccaa32c15d28c954867918f0902d205d477b92cb1c89547e2cc85a10c25547616f8a9eaa3701cc03882ccaa3305bc73154178bfe17f4a0b868eaa2f44f41845515883a1862a89c4d1268a13fc24e91d0aa23107427e550fa42a0692932c4cf24c906ce0d9899b14ae2bfc5df86770c622dcaa51c659294554361748e79844a0954a2c443f8f821964281843e982f028473c4a5785e219c493990f50d8910fe21f87f0936326c452b8c16aa1717a4343855f0a7954268ab9162aa0f043416f828aa693196418f9348a8531544a14545f8cb2517aa82c5050bc24542a81c07104cd0d061a08318a9fb043439f94fca993532410a55018ed24f420d9cbbd24d22efa0d8c1b100ae06ca8d5c40b235553fe09392e0a9af0dd421451cf8452473a21fc6590aa210fa8ddc22705ca535c8dd82d0a69315449a49048a9fb1d0414554fb844e51561bd9454a9f3178ca7bd4c90d99476632c91d8a9eb085c0fb54f38a9a14b2a78c791088d53be47d9175a2ea45baa76c5d722dd53ae2df86e8a9d30574937525d8d96207492e881aa85f102ca17545b85c6089c2dc945aa9cf438410a54a78a1215c4713486590ca36baa51c435294d2f963e0878d0cb2112ca51868e8e8b076493f87450519295e52b86d917c93b2e135822703b20b5c765828ca84b028418f85bf0f4e1ddc3968819073e51642a283ed28493c2e0ec82e91e151c5638a817aa9cb534c74851dd8cf64772a71c26b0cee4b0a79ac1651e694b0e2f282292585477632c8435090a1cfc8ee4d2f888e34bc25b47d98a0a17743ec54e18b921b1aa4dd1070f79473e2f3837b2319470617291cf23811f2e1bf949a8c6310dc086865904d6057416f8631097a163c2c587cb05ad537e107871ea1e3171c87842b58cb2123c15a8692a9bb178c36554798a0a51e2298c5dd0a61536e8cd8ce4a24f449c35a468b84520b5a318c26b0cb21ea43d791870f1a1d0c8e2844705160b5c345858d0c61536617386b4a43f19ec24284350f321f04228921f0fe5535e17291c0a9ab16cc3ee472f8f221cbaa69d415288a185aa68c5c90d81473e8dd91cea99f18bc16854cd86861a1c2f69372a2ef45dc8ce47d7842a1f5ca394331a6720cc41b68610a9973ce485b8441213d53268ba8ce4a4bb1fc48bc925ca2b317948ac54c7a2ea3dcaa62d08320fa110479140a78102030c05354c386de12d2a60c36b08ed52fe31c847ea97b3fa479c81711d2952ee8998ce4897f057425f545d8b96102ca2e54b9a2ca49baa5bc40b070a0efa727c36d0661026604c8102950705dc7274a7d94fa152454150ff87ea43fc67254b58f563392a36d2e106ee51b2a01c36f066144268849402a967122c32c94730aa252b43d3862710021a3aa58c03b0072149aa57c14908fd52b632c831f22d651ca8f2c6590f1a1f0434a86930a8a189c8f290f09e8310dc7a0545f886a517a229c43508a552ae3c68442a95314142ef837f0fb9529e24287f32946110aa2dd45b05ad0c8e2888322a94b0c7ca0154a38a8a0c6c8784a819502151c54354a18d0614f2a4fc5450b9e503aa4ec73b0e1547de2e085e723ed526e2f387dca9330574a28443f8d1e10fc8245477a20e466c21b815d28ed525e0b284468e4b0124025854283db07b4392870aa92b0df41cd452f8baa153433c852ea25b020c06581672259524e2e790f0a92300bc0198448a8c71414a31548f81f2046a435c027005221aaa46c3f1280517ce18f86630a060df42db87a70eee1f7440c85f3072d522e0848446a9131f343f054878b7e1452a42c7792519520e1139458a9031e44318547f8a0a177c3ee547d82ba51c4a3dd16505a951e62ef918c8fe719643f95477897a163c16a543d8cb250f2929c43524a551d62c782d6a8e70c7c824547182ba513a6f9d19b220e37ca3f9c67b0fe5040e0818162a8df01e4a36c0770af551ae2d985510bf951a62ec85510b660c7c1f890490f7f1efc2fe5467a83a513aa32c4bd0b161fc2a31c6810fe151863b386e685b310dc2ed82290b6e513ca2b86250c5a0b62a2fc485088d0b663d487af0fe247142c682d8a8af0df4a2b44538cf6114aa2ec3850781512618f9448a8b718b43ee5459814217141225457a2a2513aa2ac5c50fb9514e0a692d2a8a310dc8d1c37f0979332e2ec91a29983332c65bccb70a9233021dbc55119890e9e1d383b70b5d1466331831f0a32513e21b944c9c8705cc0ba8e42a89b0df425e544ba75e02baa24c5b30aa241243df85fea88f1cfc3de4519a67a1462a22c0e10165510e2c985a1077514862ed85fe865350cc2908328a8834ebc787543f80be1e1c200543d8cf6) (ReplayFast.packedGroup 6 0x140c13e865311922e340798b9d24ca2f440f58ab281e71a3c24787d30bb20dfca2894170fba03cc16782748e4720443e9867917a22e349328b9d0bb20dfc2ff87dd045e2932336c94b0a62297c2dd853d0496323c33686530c7206ccad4931910221eec3e9954b17a21c8c5ce494b9296092c5d9494b849619c45ee8531191e14f43c287f28a7b14c452f853d129648f41258a5f0a7a252c91c8c0b02ba27a231ac225251d14f62988a5f0b76323c2a485510a8a092c2818633187a14f45e58c91195a5654408880f10121e648cd8ce5221e31c4ab0928106664aec650453d8a62323c2a4824b17a219cc31985450bd214f4027853114be16ec1258635174e4c64404919b19ca2e2c5ce4c3d8a8a30f49ae824b191e14c42a88bd6a21f17b46388aef06fe1ff45454cb7a09a14447fe4c9fa75e02b2646c4d10c7218cc250812708f130f652f8531191e15241258c8d241230f46728c6c987b14c4647854904961544acb8cc2984b19ec9004b8b8b96102ca5894b694bf092c3388bdc9297092c5c6494989964caa4a3c5bd014255b23c1d4730f064812125c24b0a62458c647867710124314367492d8aa6081ca10490981aa033c1224785ab421fea125d169184a194c3388531191e297c1c88b8b1292136421b86770ce618cc5f687bd0f121f8c3fc949112961fcc347848d091e30f410a85b30bae17f42ff881f0a2e081406a87cd08021e14202824b1212251c932892c987b19c45ea494b8aa232dc63785ed24ca327c576921f0bca20748b74949886e19dc0d995a92b3e2fb44a589490f121ecc3fc84470886443c26f8d0f063a034c09b959a984b2e2c21b8a5f0722323c33b85310ce2194c31a85f10b9630940d995a9098e2fb43c487b30ff252442238443221e137ca9c8d0f06360c740698137077a15142a485532962251c0ea4c2594be19c4ad34beda33648925c5c5e3191e19dca7b4a5faa12323c93486711562542452f8c8f0a6219c49088b8a94bf19c42988c8f2a1256ac2f2867714be45dc61e4a5f8ce214c464795090cee1794366881f17da297c6124bed8f4e47645c54a5faa1219c45f68c8f0cee1794366881f0f4e14c42818671103215149408a5f17f60894a2a55ab8bca19dc2818b8b17621b342de881f0f4e54d48ec881906f62f3c2a292811735542664786770a6219c45d28aa50bca542436555a9891606caad3d59717354d762f4935cab4b203c8b14ab58bc6179455a55a385c6292aa9bc37b2a6d568636b9162ab3f19dc10a92a926a1566e2a981d4a2d319c45d24c8fa2d214c4647959b2b3e458c404919b0f7305743dc559f8cda2dea391c4d50e45567633f89ecab3719b44d15599a2ae1b42acac5bb26314a7e241929ea51f4a3caca8810ab2f19cc269942e8467163c119559585de50928dec6d10d9e16248de559384521f2aac8d1c319c9442618f85bd2211563e2bb8618ab1b10dc18f8448982f0c7c60b510987de44222adc37d086e16f418f85032b0e46747a087ab0f521e9c3bb87dd0f1a20641ce83970bba11241048361019e04ec2ad5485863e521493655018cfe488a5ccd181173153fe8a88ce4a9b3175c36853558b7652ea8b4c6710cda2f623d0c7a11031323e3368bda8a6319b43398bc50a6219cc5d04531991e14c22bdc36b043a15ea46dc5b526311c8e940935529fe5492298c673179107ce1ac81f28a5f179411482e711b65362125c043008214c20f5c5e10cf2141421b85b50a9a14bc3dd86b122d21c8c02081eb091e2044407824b0f9a1f4c3e587dd0f1a1f0429685fd07025244a809416ab1700bc019844a991f49a464747bb8cf216d42a68dc48a5f16d429787bb0d61323e3388673178d322e2ec85db15a5321e6438c8f0a92322a65dc54d0a8e32ea3d8c5690c3108ce119839c8ab71ec42ad5589842a44061fe9100ab0f467499e926cab0b0da41a451338b82189c30e9133219108ee11d8e94a79f0dd49e7558386fa45eaac0c5d722f5484e9098442aaff1714050914aaafb442c97951b3a33643143658587236525961fa85b509ba2594358557b86fe178c8bd55798a8a49fa676cce5021a10dc676557786e60f8aabac67722ed202e4058b6caae7084c97bc1d103e1202e9408b708e4719642da880b0fe51c26384872325ed55c604080b6aadf19a43604fe59fb63f942208f08aadb206418f9484a9e353c43a34803890a1fec40191790f161b6c937945f02ca137aab5c37d23dd55a600f8071023147ee86c843923f5556e2e5955aa94f141ca5354d98cbe5362191c35d064504960318124a4db198c93645318cfa14c2a5bc5cb296d20663318818a83f198ca0f527f8b7e49faab3c5c924e55596891807d008a0f8a9d3c031274d558e1ba857b00e610c2ab0c5450a9214f466147c38b7e49fc0ec87c2aabf0b7c1718a349abf357c7f3433f8d0e17a494086130c2214f4132833f08514bce1b9842892af08a44ab4387883a0f041de92f3070e4f849ae555d844e28d2aadc41d0c2d1fc63d487af0fe247142c682d6aab3102c1f0495985c22562aabc4c7216d555610c8308aaa7094ca2c55518ce24642a58c5090bd2510430a43b38ba20eca998c6712661528e3c687c12945436e2e694b08dbb1b7486d554f80e210a2991c54923b24c8c68743b385e20eca884c37b221155363da84dcaa97)))) (q (q (q (ReplayFast.packedGroup 6 0x141c2848aeb15de151c5734da39b4637baa50d4a11add4ab6956836306c237ea956d2ad1c212446283850b1221368e700852b1b4552866b3852b1af54df6a508e269bc71424286937c9b1b378c2888d8ca94336b42958df6a633141c2849318a9370a6c44a54739c4e37ac2888d96a6eb34cc9ba8d629a2b141c5e49473058634545848d9703b22932a39c5090a0e15c411192010b3a165417d8616a86f49fca4d932ea8430384a0bd3bf01594fce1bb9372859f198c1674b5d96ba4f260b881671a2d4dce110894aa6c716742ca8616927b24f4699535d842e07d25aecb5d1a31360e103820b1b054d56284850d04c607d29a6c59d0b2a184a9a4c63f0c6e1a92991c20b01a209826cfcd9d0a5637226c0cd810a22367a3d2c2eb0f494c66a1b8cbea51f141c284928ea58303448a24d91850a3642947cb5b0a8e2d7a636c5d50bb231b2932cd971b8608e467c523d9b2e37541428d32998f085c7034cb58a1232d2540c5070a122a0265accb50aa2151c6634cb58a0e142465a8cbca47317ec6e152378a0e14349594de79b2614446f352298a92529a912c6a506ee3dd28b8c0fd22e1488e31f85070a1218dc2b882170d4a487e1bb8574a4134ef4902c373085d48061ba894aa3b328445b3810d192947565038a110a9a28328ccc0cb026e05c40d6518f8cee53e289fc4d108ed42de1b991d495a316d48c048ed83662eea475cfe9216e136c85848e5806e00d401c8f0d1cd605c47d848e186ba4662188c3710621237e33b86592b522fb49b148d7ab521a4a468c56d0ade01f2147cfe902e2059c79c92d31f45040e46f810311c20a3c030804b008a019c46893ff0cd2239446b8433085613c4a6848e58cd20f8c27886c111bb164c9e448d191da2374468913f11ad234690288df02062384147804b008a12041f18ad111e213c447588d123fe4d24472513f91da4814a7c88f691bf44fc022804b051e040c47088df11e210cc46b513f82062384278828f217d23c620483e291bf237c47847bb8caa1eea46fc8df11d6234408188e1051e0184025804500ce44fc46b83e309e242fa89fc3c707e210ac85948df91ee2344022804b051e040c4708ad12306235a219d0b321520f2476f410391ee13640338063095a0a3c46f88f10866174435684d9002e0114023913f22c618e43258103034a0be486b513f80c6019c4b2c685096910ce468828f008e12044b287b50f66463c8bc90c511ae43248cb84332a4a2dda4b2c04b008a137486983ed07c6235a46fd13f11a20a3c02580450902237c46b83e3070a0fb41f584dd0bda1ecc4b288f691bf012c240837f231e13741fa88eb11ee178c8bd918111be16ec472950b16ee19f491188dca31f1ed43d99179218a43b447b513f851e012c0228481231e0f8c46b83ef227d463e24083ed227f55348bc86d72192188489f4965a69a2dda444c06700c612b241ac5eb009601141c2918e851f0a3c46b91d900c6019c26a84ac8fff15845bb428f851e23c441a865f11b916ae8bc91b4851f1ab444492010cd6141c8ec88e100c6019c24084ad11ba118489a85ab0cd6006c1f683f511d615a48ae86a30c32445414787fe906b480444491d911c2120441a896511d6105c18d88dd29b61e243d988090896137c0b986b4a403476490052058cee23da0a3c5e3028d2226472888911e219749aa88dca403018c03384b4911323948ec848111ba198c67284370f521e342238835021a295c44451d9a3b2134c46b51d989a223dcabd88dea35f0dfc8bd51ad8ac652828d1c3690202119c0138344a2d319e49915163808e012c23f5153889e3dba88dc12f02623baa887c04b27e50b4e13582d29b4f14340fc8da6a2130b9411391038bca23e2824c4370cce53f2657c5c305de1aca656c37f236a446c1e74c8f8eb6188caa04c3d8872468a38ac71505ad2e2e1b383488e471a043914543886e48a207fc5090d0e0d0c2f695250ca2150c07f814494bf0b7c0ae923690e7140ca6a457f90e60b5a1cfc62b0c3e1894316857e87330e7c2c08398929714242838576925b46bc0db48f991f224b431192c0925b1b3430e88f8900f0b942e182270eba204c0ae86b30c460b5a3c2c503044e53aa374c5030b7a0dec3744783843a0782391c5df22a51a5633e921c8ce7199c086828c8ce31704903466d811a00aa2ffc62f0c4e440c402457bab5232bc2418ca28a7b03cc01c8037055514c664185430af614fa19cc451235a0ce4387811e89cb00a49b98576891f200c1fb443f8a064422125c3852ab103ce079824b174d0fde33d8806863b17a49b9422f8a2e08bc2ff42cf90321e9c400848b1a1e189c50441eb839a08b20e4c4c7217d03ce298853d14be16ec64781c903664c6440887a72842194cad4880f0f821a543c6868f0c4e111c09c8515063a081c3f9958b1032204c36d80f3049619cc13e82b70ea207ac5ce8b8d176609d626a942e83d723244d391b107ee06ac27241c9849619c45ee80f30392565c29885bb0496140c3298b7f15662e744d3837f0bce431a0e4c5310b7614f41258653171a269c3d082ef149903ce1258bd714be14c43c2853114be56942988a5f22c6194c298853d14be16ec3b38517191e4124019894b0cda1e0c1258503102220248cd8723087e1a440e4892d0cda252c2988c8f14be1e0c2dd853d0496) (ReplayFast.packedGroup 6 0xb431f86370d4e4e54956803b0c96142426d8dcb0d1a083c6ad93971bde010c97486df0dda1bf49cc848302fe24a4683806700f645c4703847b1b46326a9ccd2dd032a34fa9cbcc591bd5356e04e81711bd6387448880cb2732356c62c8dee9ab7020c01685070a164ba4376891f0149342604e80cb005a4e546f58e1d1222141c2858929065e013c03c839125a64e640418167014a1bb468492e91be2136c6f74d099ab6083c9cb40a98dd602a2049c0a527f2020c68480931ab1363e66e829d19c1356e10782091b960a746c74d2b9ab60594695539b9ab605a46ed47458cca1d126d0c043008236829cac13f027a3732964c1fb1c0e1df2963c0d3272948e60d98b3a9ca738449cd8df49c1f03c4966491f87220cba437c2e315e9027604e8d7d10de344a0c0c4eb1c45041e286850b008a022c015864b0c9a061c0c0810690df063c711482d808a47420eac611260902760ea809d1bd624a41b68509078e394c285850727c220b474e863f0c6e536c350890c905b38041e48df48c2b04bc963454b9b8e20b223ad37d124502760ea809d1bd64f7c6f585070a164f8405a859d0b4a11d41f28df50b3a141c2ca850913a2152c4e744758b3a16942ca85091ca60f9c48f86111b6a4c1204ecdeb013a4f7c702417f8a0e142c1978dfd07220ed49fc8ce881eb141c284860f1ee9027619981d5016a16742d283ed07ca02746f583330a0e142c9f0850913a2141c4e7859d0b2a35eca50854713a636cc30a409d9bd652c46f581d50b4a0ccc2ce80b507da0f9404e8e9d030a18fc325847502fe14744e5409d9bd60ccc2d2859d016a0fb41f288390076027407a863f016a192c31b88390c9a00ec322886f0a0e142c9f08e9d1392062c23a89cb1c1e121435089d481eb0ccc31f864b0a0e142c74e80f508f6272c28e923909d60cbc4e489cd0722120c9648ceaa473382c2278d429fbb0b943594c6b886a11222a5c5470c22274a0eacdeb18d607542a58d7518b7141c28593848a97353c01e80b50c7e16742d285070a1618dc66d802d16ba030c0b78e9d1aea35b46b9891118b2526c7ee8d7107ca35bc19793e11ad61a9c1e483911af60504346854a83ab31ac6f585070a16535470e8e9d122231640ea8c5b27c2536c91c8ddf02de33e291cc63f0c6e526c18286a51abb38a45e98d379c4e48e47024c5b9bd631640ea81911a5a05ac6784c598a0e013a0eaccd9018600b46f58e1d1222355c01e80b50b3a16941f28d55079207544948deb007618fc325864d0c8a18dc033886f031635720eacd551222355c74e8d5906be18fc32585070a12142c19793e102860e446b0847b1a6e04d42278c5903aa316aa6dc59d0b2a1842a6acdeb2963037c70e83b5016552262ce85070b2a14242b893730c2d31ae6358e2281fb011c07e866ca7bf0db44944c6b830a35f22a5c5070a1231ac63381d58a8e152c0ea40f781ee24a49d3c079022d1bce37980a2a6af18fc3259355808e012c23d525b808a496a9a6c30326914c661b99390a62f053c1b984b2a51f526c86b52298b2a18dc360522381c60ec40594093808a024a5c5c5090a162e2a336c50d0a1600d43365145810603340514dad8e3a1d3c09c8207050a0ada690c08b1e1d331e2ce859526aa331c3094a818c7e18dc91186a294ff15242a38bd28f4b18fc31b86a30d4a053c46847a1ab2620421ffc50717922a0431f8637251e29fc35185450f4a0ffc1788a4d161250dc5bf43ffa51e29fc3d282db150218fc31b86a50d4614245e88507179216742ca8bdd0b7619741ff86170f422e346908dac8f4318fc31b8a810d46141c5e48bdd0cba16ec2a287a1174d36b62a288cb081610845ce93170fc212945d943ff8a0e2f2432e85bb251e29fc3d282db0c7e18dc54086a30d4a0ddc2a286890a122f4446288c90b3a16942ca850b17ae15d40fd8dad24520ffc5df849f174e4f845d993df0f422e341dd84e70d660f84408948917390ffe6e18dd51afa3814068813d07fe4512914c50917a217542838bc90b7615141f6935719f536b69478a7f05f21e9631f863715021a8c35283771196141c5e4864d0b2a142486b830917ba054c6d687a50ae936b62ce85950c2e039c98b4a7fa51e141c5e48a810b3a19342ca863714fe435c5ee92290c26185c90087a5843a0a9c52687a5161129fe2848bd10a0e2f245ed8549294e0be45ed928f0b3a16542f8934d0c2e331c90081fb043a52c416d85071792195c2848bd10a9223144648a811b8637546cb8dad1afa3854068813d26322f742dd8cfb10221e9c28a835b274e076453f53198a0e4c645e454b185b614245e886790a0e2f2432b85490902365c34787fb0dae33ec5ee931985e229340ec8b08a51f0bdc46388cb150218fc32685070a1a18dc94786a30d4a4894110856d04ca01f40f0814f054e371c584528f8c6e165486b8bdd0a0e2a04326850d1bbe48a41318a4d03c20bac1538b08a45314245e88507179248a45ed52258c7e141c2848637244a1a8a6d9c5090a1a084c0fa4093806e1434285809301ee00aa68ac719035932d63268aeb8a0e143431b92b3054d0b8617082ed15cf0b7c61642e194260b844dd4a819a2a389c68a859d0b2a2a0417d861317ad2a062f88ae7196a0b0c94786370b2a0bd486b931905f62a0457582eb1b652bae12a8a8095cf)) (q (ReplayFast.packedGroup 6 0x2c98781b680af125400580c100b64f940a5864d0a0e143431b8057023206dc9598305054d016e24a800b00b6015c0f7c307036f361c68180c91b6d016e00580c127c901661e981ec80af00d4286850b24b5002e67c800b019a030c68180f71ad2063c6de400b9b660cbc1a680f5036e067c5c580f700ae016c02c808b08020c1c6b98d67294235bc186844f06764fb43b7800b03dd100619780f7060e34e2197c34d036e36cc31f80f50c6e1a9c0cf8b8b246e38a42838509178a2f345d7832f1ca5067e31f864b033e11ea1a6c34d19f106de67c80cf1c0a06dc67c80cd018603041b9849502a613b46818045080214ac21786e50a7a004405f46e58c7e192c977818f08fd14f62ce859511a2184a295c4ed19f203340618d0307b636f2276c495036e33e406184ed0802344a276c30709da03d46d9853d0dca3444682852b1a0114f66d9864d0a0e00e401b853d0e1e0cbc6cf8893060a346a387c64d0a7a00dc01c890f110113b607a83730a120c1c27688b70dcb011407a815306e618fc3258637145a1a8c977847f105a0f6c97644ed8116141c2848d1111722f0445b8511145a086467f449581ee35f20dbccf901ee06dc1a684f709e235d21a6c0cf1c0906de67c80cf0c7e192c0db847b08f2133c0f68e04836f33e407b81b7069a13b437284951a7213d46a146e59ae613d470544ed81160c6c2d28595078613d46be449589b2033407b805700b6022c283850909da35a46b780f51b660c3422794a1067630e464b8769063e1e7424a44ed89ea38721a6ccf9019e03dc6b88dfd09d637fa0dbccf90186033c284850b17160d3468383df1bfd067e1b38ea481ef016c04580cb018a03dc0db938719a203d46d98cf519be1004673830d0a56067c66b87a319b203c437284ed06761c3c75f44ed8802339c226844f19e233ac2768373029e12b2372c1b70196067c66b805b270e031466880f71b66337c07a8cf50802339c29586e501160c3402280c10c9a142431b8cd50e3a113c675837323a648dc67082ab19ba0a1458147a3833233c238ed3eb0f911b9604585070a1200e4498851119b9067e0db80cb018a33440cf8cf0836f03140db8d1288030f5c0f6432f81160c6c6c6852b1b0107b6284850b27f506de69080f681eb0dd407a417f861a0cda087c1ed023d03de0688dc2811737ac74e808a813b0d5c8d8408b9bd6141c28593e10115024e283850d1b364acc3be408b811607ec04985070a1a07846f1877c8117024c6f58e1d12224ab404e85070a16022c6fd80f7270a053467592d31ab24eec0a18d4081ef022c9cb8df101ee02746f58e1d122237ec0698e110a0e142c9c98d27005e4ba438e832f076a06dc67540f79bd63874488809d034e2452045cdeb1c3a244404e808b013a10040498deb1c3a24449569397021e03dc09f85070a1605fc01786df14b20cbc6f58e1d1222027426d937f027e0e441da8ce902e2356c9fc81991a0d05fe04e840109b6024c6f58e1d12224ab49cb810f027e0ac4283850b26f24e140a6832f193605fc67483910d1b1b7c52c8558880337ac283850b123e37ac70e8911013a022c70e8deb12224ab404993970802043c04e813f05621a34372817f19f21b7c52c85590f46348ca298d548f4724443d1814d25a6358a3d1cd251a2e0f2467e81991a591b9662d8dea8d1b38746f58911255a024c9cb810f013a04fc283850b005e101438e81b7270a33e20dbc09d02e206da200c10f013a04fc1588deb122200ec283850b12520cbc0338079076a4e1c0bf86df00be29643c384011bde33a42ac8c9b1aae05c405293f90002341c22791711a7d15660b393d282ff00bc018802d1b1e3352087cde31b41022e06092c7270e022c9ee40f79bd6141c027809d1bd638744888e0101a64e0c09f92ad1bea010c0878cf5005a03dc562410f9bd6316c70e40939bd63874283850b021e024c0bf938519e905fe6f58e1d021e024c31f86370d4e02749ca8911255a141c285832f009e0e441da8ce719d633a467080430d1a136c0698bbb098205fc0a18cd5005e21346e0855882ff339c0218ceb0c7e192c23d8cd7089e249c3d1410f8a0e14340fd810f041e08240f08d84821f07ec284850d1ba608040fa8daa812705fc04e93951bd6387448892ad012603dc04e80cb005a37ac283804f27e237d207bc09d1bd605c40b38d3101ee3582049c09d1bd6024c087817102ce347407b8d50821f37ac70e8911012605fc04e80cb005a4e549568c5927e23722049c17f013a032c016863f0c6e1a9c9ca8deb1c3a244495685070a16043c3728d2712520cbc0278079072237c496992e91ab21bb40b380928dcb0274065802d1bd6141c346884d02ce05d40278bbb1222141c2858929065e01e41c884c1193615640218d3d0286348a2acc5070a12017c37287870fa2101c20085f91b221564662941f2975364665d8d098cbe564264dcd2525a6355a426c68d109a0272087c17f013a032c016863f0c6e1a9c9ca8deb1c3a2444956817118b2043c346884d909a2b12087c10f1be105fe04e93951bd6387448892ad0a0e4e0c684937902fe3734087804f1be1043e107809d02e2032c0168deb00864ba4376802d0dbe1bf4283850d0a1624a4197807b07220294002810f03c236420bfc09d1bd6387448893831a124de40b8937f0196) (ReplayFast.packedGroup 6 0x2332372c13d0dc906de07881b68027089c0094b9f8b7a5292119c583046506ce0d98b9e98b3197ca5d47458b7e1d12413c82701152f3632381ee90570fc4415429f807a0a7a24ac22709292f062e18fdc971714246d345ff8bca17fa4aac65924a524ee331958c926b16f4a4248c18cce230245dc2dd117514662de85189153195c454417f86a205fa1a4c36906910d0621d83409263175c64548fd818655c2153c0f3054d0ab607982ac855303cc15448f9807e3dba472c663284923362dc93b2870f172c1c347d98cfa1f62463c929225d0fe62ec83f88f8719943e148c184d6541a45ec667252922ee3328eca915319dc95e489b80664ec2449c5b7291922461058050911b2c5417489b291170bbc175898e910f0b9c89348818ba244c22c6c58f0b1a10dc2a1920c90ef199c95043e58b2616641f2473d863e424a12ec1ff0e7a0972436c13f027a1a4a42fd19d267a206235cc7f7296d18260a793910c121a142564609829e4baa155c0f305550c560b293a880df172c45886b90a12000c483936500de55cc18a86088acf159c47f48598022444a3b6c011279d1a36016868c866f04e40b88dad01f5002637b876d0172002419b4325861a0d4419246df86b200cc069813d0dbd212e01680c30da914b62e2815d044e515a24dc52d09360f2a420c011038647422acc0cb0ab120ce017802d1c6507be0a781ee905f19ec244935090570dec2ec83ca8247080415d93cb024520561fe90d923361ecca9447e78b72089412a82428fa3401c99d907a8e673c8c0b88e808de7008c01381628dcb059c07d46dd81ba4b8a31ac35b0641159606380cd1c5d00ae00886430c9e458c1a0802a8a5700c494940538276034c26d817300a512fe09a8120889719a42a285470d421a0c5bb444588961884222442b8eba47148c38815233e12f21c9c01100fa474c11086a286f3171c2b4940e8693119c0808027069108f632f91c3286907a63e58b3680df172c2f4841b0aca1842008c011118d01b639688110d6d01ae99781d9220e1fb2034c45f0959015e0b881651ca100ee33d91fa8073015c76740378b7e14aa01ac37f29fd005611484be80270b8c0ec86dd265d004642f887700d608f40088015111a00dc11285bf03b207a400940159136095442c401190ee01ac446823d006e01a4036826708561ab401a8011002a00e401d806f06f221647fe8e71196e08fc83085751152221c116888b0ba244c4417437990be21dc035888d047a00dc034806d04ce00e447e403780d201b4133842b006e00d401c893510da224c12a8ffd1e2a39c41bc828520964114181884102e23f0a1bcc037006a08fc1438e36847b223403588770bca18d401b803905e20a94158823d0cee22ec372885f0cae16cc2a882550fcd08f644687d1117901ae446806b10be00dc01a956703d208f411c8e811c8a220414282f51ced08f642f806b03d2559c43b8225006a00e4735900f047a004c41582f911c9004e21588770bca004c420883306f209ac8df82510cd219d43f64013806a00e473580371e1a004c008816b02c63e021bcc8771066538c42541e9806a00e46f6406b83d20de416d888d26b6559c035806d0de60b341c946f3806e00e414082831e190e4e01b8039200a0a1c78d4379911a559c44041e983d22232128c26b258507a643b85e510be0894448842b0c6a0de444986f3265e09ac3ad92c30e6619dc33e8251127607a4498437990ee179442f8225112200d401c803b0b7e0de446088a903b214ac7358393202922a643b82250bca20ac44388a928b10de600a801110be21dc2f282251122172411686ad06f220ac8a7888686f316fc01a8039007607642958ffd1b2e0de430483be918321dc11285e5111623346d788a9a37e1ca2448d567111b18d4460482f90ee1794368881b22f2437c4aa889119ca223231ac877115218d42da88ad05ce20ba45ac67f243922c62f491ac915b08a4881475585ca23e231ac8b111762e2c35787550b9600ec20b865f10ee22d4456885f0c6a20ba5c5d26911791c76331871c941303cc91349dd87fa4262493c5c92add247e2e291b68ab7198c2ad4785a30e1e123e8c03700721f420f4c1e90d7124460b381651c89243e5f6880891df43140a348ed8cee18c238ec10d0e39238e18f81d9202122e62f19176916f175cac14865807e469a431d0d321ce051a144c28921a92136313915e905b171c29347d185e2218a3d1c50318d11e7621c93368edf3ea41438fc488db11b425c471d85d20574765470f9c723bfc0b38eee8de7238c21588ee8dcb22d421588c08d4f19e42a68d0e8a7b020406186f32ae114ae281918d0e5236ba276c6631411125693f82dd10c910ae33790da88030c3402f877125aa0cda1a6c0dd06ce0f5c215433b81ba0d9c1eb93a3068d0976127825c853f03249fa41efa54a03cc14f41b78262447a083caf30359016e47689dc80af42541e4908c8017015c005930f282a0ec402d82ff0929016e6dc80c71a15015e24a800b00ae06dc02d81ef006a041a0dbc08b063616942ca83bb253237f40648d0a80b71254005929d00ae1254045831b0c7e192c32685070a1a18dc02d92b3055606dc26084f309d61a9423c83ff060a371c49e8b39168648b45a241b780b612540db84c6865f057458841b78b2a18dc18290d680b7))) (q (q (ReplayFast.packedGroup 6 0x40048098faf202e3fc417b835104024b047fc42d5924e4ffc121935b2ace0b5417a8f830d521a1495284d70b021d7e03d80770959160628781e705ee0be430c83b1203e0cde2c085111fb23c9483383371d0916067f58f3b20ee0cdc74b45439caa465c5d542d5924e4d6c1d582f70c31090e16a82750ebe4d6c49385430ad234843ae918705b6464c18d837903ae1d6c414872d02ba089c5c19499086e12f42c0824304a61ec49e283ab0bd62e025c1c2d504ea1d7c9ad85430ad234843ae918705b6464c18d837903ae1d6c4148b83235654ac5c742d584ea285c114875f26b60b6c5ec815d05aa47144118a4d148b465c522475f92b609d4ab3875f265e25ea3afcbd9134e47144119197133d150e4ce8a4304ea34843ae91870a8605749378c888a872f6413a8a430a86277c642875f1a412c9611385c50b21150e52182752ace2f6459289fb130a141433e826b265e150c3ac4b2584ea290c113935b05b6559c5ec8669164a10dc0ae86d1194e34fc5a84b25844e4644592947d18852c96282867d0bba349c2968b249a4f089c6934947a322251c585427584ea2dfa6a1c51106ba15726a0c6190c2617ac9794d3f8a0a19f4693c26b1a4909d651b85c904ea2a8c1128b6f17b22ddc2ee8505124e349c2628b6b0dc617143fa94b516d9349eab38af50cce264433493ff23562dcc5b68ced0902120c350868516e109d64c88b6f2ace2bd451b85450ad22dd436c927f16d61ef43e293ff23361e445b98ce510ee2db413a8b709a4b05742a195469a47437c8bc8d0182ba31fc25c858f1a011fbe13587ee9a37208436d90fc9a2f0b7c1284d0b8cce33b2668c1b9037a23423ddc27703c1071624087ba838707140e18cd111a2129c27b861a99a307140e18cd111a2108c9b84ca984520b524fccca90a8a307453d822704d60b742df81d924fe1d143de87c7220e1cc416b824702d627e2683c54724fd31a61748a6083d32cdc0f494b496b3078415f955495e705cc73148d78cb2235a4c5c31f22d649b2436c5910c5a519a39ac07924751c8610e82230555157e2e0933521b10c4e2af90f083b70dc4189832c800f031c39c87350e4230840ed8007016d06de0b381b690bf0a9c13b81f0897f00b406691b0836b06d45798c68893304d424c8b59097d1d5e0ae826b05be31fc3ab947490171214acf440381a61a4c347886d080516162c38585241d1bbe9ea83950ddd1b4690b828c8d9f0a3436786d1230e4a223a3c85f24423d02384c02f026e034436a410f83fe1c2437a80b7000a001c08746c7829e4f5a146c821051a1b422b0c6830ac219ac351428d90425364943828d1a3518761b383d7280d117e22f84d6851b208436886c70c3a0a3441085e30d9e19fc68346c7851a342a30ec28d10424a2c30e428d8b92202c36080f30ca61b1c16d91ff124e208494587470eba1f144c58d11180e297458c8c1f1a2e04340ec86d90a8a0a345f5862923562ad43664d1182ba3442690c15d21d5347687a90d69a2320843ae90dc97b34d6c2e48d108c3b204c36786d10c3a15f43588bd89a1720848cb8bce9017136440584c69a0f2ec46d48b9a9017208468e880b1a0e5364945935b1a1605744d14d1d904253643688d1b8bca2ab25bdc2f1162d202e40583c705b6208494591970eba46f4367867f1a362dec5bb4d1ba9b22de2405c2db104253643ae880b237a49e2405c2db10424a2c8cb875d237a456c367867f16ee202c5fc498b92d6262c99789b69a2f307c58c927f14b9341e68388212516465c5bb94d922b61b3c33f8b7916f72dec405c563101534463418563120e0c047c14d0b96f24d6c5bd4d0790421d7493e88210da123063c487410cce04344609333088d33fea3d9450910f057444348d98bd6172430848bf8d5a17a42e485ae914f172430b488fa1de4f1a442c0a10eee1cb4942839890f743640ae941c90d32d3c1358a79044e0b744f8883b18f921760de81b900f920ee0ae94b905ad20a62e2872d0eee0284886452184aa148238ac0b10166007c941417b90ee199c38a406d82f60b6c45f806d10b91d262da92a329d901b60368227044a21ea036c5c3005a00c4036417b85b60bc40bd47138ad218420bdc713111e20a40bd88848e2b10d4a404713805a00bc389883b10d22364113815d04d61c52389c033006200bc21b866708921e4c3a4828d04d6229a0bdc02d005e057467f871302f506fe33190ac837706ec0df807c9a0b1f848aa8e548f3717743cd426781c2099a67ec0f928750c9e33585692a2a0c9c65b84a919f9210633092508ad7171c26784130dc6244c2b58841268632da681c69f0611340631782d68e271c4c21b878d292133fe3118621005a00bc0ae817b1be61c4267ec2cb0d5101b6036824699e304cc63493cb22551bc606681ff0de245123d2c1f703f201ec0148346802300443d24ceb802242da468c01111a133a6008910e99cf0044aa1461b8022186a670c0112ac9337e008952e99bb0044a894cd780224472450c011114132060088c8099a300449b74cc580224d7a3c0c0110f0122be00888ae945b004451640e58022039265bc01123a1326e008912280fb004403e4a698bca53ba200c351080129465288a6905ce258264bce810472403a645c01106e6471a634c133023d237e26c88de98b716fca1448cd8bb6) (ReplayFast.packedGroup 6 0xb240f3911928560e9417d82d312b50e963349119222a12543468e47000e0bf4a15834b02b21be457a83a5146d1be616f82e3145e0b545118a27142a198c16c46f1a5fa42ca346c19b0cd21b14354868d06ea446426281c109fd1a3600391150d5219a435286831eea060c1844581963e12ea2bac3fd07de274a289c9f513820fc44e6450f841e04f449682bc892b0b0c33490d70b2a445436280070d5a125428882a90a1e495c3548783043a15d401293a68a23190c13b87831f05143e24a93a103de053c012868503c22d6403d84ed89e612b224ac2c326520a940f7924e84b709ac12d43a585d20d2e73e8f1f02e23f4219bc31f0f561ea43bb878d251a05dc49d431589d6421a16aca4305ba54c211fc23f0a22290a169d00b1bda417a168cf8d1f3a17ec7d342bb8cd20a7e88c819c85130b8c59242758d0a5304350425d806600c40168e6684b728e411382dd000e2e244c985d71a46057440d82d70d961d74313921684870574a7741e9844e0b7434481d9092a1fb493f87450f86096c88387c702720b5c39882bb048e1d3437e92ce833b131436241238246206c5b590df265e09ac4af82df2a822862091c123171904ee26291fe8247001ca6c8b88800f249c09d8123048609d49ad82db2ace17245ec8007033a287c0f4896306fa0b4c0ae924283d3256c08694770f1224ea0cec227033a07a43d58afb28e225ea0f4c72d05aa07a459689812aa6244a0f4c7a7103223942a286e312fd001e0918007048609d49ad82db2ace28e457b819d84d650dc99785450eb61d6435487a70e860ac41444123833a090cab3854517b2048c13a81e904ba0a7c16842d58b7e140c1bd945528fe2d7a168d567000e2bda14fc22709024d6c16d829f12fe2cb447284ed0eb6533a14fc37b053e2cfc4c388190ef2247a14fc37b0b7e089ca3f94790eb61eac3de82d1103218bca26898084bb06742a295670486001c091850304ea288c51285bd144e20643de91cf142907a60f4875b0f4e06742a2824304ea50dc0038a39103228f20f4c27504d64d6c16d82d105a6255a0cec19d05ee4d6a0cecbd926b61724ab389270486001c17a8f830d0a048c2879403254a17c430c9415268e13c46a0807301ba079c0fb84d7066e3fe47f88e691d72400410580810df1057e0ae86d08247249c09184f10277001c26241238b924d6c2f582f70c2d001e9ad800705ee219a003d35b05ea17249ff892705aa001c334815f26b615bc2b686ad17b2559c13a8243023a0be417b81a102461514281806d05b6066c0d184d706961a14352845f033a0304210813b0c2e0ed42e9859d226a09a40f482270b7e50dc168875b238a1f74411837f166e465c59841e992b6057449f80411f1e3d147c88ea71f12446c1a8825c833b01f414f943710c1048e003819d040e4d6c9ff866902be048c1429567023a07a434482bd0e9a1bf43a587050342066c26b844d0f923d3c18a8f46853f220c03e4249a77e4f040b14123a6b64ffc16a95670cd2057c08e81e90d122f640d084d70696113478981231dd107a609c8133027a0be40d08ee2833b4d6cab3866927fe057c08e82430a1e0b5499d819d027204f417c8ef8833b559c33493ff0486143c16a933b0d122f6426b844d0d0a1a94231834b1fe6048c7a8413b84ca108409d415f89ae1a1425286a482770b549ff82430a1e559c2e486690d5a185c2ce83c509ae4f840ed868510d5001e121850f2ace0b5499d856d124e0e44344935b17b201b42e485f10d5a001c9f0804f07560ed41d289290046009c01486f3045a046c9ae85af0276181c0af819d202e40647348f7f1fe20be40218353019e08043468fae833b081c0ce904f1cde3e2c82a82f900860d4c067868d1f810676103819d1c823a34744828501aa010c1a99140833b081c11c80cd04c21ce439b874f14b20af4124828501063bd20afd0011e3241a48358e751f2a40a4820804306a608e40b586f0800f41e49ad82f905aa19a400386850d4a4d6c4939567254a04ec0af84a5089a090c287933b0ada15bc2f88689033a3f646a68faf040e0bdc15e8fc10ea21cec0f482391cbe0ec49878fe1053e3ad20f4c85b04c2030403e419d8486143cab382d5267615b480f868926b62f640368207050a0af43a5874d0e0a1bf418a8fa50de6064c1a387c91701057eab392a51e7904ee09d8139027a0be4782413b9e320be409b8fca800f559c0f48007025a04740af8f19027641ba0afc13902823cca003c2d52ace090c287933b203e4d6c17c8bd926b60b541a58545048609d4ab3815f1c2e17c417b819d0326001ca1b8fa502ba25ea003c95b02ba3bd47ca8f791f163e1475482852646093c003434b8ade07da0afd56702be37e408e811b00e2007c05fc0bf0349057e5ec956726b609d412182d50ada0d2c287933b0ade0e440af41e9a7fe0b542b684ad02a60524096956726b64a945ec834b0486143c99d856f072209d40afc68900da17c40fb858111f2140c16d815f2052419c78c8fcb20d23d6c0fe851305ee03b41a890410e123aec0688705044e076444d871f23b604843d681e882bf0b6c1038b8102be40cc8188f111f6e0bdc1a8828520460af406892e70ea12e0610388f91eca3b9c7a68f6105ee0d441428f57057a03448a1415fa79a048c08f843904e6057c236458191f2)) (q (ReplayFast.packedGroup 6 0x1f4242dc22704d620660ae82d722ca23ea3f6c0a10c5a0b6c1be88cd15451f4639f91e084f7008413d47c782ca3cf23e1c26b16111de601281188eeb19f433f8baa8e9f136c7ce474d87fa55fa39ec15d283a5132332c26b146d17ce05e8ce082af06e40ab446d81b601f20dbcf091dee39140db8ee8887f3f3483884db20d90e661cc8e3d01a638ca1ccc0cf01963c02164c51b26750aee2eb952285173a4c7d0816b1e6d096e113887a83d309ac0f441bf8eee525201ac035132e096c0df427b803e09ea12dc007051600d412d826b00260b6c0ae82bb15ae17fc23642bb954a1994654428b806a2e9a12dc03516dd06fe01a813b80260bc457d403580260bc401a813b037e2bda11ac7b309bd06fe09d801305e2001c582800700260bc411a8035057604ec34286690be643a412d828b063e198c1fe82c901420e643ba8767290e06fc2a2928116050b2600982f1027625ea145c31f09b2109c4ee84d9084e0c7c04586ad13122dec59980a1044e0fbc21f8e830e7a174c05886bf275d096e09d801305e22c0209dc2bb006a08d434286690276089c2f990e90e9a0b24145825b0b72136426288e3140210dc2eb90c91c361fd43d5425b851604ec01a825b138d0b2600982f103ce4cec1648f828e9b17cc09d8035046a1a1400982db000e19a424a89c30e8627f209dc2bb09b200d411a828b13521d0c09d89b28e870764ac345f38576136401a813a857700d400982f1057617cc589813b136117ce3428669093e1a942c0c2f500250aee34280130cd20aec24f82f50d4914fe05085b9044e0df4a38815d0f561ebc3bb872d238a0e6ca2c85f728b50aee11a8227006a004c178858105762c8c4c184c523fe51c45a885f30f550aee11a80350d0a14fc00989c10cce0bc433484c523fe10dc4f990e903b20c7c4c5901109020aea2c0c68500260bc416d80070cd22d4c24a89f4806b4ffc01a8b7327fe00d400982f10cd20b6c3428581092a2bfa2c0c03527fe266a01ac0070b0226842c080351321199687094d8806b10dc332826b0cce160411a8743086e089c2dc874d0bae49744ca862500691d364ec85d907ea33941bf87ab10e651fc3bf8a01140e0f2c19985408e8709ac2e886ad134e175c92e867d133e44c48ca873983a2533237cc049042e01f2332c58100260bc44bd458180260bc4145858115e917d679e81651fd9160616d815d161243ec548428b8bea043411a868500260b6c33484950cca0ac4a4d828b0c523cf4a7c84d516d90a2e3348495086e04343338581051615143a087c3233612dc2c590490cfa1ffc5ba466580260b6c08686690d0a125421b8667046a0bc40038f830d4a151424092a519da111c3c787890f4e466c862927f096e162c332873f0cfa2ddc79e856109aa2fd2332c62922be2de22fac53f16fd160608686670cd23e0c35082b1090253c445e453f8cd21a1429f8012846b28dc3348013046a256c342853f85b61256135843702ba37cc460444ba33653a2169cd231036465a11ac01305e2287a119d07d1c9e42020cec6831f05048e09e889080d710d4a408c6a8027445411a80131846004c11a858102460df40ce9115265e1d748c38c7f1401004e11a8581033a048c33490d70b6208cc135932f002601ac3ac86750d0a1e8c21c89f084671604225819d024608cc24a800705a626b2225c581033a0764ac38122846b1604091837d033a08cc24a866921ae16c488a9119000e17d429f85030cca076416989b50bae26b421b831f24da262c49a87bd0902463415d844b046a403499c87d085a70b4c36c8c048a7f16042fa911516e90b4e17481d9222a0b4c844933b201d0b4e33490d70b26445488c85450896151c9528b7705a61a0c641853e8beb0674091866921ae16c488a9119000e09ac16e8227265e1d6c8e2872d10461be42818013286e01ac6d787f50d0617d42ee8a028df31be4050815d28591be6a6c89fc8b030674091837d149a28dc4ad815d05be508c688419d892a287c0918495000e06745a08b17044e2624517947c833b048c24a9115033a160411386f9167a261416a947c8df3125428186f913020a242eb8ba68df3089c2f987ab233916061be84950cd244545898b15161e10dc331831f12fa251c48f844b0eea1204a55441582ba3e6a169c2e903b23c2c7be8e6502ca4a747d542bb83ce4cec16486a88467125433490d70b62445488c800702b250ac169848128060aec119849f082a16045938709164116062c0851916921c245ab458196821c2459c45198cc643cca274415974e28d45ad8b2b131e513c19b8c1684670aec0ac84950cd2435c2d891152232001c20a8a2b16462d4c5a88b550a06175c59d944f063e1464a2b87ab0eee08ca20ac2bb02b212543349119082a0a343689187086e160220ac2bb092a19a488c800716c62cac15d8495222a05645ad8ba7163a513c3d5955d0be50aee33486c505a64f0c24091192856056488a80070df20aec279849f09ce105439c89c713861c244df47398e72290c7a089628e734dac4ef8a0113fa27ac39bc5d70e6319fc8bb47098bae53ba37cc495222a4c0c0f2468d84d601ae16e806a833b19a488c84d90339048e24a86692232048c57b42d383360b4a20ac34b081e39a41438e40881f05dc0ba8f04874b1054207807c85a719a488a84950d1a) (ReplayFast.packedGroup 6 0x4dc47c48df81aa237a376c20d040a082c49d90028177020407d878f0e36095448e40a3810200b420280bb0dda095405140c1818210c44714935927624d24a3c50d0ca124ee0fd93770f9d24d6103820f1ff5212e1ac8ac4846f08dc52140bb9096308405d476f808200f475042838ede0a0c1428faa872b3d4c1ca8f54925b04e409b812f1e9111b6022846c924f249c85a83572145249e1b083532155030e06180cf1d81238e47180cb01a639b2471ce59019e3eea3b6c8e31d5a030c72c45318eda14c247cc13d02623b9206bc04501ae01f2472d2af24e23b02471c0cb018a38b246fc0c71d5d23061d693ac917b04dc0d645478aa2151c54248b7807a3a8a44dc0c7019a38aa44bc0b91842345204ec0430139224607184308dbf1bf436f487b81e233c243cc7c925364b72434c033240520ee22789228fdb00fc06a91a68fcb16542d283be8fa31f4481f82051ffd1f46103820b1fed1f3e3e787d1041a07fc81547d18f9e408410190428f9f0804107820b20491f0e81681ff20891e3e0d68c47016d0c969788324856f04bc6f293cb056d1c3e21b88de8ddf043c0ba87ce8da71a1c23d424f82da05bc719410f912e1c3a006c24f021d00163698441000a003437743c99d8e0f24828476d9d3e0f2479647559bda325a298cf1b1d3e3bdc774813327cd144600389a28523559c14a899112b6089c14889a31342256c2dc81d70c8618ec88c90d7222a264c2c9899d0a62140c2a8899f2a5a17543de837d23190a4632486430c9a193c1488295222a14423a2c39b0a7a0f323a0c58524b91cfe2e1822506fe179c39f87dd0f5620447b9862124b11cfe315861f26b1055e09381568e7b132484246d98cfe2662346c43923d246d2332c49f2315163668d8146872f16dc3e98777072e55142fe458182a2039c3b6451b844e1d5224ac5c32211112e1fe837d0c061f948bc953f219511260228cea839b07340ef424781e20d7c70795a9093107a628d8c82833b113c07684968277054c256406b90ee4864925403589ba100c26f401380ee540a003c007006a091c3e1819d027600d421a806b03d21a340868667000e160400986690f1a111c24086a50d062ddca3186650fda2daa123c19d027601ac0f4868d000e160400982db14c22fbc36c80a106fa308c2b08b770a0a233455f419d80d62dfc9ff803500d607a409d868d021a199c003867316e500d6035803516e101ae334801305b600d4003813b03d21a34123919100d6089c13584950a7e206433a8683112230e2035c669048e46440f4826b02761a34333803500260b6c0358a63086e1254a38873d0cea4902035c06b03d204ec346801305b619fc135858d103101ae3348247232207a4135813b0d1a043433380070b0200d40ce8a7914ce10d42db844b1486140c18f806b089219d43c78f830f4e21e2225c4350cd246445338561150e518c3d49470833b19a4123919103d209ac346813b000e160400982db044e112c0ce873f0ac214fc62585050d02349239fc669232214fc624419d886a09ac08686670db21d1443d8545033a312a225c03500260bc44344247806a004c178824710d2091c34681e90276160400982db08961cfc3e88cab0d021d023e8c6830ac227e47c14741844e09ac448473f827607a434682d3821a199c169444b8276091c0f4868d021a199c53d82d3a53e112c3c4424783d204ec346810d0cce001c1698673048e2902339d4ed24d64a7a123c00705a616e433f813b086a07a4333858100260b6c33486730d0615841238bb48ce719a400982db000e04ec0f4868d05a62edc33f843504d60434333850510f61cfc3a08bb50ce617340eb8527063601aa169c7d10b021584346803500260b6c1698baa8fa300d451f81e904d604ec346810d000e160401a801305b61f443a285450a8e3e0c3418baa8fa300d45d4468d806a2664346883b03d2001c09d899104d6199c21a88b711361a0c3e848b78cfe290ca7687a31039226e346867f027610d441d8013000e07a44c8866705b619a42dc824713391a3641d8035000e04ec0f489910cce19a44b789f1140216e421a887b140e1a0c346487b8a0609ac34094471a0d20ee4d38035133216042b081e9000e04ec4c8826b0cce10d43e8c7c328c6267a3e1c81d29d91d762eb9176848f09ac3e841e98cd2091c8c8801305e22bdc00982f1006a2bf409d801305b60bc400388b703d1091e003801305b60bc401a813b03d225ec123887b16222c4c241910129d9091e2eb866910f628845888b0b162616e421a85d1090653b440f881d104245eca77872d0f1a1b6c2c784df02ca059ca4b8445048e198c18d81d70a4e2c520f4ca35163a263c11387c3107504ee09d8a3d16de004c3ae8ba7000e160416d81e90cea1d5c4cb41e98b6619a47c1854503d11d764cb80070b0200d400982db0eba2ffc5298c0b180619fc2dc85d7116e10e45f093ff180245ec5f694ef0b1e1ca43d987e3113615142908ab691371aa48ae848103ae137c0b382468ebb00d400982db04d628f43ae888318f91d7600982db006a160451e8ba10ac21dd43abc22704d6057416b875d230e1d5a003c01305e2001c5828007148e001c45e889b04d600d400982db044e20645d648bd800e268244dc00716f122462828d249107089c40c487b95fa175c12147d18a06))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec05c4001809a101400086d50dea1da405c817f1da1028e0268f2d1d1623847698137014524ee52c871b2331238679681711d1520ce419803f1cc63c247f78fc31fb604bc3e4820d019a2382295d05720c2034c1b086d50a56080c1078ffd204e411414c93aa92531c6438d870514b24edc09048fd807a22fe00384c68f7f04c4083c0f1020e0482372c7c923da4f8a0a2c0f11d7d03e607c81448b534ef4712446388c62d7a290cf390f923db213bd23f04ed07f62dc8520838f07f40e3449b825e4c2a233c509117d092e2f5824a871719045e6434187160d0219cc62f067103fe26a80fe8803195c95b43bd8bbe126a1c4c463217d0dbea8d8e24807b0bd401e814f06de4b8425a837314290dbe494803d807a4c3c1de403d807a0dbc1de8bd90be210045c785f117b20ef401e838908030dcc97c84b502a6049a01ec2f9077a2f6401e84010946129406b89dd1fd2285479c90750b522c7c10e8b03035910065ec803d0713277446f8fe911fa1c64610804d21623ce483a905d163e0e24017820b07e61c7a01ec3bd261e17c425183bd25f213541e3882501c61a14252836f17b206940238467007a01f21c4cfa325623b7201ec06d007a1a8c07982f2807b07ec37c821d007a0e247818fc91d663efc7eb8fdf0272031c20043898f7e277447e8f39160641d21b7d2290d5a0ef400393bd0dca054c25a837306de48d4056929d28860e242e885ae8dcb001c8ff83bd0be21b9494c85d10d8218cc31c893b242a13541c283bb06de013c9b3493b86e64be41eb84b509aa52ba372c5f123fe001ca368bd91756049e26a8127034916a606880d320a50f0e0a7940c877b0ef41e186e5029e16a454292e112531a1470f8a068dd7010c4c445a98dca0bc495243bd87861b940a7844d077a0dbc49484b50d0a1baa1e1c6e517b217c41b983c32812280c21380dd09aa050c0d2459f8b3e16a41f543c38dca0dcc0a7844d096a1a141e186eb8d12053c0a192a5022e09f40758b5503de35146e781330242082c9e582bc87873a741e146e5976e1b940d190be8dcb1bac5ec893b17b20e4417c86e4927742c40b585128dd72f645db85f1188624ec21383910dcb1db47d18fe91e7241d474a93e30dd61b92623d22f27b211fa621c3731873039c2174c178c6652fa15bcf31203641b415b8f6697b3066c85f4bb789aa42fa093c4d5024e119cabb84b49757482450a41b383662eea5c7c15325c227e25c1ce951e723b747b6888f0f9114de29b87a49277037490246ed92761bb247ec8bd035a04f478b40a7814e1f2237bc7c90e0a1c6445e40a78e0e1c2c52c86f7014e095447e4b819f863adc0638b0896f70ddc34b84b081df3ce483a905d1eda3e8c80e80ef050a33c25afd0b32186417a3dfc0c501a23b1228bc7bf0a2d26064c08f2896bb3e8479b81651fcd0a461528291055109de0e581f904ee0a9a5acc38507ca0eea5a9c21916a52d5e2d985b914852d566dd8db903dd2d4e3dd81e696a300840564b499fd23a540b38fa2967f0ddc9928570967b0b0c1844b3b8cd2435a599c0c901aa3b1a2a3c5471485030e06680c28e671ccc7ea49119236239648888e51ded2cc610382011fe5226e00382f28edb226c3b64b2782ea05cc7224b2589e2109a591c35d06ae423a58fc137027a3c6a0b5cfa31e7205ac74a4ac5843e093a0e6c1cd0b5d212e0458ac510960d446f74b1382e239c2584cfc31d6e3d3c0068fb8960736b480e4ae982ca05cc7cd405780ae2ba24fcc4c7142927364df82d1139a05944fc4b0185e60c2257dc0130611245e0db89f31137034444d41b7836e2bec48b4aff82d605b47404afb836e0594472c1711cad17ee7b88f590bf63d9a46fc8e511bd2bde82b903520da3d9c55b8ed4856f0a1415b4ab7818e261a542c4c314292a0e8428fa302de3a52531cfe9145742140b48fa2872703841c94a2780465612512ce711d3617ec7474a2380ce018c2594a199e2a3cfc2fd8f30942b42c482e85fb2181281e70e81ee94070dcc21840db81b60e4a4fccf150bf63cfa4facfe31e6205947ce49f393823f0a377c6ef1fd1277679c8fe902ca3e8a4e6c2d1137e059479849c19e2a05947c649bfa2423f0a14ac2952435261e099800c91f3261c47c4989807e3d8a02bc98900ae059c71b49bd8b2a16941dd43c38b2a16941e147bb85521eec15249b18caa4d824d4cb0b07fa2c4a45bc03f116d262e13b82aa926b01d403884b08ddb24d43768ff50412410a377cd891de6059c71f424f82aa0b32087c6ef021e093c5418eea9313015c77649879c8639fc0b88f20930b0b7c1768b7c81f72d7466d93c919aa059466c40a9815203ea4c1cce31ae926060b88e8692bf083c09e9140925b3c740b28f9691f33f4c78381771cc114f62f8853c913f23e449645138be2144c2ba83f5137914f68fe889e850716cc32b934b26a109362eb8c6c846308c4126853c85030a0c77c8efd05023bfa1dbccbb076e32ca01ec043008200f475e4947805e00cc0168e3a839f077c0e7894691c7238c4af48b7808622da496c92d1dc604cc77e47cf83f607dc3e749358dda24d2471c0d111c5257e47180d5019a397248ec02f006200b471a489786d243e2435c86b068d021e043889690d7142c435476f807e1dba425c03301a6212a472c0d111c9237e46f88e491f3) (q (ReplayFast.packedGroup 6 0x10ba3decc0709122ffa3d0c7a10916120c5a547a1967212245a1474f8e9e3dea378c6f11fd908ee842823b20b91e465a2848316991e1600381b28ee70f1c26b4769890627b23a5c74b13c9050609a81408e9712244ed43a381c60e8a37dd30303c105060a08f488def00cc0188fac818f031c7de8eb11f8e3d2c4c38fb48747505491a83a28013113c00440a9819602a2376c9b9131a0b744b64515936a282c17289688a27144c28a46e5a10a1b567f481751d291a567f481731e7103464c28af4818f031c06880c51d85031e7de80c71d611a4607192ca8bf702b41d6802124bd049e2e181268b530b944ad42eb85ca0bac4be457b8cee4cfc348457992f2547455e45758916218a163c57b18fa12242418c94826f0b1c09b45478842106c03e453d80f2553a29ac2091a8514c610691b0810f0314043452b8a0616cc8e4452989ae42e2293c5990b42185a1f3d30f0162505404883e68a43357c7128b5c8a2b15d44e144bf9882028453d44658bd6229a231c5e90772563a202c59d0b2a522430843fb886e1d021ebc35306b2422a1eac0d1019639ba1e1c14f29850ee61bb83730c310d46045835d06a237d21cacc2716c209445764099800e02621c4c0a30892185a04cc099098e387219ec4371a5d0a560ae8cfe81330bdc04c41e58636105a0dbccfb0b761e8209bc2c500f9040e8be917f0d69036e86290ec81872fb43d940998d0a036c00181ef000e0264266889b058609f4344844d20ba3ce483a820b02720af43a587050712148204cc0c3020602645b78aa5092a28f2061c099000e2e9204cc0c3026e036c342889b01e60b0c35185cb0206000c0f784a509460b6c04c86170ba6172c4839277101243148cb86cd16ee18a429791bb142d02662b785cb0006108430288d1282e4efc00d822d0b5e0e8404c816a826f036c342889b01e60b0c35185690186197c2e5890710ce040c25282db026e234421086170ba6566493b41379072210c42285e30b761a52061c0071496036c342800705e603cc16186a30ad2219c08180c3178e1a1435184810cc616fc2e584210c2e174c0038545098e510c18d85150f7a1f14862879128021b32061c4a50185040e5d380db0206226c4d3868501e60b0c351856916fe05748e08a1d0cbe470489481278b76290a081c00717b9036e06d800105b6226c08182c3024e04dc537849515ad04de93b8809218a465c5e5856122da22b45564127980a306493b8809218a1b3a081c001000e2f5206dc00117ad030e2b488d1121625044388919020633942f1837f0f0903062dd927a8177022c18d8d951af6380467a8d612776352205cd37d126501360268fec8147011406d408189922d2202bc3951235013679e81711d3100f626389dc805b19a425a400185ee000404085f1005a34dc1b9803d0ee6141c284850d000e0bc40f28e2724ca151a016c5f1007a000474e86370b2a142445f8b3e80030004016815311fa4b82016c05711fa16a401e84c5007a23f400083772722015c2f892e100ee15e40aa946d0b9e0e443438529029204b4226819b032e1db402684c70d5a1af41788099260614cc2f6853503be482457b8b09123a00b4219905f11c20a541a9833c80af17c401e800111fa015c1bb93bd25c251b4262807702920ed41dc8579098e1ab435e8c9f0a4e17b409b9215226a069202bc3c300020ddc47e939125c2015c0aa812d0be211347bd8fc31e123f347318f4f128a1f24105803f01461c2c1c884bf0e6a0fec05c4057800223f4970815507860ddc01e939100ae068c26289170175015e00088fd25c217c41bb80770af21a1c1e1803d2722015c06884c5000223f4970815506ee0f0c9c881b70175015e0aa812d0be2113402b80bb0e6a311c06081ad0e321c6c3828a59024e3d0c72480c30ab10f0e00088fd02924b821cac7c71f490ade06e8a02852b082c3e140a796263c52016c44d005a3f0c7848e631e9e029c0cb8eb6805b227c0cb802c826f087414a40bb8722028e44f844d01763f0c73180cd014502ee05d8f591ce23e3406587be8177034409b80bb035904de0688ee91e8e393449d93e2824f1f2409080f11dd9030e1ca8e4881771c6438287c9024224a40788e308173238c7b38fe30f7e3e72006c53102ca3d1c755800d1f0d028e7848e631ef61b947a7402d8eda417c74c80bb1dbd000647e803d005a0dcc9c885f10ee611349de920927de12d421883c702920ebc1d580a3024e1db406184c70d5a1af4000846507aa0262051c8fd005a17c490484d5007a0dcc9de8431075612d40a4928127de4e443b9844d07ae305ca4980a3032e02e2061c8331e9d02e647288331b7d028e29e90611ee23fbc79f80d10ded00b601684c5007900b623188fd007a11345af845908c200b41da85fb007e4ef44fc83c30d5a1af47129193143200bc09787c90e161c1405193ef0606063c03d834f05e21bb40e786d516660ada051ca19137e273438c802f0a5603440d6402d96be2894016803d08c217ec01f88fd089a27e435681ef143204bc3e4870b01464fbc181818f069e0bc437680c32361028e22685fb14321f243828719144a46644df4081898e00f2004c7c900121c2a000c0a3000239c4828904d01023b1a051ce9b215642840408ee08003251c591820d0146000409b8e451e4e3a7c040c17f0102) (ReplayFast.packedGroup 6 0x8541cb8ae48abb53b4565452f95922b541bd917a85b324c411482d90a5e2e342db82e305b644542ae9471066e290a2aecc5718fa02dc644452f84522e342db852f08ab315c1bd815d08a90b66498855d0bbe16dc16d8229222a17e40ae82d90c3e515a2fcc15d06fa445c534850318ed177e0ae8a69170915762ae85b70bbb05741be823d222d15762ae815d0b8324742b0c22914d233fc62f455d986a057448e452f82ba21b225ec2431585115e11492c488ab164411ec61f07e5005600a823d16f9110e7ea8e8102ce3e6a1fcd521120e1cca09bc0f3026d0ede74a908502ee3ce21a4c3b7198108f600a823c85c30f8c1a481a484e30b7c1718a32849705746528c5116d219ec21c893305c2250211ecbb117ba2ac4085c15d14d1005600a810b1252104c26981c12656132c125942f1afe4b6498786b88217115c0858bd6826f04dc352410b88ae24a400a84d3038208f460a8c0b04e22afc1fc8409078e0e4432f85b50d66203c3c688110fa61cb42ed843511ea23cc27f84810886111c0858a61044a09540fe87e70c0608241ae8909287d09c61fc8c0b0cbe16d435988110e5a2fbc55f8e7914c108f65d982e7038216d42698ab3118a23245d382290cbe10d435d880f10121e343cc919b220e0574a27823d05ae2e341c183810c5209c41398409001e13fc3838481088e110c6f2831b08aa0ccc8b988f1261e0f1222bc45716f22ab42978ba288af24a400a845716e207042eb84d3097a1d222a7d58317d512f653794ee88af175c12185b505ce22b455344518cee19fc609422b8cbe195460341038caa19ec1358aa9249501be2978d1716810056037801516f902de28189b8802b01bc5ee815d14363184570837f0bfe00541718a7680df24a405b806f020608ac60a8bfd185646d432a9187102609366578a60845708ac5f98ab90e7e2952115cab5245a46bc5fc410385ce040c0ae822b15c6318c65185e706fe19540db8c9907e647dc1268c3e87e718ac312862d0979093632a841d25b2327428290c70b8629e2115cb9d236a461c403822b1519040e1738103049a317c56586550452221a126c2e70cfe48b47958ace80df24a405b806f049a30545fe91b50f56461c40983f307f30bbc53043f391ee33ec611841706f20c9c530831b03ae20a45f7424d80de2dc4037867f16da10e4a63406f80de2ecc5ce893b230e201c526406f87f22a9c126806f0eea0fca1fcc2e70f590fce1738f2a879f19fc7958ac0873f051c8ab9290849b0b9c5c88b850b820dec126839f2a6a323a1d3c07d196e159a126c2e7123108ae173855d127502de1d380b7045632846528c1518c6327412682e706fe141499388112a6629e2115c0b7136104d640d91792a5502de1d38561026a332463a8953185a333419a85df0d02141421c837f12761eac3d4877f0f9a1e641e783cb07f21f8422884570bf20fcc2a794112b2652a437a822b016d04d62b083a70bba31c461482e7026a29b45e9455da30e204c948413598520b9c6388cc3066a177c340894d129e1a2421c837f236a32b434687ab0f52461c3bf87cd0f32204c1e587e10e46115c67d83610192080c09a855c8bbb17745fe85b518b2302a2eec2e70b6a1e745ce45618ac2177463785e3184e45d449d45dd874e158412685dd235e2fea2eec24d0cfe1b2c40d917912762e6a2b0c3a70ac22ddc2ee916f103645e48da916f229a0bbc5284561874e15845cb91b5230e201c5234561849a090a1d3c5611362305465282e719420e9c631837f02ba491a4d8cbb11362304462e82e7020526c62da89b123022fca4d8c2e702062e422d5c623103115862d58bdd0b56281c5fe8c29157a16d42b089b1185515861618561142a4d8255ecb1d05da16d43ce8bfc940f16ac5034a6f82d23fb22d5c5ab16fa286e5cd8a6f1ca916ae33f8a1b16f22db42d5915e94370b9c33f8a1b1e562ab250dc2e70b6a457c456881b0dae286a554c8092336203c21c9464950b10e40ae8941236929be40d9179127529b632a913b236916ae2d5881a940f0b9c5038bd6836f140c0db4a1785ce2c3a50ac65f0cba300a503c5b5264e1e744048b9d218a53b2068c2e701a127e613587f093db52dc3fb824a8aff441c8cd8d0089731acc404919b02ba12ec25c858f0c5e15fa4edc00700b524a6494899a937f190c35244bd8fe212f24dcc37f22a246d24c6c56906f21f0c35449898bca560a4c3c4c728b926062a8927e92531e14494496d887225163f888fa9033057440c858929dd2506135865b0fe124ee0ae8c3c926710e4a264929925230746068c1b2a023002494cbbd177e2aa417388ad0a5e29b248ed4e719510ea621a92de874f20249934091816602b41d183a9074e172c04883ba923726047ef4919873e47da48bc65523f24a42485c58529dd118e2318616912f053c44b490782ee2bca47ecd2b1ae923969c48d6c91c73c8c7ea81651f35238695289dc801b003458446bb85ce16d435d457d8afa1ada2fac5f51f49103e7468f2f02e23f821a5c40f06951a5634a9084881f103c72f81731c810b4616889bf02ce289244dcdd11a1a36f46a38ab7171516862cc85a10c2121ee1bb813a90e303cc15488338c861a8a3f2c15d18391f267b6907520ba21ec7d147c781160c6c3f247c598aa122462947c38436077a3dfc07900e2))) (q (q (ReplayFast.packedGroup 6 0x1cac3c6945e836b24a400a800f023e134c1e381c1000e475c14485f1082617242f595272ace1b8c27f94d3016e098c188837727b612049528ce1025a05240f982b30626028421c957f1c9639d472f8e4101a603b40da431394a628841be865905b3043419e42b3980e297458c80a1021a39020f9c94717c2233c5f58b0b021a3c642078f2507320acc0f9428989a607048eb8007016e02cc1448abb180a2fa452d837d233a179411280a10b8a33bc8a842898166001c0e0828905b20bc4aa483130142398c1fc8e81022a05a472b431397c22fac4058be685b30a248d28be117d62c2c242810d1e7a4a9485c42898bae293c33f917714a5047e0078015023e24a2136c22728b21ca411ed19b220e1faa117cd1715a905f61be828905c608f208fc4d30382001c8eb811f082617242f595272ace13fca69825309024a940be92ab2abe08bc21b8b8d28e21eac3d4872d0f1a111c0869483146908be955815d168e30dc64a8c7d04d624cc21c867b0fe105f6ab3800702fa09b433b863105b228a4590822f15310b66ab3815d11f60d2c3d782db238a32a4548426d84da29d456f822f187509b621b815d0cfe23ec121852f0bca2a720bec17d186629ac56a822f85c617142ee417d82ba23ec1a587af05b647146548aa4823f001c08f817d17a608bc650855b0cf618c45b1422f800e2f4c33b8631175a001c29f8b0482fb134c0e091d702fa2e341e78a4c82fb134c0e091d70bae090c51f83cf1709047e5d1811f09a607048eb800702ba02dc61b8c9518fa29cc0598933014219ec21c82e312823a041788b46823f175c26981c123ae001c05b80b3048630cc53580a119ee0a2208ad45315f64b4a05bc93523e9027ea5e81151691003e05b8015125208bc0078bfd18523054605837f19ca1eac3d4878d0f32027c615945f12aa3094086831b066a2c745bb80f32aa20c4c5f792111845027e3bb93ff26b62fbc16d809f1846105c1bc831b03ae20a4530409f923e2982007c0b7002a001c16c800f17e6463c609400f9252005405b822f000e0b64abd8bf711aa234c5fc8659090a0d5c26095511cb647fc58682db070e043404f833d28be14b41c183810f121e4c136826f001e1e5438b870708a605f4098811e86af172421b8bdf242243245fa87a90cde528a16ccbff2af62fc2117c0b7002a24a416c822f17fa30ac60a8c0b086a3dcc3d4878d0f82255418d84850cf61fcc9a885452326308a117c929002a02dc16c822f17e62ffca648c12845f14ac26084510bae45bc40d917906ae0dfc6728c07045e47fc601422f8bae45bc40f87d30f4e08bc52943578bae45bc40d9179103a1f043cc878d08722fc45fc8659090a50f461287f311f6255492e91cd06ae0c342a6815b067114ae22885d70a562ffc8bb8be28a5756041bf837d17bd0b669ff82d917fa2fbc60a8c0b07e233943d587770efe224c5cf882b0636157461142d985b214aa2aec3350ffe464a16cc5d727fe19a41bf917b17fe2f8c67291770f5619d416c8747181d14ae2eb93ff17e6560c5ef422f8b72195c2a8822f0a5502de00a80b71251156eab38bd68a7f559c996954917a612145c48f4117850a0e2a882828a5f0b7c13586670fe114b624291dd1a524a94704445582ba25b21f9cc53165e23b462f43cf85c614fa1d9c26b05be206209ac135028d0b661f88396852b19dc5d740b7816e0a5416c8aef15c62b74003956715e2115455042d985b2001c1d98ce5079e2a44ab38aac879f10dc0ae827d05be09ac33387f10cee15721d9c007159e2b3433b86312ace2a5216ccad7000e559c54b82df0a5d0a5605b8295079e0b6426093ff0766396c8ff92ab05b614b42f3822902ba52641bf87ab0f5e0fcc3ee91c50d1609ac51a85bf16b514b62ad8c6285b30f3c11485610bce52648c382d905b60b7c88a8b8d0dd232e4ab38b5a85b305745c694670c5a09ac2c8852d0b620b622b0c3cf18c631c42e4800724e6156e6398b3708ab19ec31843cf98ae31f4648843902ba24ec2e487af230e47141e78c3709824ffc8c883b31cb632543298b4705b619ec4fc43cf82ba315c2f382290dd2322488a82db0d16115413585c505b349cc51a429585b24ffc26083b31cb60b6c114855b052a0f3a2adc5c102ba1eb42b088ed165d0f3ea18861e85b302dc2f2800705b20b6c16f91150bbe0f3c2ad918f000e2f4cab387311695156e00385e5045255d448289030ab6319a1e7d4310b8205742ff94c685b30b6433b86290bf21794114868d0e620f3a346d47d185d18a62e0861f82ba32a48e2882329b917060858c5285b3001c11482d90b8217e60ae822919fd1706a188f2a85b33154a3e8c30816f24c416c84c127fe02dc2e08ae315e22b7433d863107662a822e0c93102ba4ffc2e892732322396c32982db0a5e157433b863129de2a622aecadf153a19fc135896c8a5f2b2456c943115aa2a1454b40b78aba14bc26093ff0ba217040ae822924e647fc5ab85f90c3e2d6c5a780b7166d187e0ae822904d618c434586250cf61d6c3e58c628bf32a3465e8b6723b222ea2e0c22918ae31f41bf893b0f5621cc8ff8c888abb4ffc2ae815d0a5e17022aed3ff28623cac297c2db1cb50b6600382d90a5e2b4c5718ac707e210e4abf8a1c8a5f24c425e852f06fa51c43d591870eee20842ae83f1173e) (ReplayFast.packedGroup 6 0x10e451882451651040e01a801500d600ec33f83c708722fb43d987f9021a122426f84dd02160e440818b17113a22642d584028207175c08182430cb22c3a086cbd30bae0a2201ac01500d600ec05b867f021a122432d80352366056e3d987f909ba1a3c1f6854511b100d600a806b0076043432d84890cfe0f1c08583910872096c0818bed11d2239c01a410b802a01ac085803a820719fc244843917da1fe434787b309ba0d842a68102821b19fc21c825b17da301c3c48876816f00ec03580b7021a056c916824082b746845b2410d802a01ac01d80b7021a19fc5b282710872243a08fc4df0d2605a413f890a806b1ecc3fc8034816f01ac01d80b7002a043624484d90495040e33f843917da1ecc26f81a90bae53b4384917b24ba20740ad83810f320ce205bc0150cfe10e45f68789101221dc9258c92807701ac00a83c700760e4405b8b67114a228c51a8b1d0cf61224aaf8d2302ba089c3cb87b50ff623ec95d84df09ba1ebc1a981ab0352471416b862307ee1a4c2018557274902de1768015016e19ec32d811f020630a48d58545091e302a081c65b078e043205bcc2b10b62a32037c4c7210900ee035801500de02dc01d8b1d146a2cacaaf8439102a09b4abf8b6304a60fb4232403b89b211f405b865b05da122433d81bf0bd60ad4709843900762fbc13581028077196c05092b9007506fe05b865b05da19ec0df811f84d61152081c15d128902de6278b6718562a3417681e480df01ac08f831100de02dc89c810317dd01be0378b688623313c2af8cce85db557c6344245814217145f6957f2ad61ca41f6881b0c2e1b2c129858904890b4e1748756856b1724a72422f845e189c0af8450845f1b2c40e881b0f1a45e415a865b05a608bc5ff42d3891610dc937949726350ad66098d1715bd09be1698c94821b13641638c2b181619ec086887710060cf43c483f7056a1a9c2c583810f2a15540bd826f0671092e23e95568217092c17683b302162a6a176cbe913122aea125c4d90bae53b441086db04960a24a94824313510a261218b188497175c33f824b091256245b58d170979092e121854e837f30a45f78815185502de616824b199d01be89c8b2a80d700540df828900d6172c20588350bd60e1426c806f000e0bcc05b800310ce46ac6ef826519a216bc2d39235098e027a037c5cb081620d42f5800726ca0bcc43391ab08220c441328cb71f66334442c806f0872057c58d8b771bae2c52037c98519e6053c2d3406b80d62eb4003806b037e02dc2eb8bb10b6a461419785b50cc212e45b8406b837e0054003806f00d615e417682e7152501ae33f806b072a2a7c56d810d0cce19ca035c749153601ac56b406f8cfe1794365881d103620843c690df0dae1b6c1ce806f15120f3c5a28b1b0f22137c0b48173100a188c94f43cf91b6285a037c67f0bca1b2c41086db103a1e341ce806f168a2c6c3c8843521f64b0c26f8623292d01be33f85e50d96206c36b874900de49dc602439d8cfe1794365881b0dae20743c68d1710ee492c6044289802a0a2400384d9099202dc17990848623171c3894289800e0a22159d4590b12560a144c015037e136426482f305120904842428985124a741e78694851319fc85f8e9508722fb440482710daa05bc0c28fa284e315f48d4425b84d6206205bc2b3016d09064c28271163507f682f81f3a07a41e476f8ab71edd0796135825a837f005426c83ff000e06fc00181e510ce50141329235130d079608f81e5194a2d3c53c8c3f0622170c1be80a110221e9c3bb872d07360e741f6831b082e07f464c41e5823e07cc08f8b69146a2cac2e280a121b249443d5865d0eee2d6c0f2928c83e707cc5478c510b8a028421c90d922961eac1f687a70eee1cb4946831b082e32fc0fec1d924fe509c12041f38cc249445c641bf800e047c0df81fd194a2d3c53c8ca121c6204439687d303e62b8a0fec00703fa2c745b483e7146907f6003811f051207f46148a8b07cf201c0ae918711f50a26616885b151d07f6003811f0cc216d425c8b7e83e74c743f381fd03e632620dfc007002a06fc08f8289171906fe6528b4f14f2328461f85b5062202841fe81bf1021047e08f888b05da28d2144c4390512157c5b4428987ce43643a69187051233321f3ca8f1082299a194c5b30a2d01d605880b3282a5114a698023004201d403986190bd20ca42bb43cf816255a405942e189a60f9c2f682e087833244626851919710b86269929d261e5054a1582e109fd0e662f5930f1afe0f9a1c1c5050bc21fd214ac67f05290d5e112837f06ae189c31590cd29b90d5e1bf8f73298e1eac31287fc8627195498f4311a1c619c453342b385da0bbc51442899026438c90385b5151507ce0eb949e836b10742e583c0823f2b9c5b440b7969a0ba453b4015823e003c00a8929051202dc0f98c14816f24a400a800f023e0a240da8a5517c602dc2e485eb29a6549c1298bff082602842e284d30382559c27f8ab916224a942f28225021a0ba4a2c8cd306fa4d0205bcc110bae29541448be30142001c6098ab904aa2ffc05b944901660df46078cf7222a0b6c466428989a607048eb41f397de302c21c8a61000e30ac55f822503e6156c6148b1d2a4e0434174825328be1cbca2c41f3800e30ac24294ad1846552458e950d021a)) (q (ReplayFast.packedGroup 6 0x1de20fec7bf0239074e343833a828310fc5c08af709b63b6482c8f69156e40da05fc6390c8e1904325948e80eb0a2483940298052050403a81d30b9202fa03ac029033637e40c1807505ee502c1a541e79c4a50e49de86f083a74c0c89e41418282034401482f70327066c84341418052060c58040bfa606025a03ac029032e064c0cd81fc805300a403a930f006a063417b81a3021e047c31986c301a2110a03ac02905fe00a4131803500ea13440d2804719be337203ac02900ea0bdca8b8021004a3c3c08d810e80eb00a417b8075000e445436181b30c6618e405f88e3035621bc50f40bf806a385c952811d048a046c23d807909aa009c1a385e9249a506c2d381ab143e0b8c4468a93163a2c3455a85bf06ad01d601482f701a2238c01480d105ee0a042214029806a00a403a81b9038206440c482f90d8609041dc802c812f074c0f840958b361f6a03ac075006a00a42f8844d031a062417c809504e2025c0e580d10fa2411c7cc8f5d201239ec2b2813301e2048411c8260812f01d404b8028812b00a494e8095005201d40de81b90b96106c04b8049074e2d440fc4097831206340864095805206240c68075037a18640a0810c80eb00a40e084c6805301d401490be80eb01d495280290be901d60148309006a2c042e480070d7a079c8c8952709fe01d421280951c2e244204ac1a508ee02fc19d80970129079e5808029006a096c70b89112446079a12dc1a508ee079c30e86dd06760e8404ac09508cd079e00381d18de206ca014c02911c200a40d0803509aa074458085c929a218cc31c847b0a6e23fc3d241d38ace07e20e8c02903460684086cf6d207641d482e8ab71db900a601a84d509a20c2445f802908c2117c22c810d198e0bcc35686bd0ca2074c18e81f8821b00d426888bf0052116423092a507720c2408686bd12221ab491184050ca209ec9de80ac821b00d426888bf00524a94488803509a2132445f80290346068426a845f254a0ec40064029806a135458086ad0b92079c0868cc7241653d4014802103a217a42d7838f114d04360f38b01021a068401a84d509a20c2412e8911177600d42e4825b0c2e174c5df86770d9a206c8bc8b932a562dca12ec1e7160204340d181a1006a13542688309018e096c48840c7818e2e0457b84db0529096e35e825b0756131212dc375033e1724356825b0a7a10a4137811900e61a1c01294330aed096e1ba86050d5a0e8408e948f020601dc343825a83cf2c042e4810d0c2617a40f381f703f201dc01281191221079e01a84d103660434488803509a213140d081a3018e2c042e486130bd21f3c2ce861906121af4356810d006a11341d5811d0236523c878807701d611bc0f3825d0ede1db45c082b51d7e1c2c8d88b23056642ea15acf4702ce3932127cbbb049e2024862857f25163072159c35506b6423a14acf9f02ce3a42086c1a3034200d426a830905022c0435685c90d7a488c30b86190bd253d4006846f08d60432006c8df113e27cc00689f484c3527413042899db6416c7b58ab720710a0608e811b00e24f9213fc685023d09c68318f9302de39ca137c53d033e477a12dc82d0aed093e5dd92911779092e33c8bd083530324432414196a2482a063c1410352031a0dfc20b037d091e70b810e848b385c6fc81a4848318cc31c8478846b1744a15422f86c21fb20ffd245049d0796140806a82c707940b190af06ba42420dfc1ff127d04d609a81be83cb0d7c0f240d181a209020a0c13f028104a6046812883cb0d641b0909a82c70d6c1b1909682534c0c3c0812902c5073625284a300f906fe4968fce824b2cdc1fa8b6280d704940df81cd07ea13843da917919ca01ac5a341cd96c62f4c5a082bb263506fe0928b37166a2cb415d95a90c1906ae16f82e9146d05ee6718d6c82e7136c123415b8a6617ba09ac13502d205cc77841359eee05b47804125a4722eea08fc11d02364a94092410d86d621aa085d24519d1040e99d821d0b9e073206dc14b276901ae1fa84e10f6a1ecc8bc80da80772fb411a40358216040c01d8007006a01ac26c84d7021a318c1f98bf2821b136423e90b909160b1c09a87bc821700d4007410380d600ec003803518be31ec651829529f102de33c863080d700ec03580b7000e2c1a05bc0150076001c26c847d091200d4294406b8076001c00a80b709b200d426b847d222201ac16f826b04de19fc081888314e1040e2418e0d02f501ae0358c06816f00d400a84d909ae00ec003847d2172120c3e2406b8906342a01dc035002a136426b84d9039100d6035803515fa005451f803b045e179455c8adf0cee0b4a027c5e5044a433a01dc4d914f2328c176865b182a09ac113815d05ae1d643c682c721ee31f201ac06b002a136401d80b70d5a00d416d81030bd6538436191150c6618dc262940510ce46ac1318265246a52dc1b893e1009e1392081c015020619fc21c810d17da12243d984df02d21b42081c2e90cfe10e45f6878910ee29c433f843917da1fe43d984890cb6047a01ac035002a01ac01d80b70d5a19fc26c81030bd6172421c8bed0f121ecc085886708fa1e841328e1509be327ca5b8e910636059c0b8844529de179454b410b8cfe10e45f687b30e5217242f5810b0912056c26e862307da20642328a211616094c159410b8cfe) (ReplayFast.packedGroup 6 0x4a3a0f8cd831b6107b60f58e2282db23949c48d4f02da34620bdcce302f6336c0b78d4e83d71364268801483cf18fc31b93c328a61a920f2c2e304d9074e03380610861071e86b84c6833f00640318116832b003400080f30d86131c006819b14c5062eab384c682e351cc9328a42801b0be4006416780ce01944a541659afa34cc0b281711ac6502c67c415b9ace002c04580331a7a1b8439394a1038d04f609e8d6b026634e209ec131027a34ea006c00d0c9a00040b3815b060248dc0a182aa82b7059c0ad800105e2003416d818b1c3a488c0ca80ee82cf0034283850902b615c4000808b006609f40058167060248dc6d9877d1a9635f4a538dd5007e04c41ae93a482cf056c00082f1001a0b6c0b3818b8a0e14242b883ff1a6e529c5e98bcb069229f433b84aa82cf0034283850902b60004178850d05b6059c97681ed03c207d428385090ae2022c18d83ff294e51cc9be834918ca0e7c658416782b600341e983db078e002c04580331a9635f4a538dc31bee344c70e8131041a4ba491186f5278e33e20adc001001a19342ca859d05ee184c30b92010e420dd403b815b028612d40cf415b89ae00342ce859505ee219ca69819b01dd00360ad800105e2131c006818b06060c14000827d0f91056e0c2800c812f4c3497883e8801b003400082f123cd003600082f1098e0794000815b052e0bc416d809703a64c3c127816711d6038c00687bf2819059e00080f30786059c89a889716b2135a0e9c19b1691025e17b81e5033600040ad829705360bc416d80f30b96074c5a4930f0342093c47580e3015a008404b810c83cb066c000815b05e2132438a8b4883a7053c1dc91350965056e0ad819b13b907460e5898b241506ae2a3809482b7056c0004167a26a4c5a0b1c1eb131608b20adc2f1098d04d61d584cc82531d4439d825e824b022c18d942b287226f2077ccf91afa059c6b140c78fd235d205fc0e72249027e47180ef017e3c2201ec36d085100d60b18442801b0f641d1400180020bf400640138cee4cfc349400d818e003404f8013018e003401e8001006a074409240c7800200f40068013018e130409492a5009904a600381f0818f004c0068001006b001c0ff4013806a00f4009827f001a127c04c8695002600d4006849f098d004e0098001112a031a009c001007a004c09484fd28720492094c00d0002004c278836f00020034562889525a20bd430c89cd1512238a009c00d03fe0002006c001007a00340098e470099031e17a802c802700d400680c700262442063c00d006a00f4063868503a5031e0068911001a031c01a803d0002385c8f1814d08ee007c16682fb04461b7416886190de22ee2063c03d0002069417a8246801b00f40638035007a00040068e2500c2546c3428128801b000409288bf007a00340d9412585ea298a01ec19b032200f40f38910807b064409280070079049601a84d1000207fc0d0800105ea00d401e84d1053e18cc31c847b006a00f4268800103ce0a7c329863714c613142e89223026a1ab426a82b12a3606cc17d80ad0b4e008c9d781ab028204940ad81e483e3546c059403d83ce00f401a41e7912a00020f2c9cd03662f4c33b928b103a1f0446b869327721d3a01ec4d10079074e01a811f12210746a1c91cb285506a6342849f24e905d6342866916760264352416382c654647bd416382d205d472b41418c32185c1b585e9068d004e26880128217026c01641018fbe326c35440ef95d205b47bd402d82021cca009ce17023a0914952811f268a074c23b400180020bfc00940298482042c60b4013800200b4014801301de0132080cb271cc605dc78440ef805200040168013281617d2009c013023901ae8408e8f02de3e72016c02d05ee0002016c06b222a001c01a84d509a2000401482ff033600b44718b5303ca2ba405fc1691ded00b601a84d100d6001c0d9819b0346068400082ff222a1354014844d023a4a940fe811b00f201dc09685a7087e009c01280eb065a50640f881e302c62cc405f802d1fc502fe05f84db02d23e7a05fcf4f1d6e1bdc0d4406b806a1344000806b060a061496b84c700e501ae01a84d10002131c7f482f7033628aa016c1691f39000603580010372070401a818905f2064414f8241182e0da4016406b800201ac0e081c880e73ce47d1816d210901ae00081850316063c03581c1098e04349d580ee80d74b5c000400d8de2488c85f4001801a02fc026800d017e0c245808007005200d4035800100e650e407cd22313b901ce98786ad09fa1af426080b3285602c41708073034a008400f827b08ba040423481df0ca210cc91e8af8800300045dc81e70be901ae03580c789fe488c27d406b800e01aca1c81d080d7001c4ee922303a100360cd81a3034200d426a84d1017e2c04003891113ba488c035845f248a4ef40068b5103e101ae01a84d11602001c01484d5033602fc48889dd244627d40d981a1113e068c21f81410396031c7848fb1050a01aa063c4db1e6a3e7a05fcb01017e001c6fc8e17006a069408f92a50d0e11dc19d86ab03a102fe01a81f708de066c26a8b0106120a0405f86ad1692031c35e87a50a1203e432841f7806a4a9405f8e170da607dc063c03516024a9401484d109aa07f40cd81a30502385c00380c7036507de0fb81f900ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1428485710b3a16540068617244601da049c01108e60462046c011098d01de932895a80a7001400680050b3a16543099304802300442748e22808300140b29304802307e42ca86370082004402990d68023010403b8595011a07d400892731bf100460a180931b66165431b90d7000a0bc408e807926e603bc008408d808213fc03b819b0b2a18dc86b80fb05ee023203bc4c1288a024c2ca863705ea435a020c1810081014e181830501250046002859d0b2a1844008890d0175010603b805300821934283850d01ee4acc07e82a7050104966be8ddf02d2358a07ec04100a603dc070814d281903de27f80050b3a141c2ca85090c2e15c469b81eb121a14546ee40eb800a03a62ce859503a90236002808b0b3a141c2ca85090c2e15c44868d371c2234c422089e280a70104074866d01d6502c002808b0636167428385950a12185c04985711a6e0234292827d00a624f400285070a12321a029c0050a12141c2ce85950c2e15c46ee8e111af638040298d30811b0234002864d055a546c05640e9808205b4002859d0c9a141c2ca850d01ee4acc15680e903aa0014a44807901f903a632682ad01d103f61108005059903de002859d0a0e165428486170ae2049469b85148083010403bc7c70995010600280412936024c070940d00f201dc2028266812700142ce85070b2a142430b85711ab90106265864d008248dc18082ab05e501061c8819d03ce1364002808b0636167428385950a12185c2b88d3717a638a40e78de3012603dc02089371b0236aa07bc0050a12141c2ce85950c2e15c469b80f7011600cc02f8787080e3812074cdc712f5001670e800501d203f208cc7c7099103f631b8595038d00160e0800481d318fc31b80fd01d21a8a07ec0fd06ee387404c800502a613b207ed34d000903a61818004818f0d44008813d02b63592008c011041e080c6ce40119ba608046d5400581fa04e40b8864d15d600140318019023204e495f8171000a03f4063854a800b04e40b880fd196a387409c863f0c6e05c4351822101ea48942ca8005018e022c18d85a50a12142c95f81fd01d20efc00881cd2b0a07dca0581fe83fb07f409c863f0c6e05c4351800506ee48942548cb68173022c18d85070a1251cc05c41f1a5660ab20f6c08b0a0e377c7138cf9047e365a0b8c2fb027303f418482c301fa001434f81390a4a07b209cc0fd061204e40f883b1000a1a7c0b841f1800a07c411b864d01fa0a9c31f859d0a0e165428486370c2e08e435141f1800a1a7c9b18d3703e2081211bc0fd06121494002869f1a6e4d8c102c0c701160c6c283947313f907b6045831b0a0e376c6dc8e191b26379c11b41399c3a07b4002863f0c6e1a8c09c83730b2a167430984f1112205c60f8817083fb18dc2ca80fd21ae133209cc1ed1a6e16742ca8617018e04e20f6c0fd1a06001207ec0fd1c3904e6045850713c627f418f89c281fb001404c863f0c6e03f40a7949b03fa04e204cc49f013104e625683770d4503f600280fd000e47aa07ec2050c7e18dc3518005040a0ddc12281ed0272022c18d85a50b2a502c1df80fd000e022c18d85a50b2a502c1df84c881fb489400280c70116141c25480fd196d04e60028205027209162ce85070b2a142491b821d0c2e487a0f6c0c7040a00140f685090a1607f404c958503ee07fe0458d7d1c0a365c6998d631baa081c36f93a883db0814002813986ee16742ca861703da03dc23881ff040a2a0400280c70a12142c26c849f09ce56146d0808b006635dc6e88d2d0272212a0b8c08b0636141c0b8420583fa142428580050132561434f81cf018e022c18d85071bc64df4a3989fa83fb00140fcc4e71c4507de6d98da0839f18fc32586450a0e18dc10d8299039d001670e8007000a131a0f8c08b06361654286821b24bd03de07b8d7101aa35a2002d349000a0b2c1f680c70c7e141c2ca85090c6e1a8429d854501ea088c8f88913083a22844229357107e20e441b8681066a0dec1de40fd908620f418f8836800b18dc31f86a503ee136407e8004824b37646ee88271a3d03f66da859d0a0e165428481f101fa502c30b812523e107c634484d91afa022c9ba8e1483db07c46c182051b09079e045835906b637ea0ced393271500160458e1506b6031c344808b1c2a3814699800519f1049629c834f018e1a24045831b1c2a24f46fb8d33033a352a063c125018e054c0f3800105860dcc31f859d0b2a18dc0f686a319a215bc1c480f5008e064444d41e783ce031c31f864d0a0e143431b81f9060e00043518783054d07e62ca859d0c2e000416181ed83ce049431f864d0a0e142431b82450d45079e063812503da026431f8637060621ec35140c7824a031c12381fd048e031c0f3812524464f0c0fc4247818e04940a781e706e607b40ffc099095907f69e1817a83cf00040f3863f0c6e489a0f3c1fd024a1a7c0f6808b063616942ca81ff077e091c0ba8099099a079c4c14247824a07f40a7837703da12b20ffc125029e0ddc34f81ed0c7e167432685070b2a142431b81ff033e12b41c980990c2e09161538239843a487a0ffd2a5024907f6092869f0b3a193428385950a12000439082ab243e48dc30b41f9a73635d20fbc2c31129049631f924f0001031e0fb80c7024a23f20fbc00703da131a0fac5950c6e) (ReplayFast.packedGroup 6 0x3a433791910206264a0fbc26b0f461d64997410f800e269c4cb810f000e269c8c8866f1332265c4d184852b3e26720dbc5050d020ea43f041b1933a25eca1b895a8303140c2a887d482b718ac3fa4119832207ac0ca80010586066c08c830881d303a44f8867b142104fe07986850586493c35184a511a104b609686ec823f12742508cb6822b139c02640c18c324f6c18440958caa15146e2405780a2013424f80fd134101460288563009a13c425384a90c35014602684f1093e129c2548cb70c36151434f830905b61ec404a80030d5e03040e380fd134e2654028805712ed030635784ca8153178c1ab404d809a130405480c1134e001c4cb810b029a264c45c89948217104c21640c18152013408580c1098226844cb810f9326175c0a69176821702a44d34103886e16148bb40f58b6e17144b440ebaace0002054c001009a559c02684c103d6136400a800109fe505417880a9021e050c0d2834d08ed02a600082f124e6045405440c1800e0132054c09f046a00b2042c10b013d015e4f789cb135e06dc4f540519caa207c40d87cd0dae1f8467d89fa809b01340b684e907da014450984cb13ce102420f8419083a06044eb8a0b06fe33943d591870efe20841e582150666283c42c87df1caa27ba028c04d02da13a41f684cb07220eac204841f083210741d783b100ae02a402880851329014620e840907da1364429885513d227640758a0d142220442da85d90fa617f4301854523aa155c2a885550d0e280493094930a46047c6468fe519ae014410d8b1e8153495434288590d4a19ac06089a7010b2b444d0405789b2015c7f690b91d3204fc06580a9036244b42e1871b02b6296440480a52336021425d405790b21aa42a280f500ae1b645688c79298d03d64f489d9141a33942ec85b50f5634243e982db26a6180202bc9c92a02272a026c16d09d20fb407a84cb08120ec426c801517ba2e6c1bf85e3009a015c0a18477034a0ccc05a83cb0ae61dec31391ee809b2f745cd85e306fe056415787ab0efe0f2c199847702860132002c0050205036e00280da8123001404841f5800a4c420f8c005289507be0028cfc83db00141c541e7800a18220f0c00503dd07560029440839f001415041c7800a50120d4c0050d310676002913682fb0014989417b800a16ba0b8c0050ca103d60b683ed09960eac204841d02e21364000801501e6499c0bd8677246616d407a918110221f4ca9d85450aa2524c5ca417182da132c1d5841d08120fb426c8001002a03cc9338b9d17ae17642da8bdb01ea204440487d32336441c2fe85450aa205c4a499499184504de342813682f705ec5e9416d82da05f44d241818bca25e20bec16d02fa265c27f8437030248ac26880e909a6531c4ea40eb81d628320c0c9bb0cbe134c4ec8ce5230e204c5e0896e82fb05b426584ff02fa269c2688180818326ac4b989cf018225fa0c0c43709a61b64a63899482fb27a44d6818113c6172c193936513be25d44f085030b76179433e86cd103e564c0be41818b6a46040bec4d3139105ee2da8b9882eb172c9b241719816315c0ae837f0bb2516c539416d83d613fa0b3c7f90805059632a865f1929056e35880eb2491053633b89a2827b05740be4139aaf21862096c2eb12b22572092c543232e274208cd445006903ee33c80fa81fb136400a40fb8baa53ca07ad32701ea4c7a07bc9cd288a244207ac2e7045503be38a803481d74c7c32f865513c903a633b959c818f175c2f189d2817718ec4df40b98bca115a049c1a902e9010609980408017128c005408d8cee092a045d1612266457a03bc5b70895016e062878e806300c429a40598382339a029c5c30a35010610082b8802316f419b400b848209d2002ce1d000a18fc325864d0a0e1434005806700ca0064008805b09e64c1c977916303c220c400682ad00010046005806300ce001400884b50016004402c8061002e02b4029804080b7002c9ab800502ce012c02480470a1238546a5937d107637da02cc00502ce012c023863f0c96141c28491631446147449589211246152471040538022002c031806100ca019c002800d049205ea020d357000a059c02580470a0e142441f884f108621142a48e5280230014005816700960124023863f0c9614240089163008213c428e84748083002c008864b0c7e458c0318067000a12c427f401189d20014005816709ce019c20280111a6e012c0249237017100469ab800502ce012c02385070a12249449c894314fe394a005ce230322002c0298077000a0164008931900b6022c020400b80a6002c326800115d6022e02c829d00ee002c02d922303d901de02d80eb0016165431b90d700b2002c049812480b30164029800b00b6488c91b81ec80b3014c005805900b603aa02cc64d0a0e14340f880008017014c182805300220014006805b00160c0403b9319008348dc002808b0636141c714947313fd002e02d807700b20d4402981f7246e0044002800d011600cc020830104c6331c964808d191604b40a4800b0e3e031a046c005011614247148a0513ca34cc2208da480ef0044002800d01d2016e2ca863700b6435c046405b80a6001407a93f300220034182891500b5014e04680110b2a18dc03b805321ad01de0468011000a141c28486370ae21b0c28685070f06)) (q (ReplayFast.packedGroup 6 0x18c03081a707da0194418804b0032005c00d804500ce020461c940905fa00040c8838505fe0be41f580870ba601241d580af02da07fc01593a1055105b69538928815f019443f816d12a1020603088310096011c26c84ef09ee11dc00a40619062018400b80ad122220c40308017015a2d2404082f700324e84032883100c2005c00d8045008e019c0d281eb07a208b421781d310fa0f641d7817a810320c40308017015a00d2032c08103820192040c06505f20204418817510c20bbc843408180ca0614040883102ea22ac1738414810302040ba86af098d02060328305060601260248045008e0432032c08100c7018c030806500ce0922040c83102ea1abc0238045034a07ac00b806102fe02bc040417f906a20c40238045034a07ac0ca800102ea1abc26b84c70d0a298c04c924e82fb20c44558051119505d64619567000220c2061c0c309b904ce02580472172454c854405f8266017a0b6c25510e903fe2e188ad12e103062ec953c817b19dc051d34f0429024e0ba80932a4a052494092e10d0e17b4392928106ee465410b80932a4a052403e85630d3605b405e840d089243a498a859f06820e340b880fe81274a041bb9195042e1a1c2f6872501824b8403e816d0d3e026422e864f0c8e18e41e3844d0146103422480e311ba024c64184c3054e07bc5c140c188ba18e42f680c107c2498c2cc817c818335e431c9281018248c4305817da28e12ba060c6470c724a04a378735070a173c06040a38c72028c1f14175a5020ddc8ca82170d0e17b439284a1074a17ca0b8c0f3190205c20b6c3430a8105a6ad4876882b317641bd83f1079904962758114820f1eac40f884d096d01ae7ce908100d605a494e8fe2820b1eac40f90ec80d30da4273806881e30c94088405f84022192021c8250bd61d8a018c4d9061a00cc021820900be1dc43b0832307fa0fbc01893d10d12113423e40b582fe22f2043c0871d8e068c82f4087810e05b2053c44d1251021e05a81251f86029c0ac81b7033e3d640d280f1010e09f4083816902fa06d48258ffd208a003410386890209041e092819f1eb23f0c09880c5035a067c7ac812502ea3f0a043c125033e056405a81a5014e041c3b981251f86067c7ac80010262021a083c001024a067c7ac8fc302620314226810683771bf438d88bc836f06dc0cf8f58836f04947e181b702eb1c643828174836f3c540928fc302b227cc06288bc836b04947e1800102d20a6c825419f8342417a0bec159024a3f0c00089c102d20a8c825417582624ad20b6cf8d0336417a092c19120bd029e053905c81b3083c04e40a782fa029c7ac80470902049402640a7a0ba029c82b84e920bd029e0b680a701b241740cf804c82db05d482e40a781b23f0c069813109b23c540b680a7035f06bc0bfc7190e0a37920b6d05d02da05f682c817589ce417a0b6cf1501b23f0c069905d09020d7c987804d1d8e012c82883c90011057e03d81fb068a0c2c434412589d6417a06cd05f09d6417206bc1f10b8e0caa060c5ed232a05ec77d92f680a305740af828d0c4e18bc8c38c7f0b1e161c88240398c1e1402011c49f0d0a008c28f863926aa1aa401c86190846109442c40398072127c01186a9043e1a1428f863926aa0b2c02688a101ad00e624f80230d520c1c24f80230c3213bc01c402389a2008c2b6856f0ac6127c0dd810b09fe0c5c4504023893e13440ff401d883a008c2b7856d003a127c33284d103fe06ea00ec01d004615b42b785690a8a10740ba93ff000603f406c848109521a5c34d80e102da06ec1c9955b00a225c4a2181db02fa09a406082db132255048e28823024a269a06cc41d01c205b40dd80d882db211441c88571a0a20fa070c5cb0bd60754433403983fe070a00ed3ff01c205b40e180230ad20e1c9ff841d01c205b427584d9003a20d40ff93e1002a067c0258045107a00e441c416d883a036427f812d83d620c2070c0230ad20e1c20e81750902127c27984e713da03f4028d3ff004615a42a2841d02ea269402880e1107e211441c88570c5e1e6a070c851107e2114421883d107219740db40d982da140201cc0391a6a110476b40238046070ca8a841d0b4203640da806300ca019ca104023aa2a10742d080d9036a140425484a700460194a104023aa2a107406c8501094e16840da85cb077603844578219281e0cb40118f0e81b304b4354841d05960362096c41d0b961844a8a84a9094e186c131812d003a006c0cf9421078a0cb41bc81df05ee21c2096c4a7095254542e58611043e1a74a1083c50c360b0c00e801b0f864fda06cd5150b96184406c93ff0d5205b410f8067003a006ca1082c3078a263419640d9860e462206bc6a9060e1402051c45d08b610ec21e84590c8e128c34284a50146026424f844d078e0f842cc85ad070a435c46384c321624174853909f1eda1bac1eb80d502fe00cc3b5877114b2035c0fd805f025e04cc79c9075058a50ea06bc4a50132128c02280d7039a08ec74a80d9051e37a2068c0d10259080e02684fa83ff011c6cc41dd83ba0de20fed115148507e621c874083ef013427c403b886e00ea087c67725164aa4687410385ba538a074c991000e268c003810f1342559c4cc8997086a03a44bd8103133a07dc4ad4103800e043c4d09567134e25ec13589970cb2) (ReplayFast.packedGroup 6 0xce03480f3000100c600b90811faa034c05a401786e600c47ea8153002e12d2018c03100be032c7cd81a11ebe42149118e810106007c791812f00661134885847d102e02941c884cd26b6280a00bc68906e6039c0a9801b002e07ec0d08f5f003e3c8c0979065279a379202fcf9b003e3c8c0e680728063007c08d806f006241f409a9084806301bc39e8031089a026c1b980e702a6006c0d08f5f003e3c8c076812f005e421402f82fd0199026e018844d03423d7c00f8f2301da04bc09087050e323f5404d91991d01026e04d908480df00c422681a11ebe007c79180ed025e01bc33490e526b6446404d8b25056e3a041e38ecd111e0482037c031089a44541b9801f1e4606847af84b5248a055430a8cf304fa4c0c0f14031803e046c037811d0062421a08ec373000e4bba08dc183003100c67ea8031016b06847af801f016a3c8a083c1bb0221007e00f80c58322421a053c14b09e60562018c0d3018a420476683db03a5007e843801f024a421200fc1931f3600c400f9083210e3f540d08f5f1bc242144cd85a724463a04019844d089e05a483f941307a60d9c3418345039e1a9401380f3023500ce0a2870714b215641c884c48063007c84190871faa06847af803f0062514c83280a709b2045428086e50d220eb483e803306b6502c0918086814f00c46fc80f3210a01a668e84c68063007c7cd8035210a488c7ea9085009a06847af90832102169c0538172803f421c7ea81a11ebe00fc6f0814f0062047408b93c303c2421413e8027003e00d42308b7b09ce01a49c0938d08fa4224493907d0d1206a4065803312be4192018d0870062139c8424031933642147ea80cb029e421c0d08f5f026200fc6f0806920fe076425686c708fa041c1a7837720fa420484480330062403c0ea94df20c907668438de108c207820acc15903c107560d49300835b034c0ea90808197032c0d68e8083ab032c06281d31d023b34204929883a7032c0628e81242a3b320d0c1a1210d07369118afe838b13cc8424181a0ca081c0c0900e838742140dbc04d133506d688a84cc835b034c062908521024e3c7664181a0ca0804107902f03d24222066cf2319e60a94000861480bf07ec023821b043a08440439065211240bc1ae805f045e033484083b11d0105ee13c82a682e30d541ad907f061e41f20b0c2bf2aaa0a9a06bc99f134e18f44ad40478432011a021c3ad06da038c02180d7104905664b284ac820f0dcc96d40c18426011a05cc0b913d201dc509865f132a16dca5d40b9932a06dc05c8ce50f560dec2ec877f079a1f4c21b94f90c4a05c205cc077132a460c4f34077800e26540db807714220dec2ec80b902f627fa05cc96b0a060dec2ec810729f626da03bc0c1132a06dc1c885f100ee02e40e18125216502e614993311322060416a80b880ef1abc4ca837b0bb206dc0da81ad072e1eac3db881f028e214c42a89bb1ee612ec26e84e10c560584249895706f617642db80772196016c0ac41ad8d5e06d44ca81ad13be15d450041ada96651ac4f488ef0fc50306060866f132a06dc0d68991133a06061bd85d90b6e51a40c0822712c506b6060866f01e6001c4ca837b0bb20b6c0e240c18a2206dc1c885f1035a109c70182f10d5e06d44ca81b701821d6c40f8147137625bc997898e82b31dec0ac41ad836e06b435f81250be20e448598b2525f601320d6c2db000e26541bd85d9036e0bc48ff81c5017225744be81ad136502e61bd85d90b6e073405c8970839b25bc4c78a01044e140ca308980838b26dc4b58b0713fe089c01b825512e103061bd85d90b6e1ddc3bf87d30fba0e6c6c582310181070e2138b25035506de1f88994836b276c4fb41ad8cb615440ec8328835713d402641a38002269a0cfd44d22ca297a0bfc37d044a1714a8240bd817a041a061c0a301d100ee5e989e31092211c33b848b29f2196421b80c3007505f6051816783820132061cbed02ce030a0bdc397020d05d60a181e1023a046c23d807923e505a60d981690e9501de2ed83fd00ee1374270825904ae124c248871e82e316dc8a58ccb04621fd20a6c8a913bd02f61be83fd072d028e051849f134e024c4ca8997029a53e2049c4cf012500ae250849d0056133c209886702e24db2051c0bd0146128424e802b132e07044d3808d086e531c4ca886702e22522051c0a3017b127c4d140a39342267c4cb81751322196424085050cf21534051868f0ff602f44d2932d0fde263a051c54d0cf2265c4c8865909021a3c40080a3138e16dc4b882290705028e33c854d132e196424080a282eb07144cf41718056549a049c343012505b61ea8fc1019a397a09fc2dd04a1003e0078170824b003c0924115801e045209bc00f040504ce00781f6825b003c09f411f801e047a02bc00f00ad0136007804c81cb003c09b40af801e06aa042c00f0b01020600781cc80fb003c42e4067801e070a032c00f19a1018e007856a80c3003c4684059801e0162025c00f1989012600788ae808f003c5164045801e0392015c00f196d006e007807c802f2164007c0450096005c01583e30036003c2198900801f00ac00d800f111204ca007c831008a012c00b802b07c6006c26c800e8057006c096817d1251006e00d81c1008a006c268804700c6069200dc17d116500660428694802f))) (q (q (ReplayFast.packedGroup 6 0x1340518155266200fc092805507c2006c4d0404b94ae004e17d91150562017c025805d132256a4009404b80be266c043804b12f6196c15885c929c2018491187550e1e258a030c2b10c2e18642e985450af5017e88a82fd0d12017c2e494e1009a00fc30c822308c5017e44a8e5b222a0ac402f805d007e393c4c880130902532a02fc2fd018600f2009c97b0cb6001400985d7145d01760a689e2809744549b44049886e2fb43fc87890cb256a43878d0f07f6111c107826b04e61c02023c00112f5011650c8a2502ee001200cc01905fe01140f58194808b42fc00082ff03161364026811f0029010e09281948047008c07e403d809a140201cc00301c100ce9988000803b0074161801906120624079800300ca06440c686a90d4621c41dc8683014e09dc03a401d858609f400c86890012011430c803309b2019c07e801d009600fca0a816d1fce42f4287907280670b0c00c80450d520ee400181e7007200641618047008a18643548009007a001c1558043082e00cca0a89a709921bbc3af86fa806718642e580490ebe00ca024d51f098e4e7a021c0390032011c02286190012000c021804908420eac4d386ef03361482024c0190c320b0c354957d0bd64f14a01403980320b0c02380450c3203cc35486a30d06002400180070092105c9e280430bd61fdc363957d07560174a5e803880bb26945e78bb117360cd448d40498bca0b0c02280f3001224a4351867505b6001c024805d00a22692024c12722b21ada023c2c30032011407986a9001224a435186750772120416d8007034e01f40ee80470c320fb4024405d96fa2dc45ba81270cba22d2024c5e509c61b32023c9a716fe2ecc0238809233624ba023cbdd19f62f22022c007008a269c4c889a5092a256a022c2db008e01140048014808b158c2b482db009201440224049824e22b435b8b77101219f48629296808f15a40038b7f17ba2f2467d857f101101160038b7c807b18ec419403981ae264200cc2ff04ca098c17d8039117e0062017c03d005d01063568880807f13c40d5403381c617ea018c0810201006617b826504c600fc17f82fb007200cc018814f0d8e0064952403184c60bec17b80310f7615a4438403f85fe0bec354860f11d609941318039006624a201cc049009a00e4354403385f6098c1328081025a1aa403080331bf2055a019c2ff04c6099404086a90c1e0184303932127fa1a1409680230006001c019803f09aa05d40ab403f8de209fc263828b133500c60038030805f00bc4c8403d807a0b9cad1403d946e0bbc5be4019882e0062019d235012100c60688004805f16a44d2401b8172264a00cc7bb022e0094959817a802f4c3c7d1816b16923a540b7801f000209f414d8187060a1f22004c09924a9001600280c501963f52002c031002e001484381910b4d0016843803109b206847af801f1e4603b40978033000a3f5400c8106800b00c426c8009006600bc83f8367002e420c0d08f5f003e3c8c076812f007e378407380bf08520e4401e844d090e165c1a2941307ba41f418585e902be21a4190801b0ec2054438190650226083c13e8cf3000a422201ec03109b200cc0d08f5f003e3c8c43c818500bd00be004803109b2005c84181a11ebe007c79180ed025e00fc1aa844f210e00cc017804101ce00f483e8045008e0e4404b827d0001011e08c8426808b005c84181a11ebe113c1aa801f1e4603b40978497261203c41c8855329ae4222020c01f1e4606847af801910f100ce1f680172106007c79194c5088242141d581b5046500260198ecd002e420c0d08f5f003e3c8c1e380450082002483f4045802e420c1aa907f00830f4c84340338066421a01ec36d008900ce0188017006641fc01e8040808b07ec0c08151003500f600b908303423d7c22780dd07b6063c26c8017003e3c8c0d08f5f0032421443c94c5075600f2019c03109b2005c00f8f2303423d7c1ef8033008a063c2d380dd06ce10a484283ab298a21e2022c03307be136400b908303423d7c00f8f2301da04bc2268483273a41f408886ff0eca010406e83670f3e10a418583910c6900ce00b80330083063c2d340338332017a018c01f006600c42269087008224a40928073214a0eda020c01f0d2a045449440338062005c84181a11ebe007c79180ed00824b340188041002e420c0d08f5f003e3c8c0769085093200ccad44041802e420c0d08f5f003e3c8c076812f00ba0d7c1ad836302e2420483e90890032021483281210e1a1c1c3a986fd008233cc24d848d057101069d688c107560eda018d08500620c544cd40318386005e0d08f5f003e3c8c097801709b200c47ea81ad035e005c018801f0d2a00ce09290868063071400b402f805e354c8d880010dfe4fa200bc01703423d7c00f8f2300620da41bb907f210a3794844908103423d7c00f8f23025e00bc38587050e32010404e80d9041a419482583071faa00cc45e4041819e0324740930f1d9900c600b908103423d7c00f8f2301da04bc0188153027612d4226868902421c343858753008a41940238041205e0304043820b057901160d08f5f003e3c8c097802f007e011434f8087211203541b08530808f09f40d08f5f003e3c8c097802f007e41946798047010e035410591b127ea0d8483e82c9211100c600f80310d2a) (ReplayFast.packedGroup 6 0x1e0038010805304a415e401f829207d200cc61725fe06aa003c00726620064026801f09b2014200cd33109e6007caa882f1003203bc04f4019a856006200fd551003d00669e1802c802b1ad435b86210c46160c21582d68027131c008ca57000f000400880150cee001c00989710bca007c014803112f603cc1789191133600ec01b8033132e1b3400c881c806f154408789968067266c33b89b30092277a018c9710022005433b8031003e396c4c88015002219dc4cd8049132d00a6ab3897b12e2004400a867700525384018c99105b60942014c01f002a00442608997133619dc0248990803f264c009c01f0022004c079897b0cde005433b899112e24a5c09f881f103645e44b0953719ca277a00fc01301e600a400f85c90dc6151433781b11321007e009899100220054079897b003e040c4b8401f8062007c008899b005217c4009866f12c601142a282ce8063004c337804a803f266c00880130cde007c00a4029802619bc01489fd13c603cc018897a8053004402080148033173400880150cee56a48f28be5056204241484013802a004433b80132ace25ec32d801906fa256c2e2804f12e10066315862d0e81004e0098019133600544d0837d0bae02f200cc0130022005433b91152a9247fc16d897b003200a400880132a9225ec135865b23fe005426c8677038206dc05181f9133100a64d6875d1369006601f92d912e209444d6895d16ee05fc8ce40138022005433b8013005200ccab3897b29a21b0c01f82db12e2006412889b28033179433b85bd006e25844d5837d003100de2de85e506f600dc128895c806f140c11286e7006e1d9c12981388067005403b8011018e274c4fe89b501ea25a41bd8018805300540098077072200cc06389d313fa26d4014837b0a0616f408287770efe564ca7d87448067004c4ca8015002219dc009899b2ace25ec32d80330b7a140c2f1837b028e0fbc431858d103e124c3bf87dd079a02244ad822500b500ce4d98a43139e09ac08285c5044e178c0ad8740803f007c4ef8575139d007e4cd8503132a178c0a38575103e26b4a7d89628033089c2818677219d004e00a8011000e0064178956700664cc49398013024a00fc2c9859905220f844d083330212175c10a801f103e20743e6878d01f6011c3eb945f13f60d0c4f5404793be316c4b1403383662684019916713bd00661c880150022006402084c529a22682022c0112b52001c0d9839112d2290c2e485eb06620c7c8b4909d12ce0cfc23e4041932e00ce2eb957480330064360817d01d100664bd85c9003227f44f180318e8625a200cc011002a265c3eb899c802b269c01883910022001c020804700aa0174019803f009a00642f8800105e2552400a9345093a0114a22941900be23e42a88bc880bf4f0c08b814304f206940b0846c808b17c418492e5008a1c549e182d0808b03dca15804480330064023805d006200cc0268481002230a460595670cb20df416c8b1c8033011c02e8031006601342408391003205741e095490001006602e8031006600fc00895670b92006430b85d30bd204f451a8a87016e29ca02ec0410f090156020800703660494019405180160052023c1a7038200c40208391183a1f9453d84bf044e0b8c0bc823d0e210106075804115160104000803100220bc40fe94b314e50106018803309b20e4400880070142011c00082f12a92001402082e32446308c2a895631d35011e61482e3008d01061c883fd00d650ac74740318062012caa481a2806300c4ab381a280632e345eb8007034603cc17886c9036600444d38ba7086e43fcad48031173a2ecc028808d232a1ce402040518aa2195c687840105061fec13481d70f16522c1564031900620ba008c011265a00042884011800e00444db80310022001c6038beb006610dc1be8001038255240268a5d183e1204331831f2426247a018c011000e131401989b68023001c008954923fe1314018805100022712028c227000e5524583826b23fe445416d837d0b8a01444f28a11007e10dc33387d9140a4b640e08bd3009a028c39b899880a3089c33785cd000e297c09e81e50eb6174c129888507da17dc4538bd280630044aa48007000225aa008c0071492001c4d1822700a210dc0038011160e1c740cf8c448023004401840518022001c4f28047800200c617880048023001c018801113ca0b8c538403193fe0b8c5214011800e004417189a28023001c4b58a65002251c2014c5131335002e0c482ff010e0bf40c6819103e60be40c8800b031207040dc81bd0062011c0148068808f00a4362403185f20bf40e58191000a0624068885f054e4ca4152807b0c92193c23c80a7217d002e0c68685000e0be4002818903820bfc0dc81bd05fa06440058031098e043437c82111412011c70f901d01b60a1c79c404b933a01445e3804b01d62f0a028cbc900a22f1433b8655133a43440ae8b7480a326740258bc300020074555404b979201540288bb500be20244ce805d24ce2f140258313178d012e0288bb5133a01749338bc52662012c2608b8680a326740288b7480bf4314a6c405d9752175c1218b7480ab00044ce404b933a2e84025918710420852025d47116e9006e267834301260f8c23b81870265004e17e8689002603cc99890d72232164c2cc85c90096)) (q (ReplayFast.packedGroup 5 0x13f2009c017001a006401e804d00264c3c021806f034a468c01680630037174c2198034801b0014005800d0be9005e009800b01f1004e00589108023002c0098011005e0704009c019009a168c2cd800b0002004c16082bf122201dc03040138002002c488808f02c5004606f92348017002c00981670026002c0f584f301fa050c00c802d00a24e840138481007e008c084804d00b200ac00a85452a1e01cc2e983c5008a0c6c33a801705b600d400d801102ca2e9c22287890f1a51dc407824c8037006ca7c80328037245c00d8aaf0b8602a201acb9d0076006c0298b6c802f002c009801903d613cc07e81430056543c01a40138026002e032801700720bfc00590bf09ae037c00c805b016500e60e08017802e07ac0a18048802f019400c804b26f601d400b81a509ae00e4025801726f60694032807509ae24a4a22801900aa0104030941501620f9451388ea80eb006403a8048809700640258075000d012e00080190d0a000c025819c80cb2d2417c8a828093005c0d2401f8c86192404c801e808b44fc0f6847e80530fb402688df116e00dc056807f009206fc014836523b60d4c7644037808a269c4c8803712b5010602b806507a6013a014c20b0051006602680870032175c00d82551546014c02040198036095455940098016002200ac0190029008e01180148087010c00a40398072005200ec01d002900ae015801480ef02bc00a4075832a0052039c141002901be1cc801480d7149c00a40698f620052033d51100290196458801480b3016400a4063aab60052030d4d30029017e0e3801480bb35fc00a405b90ce0052001c0030029015e2b1801480ab17ac00a40518b960052027c61900290026004804e806f0b9407f4015802a203401b401593422f5c00a8036809f2cf4026c2f7000900be009816a802b2de40ae87b922920052002c02f0009012e03c8071094a0392024c2f7010d011e0e08191000f001c0e4402f800e00ba022c007134901060038ab08077001c5cd4037800e2f52019c007174900c600384c8805b001c265401b800e00b4520801b006628ec2048a390062291c526808b149500ce0038a4b149a00c45688a468037001c5258031148e006c40d86d7006d006e526801b006628fa00dc01b10361b5c01d401b800e29340168a41149600c452385b5230228ec00d8a448077001c5258031148e00de98f865f147900ce01894ed148d00c6003802d148217c45268a4b038200c451d841302164cac2408057149219dc9168a3f00c601640938094806300b452080311492008c4ad4031949a463c51e402d947a001c5268a4b2372206c367401197ba) (ReplayFast.packedGroup 3 0x6e00140008003000d00060cd8000800b060c00040038002000c0168019024a001402e8051007e1bcc026801500e6006a002c1970001000e0f5800300024f0c09b4003800200640f584fd00ce1a44a5e4001808e002c48880470002002c4ee4001803200340118031000a003400c804d2446013c02b806d00020b0c005804703a20024001806b003a03cc13e930f0d1200441da805f25ea004c321864f0176007c18c800f113e02ac01489f4802700640068023000200240269223009e01a4161800b008e4c3c15587830042009405680710256135c0d2400d808e005c006801303d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27922 : (runProg 6 (evenMask 217) (s27922,get4 s27922 0) p27922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s27922 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7519 u47 47),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R Z4893 u78 78) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2052,(R (R Z5544 u93 93) u106 106),Z2052,Z2052⟩,⟨Z2882,Z6666,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4254 u27 27) u91 91),(R (R Z7758 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1299,(R (R Z5182 u86 86) u127 127),Z1299,Z1299⟩,⟨Z2242,(R Z5770 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R (R Z6847 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4520,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1643 96),(R (R Z5321 u27 27) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2506 u128 128),Z6050,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3418,Z7076,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4789 u78 78) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5443 u27 27) u91 91),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2724 53),Z6350,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3686,(R (R Z7319 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,Z7567,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z5074 u86 86) u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2072,(R Z5575 u93 93),Z2072,Z2072⟩,⟨(R u57 Z2917 57),(R Z6702 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z248,Z4308,(R (R Z7817 u64 64) u128 128),Z248⟩,⟨Z1330,(R (R Z5207 u87 87) u127 127),Z1330,Z1330⟩,⟨Z2275,(R Z5813 u127 127),Z2275,Z2275⟩,⟨(R Z3099 u128 128),Z6904,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4600,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1734,Z5354,Z1734,Z1734⟩,⟨Z2608,Z6140,Z2608,Z2608⟩,⟨Z3491,Z7135,Z3491,Z3491⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z1952,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1952,Z1952⟩,⟨(R u117 Z2744 117),Z6422,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,(R (R Z7392 u46 46) u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4026 u78 78),(R Z7640 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1097,Z1097⟩,⟨Z2151,(R Z5692 u127 127),Z2151,Z2151⟩,⟨(R u121 Z2937 121),(R Z6745 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,(R (R Z4362 u27 27) u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),Z334⟩,⟨(R u96 Z1432 96),(R Z5247 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2388,Z5864,Z2388,Z2388⟩,⟨(R Z3205 u128 128),Z6976,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4688,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1802,(R Z5378 u106 106),Z1802,Z1802⟩,⟨Z2663,Z6214,Z2663,Z2663⟩,⟨Z3563,Z7173,Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4842 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1974,(R (R Z5494 u27 27) u91 91),Z1974,Z1974⟩,⟨(R u53 Z2761 53),Z6486,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3778,(R Z7431 u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4132 u27 27) u86 86) u91 91),(R (R Z7687 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z5114 u86 86) u93 93) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2221,Z5723,Z2221,Z2221⟩,⟨(R u57 Z2953 57),Z6791,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4396 u93 93),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1507,(R Z5283 u87 87),Z1507,Z1507⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5986,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3352,(R (R Z7036 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u45 Z619 45),(R (R Z4757 u78 78) u86 86),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u4 Z1837 4),Z5413,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2694,Z6286,Z2694,Z2694⟩,⟨Z3613,(R Z7269 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4863 u78 78) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2024,(R (R Z5522 u93 93) u106 106),Z2024,Z2024⟩,⟨(R u53 Z2819 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3823,(R Z7476 u47 47),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R Z7527 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4898 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2058,(R (R Z5549 u93 93) u106 106),Z2058,Z2058⟩,⟨Z2895,(R Z6673 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z187 1),(R Z4260 u93 93),(R (R Z7768 u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1310,(R Z5188 u86 86),Z1310,Z1310⟩,⟨Z2248,(R (R Z5778 u106 106) u127 127),Z2248,Z2248⟩,⟨Z3052,(R Z6866 u47 47),Z3052,Z3052⟩⟩,⟨⟨Z440,Z4547,Z440,Z440⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5326 u27 27) u91 91) u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6082,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R (R Z7081 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4795 u78 78),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u117 Z1907 117),(R (R Z5450 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6364,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,Z7332,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3985 u78 78),(R Z7585 u47 47),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5079 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2078,(R (R Z5583 u93 93) u127 127),Z2078,Z2078⟩,⟨(R u57 Z2922 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z254,(R (R (R Z4314 u27 27) u91 91) u93 93),(R (R (R Z7831 u47 47) u64 64) u128 128),Z254⟩,⟨Z1337,(R (R (R Z5215 u27 27) u87 87) u91 91),Z1337,Z1337⟩,⟨Z2287,(R Z5842 u127 127),Z2287,Z2287⟩,⟨(R Z3103 u128 128),(R Z6929 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z532 79),Z4611,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1760 u106 106),Z5360,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,(R Z6153 u46 46),Z2613,Z2613⟩,⟨Z3527,(R Z7154 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z771,(R (R Z4814 u78 78) u93 93),Z771,Z771⟩,⟨Z1959,(R (R Z5475 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u117 Z2749 117),(R Z6440 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,Z7400,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4035 u78 78),(R Z7649 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R (R (R Z5099 u27 27) u86 86) u91 91),Z1102,Z1102⟩,⟨(R Z2161 u46 46),(R Z5697 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2941 121),Z6752,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4367 u27 27) u91 91) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1438 96),(R (R Z5258 u87 87) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5868 u127 127),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3209,Z6985,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z581 68),Z4713,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,Z5384,Z1815,Z1815⟩,⟨Z2668,Z6226,Z2668,Z2668⟩,⟨Z3570,Z7191,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4849 u78 78) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1984,(R (R (R Z5498 u27 27) u91 91) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2781 117),Z6506,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3784,(R Z7440 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4149 u86 86) u106 106),(R Z7715 u47 47),(R u68 Z164 68)⟩,⟨Z1235,(R Z5146 u86 86),Z1235,Z1235⟩,⟨Z2225,Z5741,Z2225,Z2225⟩,⟨(R u121 Z2973 121),(R Z6803 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4407 u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1517,(R Z5305 u87 87),Z1517,Z1517⟩,⟨Z2482,Z6006,Z2482,Z2482⟩,⟨Z3359,(R (R Z7052 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z655,(R (R Z4764 u78 78) u86 86),Z655,Z655⟩,⟨(R u68 Z1853 68),(R Z5417 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2703,Z6302,Z2703,Z2703⟩,⟨Z3642,(R (R Z7286 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z917,(R (R (R Z4867 u78 78) u106 106) u127 127),Z917,Z917⟩,⟨Z2028,(R Z5528 u93 93),Z2028,Z2028⟩,⟨(R u117 Z2833 117),Z6622,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3829,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R Z7542 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z4902 u78 78) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2062,(R Z5555 u93 93),Z2062,Z2062⟩,⟨(R Z2906 u128 128),Z6682,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4274 u106 106),Z7803,(R u65 Z208 65)⟩,⟨Z1316,(R (R (R Z5193 u27 27) u87 87) u91 91),Z1316,Z1316⟩,⟨Z2259,(R (R Z5785 u106 106) u127 127),Z2259,Z2259⟩,⟨(R Z3074 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z462,(R Z4567 u106 106),Z462,Z462⟩,⟨(R u65 Z1692 65),(R Z5331 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6094,Z2576,Z2576⟩,⟨Z3451,(R Z7104 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R (R (R Z4799 u27 27) u78 78) u91 91) u93 93),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨Z1924,(R (R Z5455 u27 27) u91 91),Z1924,Z1924⟩,⟨(R (R u53 Z2736 53) u61 61),Z6382,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3713,Z7346,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7609 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R Z5085 u86 86),Z1079,Z1079⟩,⟨Z2082,Z5660,Z2082,Z2082⟩,⟨(R (R u57 Z2929 57) u61 61),Z6732,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1394,(R (R (R Z5220 u27 27) u87 87) u91 91),Z1394,Z1394⟩,⟨(R Z2292 u106 106),Z5854,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6941,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4674,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1764 u106 106),Z5368,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z6162,Z2639,Z2639⟩,⟨Z3534,(R (R Z7162 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4819 u78 78) u93 93),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1965,(R (R Z5479 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2753,Z6450,Z2753,Z2753⟩,⟨Z3756,(R (R Z7410 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4044 u78 78),(R (R Z7672 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R Z1151 u31 31),(R (R Z5104 u86 86) u93 93),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2210 u47 47),(R Z5707 u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2945 121),Z6767,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4376 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5266 u87 87),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u79 Z2434 79),Z5954,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z7015 u64 64) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4720 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1822 4),Z5397,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z6250,Z2677,Z2677⟩,⟨Z3585,(R (R Z7214 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z849 65),(R Z4854 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2005,(R (R (R Z5502 u27 27) u91 91) u127 127),Z2005,Z2005⟩,⟨(R u117 Z2787 117),(R Z6522 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3799,(R Z7450 u47 47),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4184 u86 86),(R (R Z7726 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u57 Z1253 57),(R (R Z5154 u86 86) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2233,(R Z5749 u127 127),Z2233,Z2233⟩,⟨(R u121 Z2979 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4416 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1539 96),(R (R Z5311 u87 87) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2491,(R Z6018 u47 47),Z2491,Z2491⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R (R (R Z4769 u27 27) u78 78) u87 87) u91 91),Z663,Z663⟩,⟨(R u68 Z1860 68),(R (R (R Z5422 u27 27) u91 91) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2713,Z6326,Z2713,Z2713⟩,⟨Z3651,(R (R Z7292 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z4875 u78 78) u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2033,(R (R Z5532 u93 93) u106 106),Z2033,Z2033⟩,⟨Z2859,Z6634,Z2859,Z2859⟩,⟨Z3837,(R Z7498 u47 47),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7554 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z5061 u86 86) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2067,(R Z5568 u93 93),Z2067,Z2067⟩,⟨(R Z2910 u128 128),(R Z6694 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z4297,(R (R Z7807 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1325,(R Z5199 u87 87),Z1325,Z1325⟩,⟨Z2267,(R Z5806 u127 127),Z2267,Z2267⟩,⟨Z3088,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z490 u106 106),(R Z4584 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1706,(R Z5337 u93 93),Z1706,Z1706⟩,⟨Z2585,Z6110,Z2585,Z2585⟩,⟨Z3469,(R Z7125 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1946 u46 46),(R (R Z5461 u27 27) u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2740 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,(R Z7358 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4008 u78 78),(R (R Z7627 u46 46) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R (R Z5090 u27 27) u86 86) u91 91),Z1088,Z1088⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5675,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2933 121),Z6738,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4352 u27 27) u91 91),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R Z1418 u27 27),(R (R Z5226 u87 87) u93 93),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z5859 u127 127),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z6956 u47 47),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z560 4),Z4680,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1788,(R Z5373 u106 106),Z1788,Z1788⟩,⟨Z2658,Z6174,Z2658,Z2658⟩,⟨Z3547,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4824 u78 78) u93 93),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1970,(R (R Z5490 u27 27) u91 91),Z1970,Z1970⟩,⟨(R u53 Z2757 53),(R Z6478 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3762,(R (R Z7422 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4126 u86 86),(R (R Z7681 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1192,(R (R Z5109 u86 86) u93 93),Z1192,Z1192⟩,⟨Z2216,Z5719,Z2216,Z2216⟩,⟨(R u57 Z2949 57),Z6781,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4381 u93 93) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5274 u87 87) u106 106),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨Z3333,(R (R Z7030 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z599,(R (R Z4752 u78 78) u86 86),Z599,Z599⟩,⟨(R u4 Z1831 4),Z5406,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2690,Z6274,Z2690,Z2690⟩,⟨Z3593,(R (R Z7237 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z882,(R (R Z4858 u78 78) u127 127),Z882,Z882⟩,⟨Z2011,(R (R Z5506 u27 27) u91 91),Z2011,Z2011⟩,⟨(R u53 Z2809 53),Z6550,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3805,(R Z7465 u47 47),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4196 u27 27) u87 87) u91 91),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),(R (R Z5164 u86 86) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,(R Z5757 u106 106),Z2238,Z2238⟩,⟨(R u57 Z3001 57),Z6840,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4474 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z5316 u27 27) u91 91),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2502,(R (R Z6026 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3388,Z7068,Z3388,Z3388⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4782 u78 78) u87 87),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1871,(R (R (R Z5427 u27 27) u91 91) u93 93),Z1871,Z1871⟩,⟨Z2717,(R Z6340 u47 47),Z2717,Z2717⟩,⟨Z3677,(R Z7304 u47 47),Z3677,Z3677⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z4888 u78 78) u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2040,(R Z5539 u93 93),Z2040,Z2040⟩,⟨Z2871,(R (R Z6652 u64 64) u128 128),Z2871,Z2871⟩,⟨Z3858,(R Z7509 u47 47),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,Z7520,(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4894 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2053,(R (R Z5545 u93 93) u106 106),Z2053,Z2053⟩,⟨(R Z2883 u64 64),(R (R Z6669 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4256 u27 27) u91 91),(R (R Z7762 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1300,(R Z5183 u86 86),Z1300,Z1300⟩,⟨Z2243,(R Z5772 u106 106),Z2243,Z2243⟩,⟨(R u121 Z3027 121),Z6857,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4541,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1644 96),(R (R Z5322 u27 27) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6054,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R Z7078 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4792 u78 78),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2725 53),Z6354,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,Z7321,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7575 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z5076 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2073,(R (R Z5576 u93 93) u127 127),Z2073,Z2073⟩,⟨(R u57 Z2918 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z249,(R Z4309 u127 127),(R (R Z7822 u64 64) u128 128),Z249⟩,⟨Z1331,(R (R (R (R Z5208 u27 27) u87 87) u91 91) u93 93),Z1331,Z1331⟩,⟨Z2276,(R Z5815 u127 127),Z2276,Z2276⟩,⟨(R Z3100 u128 128),Z6910,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4604,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1735,Z5356,Z1735,Z1735⟩,⟨Z2609,Z6142,Z2609,Z2609⟩,⟨Z3501,(R (R Z7136 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z1954,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1954,Z1954⟩,⟨(R u117 Z2745 117),Z6426,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4028 u78 78),Z7641,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1098,Z1098⟩,⟨(R Z2157 u46 46),Z5693,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),Z6746,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4364 u27 27) u91 91),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1433 96),(R Z5249 u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5865 u127 127),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3206 u128 128),Z6977,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4696,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1808,(R Z5379 u106 106),Z1808,Z1808⟩,⟨Z2665,(R Z6218 u46 46),Z2665,Z2665⟩,⟨Z3566,Z7176,Z3566,Z3566⟩⟩,⟨⟨(R u96 Z803 96),(R Z4845 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1975,(R (R Z5495 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u53 Z2762 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3780,(R (R Z7433 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4134 u86 86) u93 93),(R Z7693 u46 46),(R u68 Z161 68)⟩,⟨(R u96 Z1226 96),(R Z5129 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,(R Z5724 u127 127),Z2222,Z2222⟩,⟨(R u57 Z2954 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4398 u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1508,(R (R Z5284 u87 87) u127 127),Z1508,Z1508⟩,⟨(R (R Z2479 u47 47) u64 64),Z5990,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u4 Z1838 4),(R Z5414 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,(R (R Z6290 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3620,(R Z7274 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z914,(R (R Z4864 u78 78) u106 106),Z914,Z914⟩,⟨Z2025,(R Z5523 u93 93),Z2025,Z2025⟩,⟨(R u53 Z2820 53),Z6602,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3826,(R (R Z7478 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R Z7528 u47 47),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z4899 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2059,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2059,Z2059⟩,⟨Z2897,(R Z6674 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z202 65),Z4266,(R Z7799 u46 46),(R u65 Z202 65)⟩,⟨Z1311,(R (R Z5189 u86 86) u127 127),Z1311,Z1311⟩,⟨Z2254,(R Z5779 u106 106),Z2254,Z2254⟩,⟨Z3062,(R (R Z6868 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨Z453,Z4548,Z453,Z453⟩,⟨Z1659,(R Z5328 u93 93),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6086 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7085,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z738 79),(R Z4796 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u117 Z1909 117),(R (R Z5452 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z6372,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3708,(R Z7340 u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u78 78),Z7586,(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R Z5081 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2079,(R (R Z5585 u93 93) u127 127),Z2079,Z2079⟩,⟨(R u57 Z2926 57),Z6716,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z258,(R (R (R Z4316 u27 27) u91 91) u93 93),(R (R Z7832 u64 64) u128 128),Z258⟩,⟨Z1338,(R (R (R Z5216 u27 27) u87 87) u91 91),Z1338,Z1338⟩,⟨(R Z2289 u106 106),(R Z5846 u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4612,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1761,(R Z5362 u127 127),Z1761,Z1761⟩,⟨Z2623,(R Z6154 u46 46),Z2623,Z2623⟩,⟨Z3530,(R Z7155 u47 47),Z3530,Z3530⟩⟩,⟨⟨Z773,(R (R Z4815 u78 78) u93 93),Z773,Z773⟩,⟨Z1961,(R (R Z5476 u27 27) u91 91),Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,Z7401,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4038 u78 78),(R (R Z7651 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1130,Z1130⟩,⟨(R Z2162 u46 46),(R Z5701 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6761 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4368 u27 27) u91 91) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1439 96),(R Z5259 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5869,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6991 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4715,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1816,Z5387,Z1816,Z1816⟩,⟨Z2670,(R (R Z6230 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3581,Z7197,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z840 65),(R Z4850 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1998 u47 47),(R (R Z5499 u27 27) u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2782 117),Z6510,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3787,(R Z7441 u47 47),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4150 u86 86) u106 106),(R Z7720 u47 47),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),(R (R Z5148 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z5744,Z2226,Z2226⟩,⟨(R u121 Z2974 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z387,(R Z4408 u93 93),Z387,Z387⟩,⟨Z1518,(R (R Z5306 u87 87) u127 127),Z1518,Z1518⟩,⟨Z2484,Z6010,Z2484,Z2484⟩,⟨Z3373,Z7053,Z3373,Z3373⟩⟩,⟨⟨Z657,(R (R Z4765 u78 78) u86 86),Z657,Z657⟩,⟨(R u68 Z1854 68),(R (R (R Z5419 u27 27) u91 91) u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2704,Z6306,Z2704,Z2704⟩,⟨Z3644,(R (R Z7287 u46 46) u47 47),Z3644,Z3644⟩⟩,⟨⟨Z924,(R Z4870 u78 78),Z924,Z924⟩,⟨Z2029,(R Z5529 u93 93),Z2029,Z2029⟩,⟨(R u117 Z2835 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3830,(R Z7486 u47 47),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7543 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z4903 u78 78) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2064,(R Z5556 u93 93),Z2064,Z2064⟩,⟨(R Z2907 u128 128),(R (R Z6685 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z4290,(R Z7804 u46 46),(R u65 Z212 65)⟩,⟨Z1317,(R (R Z5194 u87 87) u93 93),Z1317,Z1317⟩,⟨Z2261,(R Z5786 u106 106),Z2261,Z2261⟩,⟨(R Z3075 u64 64),(R (R Z6878 u46 46) u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z464,(R Z4570 u106 106),Z464,Z464⟩,⟨(R u65 Z1694 65),(R Z5333 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R (R Z6098 u64 64) u128 128),Z2579,Z2579⟩,⟨Z3454,(R (R Z7106 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z1931,(R (R Z5457 u27 27) u91 91),Z1931,Z1931⟩,⟨(R u117 Z2737 117),(R Z6386 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3715,(R Z7349 u46 46),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3994 u78 78) u93 93),(R Z7615 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R Z5086 u86 86),Z1082,Z1082⟩,⟨Z2083,(R Z5663 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z6733,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4344 u27 27) u91 91),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1409,(R (R (R (R Z5221 u27 27) u87 87) u91 91) u127 127),Z1409,Z1409⟩,⟨Z2293,Z5855,Z2293,Z2293⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6942 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4676,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1765,Z5369,Z1765,Z1765⟩,⟨Z2645,(R (R Z6166 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3540,(R Z7164 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4820 u78 78) u93 93),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1966,(R (R (R Z5480 u27 27) u91 91) u127 127),Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6454,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3758,Z7412,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4045 u78 78) u127 127),(R Z7674 u46 46),(R u4 Z146 4)⟩,⟨Z1182,(R (R (R Z5105 u86 86) u93 93) u106 106),Z1182,Z1182⟩,⟨(R Z2212 u47 47),(R Z5708 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,Z6769,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),(R Z4377 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5267 u87 87) u127 127),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u79 Z2436 79),Z5957,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z7021 u64 64) u128 128),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4729 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1825 4),Z5399,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,Z6254,Z2681,Z2681⟩,⟨Z3586,Z7230,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z851 65),(R Z4855 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2008,(R (R Z5503 u27 27) u91 91),Z2008,Z2008⟩,⟨Z2806,Z6526,Z2806,Z2806⟩,⟨Z3800,Z7451,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4186 u86 86) u127 127),(R (R Z7727 u46 46) u47 47),(R u68 Z169 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,(R Z5751 u127 127),Z2235,Z2235⟩,⟨(R u121 Z2981 121),(R Z6835 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4417 u93 93) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R Z5312 u87 87) u127 127),(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨Z2493,(R Z6020 u47 47),Z2493,Z2493⟩,⟨Z3384,(R Z7064 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z664,(R (R Z4773 u78 78) u87 87),Z664,Z664⟩,⟨(R u68 Z1862 68),(R (R (R Z5424 u27 27) u91 91) u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2714,Z6330,Z2714,Z2714⟩,⟨Z3671,Z7295,Z3671,Z3671⟩⟩,⟨⟨(R Z966 u87 87),(R Z4883 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2036,(R Z5533 u93 93),Z2036,Z2036⟩,⟨Z2865,(R Z6642 u47 47),Z2865,Z2865⟩,⟨Z3839,(R (R Z7500 u64 64) u128 128),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R (R Z7556 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2068,(R Z5570 u93 93),Z2068,Z2068⟩,⟨(R Z2911 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z4298,Z7810,(R u65 Z219 65)⟩,⟨Z1326,(R Z5204 u87 87),Z1326,Z1326⟩,⟨Z2268,Z5808,Z2268,Z2268⟩,⟨Z3092,(R (R Z6883 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4586 u106 106) u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1712,(R Z5338 u93 93),Z1712,Z1712⟩,⟨Z2602,Z6114,Z2602,Z2602⟩,⟨Z3470,(R (R Z7127 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R Z1948 u46 46),(R (R Z5462 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2741 117),Z6402,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3721,(R (R Z7361 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4009 u78 78) u106 106),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1090,Z1090⟩,⟨(R u121 Z2123 121),Z5677,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z6740,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z304,(R (R Z4354 u27 27) u91 91),(R (R Z7848 u64 64) u128 128),Z304⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5231 u87 87) u93 93),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5860,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z6958 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4682,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1789,(R Z5375 u106 106),Z1789,Z1789⟩,⟨Z2659,Z6190,Z2659,Z2659⟩,⟨Z3548,(R Z7170 u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1971,(R (R Z5491 u27 27) u91 91),Z1971,Z1971⟩,⟨(R u53 Z2758 53),(R Z6480 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3763,Z7428,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4128 u86 86),(R (R Z7682 u46 46) u47 47),(R u4 Z154 4)⟩,⟨Z1195,(R (R Z5111 u86 86) u93 93),Z1195,Z1195⟩,⟨Z2217,Z5720,Z2217,Z2217⟩,⟨(R u57 Z2950 57),Z6783,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4382 u93 93) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1500,(R (R Z5275 u87 87) u106 106),Z1500,Z1500⟩,⟨Z2472,Z5970,Z2472,Z2472⟩,⟨Z3337,(R (R Z7031 u46 46) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z606 45),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u4 Z1833 4),(R Z5407 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2691,(R Z6278 u46 46),Z2691,Z2691⟩,⟨Z3594,(R Z7245 u47 47),Z3594,Z3594⟩⟩,⟨⟨Z885,(R (R Z4859 u78 78) u106 106),Z885,Z885⟩,⟨Z2012,(R (R (R Z5507 u27 27) u91 91) u127 127),Z2012,Z2012⟩,⟨(R u53 Z2810 53),(R Z6554 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3806,(R (R Z7467 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4197 u87 87) u93 93),Z7746,(R u68 Z173 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5177 u86 86) u127 127),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2239,(R Z5758 u106 106),Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R Z6844 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4494,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2503 u128 128),(R (R Z6028 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3390,Z7070,Z3390,Z3390⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4784 u27 27) u78 78) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u53 Z1874 53),(R (R (R Z5428 u27 27) u91 91) u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2718,Z6342,Z2718,Z2718⟩,⟨Z3682,(R (R Z7306 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨Z970,(R Z4889 u78 78),Z970,Z970⟩,⟨Z2042,(R Z5540 u93 93),Z2042,Z2042⟩,⟨Z2878,Z6654,Z2878,Z2878⟩,⟨Z3859,Z7510,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R (R Z7521 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R Z4895 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2055,(R (R Z5547 u93 93) u106 106),Z2055,Z2055⟩,⟨Z2891,(R (R Z6670 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z182 1),(R Z4257 u93 93),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1302,(R Z5184 u86 86),Z1302,Z1302⟩,⟨Z2245,(R Z5774 u106 106),Z2245,Z2245⟩,⟨(R u121 Z3028 121),(R Z6860 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4543,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1646 96),(R (R Z5323 u27 27) u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6074,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R Z7079 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z735 79),(R Z4793 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u117 Z1900 117),(R (R Z5445 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),Z6358,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3691,(R Z7329 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3895 u78 78),Z7576,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z5077 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2076,(R Z5579 u93 93),Z2076,Z2076⟩,⟨(R u57 Z2920 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z250,(R Z4311 u127 127),(R Z7824 u47 47),Z250⟩,⟨Z1335,(R (R (R (R Z5212 u27 27) u87 87) u91 91) u106 106),Z1335,Z1335⟩,⟨Z2278,(R Z5816 u127 127),Z2278,Z2278⟩,⟨(R Z3101 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z523,Z4608,Z523,Z523⟩,⟨Z1736,Z5357,Z1736,Z1736⟩,⟨Z2610,Z6146,Z2610,Z2610⟩,⟨Z3503,(R Z7149 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1955,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1955,Z1955⟩,⟨(R u117 Z2747 117),Z6430,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u78 78),(R (R Z7642 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1100,Z1100⟩,⟨(R Z2158 u46 46),Z5695,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2939 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4365 u27 27) u91 91) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1435,(R Z5256 u87 87),Z1435,Z1435⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5866,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3207 u128 128),(R Z6978 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4702,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1813,(R Z5380 u106 106),Z1813,Z1813⟩,⟨Z2666,(R Z6220 u46 46),Z2666,Z2666⟩,⟨Z3568,Z7177,Z3568,Z3568⟩⟩,⟨⟨(R u96 Z804 96),(R Z4846 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1976,(R (R Z5496 u27 27) u91 91),Z1976,Z1976⟩,⟨(R u53 Z2763 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3782,Z7434,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4142 u86 86),(R (R Z7696 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u96 Z1228 96),(R Z5135 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2223,Z5738,Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z6796,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4400 u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1509,(R Z5300 u87 87),Z1509,Z1509⟩,⟨(R (R Z2480 u46 46) u64 64),Z6000,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3355,Z7042,Z3355,Z3355⟩⟩,⟨⟨Z653,(R (R Z4762 u78 78) u86 86),Z653,Z653⟩,⟨(R u68 Z1848 68),Z5415,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,Z6294,Z2698,Z2698⟩,⟨Z3637,(R Z7275 u47 47),Z3637,Z3637⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4865 u78 78) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2026,(R Z5525 u93 93),Z2026,Z2026⟩,⟨(R u53 Z2821 53),Z6606,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3827,(R (R Z7482 u64 64) u128 128),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,Z7529,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R Z4900 u78 78) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2060,(R Z5552 u93 93),Z2060,Z2060⟩,⟨Z2901,(R Z6677 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z206 65),Z4270,(R Z7800 u47 47),(R u65 Z206 65)⟩,⟨Z1313,(R (R Z5191 u86 86) u127 127),Z1313,Z1313⟩,⟨Z2256,(R (R Z5782 u106 106) u127 127),Z2256,Z2256⟩,⟨Z3072,(R Z6871 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z459,(R Z4555 u106 106),Z459,Z459⟩,⟨(R u1 Z1663 1),(R Z5329 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6090 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R (R Z7094 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z4797 u78 78),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u117 Z1913 117),(R (R (R Z5453 u27 27) u91 91) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6374,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,(R (R Z7342 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3988 u78 78),(R (R Z7587 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z5082 u86 86),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2080,(R (R Z5586 u93 93) u127 127),Z2080,Z2080⟩,⟨(R u57 Z2927 57),Z6719,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4322 u27 27) u91 91),(R Z7834 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨Z1339,(R (R (R Z5218 u27 27) u87 87) u91 91),Z1339,Z1339⟩,⟨(R Z2290 u106 106),(R Z5849 u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6934,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z4615,Z546,Z546⟩,⟨(R Z1762 u106 106),(R Z5363 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,(R Z6158 u47 47),Z2634,Z2634⟩,⟨Z3531,(R (R Z7157 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4816 u78 78) u93 93) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1963,(R (R Z5477 u27 27) u91 91),Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,Z7403,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4039 u78 78),(R (R Z7666 u64 64) u128 128),(R u4 Z143 4)⟩,⟨Z1132,(R (R (R (R Z5101 u27 27) u86 86) u91 91) u127 127),Z1132,Z1132⟩,⟨Z2189,(R Z5704 u127 127),Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4374 u93 93),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1444 u91 91),(R Z5264 u87 87),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5871 u127 127),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z7000 u64 64) u128 128),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4717 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1817,Z5388,Z1817,Z1817⟩,⟨Z2671,(R (R Z6232 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3582,(R Z7199 u47 47),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z843 65),(R Z4852 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2001 u47 47),(R (R Z5500 u27 27) u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2784 117),Z6514,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3789,(R (R Z7443 u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4166 u86 86),(R (R Z7722 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u57 Z1244 57),(R (R Z5150 u86 86) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,(R Z5746 u127 127),Z2230,Z2230⟩,⟨(R u121 Z2976 121),Z6823,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4412 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1519,(R Z5308 u87 87),Z1519,Z1519⟩,⟨Z2485,(R Z6014 u46 46),Z2485,Z2485⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩,⟨⟨Z658,(R (R Z4766 u78 78) u86 86),Z658,Z658⟩,⟨(R u68 Z1857 68),(R (R (R Z5420 u27 27) u91 91) u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2709,Z6310,Z2709,Z2709⟩,⟨Z3647,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R Z938 u27 27),(R Z4873 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2030,(R Z5530 u93 93),Z2030,Z2030⟩,⟨(R u117 Z2844 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3833,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R (R Z7545 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z5057 u86 86) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2065,(R (R Z5558 u93 93) u127 127),Z2065,Z2065⟩,⟨Z2908,(R (R Z6686 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z213 65),Z4291,(R Z7805 u47 47),(R u65 Z213 65)⟩,⟨Z1319,(R Z5197 u87 87),Z1319,Z1319⟩,⟨Z2264,(R (R Z5787 u106 106) u127 127),Z2264,Z2264⟩,⟨(R Z3078 u64 64),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4579 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1698 65),(R Z5334 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R (R Z6100 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3456,(R (R Z7117 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1937,(R (R Z5458 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6394,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3716,(R Z7350 u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3996 u78 78) u93 93),(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1084,(R (R Z5087 u86 86) u127 127),Z1084,Z1084⟩,⟨(R u57 Z2086 57),(R Z5669 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),Z6734,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z281,(R (R Z4346 u27 27) u91 91),(R (R Z7842 u64 64) u128 128),Z281⟩,⟨Z1410,(R (R Z5224 u87 87) u93 93),Z1410,Z1410⟩,⟨(R Z2294 u106 106),(R Z5856 u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6943 u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4678,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1782,Z5370,Z1782,Z1782⟩,⟨Z2646,(R (R Z6168 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3545,(R (R Z7166 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4822 u78 78) u93 93),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1968,(R (R Z5488 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z6456,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3759,Z7418,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4047 u78 78) u127 127),(R Z7675 u47 47),(R u4 Z147 4)⟩,⟨Z1186,(R (R Z5106 u86 86) u93 93),Z1186,Z1186⟩,⟨Z2213,(R Z5714 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2947 57),(R Z6775 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4379 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5268 u87 87) u106 106),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u79 Z2445 79),Z5958,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3319,(R (R Z7026 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z592 68),(R Z4730 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1827 4),(R Z5402 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2683,Z6266,Z2683,Z2683⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩,⟨⟨Z859,(R Z4856 u78 78),Z859,Z859⟩,⟨Z2009,(R (R Z5504 u27 27) u91 91),Z2009,Z2009⟩,⟨(R u53 Z2807 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3801,(R (R Z7452 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4188 u86 86) u127 127),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1256 u27 27),(R Z5162 u86 86),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2236,(R Z5752 u127 127),Z2236,Z2236⟩,⟨Z2999,(R Z6836 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4419 u93 93) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R (R Z5313 u27 27) u91 91) u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2495,Z6022,Z2495,Z2495⟩,⟨Z3385,(R Z7065 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z666,(R (R (R Z4774 u78 78) u87 87) u106 106),Z666,Z666⟩,⟨(R u68 Z1863 68),(R (R (R Z5425 u27 27) u91 91) u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,(R Z6334 u46 46),Z2715,Z2715⟩,⟨Z3674,Z7297,Z3674,Z3674⟩⟩,⟨⟨(R Z967 u91 91),(R Z4885 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2038,(R Z5536 u93 93),Z2038,Z2038⟩,⟨Z2866,Z6646,Z2866,Z2866⟩,⟨Z3840,Z7501,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5072 u86 86) u87 87) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2070,(R (R Z5571 u93 93) u127 127),Z2070,Z2070⟩,⟨(R u57 Z2914 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z225,Z4299,(R (R Z7811 u64 64) u128 128),Z225⟩,⟨Z1328,(R Z5205 u87 87),Z1328,Z1328⟩,⟨Z2273,(R Z5810 u127 127),Z2273,Z2273⟩,⟨Z3094,(R Z6898 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4595,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1726,(R (R Z5339 u93 93) u127 127),Z1726,Z1726⟩,⟨Z2606,Z6126,Z2606,Z2606⟩,⟨Z3471,Z7131,Z3471,Z3471⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R Z1949 u46 46),(R (R (R Z5463 u27 27) u91 91) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2742 117),Z6406,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,(R (R Z7387 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4012 u78 78) u106 106),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1092,(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),Z1092,Z1092⟩,⟨(R u121 Z2125 121),Z5678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z6742,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4358 u27 27) u91 91),(R (R Z7849 u46 46) u47 47),(R u79 Z316 79)⟩,⟨(R Z1420 u32 32),(R (R Z5233 u87 87) u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z5861 u127 127),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3203,Z6964,Z3203,Z3203⟩⟩,⟨⟨(R u4 Z563 4),Z4683,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1790,(R Z5376 u106 106),Z1790,Z1790⟩,⟨Z2660,Z6206,Z2660,Z2660⟩,⟨Z3550,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4838 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1972,(R (R Z5492 u27 27) u91 91),Z1972,Z1972⟩,⟨(R u53 Z2759 53),(R Z6482 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3775,Z7429,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4129 u27 27) u86 86) u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1203 u32 32),(R (R Z5112 u86 86) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,Z5721,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z6787,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4384 u93 93) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1505,(R (R (R Z5276 u87 87) u106 106) u127 127),Z1505,Z1505⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5974,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u45 Z609 45),(R (R (R Z4754 u78 78) u86 86) u93 93),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u4 Z1834 4),Z5410,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2692,(R Z6282 u47 47),Z2692,Z2692⟩,⟨Z3595,(R Z7253 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z905,(R (R Z4861 u78 78) u106 106),Z905,Z905⟩,⟨Z2014,(R (R (R Z5508 u27 27) u91 91) u127 127),Z2014,Z2014⟩,⟨(R u53 Z2817 53),Z6562,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3808,Z7468,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4220 u87 87),(R (R Z7747 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1288,(R Z5179 u86 86),Z1288,Z1288⟩,⟨Z2240,(R (R Z5760 u106 106) u127 127),Z2240,Z2240⟩,⟨(R u57 Z3010 57),(R Z6845 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4506,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5318 u27 27) u91 91),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2504 u128 128),Z6030,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3413,Z7071,Z3413,Z3413⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4785 u78 78) u93 93),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R (R Z5429 u27 27) u91 91) u93 93),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2721 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3683,Z7310,Z3683,Z3683⟩⟩,⟨⟨(R u4 Z973 4),(R Z4890 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2044,(R (R Z5541 u93 93) u127 127),Z2044,Z2044⟩,⟨(R Z2880 u64 64),(R Z6658 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3860,(R (R Z7511 u64 64) u128 128),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3868,Z7523,(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z4897 u78 78) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2056,(R (R Z5548 u93 93) u106 106),Z2056,Z2056⟩,⟨Z2892,(R (R Z6672 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z186 1),(R Z4258 u93 93),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1305,(R (R Z5186 u86 86) u127 127),Z1305,Z1305⟩,⟨Z2247,(R Z5775 u106 106),Z2247,Z2247⟩,⟨(R u121 Z3039 121),(R Z6865 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,Z4546,Z436,Z436⟩,⟨(R u96 Z1649 96),(R (R Z5324 u27 27) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6078,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z7080,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z736 79),(R Z4794 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u117 Z1903 117),(R (R Z5448 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z6362,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R (R Z7331 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3963,(R (R Z7577 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z5078 u86 86) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2077,(R Z5582 u93 93),Z2077,Z2077⟩,⟨(R u57 Z2921 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z251,(R (R (R Z4313 u27 27) u91 91) u93 93),(R (R (R Z7829 u46 46) u64 64) u128 128),Z251⟩,⟨Z1336,(R (R (R Z5213 u27 27) u87 87) u91 91),Z1336,Z1336⟩,⟨Z2285,Z5838,Z2285,Z2285⟩,⟨Z3102,Z6921,Z3102,Z3102⟩⟩,⟨⟨(R u79 Z526 79),Z4609,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1750,Z5359,Z1750,Z1750⟩,⟨Z2611,Z6150,Z2611,Z2611⟩,⟨Z3505,(R (R Z7151 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z758,(R (R (R (R Z4812 u27 27) u78 78) u91 91) u127 127),Z758,Z758⟩,⟨Z1957,(R (R (R (R Z5472 u27 27) u91 91) u106 106) u127 127),Z1957,Z1957⟩,⟨(R u117 Z2748 117),(R Z6438 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,(R (R Z7397 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4033 u78 78),(R Z7648 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R (R Z5098 u27 27) u86 86) u91 91),Z1101,Z1101⟩,⟨(R Z2159 u46 46),Z5696,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2940 121),Z6749,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4366 u27 27) u91 91) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1436,(R (R Z5257 u87 87) u127 127),Z1436,Z1436⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5867 u127 127),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3208 u128 128),(R (R Z6981 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4703,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1814,(R (R Z5381 u106 106) u127 127),Z1814,Z1814⟩,⟨Z2667,(R Z6222 u47 47),Z2667,Z2667⟩,⟨Z3569,(R (R Z7187 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4848 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,(R (R Z5497 u27 27) u91 91),Z1977,Z1977⟩,⟨(R u117 Z2780 117),Z6494,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3783,Z7439,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4146 u86 86),(R Z7709 u47 47),(R u68 Z163 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5137 u86 86) u127 127),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2224,Z5740,Z2224,Z2224⟩,⟨(R u57 Z2956 57),Z6798,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4405 u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1510,(R (R Z5302 u87 87) u127 127),Z1510,Z1510⟩,⟨Z2481,Z6002,Z2481,Z2481⟩,⟨Z3357,(R Z7050 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R Z4763 u78 78) u86 86),Z654,Z654⟩,⟨(R u68 Z1851 68),(R Z5416 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,Z6298,Z2699,Z2699⟩,⟨Z3641,(R (R Z7282 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4866 u78 78) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2027,(R Z5526 u93 93),Z2027,Z2027⟩,⟨(R u53 Z2822 53),(R Z6614 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3828,(R (R Z7483 u46 46) u47 47),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R (R Z7530 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z4901 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2061,(R Z5553 u93 93),Z2061,Z2061⟩,⟨Z2904,(R Z6678 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z207 65),(R Z4273 u106 106),(R (R Z7802 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1315,(R (R Z5192 u86 86) u127 127),Z1315,Z1315⟩,⟨Z2258,(R Z5783 u106 106),Z2258,Z2258⟩,⟨(R Z3073 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z461,(R Z4563 u106 106),Z461,Z461⟩,⟨(R u65 Z1689 65),(R (R Z5330 u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6092 u47 47),Z2560,Z2560⟩,⟨Z3430,Z7096,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4798 u78 78) u127 127),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1919 u109 109),(R (R (R Z5454 u27 27) u91 91) u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),Z6378,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,Z7345,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7596 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,(R Z5084 u86 86),Z1077,Z1077⟩,⟨Z2081,Z5654,Z2081,Z2081⟩,⟨(R u57 Z2928 57),(R Z6727 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4328 u27 27) u91 91),Z7835,(R Z277 u86 86)⟩,⟨Z1340,(R (R (R Z5219 u27 27) u87 87) u91 91),Z1340,Z1340⟩,⟨(R Z2291 u106 106),(R Z5851 u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3158,Z6940,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),Z4663,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1763 u106 106),Z5364,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,(R Z6160 u47 47),Z2635,Z2635⟩,⟨Z3533,(R Z7160 u47 47),Z3533,Z3533⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4817 u78 78) u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1964,(R (R Z5478 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u117 Z2752 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,(R Z7408 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4040 u78 78),(R Z7670 u47 47),(R u4 Z144 4)⟩,⟨Z1135,(R (R Z5103 u86 86) u93 93),Z1135,Z1135⟩,⟨Z2198,(R Z5706 u127 127),Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z6764,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4375 u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1464,(R Z5265 u87 87),Z1464,Z1464⟩,⟨Z2432,(R Z5872 u127 127),Z2432,Z2432⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z7013 u47 47),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4719 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1818,(R Z5389 u127 127),Z1818,Z1818⟩,⟨Z2673,Z6234,Z2673,Z2673⟩,⟨Z3583,(R (R Z7201 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2003 u47 47),(R (R Z5501 u27 27) u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2785 117),(R Z6520 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3795,Z7447,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4182 u86 86),(R Z7724 u47 47),(R u68 Z167 68)⟩,⟨(R u57 Z1245 57),(R (R Z5153 u86 86) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2232,Z5748,Z2232,Z2232⟩,⟨(R u121 Z2977 121),(R Z6826 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4414 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1520,(R (R Z5309 u87 87) u127 127),Z1520,Z1520⟩,⟨Z2489,(R Z6017 u47 47),Z2489,Z2489⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩,⟨⟨Z660,(R (R (R Z4767 u78 78) u86 86) u127 127),Z660,Z660⟩,⟨(R u68 Z1859 68),(R (R (R (R Z5421 u27 27) u91 91) u93 93) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2710,Z6322,Z2710,Z2710⟩,⟨Z3649,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3649,Z3649⟩⟩,⟨⟨(R Z941 u27 27),(R Z4874 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2032,(R (R Z5531 u93 93) u127 127),Z2032,Z2032⟩,⟨(R (R Z2857 u87 87) u127 127),Z6630,(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩,⟨Z3835,(R (R Z7488 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7549 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z5058 u27 27) u86 86) u87 87) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2066,(R Z5566 u93 93),Z2066,Z2066⟩,⟨(R Z2909 u128 128),(R (R Z6688 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4292,Z7806,(R u65 Z214 65)⟩,⟨Z1320,(R (R Z5198 u87 87) u106 106),Z1320,Z1320⟩,⟨Z2266,Z5802,Z2266,Z2266⟩,⟨Z3086,(R Z6881 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4582 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1700 65),(R Z5336 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6106,Z2582,Z2582⟩,⟨Z3458,(R Z7124 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R Z1945 u46 46),(R (R Z5460 u27 27) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2739 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3718,Z7356,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4004 u78 78),(R (R Z7626 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R (R (R Z5088 u27 27) u86 86) u91 91) u93 93),Z1087,Z1087⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z5671 u106 106) u127 127),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2932 121),Z6736,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4350 u27 27) u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5225 u87 87) u93 93) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5858,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6945 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4679,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1787,(R Z5372 u127 127),Z1787,Z1787⟩,⟨Z2649,Z6170,Z2649,Z2649⟩,⟨Z3546,(R (R Z7167 u46 46) u47 47),Z3546,Z3546⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4823 u78 78) u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1969,(R (R Z5489 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u53 Z2756 53),Z6470,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3761,(R Z7420 u47 47),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4048 u78 78) u127 127),(R (R Z7677 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1189,(R (R Z5108 u86 86) u93 93),Z1189,Z1189⟩,⟨(R Z2215 u47 47),(R (R Z5716 u106 106) u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2948 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4380 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1472 u61 61),(R (R Z5273 u87 87) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5962,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3331,(R Z7028 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z595,(R (R (R Z4751 u78 78) u86 86) u87 87),Z595,Z595⟩,⟨(R u4 Z1828 4),Z5404,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2684,Z6270,Z2684,Z2684⟩,⟨Z3591,(R Z7235 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z864,(R Z4857 u78 78),Z864,Z864⟩,⟨Z2010,(R (R (R Z5505 u27 27) u91 91) u127 127),Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3803,(R Z7464 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4194 u27 27) u87 87) u91 91),(R Z7730 u47 47),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),(R Z5163 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R Z5755 u106 106),Z2237,Z2237⟩,⟨(R u57 Z3000 57),(R (R Z6838 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4420 u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5315 u27 27) u91 91),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2498,(R (R Z6025 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3386,(R (R Z7067 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z669,(R (R Z4775 u78 78) u87 87),Z669,Z669⟩,⟨(R u68 Z1864 68),(R (R (R Z5426 u27 27) u91 91) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,(R Z6338 u47 47),Z2716,Z2716⟩,⟨Z3675,Z7301,Z3675,Z3675⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z4887 u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2039,(R Z5538 u93 93),Z2039,Z2039⟩,⟨Z2869,(R (R Z6650 u64 64) u128 128),Z2869,Z2869⟩,⟨Z3854,(R Z7508 u46 46),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5073 u27 27) u86 86) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2071,(R Z5574 u93 93),Z2071,Z2071⟩,⟨(R u57 Z2916 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z228,Z4303,(R (R (R Z7814 u46 46) u64 64) u128 128),Z228⟩,⟨Z1329,(R Z5206 u87 87),Z1329,Z1329⟩,⟨Z2274,Z5812,Z2274,Z2274⟩,⟨Z3098,(R (R Z6900 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4599,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1729,(R Z5353 u106 106),Z1729,Z1729⟩,⟨Z2607,Z6130,Z2607,Z2607⟩,⟨Z3472,(R Z7134 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1950 u46 46),(R (R (R Z5466 u27 27) u91 91) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2743 117),Z6418,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3726,(R (R Z7391 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4016 u78 78),(R Z7639 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1093,Z1093⟩,⟨Z2138,(R Z5679 u127 127),Z2138,Z2138⟩,⟨(R u121 Z2936 121),(R Z6744 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4361 u27 27) u91 91),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z330 u87 87)⟩,⟨(R u96 Z1431 96),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z5862 u127 127),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3204,(R (R Z6970 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z564 4),Z4686,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1799,(R Z5377 u106 106),Z1799,Z1799⟩,⟨Z2661,Z6210,Z2661,Z2661⟩,⟨Z3553,(R (R Z7172 u64 64) u128 128),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z793 79),(R Z4840 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1973,(R (R (R Z5493 u27 27) u91 91) u127 127),Z1973,Z1973⟩,⟨(R u53 Z2760 53),(R Z6484 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3776,(R Z7430 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4130 u27 27) u86 86) u91 91),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),(R (R Z5113 u86 86) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,Z5722,Z2220,Z2220⟩,⟨(R u57 Z2952 57),(R Z6790 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4388 u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1506,(R Z5282 u87 87),Z1506,Z1506⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5978,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3351,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u45 Z618 45),(R (R Z4756 u78 78) u86 86),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u4 Z1836 4),(R Z5411 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,(R Z6284 u47 47),Z2693,Z2693⟩,⟨Z3596,(R (R Z7256 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4862 u78 78) u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2021,(R Z5521 u93 93),Z2021,Z2021⟩,⟨(R u53 Z2818 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3809,(R Z7470 u46 46),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4252 u87 87) u127 127),(R (R Z7753 u64 64) u128 128),Z175⟩,⟨Z1289,(R Z5181 u86 86),Z1289,Z1289⟩,⟨Z2241,(R Z5768 u106 106),Z2241,Z2241⟩,⟨(R u57 Z3011 57),Z6846,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4510 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5320 u27 27) u91 91),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2505 u128 128),Z6046,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3417,Z7072,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z732 79),(R Z4788 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R (R (R Z5430 u27 27) u91 91) u93 93) u127 127),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2722 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,(R Z7317 u47 47),Z3684,Z3684⟩⟩,⟨⟨(R u4 Z976 4),(R Z4891 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2047,(R (R Z5542 u93 93) u106 106),Z2047,Z2047⟩,⟨(R Z2881 u64 64),(R Z6662 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3861,(R Z7518 u46 46),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27922 ok27922)
