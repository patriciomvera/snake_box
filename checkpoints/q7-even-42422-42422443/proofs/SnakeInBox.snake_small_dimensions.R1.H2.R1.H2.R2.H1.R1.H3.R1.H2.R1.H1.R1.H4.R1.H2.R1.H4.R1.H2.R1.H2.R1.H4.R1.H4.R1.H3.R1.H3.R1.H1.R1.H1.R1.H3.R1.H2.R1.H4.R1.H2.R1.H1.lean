import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s38930 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 1153025968949411872) (lf 90117)) (node (lf 88253503491431971867082756) (lf 112159112249420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969645944864) (lf 7896044232040197341236) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134705812644005) (lf 101165405331482) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646737) (lf 3424599) (lf 855787288662622268) (lf 1646737)) (node (lf 11745452171) (lf 94561624227868) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 1144040757645852726) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 855787289937690684) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 112158239719452) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 9372081008709192351820) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 7010483400919983849484) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426366930954) (lf 94567060422700) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 94905178124557991190806554) (lf 963864884297777196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368585) (lf 9372081023002843512934) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529086) (lf 828752501322055700) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1138823) (lf 3244337) (lf 8191201136722760400934) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1026937272199315540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 954862085102796852) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1022420480244023328) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476787339) (lf 3244381) (lf 999903577189777470) (lf 11476787339)) (node (lf 103915728511117) (lf 927837185984806940) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 9371873833230728282170) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1022424880303865918) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 9060139036) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1135023662652096540) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 1135020364117262414) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 8191201122429109239820) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 95666437832750) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124085) (lf 9371756733043346669614) (lf 4094124085) (lf 4094124085)) (node (lf 5704884253) (lf 1022435872064864268) (lf 5704884253) (lf 5704884253)) (node (lf 2105599) (lf 1153024868632461332) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1220741) (lf 3506491) (lf 8560136023695180660784) (lf 1220741)) (node (lf 1035920284480454790) (lf 1135024762163740679) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167501956) (lf 102262634922038) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257865) (lf 1044959919126413348) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3539303) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060967) (lf 1026919677798285340) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 9298185936127558189114) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 124809065988176) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 117653515763719) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 1144040757645852700) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1135023662652145748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 8191075022739054264334) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966595727) (lf 98964972716084) (lf 14966595727) (lf 14966595727)) (node (lf 33538661785629) (lf 9371783754641110941742) (lf 33538661785629) (lf 33538661785629)) (node (lf 17114587343) (lf 1022435872199081998) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 999900282413105174) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598033) (lf 3162439) (lf 104465953325118) (lf 598033)) (node (lf 15637749925) (lf 1135032459483644004) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 1026937269984591926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 140749300326448) (lf 614443) (lf 614443))) (node (node (lf 2214731791) (lf 3408249) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 918836583665713180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513254010252525640) (lf 9298113888429124780108) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958515) (lf 6051198665889813790732) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 139646432673797) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503480342) (lf 837764094731173932) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076770979996205891734) (lf 9298194958719975735382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 8191210130727875624974) (lf 1007707) (lf 1007707))) (node (node (lf 999903581619536014) (lf 138547391594550) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4228309039) (lf 95665565417518) (lf 4228309039) (lf 4228309039)) (node (lf 17181638816) (lf 1022401787874983958) (lf 17181638816) (lf 17181638816)) (node (lf 3162391) (lf 7010609509406131847194) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 7010555471708161441828) (lf 548871)) (node (lf 95119098552483) (lf 112159112495180) (lf 95119098552483) (lf 95119098552483)) (node (lf 175926021586976) (lf 7822338320538517733428) (lf 175926021586976) (lf 175926021586976)) (node (lf 8707908163813707907236) (lf 1022420479841370138) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 1153029269363392572) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 954857684640038940) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 7822338323837052616762) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 1022425979681292348) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570224147) (lf 9059926021) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 963883575726948380) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 8486457150283939741774) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 6494001588452941152268) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 1135001672419213317) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648939) (lf 94566053789740) (lf 103916399648939) (lf 103916399648939)) (node (lf 6376087579) (lf 1022398488668962828) (lf 6376087579) (lf 6376087579)) (node (lf 141304358953183) (lf 828759098391920660) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1335435) (lf 3391797) (lf 1153043561538371622) (lf 1335435)) (node (lf 30239724216359) (lf 1135023663256404052) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904068) (lf 1026919677798596660) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 124805307826208) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3277151) (lf 891820483728162884) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1026916379263352860) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 954865383637680186) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1044959920871243838) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 102263641554972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716799950764785700) (lf 1135024762163740700) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098997070630109332) (lf 1135020364117508174) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549813) (lf 1153029266142167052) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946329101) (lf 1135002771930857477) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504365) (lf 95663551856686) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846086275100) (lf 1022398488803180558) (lf 1567320846086275100) (lf 1567320846086275100)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3408193) (lf 1153029268558086192) (lf 122887)) (node (lf 2751782949) (lf 8926462042) (lf 2751782949) (lf 2751782949)) (node (lf 47834057990211) (lf 963882476215304246) (lf 47834057990211) (lf 47834057990211)) (node (lf 1049465172316979368) (lf 1022425978204897318) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961448974183116652550) (lf 3391851) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 1144013269854748700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 1144016568390189114) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248936113) (lf 1022439175700070488) (lf 17248936113) (lf 17248936113))) (node (node (lf 118207768879251) (lf 6040027143) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 783720899202629676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 9371972926716181774420) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 1153018271159943182) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966546583) (lf 98964972961844) (lf 14966546583) (lf 14966546583)) (node (lf 103916399665325) (lf 7822347324439237607470) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967038159) (lf 1022401787740766228) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 828750302701420570) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 972885284000301124) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1135033558256893957) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 1035945568885194806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 124807187726396) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 3539321) (lf 3288473613) (lf 3288473613)) (node (lf 3288719405) (lf 102260621656092) (lf 3288719405) (lf 3288719405)) (node (lf 1513254010252492816) (lf 9371909871923351961676) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811059) (lf 7010429357724455305228) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 783720902088310828) (lf 12416393365) (lf 12416393365)) (node (lf 12416614552) (lf 918828888023990316) (lf 12416614552) (lf 12416614552)) (node (lf 66526426882133) (lf 1035953265466703962) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 1153043559927758862) (lf 2056379) (lf 2056379))) (node (node (lf 2214830097) (lf 918836587491065914) (lf 2214830097) (lf 2214830097)) (node (lf 69823216705591) (lf 9371972905825460846638) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 1022420479572934678) (lf 811043) (lf 811043)) (node (lf 3293463) (lf 828753601639006240) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 140749837729828) (lf 286739)) (node (lf 125905692565667) (lf 113255738097669) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 918833288083767348) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1022435873004388378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812062219) (lf 3359067) (lf 1153040264479834172) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 1035922479140667420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 918836586618650682) (lf 6107537483) (lf 6107537483)) (node (lf 2072813) (lf 1022435875286089788) (lf 2072813) (lf 2072813))) (node (node (lf 12013707411) (lf 94566925828124) (lf 12013707411) (lf 12013707411)) (node (lf 3691405347) (lf 113257751363612) (lf 3691405347) (lf 3691405347)) (node (lf 5973385237) (lf 963883575995449422) (lf 5973385237) (lf 5973385237)) (node (lf 8389599349) (lf 7010555458514021908492) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 1144008872412823596) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9371972904725949218860) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 1022407284762116108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310257855) (lf 846777894948012052) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3408183) (lf 999900284157935664) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1144030862041055239) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 1144013269855060020) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 1022408385884373028) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 1153043563551637572) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1144009971319816220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 963872582892437562) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 1022439174357893188) (lf 1958119) (lf 1958119))) (node (node (lf 117108257235091) (lf 112159246352412) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 8053800988) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 8412679184486756958292) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 6493920524759159963662) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10805797015) (lf 1144009971790233646) (lf 10805797015) (lf 10805797015)) (node (lf 68723570860077) (lf 1144009971319881774) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451407) (lf 1022407284896333838) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3522881) (lf 1153043562209460272) (lf 1171591)) (node (lf 7046766629) (lf 138546787336199) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 1144026463994478646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 124806919225392) (lf 893003) (lf 893003))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510351) (lf 116553870131228) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 927853679464792140) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753462198504) (lf 1044959923018727518) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1253401) (lf 126450682527749) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 7822230229749414133804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1144030862041350228) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 972878684111962126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819030159) (lf 1144013270325116980) (lf 12819030159) (lf 12819030159)) (node (lf 103916332548268) (lf 7896161322331974303790) (lf 103916332548268) (lf 103916332548268)) (node (lf 14967054497) (lf 1022420479438716948) (lf 14967054497) (lf 14967054497)) (node (lf 3260687) (lf 828753601236353050) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384583) (lf 3244369) (lf 999907981276201030) (lf 1384583)) (node (lf 3959775267) (lf 1144040758250029158) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 126450683035702) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 15235219536) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (node (lf 3288702993) (lf 1135009369000722460) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 1135019264605634636) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 1153002877862707212) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 918828890909671468) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 927836087278747692) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 126451891093594) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224719037) (lf 6936669407425293664276) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2617548835) (lf 1026922978548154426) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 1144009971320422446) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 1022435872735952918) (lf 1859747) (lf 1859747)) (node (lf 3244315) (lf 1153018272367902752) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 846777896155971622) (lf 1138821)) (node (lf 125906229469349) (lf 963886877416013908) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161600707) (lf 9298086853637220974644) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1022408385615937568) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403029131) (lf 3490139) (lf 8191237178713918963774) (lf 10403029131)) (node (lf 95119232770189) (lf 810743593928343580) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 7896134307331279798330) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 1044959920737026108) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 98964972404764) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 116554273030172) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 9298122896727891165262) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566565) (lf 882806691430170636) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878299) (lf 918829990421299246) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150619963546) (lf 9372080991117006307372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389353549) (lf 1022420478901846028) (lf 8389353549) (lf 8389353549)) (node (lf 9445881521099197104318) (lf 972878684514615316) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 172037) (lf 3359035) (lf 7305757426680649449520) (lf 172037)) (node (lf 127005338443943) (lf 117656804606038) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 1144013269855305780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 1022424878559035428) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 3359079) (lf 140752387293264) (lf 112711552868493)) (node (lf 1433647) (lf 927840484519739420) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1035930175722438714) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1022435875957178438) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 116553869918215) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447589) (lf 1135032458745249820) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 9371909876321398472788) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 828747003361181710) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764239) (lf 918833288956182580) (lf 10805764239) (lf 10805764239)) (node (lf 8389107765) (lf 7896044228741662457902) (lf 8389107765) (lf 8389107765)) (node (lf 1576329145188270158) (lf 1022420479036063758) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3227913) (lf 855785094336987158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3227973) (lf 972880885953790012) (lf 204807)) (node (lf 12416524455) (lf 1035953267681312868) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1135020364117164086) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 1022424879364341808) (lf 909355) (lf 909355))) (node (node (lf 13892968591) (lf 3506547) (lf 13892968591) (lf 13892968591)) (node (lf 131404458762415) (lf 126450682740764) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071970524325265550) (lf 9298086866831360507980) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140753462165680) (lf 828740406157099020) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 2214797333) (lf 138546786828293) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 94564040228908) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 117655797973078) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264484952) (lf 8191201123528620867598) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 855771900466610318) (lf 8926216246) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1564735) (lf 9371900848231422787630) (lf 1564735) (lf 1564735)) (node (lf 14899937440) (lf 1022435872601735188) (lf 14899937440) (lf 14899937440)) (node (lf 3195157) (lf 855785094605422618) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3162451) (lf 999917876880851032) (lf 1384581)) (node (lf 12550774955) (lf 1144052852743716988) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 1135032458745249846) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 127558584041576) (lf 2056395) (lf 2056395))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 963882476215304220) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 9298185946023162839116) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 7010456379322219577356) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 963864887183458348) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665770) (lf 8486457131592242069548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384981) (lf 139646433427546) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606910140) (lf 6936696429023057936404) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8338730055520019054755) (lf 1144016568860000314) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228358193) (lf 1135006070465806388) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 1022405086678351898) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 999900283084193824) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 999887084515360800) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1026932874152804428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926021685296) (lf 837768492777685044) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108474179749) (lf 124806919045146) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1384601) (lf 3473751) (lf 7969849227131725791292) (lf 1384601)) (node (lf 12550758563) (lf 837764092583575580) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 138546787582006) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 882808887701962812) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 1135019264605519900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 7896161339924160348238) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1153009474932572172) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 1026915281966759980) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 9298122878036193493036) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 1144052852273938552) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902398014) (lf 1153011674492731412) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204359) (lf 3260721) (lf 1153024869840420902) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1035944469373550597) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 9371900851529957670964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 1022421579755667488) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624270987) (lf 3342685) (lf 140750239694910) (lf 13624270987)) (node (lf 130304812916909) (lf 954858784151683100) (lf 130304812916909) (lf 130304812916909)) (node (lf 42336231399437) (lf 7896161328929044070458) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 124807321092158) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 102258473926661) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 1144030862041055260) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1144027563506221134) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 1153024868095590412) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214830093) (lf 1026916381478387758) (lf 2214830093) (lf 2214830093)) (node (lf 4094124077) (lf 837765192095285294) (lf 4094124077) (lf 4094124077)) (node (lf 8389304349) (lf 1022439170599796748) (lf 8389304349) (lf 8389304349)) (node (lf 2105597) (lf 7231979442191768993812) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1351813) (lf 3522875) (lf 1153024870511509552) (lf 1351813)) (node (lf 1035923583082487942) (lf 125351037190149) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 1135009369000722486) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 124806919143462) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 1035926877187244060) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 9371972912422530613306) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040714415) (lf 124809468690512) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256632912558071889926) (lf 117656804573212) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702591025301) (lf 138546787581980) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1144030862041104468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 1153012773601722382) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841505) (lf 98965106933812) (lf 14966841505) (lf 14966841505)) (node (lf 68723570810925) (lf 918829987535618094) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827023) (lf 1022439170734014478) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 140749837615126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335897) (lf 3211591) (lf 999903583229689918) (lf 335897)) (node (lf 12416589993) (lf 1144039658604183652) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 1135023662652096566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 140749300523056) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 3424633) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 927843783054671900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 9371900864724097204300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 139646903238684) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 9297996777246626889772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1135024762164019286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 1153025967741452302) (lf 1007675) (lf 1007675))) (node (node (lf 999903581216882830) (lf 138547525812278) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 8523341879) (lf 1135002771931217966) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 1022405086409916438) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 1153024869035114522) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 1153018272636338212) (lf 155659)) (node (lf 99517145063587) (lf 112159246712908) (lf 99517145063587) (lf 99517145063587)) (node (lf 175925887369248) (lf 7896125296833490157620) (lf 175925887369248) (lf 175925887369248)) (node (lf 9003056068993060733092) (lf 1022424877887946778) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1138699) (lf 3277145) (lf 1153030368875036732) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 963864884028997660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143177) (lf 7896125300132025040954) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 103360737443900) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570256915) (lf 102263507337223) (lf 5570256915) (lf 5570256915)) (node (lf 3557187619) (lf 113255738097692) (lf 3557187619) (lf 3557187619)) (node (lf 5704933397) (lf 954876378753957966) (lf 5704933397) (lf 5704933397)) (node (lf 1728691) (lf 7010510422517748121612) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 1135001673023848492) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 1135001672419590188) (lf 103916399648923) (lf 103916399648923)) (node (lf 6107586587) (lf 1022399588180606988) (lf 6107586587) (lf 6107586587)) (node (lf 141304358953151) (lf 6936768486617095995412) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597579) (lf 3424565) (lf 846777896827060272) (lf 1597579)) (node (lf 56628540153895) (lf 1135023662652096519) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289283) (lf 1035926877187555380) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 1022435873407041568) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3318163) (lf 8560181070686570725444) (lf 1155085)) (node (lf 130304812884109) (lf 1035923578652311580) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315529805) (lf 9298113878533520130106) (lf 7315529805) (lf 7315529805)) (node (lf 8523735119) (lf 1022425980218163268) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980732527781374738436) (lf 112155286536197) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716799950764785684) (lf 1144031961552699420) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9002984002601856041108) (lf 1144027563506466894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 140746884251660) (lf 16443547861) (lf 16443547861))) (node (node (lf 4093878293) (lf 1135002772535476270) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504349) (lf 1035923578652377134) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1022399588314824718) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 8191237155624174780436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3440961) (lf 1153030368069730352) (lf 188423)) (node (lf 3288670247) (lf 9060679770) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 112156226453558) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 124805710479398) (lf 909421) (lf 909421))) (node (node (lf 9961593089371192508422) (lf 3457387) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943850287122169870) (lf 102258474139676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 9372080998813587701818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906709681) (lf 1044959922616074328) (lf 15906709681) (lf 15906709681))) (node (node (lf 14429659287) (lf 9060433948) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 9297942734051098345516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 9298194957620464107604) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 846777894545358862) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819062927) (lf 1135006070465789957) (lf 12819062927) (lf 12819062927)) (node (lf 139100906021045) (lf 7896134300734210031662) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587351) (lf 1022405086275698708) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 6936696432321592819738) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1106053) (lf 3457359) (lf 999906881764573252) (lf 1106053)) (node (lf 3154485291) (lf 1135033558861054054) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 117655797940278) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 124807321944126) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 3288719401) (lf 1026922976333217820) (lf 3288719401) (lf 3288719401)) (node (lf 1513254010118275088) (lf 1026932871938129996) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 810742499852582956) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 8412634126500250615852) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426882121) (lf 125352379449434) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 828744804740546580) (lf 2072701) (lf 2072701))) (node (node (lf 1297054836503805968) (lf 954865384510095418) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705583) (lf 9298194936729743179822) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1022424877619511318) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 828759099197227040) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 1153024869706203172) (lf 548883)) (node (lf 125906229436579) (lf 113258623877198) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 9298077846437966217268) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022439171539320858) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885804043) (lf 3391835) (lf 1153043563014766652) (lf 2885804043)) (node (lf 90673421238059478307602444) (lf 94566053412892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107553867) (lf 9298077849736501100602) (lf 6107553867) (lf 6107553867)) (node (lf 1941709) (lf 999902478013808700) (lf 1941709) (lf 1941709))) (node (node (lf 14161191059) (lf 94567060045852) (lf 14161191059) (lf 14161191059)) (node (lf 3691405331) (lf 1135020364117164060) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 8412679181188222074958) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 1153018271025725452) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 810743599364210734) (lf 33537051025429) (lf 33537051025429)) (node (lf 102816351084699) (lf 9298194935630231552044) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107603021) (lf 101164465807372) (lf 6107603021) (lf 6107603021)) (node (lf 9445881521099734106334) (lf 855785094202769428) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 140749837828144) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 117653784674309) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840344261) (lf 1026919679140855860) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 124806919127076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 1044943972181082182) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 98959670804508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 9298122885732774887482) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089199) (lf 1044959921273897028) (lf 2089199) (lf 2089199))) (node (node (lf 117110136283283) (lf 113258757996572) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 138546787336220) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721043) (lf 8486466160781729382484) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023543) (lf 828743704826249230) (lf 2023543) (lf 2023543))) (node (node (lf 10805797007) (lf 1144009971924451374) (lf 10805797007) (lf 10805797007)) (node (lf 68723570860061) (lf 7527109347266800336942) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 1022408384407977998) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 6936768487716607623190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3547567) (lf 1153049059767681072) (lf 1237127)) (node (lf 7046832169) (lf 138547525812314) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 954876376337989686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 846773493613166640) (lf 892971) (lf 892971))) (node (node (lf 13892722831) (lf 3359091) (lf 13892722831) (lf 13892722831)) (node (lf 105015240155303) (lf 117653515976732) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439662223) (lf 8412643151291691417676) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153052362330144944) (lf 140753059471464) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1677910037) (lf 126452897726492) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 810742496966901804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 9372081013107238862932) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583272) (lf 140749837549582) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966513807) (lf 102263507337270) (lf 14966513807) (lf 14966513807)) (node (lf 138551150198964) (lf 954858784554647598) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248805025) (lf 1022424877485293588) (lf 17248805025) (lf 17248805025)) (node (lf 3293455) (lf 6936768489915630878746) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646727) (lf 3260753) (lf 140750777417798) (lf 1646727)) (node (lf 3959775243) (lf 138547391594616) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 8053801014) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 124809066774616) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1144016568389681180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 1144026463994593356) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 5903651734897633214476) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 954857684640038917) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 9298086849239174463532) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691760790363645214744) (lf 1135033558256894042) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153060609606975724) (lf 7010456383720266088468) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11208532131) (lf 102263507845178) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 9372080992216517935150) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 1022439171270885398) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 846777895753318432) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 855785095410728998) (lf 1204357)) (node (lf 125906229502117) (lf 116554273030149) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 7896161325630509187124) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 1022413883174158368) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476770955) (lf 3539291) (lf 891817185193279550) (lf 11476770955)) (node (lf 103915460059277) (lf 95661135872028) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198019) (lf 927843783860142138) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 140750105632828) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 98965106622492) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1026937269984591900) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1026933971449757774) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566549) (lf 101164465651724) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 927837189676056622) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 7822230230848925761582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107537437) (lf 1022424876948422668) (lf 6107537437) (lf 6107537437)) (node (lf 9408965512754617893054) (lf 999900282278887444) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 303109) (lf 3391803) (lf 846773492338098224) (lf 303109)) (node (lf 127005338427555) (lf 1026938371710943318) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757233557544) (lf 1022425978070679588) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 774698310208405636) (lf 3408231) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349415) (lf 954862082686615580) (lf 26941189349415) (lf 26941189349415)) (node (lf 129756131049612) (lf 102262635184186) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040911055) (lf 1022439174492110918) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230218758660702340) (lf 116557292929052) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1144039658134208540) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1026937269984641108) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 6493974567954688507918) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819112087) (lf 927840488210939956) (lf 12819112087) (lf 12819112087)) (node (lf 4094009373) (lf 837765194242801710) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 1022424877082640398) (lf 14967038159) (lf 14967038159)) (node (lf 3260681) (lf 891813891356016662) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204805) (lf 3260741) (lf 999902483718062140) (lf 204805)) (node (lf 15637749927) (lf 125353252028516) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1144027563506122806) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 1022425978875985968) (lf 811083) (lf 811083))) (node (node (lf 7600842263877932630150) (lf 3539315) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 8053506076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770998050958) (lf 9371873843126332932172) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753327947952) (lf 7010402336126691033100) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 5972893717) (lf 138547391594524) (lf 5972893717) (lf 5972893717)) (node (lf 11437512784544503578662) (lf 1135001672419295276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571270) (lf 1135024762163773526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988130267224) (lf 1153024868229808142) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 999887088542466190) (lf 9060433974) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4228341815) (lf 963865983809404974) (lf 4228341815) (lf 4228341815)) (node (lf 140752388292768) (lf 1022439171136667668) (lf 140752388292768) (lf 140752388292768)) (node (lf 3227925) (lf 101165405175834) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646725) (lf 3391829) (lf 140751985377368) (lf 1646725)) (node (lf 11611234443) (lf 1144052852877934716) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 1144039658134208566) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 17181376611) (lf 2056363) (lf 2056363))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 112156226453532) (lf 11879702697) (lf 11879702697)) (node (lf 14295916739) (lf 9298194953222417596492) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 1153006176397639692) (lf 2023651) (lf 2023651))) (node (node (lf 10404224881745549475850) (lf 94564040146949) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 94905178124558541550665754) (lf 954857687056285740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764553) (lf 1144052852273938522) (lf 119311441764553) (lf 119311441764553)) (node (lf 1139548161054703804) (lf 7010483405318030360596) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351717) (lf 927853682484691020) (lf 1351717) (lf 1351717)) (node (lf 4228358177) (lf 1144013269854765108) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 1022407285701640218) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 140749837697056) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 828759099465662500) (lf 548869)) (node (lf 88255274414891845003001860) (lf 1026932874287022156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926021685280) (lf 9297996781644673400884) (lf 175926021685280) (lf 175926021685280)) (node (lf 9003074085041039229124) (lf 101165405528090) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1646745) (lf 3178841) (lf 8191210156016643063868) (lf 1646745)) (node (lf 12550758539) (lf 918828887084204060) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 139646433427510) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 1022424880169648188) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 1144026463994478620) (lf 1466419) (lf 1466419)) (node (lf 5973385299) (lf 954876376740692046) (lf 5973385299) (lf 5973385299)) (node (lf 2056371) (lf 828752500785184780) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 1035922481221517356) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 1026915279752085548) (lf 105016045559979) (lf 105016045559979)) (node (lf 977398781112287384) (lf 138001326563388) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 14093884496544365527102) (lf 6494001592850987663380) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335431) (lf 3309873) (lf 1153025969352065062) (lf 1335431)) (node (lf 8412526040113757855876) (lf 116557159006292) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 963869282344288308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 1022424878290599968) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476885643) (lf 3162463) (lf 8191327250706466537534) (lf 11476885643)) (node (lf 130304007577741) (lf 963865983540641820) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167996941) (lf 954865381624414266) (lf 5167996941) (lf 5167996941)) (node (lf 8523735143) (lf 1022439173955239998) (lf 8523735143) (lf 8523735143))) (node (node (lf 29139004497941) (lf 102263507337244) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834773) (lf 117653784674332) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098997070630109380) (lf 9298185947122674466894) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980549861) (lf 8191210129628363997196) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093911069) (lf 1035923578652311559) (lf 4093911069) (lf 4093911069)) (node (lf 4094124061) (lf 918829986595913774) (lf 4094124061) (lf 4094124061)) (node (lf 8389238813) (lf 1044959917515800588) (lf 8389238813) (lf 8389238813)) (node (lf 3162371) (lf 7969849205141493235732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3350935) (lf 8191210149419573297200) (lf 1613957)) (node (lf 1035923583015338118) (lf 125351037190151) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 1144016568389681206) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 846767996055027750) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 98964099989532) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 9298194943326812946490) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936169) (lf 127558583386192) (lf 17248936169) (lf 17248936169))) (node (node (lf 10256777027746147745798) (lf 6040027141) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 139646433427484) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 1026937271326900308) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 6936768483318561112078) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111055) (lf 1026919680013271092) (lf 10403111055) (lf 10403111055)) (node (lf 68723570810909) (lf 9298077843139431333934) (lf 68723570810909) (lf 68723570810909)) (node (lf 2089183) (lf 1044959917650018318) (lf 2089183) (lf 2089183)) (node (lf 3244301) (lf 1153024868766679062) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3227975) (lf 140750240546878) (lf 598041)) (node (lf 15637815465) (lf 1144039658738401380) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1144030862041055286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 140754334122032) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 3449251) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 954865381221548060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396576851988690042896) (lf 963882476483821644) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 828743704692031500) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 139646432673799) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 9371783753541599313964) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798001593970114710) (lf 1144031961552978006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1153030365788028942) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 139646903238710) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 1144009971320176686) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 1022407285433204758) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 8191210137324945391642) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 855785095276511268) (lf 286731)) (node (lf 125905424130211) (lf 1144026464464650316) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 918833286070501428) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1022425977399590938) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3293529) (lf 999902477678149692) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 94564040146972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 918836584605384762) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 124807186874428) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 125353386082309) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 1026933971449659420) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 9298113889528636407886) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 828759097855049740) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 1135001673158066220) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 1144008871808548908) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107521051) (lf 1022401787203895308) (lf 6107521051) (lf 6107521051)) (node (lf 141304358887615) (lf 7010555462912068419604) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3473717) (lf 855785096081817648) (lf 1335443)) (node (lf 56628540203047) (lf 1144030862041055237) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 98964100300852) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1022439171941974048) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 3342687) (lf 1044942872669454404) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 95665565057052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448781) (lf 9371900854828492554298) (lf 5436448781) (lf 5436448781)) (node (lf 8523735087) (lf 124807723745348) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 112159112134684) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 125351037190172) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098995421161226388) (lf 9372081009808703979598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547829) (lf 1153043559793541132) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878285) (lf 1135002771930857479) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860085) (lf 95665565122606) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 1022401787338113038) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 828747003898052630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3473729) (lf 140749300170800) (lf 319495)) (node (lf 7046766631) (lf 138546787336197) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 112158239719478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 1022435873809694758) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 3506539) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122137102) (lf 112155286749212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 7822347340931912024140) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248919729) (lf 140751984681048) (lf 17248919729) (lf 17248919729))) (node (node (lf 14429642899) (lf 125353251864604) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9371729710346070769708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 9371981933915436531796) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 855785093800116238) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966546575) (lf 1135006071070359604) (lf 14966546575) (lf 14966546575)) (node (lf 139100906021037) (lf 927837186790375470) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587343) (lf 124806918995988) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 7010483408616565243930) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187975) (lf 3178833) (lf 140750643200068) (lf 1187975)) (node (lf 3959791659) (lf 1135033558995271782) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1135024762163740726) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 124807724597316) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 3288719377) (lf 1035930175722176540) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1035940071327088716) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 7969660049559096819724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 94566925910060) (lf 12416458905) (lf 12416458905)) (node (lf 12416516248) (lf 9298077842039919706156) (lf 12416516248) (lf 12416516248)) (node (lf 66526426882073) (lf 1135032458745249882) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566525) (lf 5903651739295679725588) (lf 8389566525) (lf 8389566525))) (node (node (lf 1319065) (lf 102263507599418) (lf 1319065) (lf 1319065)) (node (lf 69823216672815) (lf 9371981913024715604014) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 1022425977131155478) (lf 1892579) (lf 1892579)) (node (lf 3162395) (lf 6936768493214165762080) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 6936768496512700645414) (lf 548899)) (node (lf 99517413531813) (lf 113258758094926) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 7822347327737772490804) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5033385995) (lf 3440987) (lf 1153049060572987452) (lf 5033385995)) (node (lf 103915728511147) (lf 1135001672419213340) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 1941677) (lf 1022439173821022268) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 95666437472284) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 1144027563506122780) (lf 3959840803) (lf 3959840803)) (node (lf 5704818709) (lf 8486466157483194499150) (lf 5704818709) (lf 5704818709)) (node (lf 8121131093) (lf 846777894411141132) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378261) (lf 95666437537838) (lf 1946378261) (lf 1946378261)) (node (lf 9224227824150620029098) (lf 9371981911925203976236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389353557) (lf 124806918930444) (lf 8389353557) (lf 8389353557)) (node (lf 9445881521099734106302) (lf 882806691967041556) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1089541) (lf 3473719) (lf 7010609521500759752752) (lf 1089541)) (node (lf 96218610196643) (lf 117656670388310) (lf 96218610196643) (lf 96218610196643)) (node (lf 125908377215173) (lf 9371981916323250487348) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 846766896543399972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136398098436) (lf 3424613) (lf 140750776565830) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 837768490630152220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756131049668) (lf 9371909862027747311674) (lf 129756131049668) (lf 129756131049668)) (node (lf 1958095) (lf 140752723673156) (lf 1958095) (lf 1958095))) (node (node (lf 117110136316053) (lf 116553869918213) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995733) (lf 139646433181724) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587159) (lf 963886876543598676) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 7010429358823966933006) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819112091) (lf 98964972421172) (lf 12819112091) (lf 12819112091)) (node (lf 4094074925) (lf 7600896323561772761134) (lf 4094074925) (lf 4094074925)) (node (lf 1576312102422495310) (lf 124806918946830) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178761) (lf 1153018271696814102) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3178821) (lf 855787295641944124) (lf 1368199)) (node (lf 11342766245) (lf 139646903238746) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 963883575726948406) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 1022420481317765168) (lf 909411) (lf 909411))) (node (node (lf 11745222795) (lf 3391859) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 6040240156) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 8486430127586663841868) (lf 131405532684431) (lf 131405532684431)) (node (lf 130857723297968) (lf 6124958620587021942796) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 2214797335) (lf 8926461980) (lf 2214797335) (lf 2214797335)) (node (lf 34638307680295) (lf 9297969755648862617644) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415255) (lf 1026938369496268886) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693419988264583256) (lf 7010609502809062080526) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966841495) (lf 112159112134710) (lf 14966841495) (lf 14966841495)) (node (lf 138551150198956) (lf 8486457132691753697326) (lf 138551150198956) (lf 138551150198956)) (node (lf 17248755873) (lf 1022425976996937748) (lf 17248755873) (lf 17248755873)) (node (lf 3326223) (lf 1153018271965249562) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187973) (lf 3293521) (lf 118759604551760) (lf 1187973)) (node (lf 11745468587) (lf 138547525812344) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 138546787336246) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 122058139525214) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3441021) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526761) (lf 927853678659469340) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 8486529206778466173004) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397651) (lf 954857687928700972) (lf 32437539397651) (lf 32437539397651)) (node (lf 33539064422427) (lf 954857685043019820) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691900403601495359512) (lf 1144040757645852762) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445872513900345131196) (lf 1153006176934510612) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11476983971) (lf 1135009369605242938) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 837768490630168628) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 1044959918186889238) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 855785095008075808) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 999900283486847014) (lf 1335429)) (node (lf 6641602578041397330052) (lf 116557158760532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 954862083089530932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 124806919094304) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624254603) (lf 3178845) (lf 8191246185913173721150) (lf 13624254603)) (node (lf 103915728511141) (lf 837765192095219740) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 8412643141396086767674) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 140750105829436) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161240211) (lf 3624108037) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1035944469373550620) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1035941170838716494) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 140749837533196) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 954858787440328750) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 810743596478529582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389353501) (lf 1022425976460066828) (lf 8389353501) (lf 8389353501)) (node (lf 17249067261) (lf 140749837598740) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 565253) (lf 3440955) (lf 7969840213335401267248) (lf 565253)) (node (lf 783718705347707014) (lf 1135024762163740677) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8412670170696942895236) (lf 963872580610506806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 124805576261668) (lf 15638257893) (lf 15638257893))) (node (node (lf 918813498284261508) (lf 3424615) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994343) (lf 963869282075574300) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062962225558880396) (lf 1135009369000984634) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 1044959921408114758) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 117653515763717) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859493557) (lf 126451891093532) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 1035944469373599828) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 828750301896114190) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595735) (lf 927840488345157684) (lf 14966595735) (lf 14966595735)) (node (lf 8389107757) (lf 837765196256067630) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1022425976594284558) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 101165136740374) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3293509) (lf 140750106329148) (lf 204817)) (node (lf 11879653541) (lf 1135032458745249797) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 963886874261880886) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 124806381568048) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 138546787041308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770998018190) (lf 954875277229064268) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 974965) (lf 5682263784414951669772) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 138546786828295) (lf 5972959257) (lf 5972959257)) (node (lf 11437512784544503578646) (lf 1144008871808253996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191327264458147414166) (lf 1144031961552732246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 7305766415188206534670) (lf 1024123) (lf 1024123))) (node (node (lf 999903581619568790) (lf 125353251864630) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4228341807) (lf 9298122879135705120814) (lf 4228341807) (lf 4228341807)) (node (lf 17181687968) (lf 1044959918052671508) (lf 17181687968) (lf 17181687968)) (node (lf 3277077) (lf 972878684917268506) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253521) (lf 3359063) (lf 140752388030558) (lf 1253521)) (node (lf 11745452195) (lf 783720896249823260) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 126451891093558) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 17181728952) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 1026932871938015260) (lf 11879702673) (lf 11879702673)) (node (lf 14295916691) (lf 1135019264605880396) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 828750301761896460) (lf 2023635) (lf 2023635))) (node (node (lf 10404368996933625331722) (lf 94566926204972) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178124558541550600218) (lf 9298113870836938735660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 9371981942711529554020) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 8191075026037589147668) (lf 2089087) (lf 2089087))) (node (node (lf 55528894308389) (lf 954875280114745420) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228259873) (lf 7527109350565335220276) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076771388835266596) (lf 1022408385213284378) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 8191201133424225517600) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 6936768495413189017636) (lf 90119)) (node (lf 88255274414894044026257412) (lf 1035940073541779532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441185969645944864) (lf 9371783757939645825076) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074085041039229092) (lf 846761398985261082) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646761) (lf 3211609) (lf 1153025970828460092) (lf 1646761)) (node (lf 1417261) (lf 927836086473162780) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1144052852273938486) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 891816086956720188) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 954876376337989660) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 8412670173988967317582) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 6936714439023520940044) (lf 1859795) (lf 1859795))) (node (node (lf 102264984453258) (lf 94566926450732) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 1035922479141044268) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087635) (lf 1022395190134030348) (lf 6376087635) (lf 6376087635)) (node (lf 115457101795695841518534718) (lf 7010510426915794632724) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3375413) (lf 8191246172719034187814) (lf 1204363)) (node (lf 1368103) (lf 1135023662652096517) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9298122882434240004148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8781695141208057757862) (lf 1022425977802244128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624369291) (lf 3244383) (lf 1153043563148984382) (lf 13624369291)) (node (lf 103915460010125) (lf 95663551791132) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448837) (lf 8486457139288823463994) (lf 5436448837) (lf 5436448837)) (node (lf 7449927759) (lf 1130525565012131902) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 102258473926663) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 117655797940252) (lf 33538661720085) (lf 33538661720085)) (node (lf 972894631594852500) (lf 9298194954321929224270) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980549845) (lf 1153025967607234572) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 95666438078510) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107771) (lf 954858784151748654) (lf 8389107771) (lf 8389107771)) (node (lf 1567302153985949724) (lf 140752723214348) (lf 1567302153985949724) (lf 1567302153985949724)) (node (lf 3195139) (lf 1153025968144105492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1153025970023153712) (lf 1105927)) (node (lf 1384489) (lf 126450683035653) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 954875276826345526) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638241449) (lf 1022424878693253158) (lf 15638241449) (lf 15638241449))) (node (node (lf 43433863553039) (lf 3359083) (lf 43433863553039) (lf 43433863553039)) (node (lf 91276186993368266130636814) (lf 1135006070465789980) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232238784527) (lf 1135009369001230394) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040927409) (lf 17181728848) (lf 16040927409) (lf 16040927409))) (node (node (lf 10256777044238889312262) (lf 8926216220) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702859460773) (lf 1144052852273938460) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 9298185950421209350228) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 792711605111881742) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819062935) (lf 1035926879268028468) (lf 12819062935) (lf 12819062935)) (node (lf 68723570745373) (lf 9371864819434403758126) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579599) (lf 1022399588717477908) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 8191210135125922136086) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598057) (lf 3260743) (lf 107764488208452) (lf 598057)) (node (lf 15637881001) (lf 126452763656294) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 117653784674358) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 103366441852988) (lf 1941731) (lf 1941731))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 963872580610506780) (lf 1450033) (lf 1450033)) (node (lf 1513254010252525584) (lf 9298122895628379537484) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974899) (lf 6936642381429482881036) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 139647037456412) (lf 10805780629) (lf 10805780629)) (node (lf 12416614568) (lf 7822338316140471222316) (lf 12416614568) (lf 12416614568)) (node (lf 1777753) (lf 9372081014206750490710) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 140747018469390) (lf 2089211) (lf 2089211))) (node (node (lf 2214830105) (lf 139647037456438) (lf 2214830105) (lf 2214830105)) (node (lf 34638576148527) (lf 9298185929530488422446) (lf 34638576148527) (lf 34638576148527)) (node (lf 811075) (lf 846759199962005526) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 1153025968546758682) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 882806693040783396) (lf 548875)) (node (lf 99517413499043) (lf 963883579015348302) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 8412634130898297126964) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 124804905173018) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3342681) (lf 140750105477180) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1026915279751708700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 8412634134196832010298) (lf 5302231115) (lf 5302231115)) (node (lf 1941733) (lf 972880880249536572) (lf 1941733) (lf 1941733))) (node (node (lf 10403094675) (lf 126452897726469) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 1035941170838618140) (lf 3959873587) (lf 3959873587)) (node (lf 5973385285) (lf 9371900865823608832078) (lf 5973385285) (lf 5973385285)) (node (lf 2007157) (lf 6936768482219049484300) (lf 2007157) (lf 2007157))) (node (node (lf 2214830107) (lf 1144008872278605868) (lf 2214830107) (lf 2214830107)) (node (lf 105015911276699) (lf 9298185928430976794668) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1022405085738827788) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358756543) (lf 1153018271562596372) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3522869) (lf 882806693846089776) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1144030862511161428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182403) (lf 1135006070466101300) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498665) (lf 1044959918857977888) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 140750642348100) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1135002771930857500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167947789) (lf 963872580879171642) (lf 5167947789) (lf 5167947789)) (node (lf 7449731119) (lf 1022435875822960708) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840616371656237060) (lf 112155286536199) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716799950764670996) (lf 126450683035676) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098997070629994644) (lf 963886874530332756) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443416757) (lf 6124985643284297842702) (lf 16443416757) (lf 16443416757))) (node (node (lf 85835946946058649289785356) (lf 1135002772669693998) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064438813) (lf 1135002771930923054) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451415) (lf 1022405085873045518) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3506497) (lf 1153040263674527792) (lf 581639)) (node (lf 3288670245) (lf 138547391594586) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 1135019264605519926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 1044959919260631078) (lf 1007725) (lf 1007725))) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524510375) (lf 113254932594716) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439695047) (lf 7896134317226884448332) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248886961) (lf 140752723837016) (lf 17248886961) (lf 17248886961))) (node (node (lf 963853893275631750) (lf 125353386082332) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 6862999537914772619308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1135023662652391508) (lf 122610110881943) (lf 122610110881943)) (node (lf 139654554501334) (lf 101164599869454) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14966841499) (lf 1135006071204577332) (lf 14966841499) (lf 14966841499)) (node (lf 139100905971885) (lf 9298086850338686091310) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248805081) (lf 846758100450377748) (lf 17248805081) (lf 17248805081)) (node (lf 3244303) (lf 1153009475872096282) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253511) (lf 3211601) (lf 972886383511928902) (lf 1253511)) (node (lf 3959808043) (lf 1144040758115811430) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 125351037190198) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 124807858815046) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 102262634922012) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 112158239834188) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 8559955859918876213260) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 837764097616855084) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 7822347323339725979692) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426865737) (lf 1144039658134208602) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675347516) (lf 828747003763834900) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319057) (lf 102263641817146) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 1135002771931463726) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 124804636737558) (lf 1859779) (lf 1859779)) (node (lf 3195163) (lf 792721500716531744) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 1153018272770555942) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1135020364855738446) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 927840485325258804) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1022407286104293408) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3473755) (lf 7969876249829001691198) (lf 9597722763)) (node (lf 97318390292621) (lf 1144008871808172060) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 7822347331036307374138) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 1044938474623098940) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 95666571690012) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 963886874261880860) (lf 3959840787) (lf 3959840787)) (node (lf 102762974708232082422267924) (lf 963883578008715342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131061) (lf 855785093665898508) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946378253) (lf 837765197128482862) (lf 1946378253) (lf 1946378253)) (node (lf 9224227824150620029082) (lf 1144008871808794668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107602973) (lf 846753702403866636) (lf 6107602973) (lf 6107602973)) (node (lf 9445881521099733975230) (lf 101165002522644) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 106501) (lf 3522871) (lf 7231970450385677025328) (lf 106501)) (node (lf 127004935774371) (lf 117653784674311) (lf 127004935774371) (lf 127004935774371)) (node (lf 125908377247941) (lf 1135006070466347060) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738601) (lf 1022420480512458788) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552835723) (lf 3457381) (lf 1153043563685855302) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 918833285130780700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713499443340) (lf 1026922976333479994) (lf 112713499443340) (lf 112713499443340)) (node (lf 1958063) (lf 124807857963078) (lf 1958063) (lf 1958063))) (node (node (lf 810731505810817156) (lf 116557158711324) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 125352379449372) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 9298122900026426048596) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 828744804337893390) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966595739) (lf 837768495663366196) (lf 14966595739) (lf 14966595739)) (node (lf 4094074909) (lf 7822257252446690033710) (lf 4094074909) (lf 4094074909)) (node (lf 1576329145188302926) (lf 846754801915494414) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3211529) (lf 846777895082229782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3195205) (lf 882808893406216252) (lf 1630343)) (node (lf 11879653543) (lf 139647037456474) (lf 11879653543) (lf 11879653543)) (node (lf 127007486189767) (lf 113255738097718) (lf 127007486189767) (lf 127007486189767)) (node (lf 909387) (lf 1130506872374657072) (lf 909387) (lf 909387))) (node (node (lf 13892706443) (lf 3424627) (lf 13892706443) (lf 13892706443)) (node (lf 105015240155279) (lf 125351036895260) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998051014) (lf 927853681478058060) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753462198448) (lf 6493893502061884063756) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 5972893719) (lf 9060679708) (lf 5972893719) (lf 5972893719)) (node (lf 34638307680279) (lf 9371756731943835041836) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211661586583) (lf 1035945568885227606) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 846754800640425998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966841487) (lf 116557158711350) (lf 14966841487) (lf 14966841487)) (node (lf 138551150149804) (lf 9298113871936450363438) (lf 138551150149804) (lf 138551150149804)) (node (lf 17181688024) (lf 124804502519828) (lf 17181688024) (lf 17181688024)) (node (lf 3178773) (lf 846777895350665242) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253509) (lf 3342673) (lf 17181376592) (lf 1253509)) (node (lf 11611234467) (lf 139646903238776) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 139646433181750) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 124809469427806) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 954875276826345500) (lf 97318524526737) (lf 97318524526737)) (node (lf 102157552558725185994768402) (lf 1026932873280389196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 6936669403027247153164) (lf 2007219) (lf 2007219))) (node (node (lf 32437539397643) (lf 954857684640038919) (lf 32437539397643) (lf 32437539397643)) (node (lf 32439015923739) (lf 8412670155297269645356) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601361141784) (lf 138546787582042) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1153060609606975676) (lf 828750302298767380) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013854883) (lf 1135009369739460666) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 98962086740020) (lf 139650796044462) (lf 139650796044462)) (node (lf 64328745918533) (lf 140752723296278) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178785) (lf 101165807829024) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 140749837746214) (lf 1597573)) (node (lf 8412490009117514285188) (lf 116554273030151) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8412670159695316156468) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 846764697520144416) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3195229) (lf 1153030369009254462) (lf 10403045515)) (node (lf 97318390243469) (lf 918829986595848220) (lf 97318390243469) (lf 97318390243469)) (node (lf 927853687049044106) (lf 9298086856935755857978) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484269) (lf 140754334220348) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 3624108039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 116556286296092) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 113257751461966) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564565) (lf 7010609501709550452748) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214830101) (lf 95663551791109) (lf 2214830101) (lf 2214830101)) (node (lf 1548349) (lf 9297969756748374245422) (lf 1548349) (lf 1548349)) (node (lf 8389304397) (lf 124803965648908) (lf 8389304397) (lf 8389304397)) (node (lf 17249067261) (lf 7010609506107596963860) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1155205) (lf 3473723) (lf 8191201142220318539824) (lf 1155205)) (node (lf 8486285992611741450374) (lf 1135024762768031830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 102260621656118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659625) (lf 1022439172210409508) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 98962086723612) (lf 26941189316623) (lf 26941189316623)) (node (lf 129756131000460) (lf 1144016568389943354) (lf 129756131000460) (lf 129756131000460)) (node (lf 17114718415) (lf 140752723689542) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087250813060) (lf 117656670355484) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 1135033558256893980) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 116556286345300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 720654011073822734) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819112079) (lf 954862085975212084) (lf 12819112079) (lf 12819112079)) (node (lf 8389107741) (lf 9297996778346138517550) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 124804099866638) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 972878684648833046) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3342661) (lf 891817192172601406) (lf 335889)) (node (lf 12416524453) (lf 1135032459349426276) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 116554273030198) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007659) (lf 1022439173015715888) (lf 1007659) (lf 1007659))) (node (node (lf 1140973581) (lf 3375481) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 139646432886812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092016033906830) (lf 954875279242330188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 5903624713299868942348) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 138547525812252) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 7822257251347178405932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571222) (lf 9298185951520720978006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 855761999895183374) (lf 1040507) (lf 1040507))) (node (node (lf 999903581619568782) (lf 8926462006) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 8523341883) (lf 1026916379263713326) (lf 8523341883) (lf 8523341883)) (node (lf 140752388292768) (lf 140752723279892) (lf 140752388292768) (lf 140752388292768)) (node (lf 3326229) (lf 140749837647898) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384593) (lf 3408215) (lf 140753059119208) (lf 1384593)) (node (lf 12550791339) (lf 810742494416699420) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 1135033558256894006) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 17181376635) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 1035940071326973980) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 1144026463994839116) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 6936696424625011425292) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426366930962) (lf 94564040146951) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 94905178115550791936065562) (lf 9371900847131911159852) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384921) (lf 9372081021903331885156) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529118) (lf 1153009475469443092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894341157) (lf 963882479369502796) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094042145) (lf 7600896326860307644468) (lf 4094042145) (lf 4094042145)) (node (lf 134705812644037) (lf 1022413882771505178) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326241) (lf 1153024869437767712) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p38930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc3ca4eef807e010c369867305613bae020803f008a3bbc2fa8eeaa43b1ac4312507fa0fe40442fa906ca437172c8cd5219a1ce211a90bc26b0591485646888b68f97012447587cb0195484e35286128f7323743dc80688fff21dc0f588450ffd478e8f18068a3d701a48f58200a4231c6434185e3069e0d340fd839f0bf61dbc907c8b511ca23d2906c8850fc323ac3f048d591e62354376520b898a14ec50751f783d647dc3f247d991da1f62904c4770aed481e8f887b68fa7209445587d28f8704040a2418183021f0a902cc2f0b623062901c35d120220ce4728832a4030edc1dd8b54a3ff1c8446bc8e511ae1bb2414c8f31051222646e8888a3fb1fdc8fdc8eb0f9547e644491f791ba1fea8ebd1f723ae356a8fbc5af0b6634828fac73d0d4a15842af85ab08861e1c8b08612a28b1d0c29f91450c2547ce43791f191da1f0a8f7c16f01fa02228f6c5af0b62344a8f5c8030f6d47a62ca8b2c8f7701a43dd888aa3c7478c3dc51e788f605742bb84eb23cb22248f1c8dd10e147861808088a3bf0c8c1b251dd80a20b92402c8dd100929965318a650111476e85f8402a3b305c404451d78b6234628eac2f923a71adc17051d186fa47342c8452f849e0802293c5270dea14ba20cc419082614928e7c321063e45928b7c7670d8245ba8e6c84310a6226a8e5c7670e921ae43ca51c98ec60fa48c1513d8eca44f28cfd19f0f2922064728880a38f214c42151c5906a22fe46888bea2831d8c1f4914085970ba416548fb91f620e43c0c75f0f021b9c1bc51c3a1ce23ba8e0c76307b645028dfc7690eea1bdc1ca51478bca451a8dec73d0d4a1dfa8ddc44b0c2546e637b831f0a4a10ac01951b79842165c61651b5831e067c7b951b384c60dba8d8c3bd235f0ba420351ad892a12d28d5c489011146a60f5817b0fee1fb647587eca34f1eec034454189ea15028c7c579231d46963b483f10f31468e30f86488f671ecc40a51a18d261b428cfc6ff072946761df90929197232c331519b8d661e4a8ccc6b705b9465e3a5879291e31d7439f87828f5b1eb4478519584fe19fa8c9c0d909b5464621b84b4a31f13e42af518d8dee1c2c294518b8ed209fc1f886c1072a1bfc3cd489191fa22423c2c75f0f0946263558784a30f1acc3cc518591e223cc42451838e821e0a8c0c4fb09fa00ca8b4c76907e61e6a8abc0d30605304613283028ac7158c608869d22ad158e8b48c2c8abb158c37e855ca2ff1ab43af874107da1e028bec6b50cfd45ee24e849b006545e640f91778ebe1cf435287808c2f179430b51758bda1aec22f874d0c5145ce24a9154a2e31e743ca516f87e21e528b6c5ed0be208fa463c7b3118e198a44cc66311de23f446347af8f5e22628b5c583011145a62cd8ac4a2cf23cc44951658932125c01950e3a1c6224a8b1c70d0837029c20d811d0065458645e8900a2bf17bc2f88032a2bb1cfc2d9877ea2b71a743bc5159830606140195157a2a230da8aac6a12229454e3af8780a2a32b142ce8c2ca29f17ac39286970c0d453606c827f07de0b828a5c27f05c145262f5869b2229207e89d88fa8f631ec440f51438ebe09ac8a1481b8c2a206c45ec8e51179451e2258616a28b22fc4688882a2870f941748787226e0b22870d0e10f0d45061878378a27f09bc18783808eff1d7c3bf513d8e4e1dca89dc8fd11dd44e63af8787226e0b3240ec8d1103944de40e88d1120544d602a823d0d7a43ea899c03f225a04da3ddc8cf0f7544c6209846286a7010c12a81f304410d261a486f706a502ee01f82a1017544be3ec818191da1fe20bfc181001605fa896c11302221c32895c319072944a635b80c301761a4c04e82810cfd449e37f870b0ab515162a2854d0e19449602081690111442630f84852211448e0f9821ea2430d341a4872d04c2192288fc34d0e5e17fc21e511d80ae105c24a8460a237095c12a82aea233389c2378e28899f133c20b846088d311a488b8465082612d288bc481096911a62678468a22b1da413c867ea22705c4245910ea2231aec24a867ea20f09d4883510980aa4422887c05504b20222886c10f026d442e0878169026d4426120803108c9441e35e82dea20b015c2428088a2070a9c87e5101821e0cfc09b50ffa1fa02f435082aea1fb00fc05d480391da200a87bc05521ed43ee12a805503e6090287cc2d321e943de120801d011143d602a8257048543ce0078007000201a422687b510c323ac43050f18eca1a5c3928774a1df23bc3d9883911a60de432e86eca1db193432986ed06f243ae46b88e5107943a6086813ca1cf23f441c50e58ebe0c3c3a0838121ae1e02871c7ad11fd434634690d0a1c3435c1be50cd8bc61c8434390cca1bf0c641a850dd83ba0b5c0ed46058bd61812428c7b110a1436e10d90d98bd610dc30650d38e3a1a2c1e1876e90771d7c86987b311de432c41d87ad11fe1e0c3c286dd0c961dba865c37b0dc2432a86bc8ff21ab23cc41d50d38ebe20e447d837b0dce1e0a868c0ad0521433e18483788ef71d943bd50cd83fe17f2865c37d0ca61dba864c62b0ea523263e588eb10d90da63af86ad04d61e0433188ff11e623221b3c36901060d9a863c7110d121dba862c31f0481430e38b8754a1830ba435683e508061e0485fc847217b23f447d50bb8e4e1dea234c41708d1) (ReplayFast.packedGroup 6 0x18b434291b8a507086c1a55281886e149293fc7a70f9949f63f087a8a4d710dc27c85790e561492912c49523231a648c8521b892a135a909c6990e5610dc30252118d7e465a8fac69d0ee5479e35f85c10f25474634e84baa3771c9434b8772844b097411251b9884217e28cfc26f0701460e440853ea2e309ac4615145882611928a1c7a50f5144fe2b48750a2731d7c8fa5133864246e2894c75d2421447e3b191d0a203011488f50ff84be0daa876c5e5228943960b39132a19f1ab489c50cb807e44a2860c03f21fd193e32790ec91fb1d7486548f38ebe430240dc5e5103523b607791e691d71d0c8dd48e58ece467a471c6ad228511a602b846891bb0fa487248db8bca49aa46cc7692449234e3b190ce8f87012c3e148d18bca484a467c767243514be01d852e919b058c1b248cb8ece45c2462c3e7227d22e63af9182827f00fc09f48b382d244021bec76306f917e62f185f8825300e409446138bca184a103c03b040d080e01d8202840b00ec102420180760802212c03d0849108e01e8422884f00f421340b3806e02ca057c037015d02c601b80b0816b00dc05a4145809605120a3c04b028d050e0258142825b00e409640c980920322066c0490199032e02480ca819f01240674231809a08c2117c04d045d04be01c812e885300f42144233809a08ca095c0390255113e027844e88a3013c228444d809e1132229c04f08a51e0e3af87828c2b179430a487b91e621ea457c8f311651ef647e87bc90fb23f445c487391fa21f200bc8cf002d216e467885a9023233c4084807919e201a3e3c8cf0f8d208e46788228fa3233c3e84867919e21ca432c8cf10cd216646e8858901f237440747e591ba1f923edc8dd0fb5214e46e8864906f214c41b482f90a620ba3fac8af0fe9230e46888ca915b2394471482b91ca20aa422c8451159228e42288a290bf211442f48ab908a2312447c845111d21de422887690d3211443448a59156230a412c8ab1049204e4558812901322ac40447a791da1e9a44fc8ed113d215e47688568fdf23b43f744f791d613da3d2c8eb0f4921e647588a4901b23ac40646ed91b61bb23dfc8d90dd91ef646986ec8cc7233433144f790f213da034c7bf00d11ede3de80688f6b1edc03447a98f6a01a200bc7a9002d1eae3d580168f4f1e9c00b527b83f617f2870c3eb0d5a1d7c0bc826f21c1210e4218853120e1e1a93cc8ff112723cc4498590a3131d7c8c443798ec60de21c0c76307010dee3b1837a86ff1d8c1bf50c78eba431a3c3c75f0f0d16463b085908bf7178c2fd45fd8bc617f2934c05724d1409634a9024a43f1d9c90f521d8bda487293bc693247d49263499248a3ab09d48ea51878ece461a8cdc7672335469636091a4a32f1d9c8cb513584aa44d205dc0fb017542ee3b290baa263015c898514d8d8645328adc76522b54576355915ca2571da489544cf80ae133a891c2552245442e020910aa213096c884510d8082443211ec055047908fe02a823e84830154120424580aa0912232c05708c9118e02b846288c3015c230446780ae119a3cbc7670f2d1e563b387948f331d9c3cc47938ece1e4a3cdc7670f35090e02a8242843f010c10f50c580aa43121cec76907391dde3b28776818300fc06040bd807e02f20fcc5f103f110762f7841c827b010409e4139808204e209bc041026d036e02880da8c5317b431450e9808243a20a7c053029d02fe01f80be818700fc061413b808204ea93ac041027d181e2f586068c1717ac30546278bda189a312c5ed0c49188e2f68622843b010c10e422580860892110c0430441088e02182228877011421d4439808a10e221fc045087d10f6022843c8883011422043958ed20e521cbc769072d0e663b4839887371da41cd50d38eba434a304c5eb0c1118362f5860c8ef31d943bc47758eca1dd23b9c7650ee522d634a88b4a2db01548b647a58f4a005a939c0ed01e23fda938c87109d5028e051867ea4df19dc14282830e1a13fe27f8501006549b633b86750152457a935c6a50c2949a620b8462a4cf014402a82dea4cb1a1c0ff828ca4c7015c2ae5025860248fa7b1cf63057e4092930c6ad0d4a2faa92cd259160633842cb8cf0a4bf05c41b2525d8d6a427624a84da9e033c040d48f7a9ec33d8485084c52139496e2f081b70bad496692c85a10b36350292ccb210b262cca929c5e50d521d14929525784de23ee1f588faa4ab18ac3695253845a185247dc6ad10731d7447d47b38f6620e2928c7190d061dbe3ae876ea49f09e4158524d8c560b9c369524b905a20664688818a49300fc02284bea48f0f8c1f2899489bb1ad426e5245a17e1012921c3e322f1490613791c0a19f09bc8674295852a19fa91fc6b50dad44ee35886d291f71dbc89d88fa90d72344435523d87ca0f7c4cb523b8b5e1dfa91cc8f910a2100a8bcc75d22f21dba91bc5470e1948c60ff9230902f07fc40b523586120ca2919d1c5245948c634385e30e420ed418385fb065222de45b88d1105948be13683a3238122d601f804305f209d415848178e42178c34382e904d60ed42fd828d116a239440b521785d2485a916c30706b548ae33986d6a1d743ac376481b8d521d14116881b059948a60ff8e36a44f09247275207a40e01a2912c2d105ae0e72911c6b50da14886093895aa43f)) (q (ReplayFast.packedGroup 6 0x4ae2a2cd36122a5515e0f785dea5d74e5c18392eaa8ab12242205453860e1ef2a28c30715355116a229450a88f1e8c8fa5445a88a2abc34b87a3227a511c551545195521c4c556544f889643b2a26c79d0ee5512e1ed922f24334864201544984da0de2a23c715155951163888aaca88718ac909544187c62a6aa1fc79f227950f6133836ca5831c2ca0592c10735436e35090daa8772404a1cc8ad0ea550de37f834aa86b10dc34c860d068a14b2a19c31921be0d2c0b48138a5e71cb421b869925e62d22a18c6ff073550be301852aa85b086c34d82aea8571d4c45788e0a85342f48a954278e822a6aa12d0bd0efd2e965d983e91749508e38e83ad0edd508621b852ca5ff1a6c97f4ba787d22e9a0a4c02d004e05249b7534588ca118488e9344a83f053ca0ec119022e1c32a0dc4950d864c52a0cc8690fa9505e07280b10f8a214c262844ca82b1af416e5413a7fe1ea2a08c513281f040409644bf8cca19c425c44b7897e19ac25b540d81de1ffc271540b863e0a0c1cd540988da103c09593df0845501e0b38138a80b184411854038d36181aa00c0ef0ff607aa9ffc7e102854ff601b80eb0f514fee30d855108c94fce0738037009604043da87d927e54fe6336867d09754fde0168029030d4fd60cd80b4a7e7066c09553f18206062409553ef8e5a18329f6c8690fd54fae289840f08454fa603e80bc904b1ae43cd47b78f6e20941794c4587ca0f741f08c448023050c008822ea7cf121423353e58dde1bf429453e38d820fd43cc53e18cca19c425d53158d424c529efc85f0fbd4f764238404a7b705c41b647cb81221f2a9ecc4730f714f5e34f851d8e521dea28cc5190a3a1c329eac31d06d54f4e2c48b0aa7a3180c21e53cf82361c329e6c10102554f2e09593470f854f2619b8136a78f180411053c58aa216129e1c25504794f0628f8138a77f04a400580aea77b154c0a753bb8c3619229dcc10f02714cee99d812aa76f040c0c8812aa76b1f4445453b3813202f29d8c08d019602c48f887cca75f04a49a38144a75b041c0be81450fca1fc22ffc5ff0a3a10f29d5c19701614ea60be93a78fda1f023c0d0bd21ce1e029d2c849108e435485e8780a7471d8c9d088c3107e240c3c053a18dc61ba49cfd153273b435c1bc539b84ba08829ccc25f043d4e5e1838328a35701148d5539581b20fda610c71f0e421c4c610539389ea13bc6a05391874a2b229aac3a726a94e3e3259152a71b43ac469538b8e761ce463653898f7a237a907d20f0bf11b9e37383789fdf038c0708feea70f05a49c2c33b06dd3cee04880ca89cf03bc0728f3a89c3138403084e6a7071ab41378838914b11ec7624875914a21d29c0c16906a1393675c8e4d0c223b2a9bfc51102554df6042808706d94d9e03f9366a6f701fc9bcc07d06dd4dde27a84ef1a854dd639b87110ea6239c47088bf0f5a184c325876ea6e74dcc61c87231aa14dce38a871718454dc642287eaa6df13fc2af536d8e7a45dc8b088d0a6d71bfc385855ea6d3047c019536780fa0db29b2c08506d945162409144a6c71cf48bb928f26c322b448044698b7611a29afc1f104014d7614f821ea6b737741938e40a6b30e841da83b715054d5e16b80f706054d561d18b82a6a70ef41d383b9169d4d36182928ca66b09e49a69334a6a305ac93a534f84f20e629a6c6f707354d2e17382dea69303e406153478fb21f8a9a2c6bb0cfd4d0e07980c2a6831ab43c3533f8e460c1c99ec127065545be1f8827f22de1bfc1ce4795872e0e6437f86730f294cee3e387dca6730c241d0837aa66f1cd43c153358d3e0f343ba5333860e0d72998c673073923f61d388fca65f09bc88f532d83f60cba995c72f0e194ca603e8138a64f1aec3a6845f0c454c960ff87210bf54c8e18388d6a64319841c0531f875a234a98ec6ad0f094c6e3948774a63309d4159531784ea0b8298ac2750cfd4c4e0ff8328a6231b041f8879aa61f086c1a8530d89261abc266530b8e761c443aa530987161c32983d17b0cfd4a0e3969282a4df49bc1cd52e78f2e1e6437f92e6a577125435d92baa60b1d3431453038d160f1c146530186320e6a97fc21b0c0d4bf611682c8a5f7458492952f9845a494c8e2d1c506b54bde18c8396a2e31abc8b852f5850a0e6286dc72b21b54bce10d860ca5e322b43aa52ef8f721f3a976c30f06f54bae41786eca5d3096412152e78ce60e528b1c78d0f16458c88a52e58e56120421d52e385d2100a970c57925bf13e429452dd82da0db296dc42b0a494b6618c834ca53b13bc94e52d784364b5634d860ca5a70f2c3bd52d187464b3e136837ca59b1b0c33f52cb915a20f2964c27907294b1e18c870ca3c7478c27252c584f244aa961c28325830a148c052bf813643f295ec20f055d4aee22f84d6a5731d2435c8792a56f1a2c1de876ea56b214c43852b38c56110c3115073a0e614ec7e152b18c564abe2b38750a55b207c3b752ab88261182954c76f23860dea953c6b90e92120c2458622a54b13e429252a384b608f2950c16906c94a7e211885f00d14a762b4853ea5371c4c2fc52998ea221f643e88dea52f1a642198604a52b235447f529384fe0b923dfc7af0f7d4a463d688e0a51f1c4c3168752a51b09e41cd528b8f6e204c117528982d204da943c27f07294a168968136a373) (q (ReplayFast.packedGroup 6 0x1f649df550795fe18b457e550582d20db2698cd311a69540e010806d0179540619f94c6a9ff05a4a7ec26306d953ee04b80da8a97120c2a554f98fce0512a7bcdd50a76371aa7ac085010e0dbaa79c4c30a6e340a6f9c66f0cea135c6f98ded098614dc68885891bc153c60b39274a9df055c29c920d828a48342b954ed821e04f2a73c7a329cd53ae886806f297953a60c594e8a94f057ca5354e981ce023c0578181830207aaa63c5eb0be2531aa73c6f329cb1a7c3b954e3a1ce209aa70c0270179537e0aa81449a67013c0258dec9a6317ac2f68d330c5a34c2a6ec0d309b5536e2f685f10481536615086d4a9af3ad42898ecea9ab0c0436b454b8bda17bc2a58464a4671d141f09253045a48ca48dc91912360222a69c915122e0222a5ec041297953460b49274a99f01a442f8428a99b23fc86a837a9b13067c0d18d88a99738cc2fa8e6ca97f063ca5f54c9901a1ea2a63c25f0441531675d8ec90a7637ca186c2f90da5048e091830d0655530e1ad82f9044e0b7aa60c26706c952fe70a819f034637746d294bd821e52ee04c915ea9731e748cd54b78e4a1dea97fc72d25fd468e24291a28f771eec2b954af90ca222aa55c69b0c094ef60b293bca94f043409b549982ca154ca4754958fbe223c2b951a384b6468aa49c413087952462b9842710b6222aa47c4830b09156631082408aaf155c2ac870ca91b1fe43ec8128a91709641205489821a057c0a7548783e60872a42c72723e951de07d90fca8eb0c7c1418394a8e318a49518622a4871834130860495571a8415a4aa382d6443254fc0fb09712a6607c84ba94fb014c02881e28db72aac552924315621cfc3af86db288a1dc45578a9b07c651c4a478a9f28ea522445c8aa311fe1eb455392b709ea29f4a3b8e9324a22354554830721b62a62a3bd4450ee22abc9218ab115360f8ca38948f153e51d445c88ff0f5a4adc53e827915562a9436d8aa709ea459c1dc9495153205cc89585910396124c92e8aa0a8e351c4a425475955651daa38c39f24862ac454d83e30ee22abc5558aa50e7e5114a388a9f0d121dbc47790bd28ea1e0aa38c39f24862ac454d83e30ee22abc5558aa50e7e511455385af117223fc3d692b70ede29f432594aaa84f13d42c852f187c622e4969d2f11201490e36d8aad8f420fcc8c34aab95562a7ca388aa69557509c55086b50ee22abc24a8aab0d061a2c554914914f92aae36d942715424aec55592d315622ab445e890129312ab6a138aa10db61ad424a84d708864b4c55892bb15562ab439a8771155e5114468862d1552452453e83bd248551c63b88599155d509e9698ab10ee22abca388aab0e7a5224551948b284e24044569445155a1d4c947862b292151c6a499471290b522455154718e9a17b49698ab10ee22abc36d948b0af2157ca1388ff0f5a51c43958aa9290e4942a38c7690e1a14a418c832129195096a1288dea84f1aaca1352d38db61e848cb46db8ee22abc36d9484a37b1a4428ec3cb0a391b6ea53872f0db62abc34892d28db752bc55885ab0ed21b6c55294a706324cac55591bd11fe1eb4a229471256e29f413c912b296b073c1cd54b38c5a50ea995c5ed0e9a4caaa53ca990db62a94a578771294d52c63e887f2a94f2ab455887350b56511455783b90b762a9c55086ab0b321dfca568a9f12021a0c45694a6a95f1b6c2de8aa4a9071a449a6c3cb26354cae27c932a8db71b6c2e28ab0a583237c3aa46dba5821b6c2d585c315422a9c24984f529064d340b9949d8b221ebc482915ca69b1dc4557934d292b525413c949ca92b0e6c18c9494a69b13d43b88aaf0e7e1d7ca22877f295a3a6c480868b11ae4d3453e54838ee22abc39f8599153e520c1cf8771155e5114a558a7d0d1652b6956877ea9571a4c1cf877f11fe1eb49288aa9086e4364a54c2a7096d4b0639f86db0b56511448a89170efe240447f88ad22ce1eb43b885c30b9e2abc5508aa7155a16642ca849309ea4adc54f8aa30b2229f40b992c1073e4944a53caa92192484a960c27925820e641cd81d72266473c05b80a8a9470e6c18288d68db7528c3d086db156152960ff92eaa9471b6c55883f30b9a472c55086a715551b6e35585c315411b6636d86650db123ae2f288eaa9430c1c3a387bca93f4a443aa549d877a29f2a4dc45f0e9a156aa4cd44122ed48ee39f923aa92f1eb43b7549587722a62a49c771155e13e4a425427a84e1dfaa48caa924262a7ca47c599154d52360af8136a91716c455354898ee22abc2ca8aa6a90f0ee454c872f290b2a9ca41c5951545520604c8398a22317b4888547f883e17e2a3ed1c7120e454a86cc72b21b1490e9218a9aa8f71e743ba547987c6454aa3bcaa528eb16bc553547384ba0c0aa38d44507924adc53e546f8b2a51a63b88aaea8b721f43095451905223823b8c7a30ee220b634887788ee35194556877128b60e7c3928aa90e522a643938aa30dde51a454e83cd155229f40ff8687288a5144194882d105e485447485fd0a1e1d52a34d45b061251a441e890128d62ac41ef946da2a619641bc546b8b8a466aa34c3090ec6516c2f1944528cf20ac45688d7065614243aa54658f46518a1bbc65d06ee2352a31c6910ee5518631e945f8d621b42a2ec1ed0afe177a8cbc6b3232d516e39b8aab0e721cd45528ab10b7a) (ReplayFast.packedGroup 6 0x188410e82210d36093480a823d04ea0acc2ac9213004e4fa41b24621848e00b49509041049a40541208251200e008c00d80270ab24604281806301fe395472b832302660d047c58621025a40e43ef888f285e560c81e542fab6a3ecc03380632b954a86011801b005a009c2ac9181048e00bc72a8e5725423e2ca4a9039090a573480a8249200e573c39783410c364feca178648ab9f497c11093c7285d4a8609992a0a92b52541918366a92b04842ac85032b6a3ecc0338063048e03fc09687df111e525481b9581207a572e29d8572ab0312240178e5702e257142ff925f27aa0d4499595458c061922a4ac0ff00c61564281812d0fba216cada8fb300ce091c72b840f292a109c81e85f302e25714245925f0c924f549954559ab6a3ecc123802f0ab240e41b38323063a5514ac08f8b2b9e0d449e895caab9f56047c5954506ce0c8c2ac90392b6a3ecc123802f2b9d57463078240ab9f1cb4ae495cba06e5254ae75581aa8a0d9c18e8247005a395472b81130686560438690150c3a0902a4ac53b00ce018ca088513292955162ac903906ce41041289007048e0cfc7c595cb207a4b747f695b51f6614ec033806300be5512302c68f0c09573e9ed903caaaf1144aab8426ab9b187c120455980c6017c12380ff005a395472b95cb207a57342ac8f8b25ba0d9c1b68fed06460c741a880852b9e4104126901504821884386811d1fa60624a46d48d03d5573eada8fb300ce018c01793d1206e144ca0887d70fbe47ec44785732b6a3ecc02f802f1caa395c29885392b8e118481f861b098254e43868f45023a3cec7e94559848e00b472a8e5702d244b41b595810ab24052ae6c3670dea1bbc72a8e5706821cb4803824904a240548d19040ab97091c9ed555583225552ae4c4890879571e2428464ab8b560cae055c3ab7a3c3aae0c1712b7f122c2c255bd894256ee07c80bcab7314dc0de903eab6f06247f655b5a056058c123836cab6703e487e55b1894212a4ad7c0bd1e1d56b608c802d283a0d049e355ab84824052ad4c5030a2610e481b55a78826120421c53b581ca131c2c480cb276a16daad2c0eb095202c2aaac08f0161171e3a585c72aa9568e237844cab4305548fb8144ab3f121c044559d811a037c065559b89061182ac1d583207e173c8215599820254d2acbc115029d565604b80f30179564e29e844cab0756147f695832b1b03bc81d558987de53eaac1d5832b0a3fb4ac6958903d5560eac195851fda160cac95589ab0656147f685832b12564e0d1818f033e3c3c7e98f8b021e026488690fd030e09e4860833f20555626ac4903aab23098488255898ff21f643fb91fb0af256147f6958d0b02140cac490370a3e3e2c09593f1001604047e995691f6607147a255898ffa219c3fc885708ea129ca0684232aee130420684612071560eac28fed2b1a140c06e958901e63c3c81d81a3095a07ac3fc91f10162002ca9a8f8b0a3e40dc23a91f110ae560aac4c0dd2b0a3fb42818f452076131cac4819f1f16147c81b8475094e563e271887110da21648fd8423001e032aac4d58d2b0a3fb428181eb0fee56248fd84a7019640dc005851f2a6a3e2aac4d58d2b0a3fb428195890196002ca9a940d1f1611d428f9036ab1b56147f685790b0605640aa8f8b1f66562e086814eab131f548fd88770fee138c03281eaab0f1afc3cc55858baa410aac1c4af0346108c00780b0ab030924815833f200d55fe04c90c0a7b3013c9ec557d8036008c044557b803200840445579a25a04e21a0c34106621c32abbc46f0986138a9dfd1f1277d55d600580b0aae7013c207929eaae3099c324413b82760ccc1a1870ca7e305649f8556f823a061aab6c33b221555ae04d809d0cfd55a626380caa7a312249e85487858a032212ac255290d559e26280caaacb0afc064552180725482ab1c03902b611eca905561881e184422753c1821e4f02aafc08d095202caa6ac69529a955763938776aab703cc87e5559807e03e4044555790ae218aaaac6bf0f35554e1d083dd11a55546388876ea423171c908554f8e820f8c8ed9152a7af0f3c9eb554d8d1e488a92cd2592a9a553c2d1859f15f5553eaa68b190b4a3372aa6c59d0b2a166457b554b8206065428a9408aa9311ac040885527d6128405e55478a760512149c28901650a2e1458653052555160cf851123f307ac8fc8572aa8718041a9554180620882a9fc155020e47dc0a1553d820606540ad85112a775254095553989a61182a9bc26704be181a9e5c153020206549e542d180fa02042c240a181420b4406d5535833e44be0f5912f025554ce24084d3255554c601e8477234d366604880c89b1b36640d0818d1b1954be15782b501f602f2a96c53b1be94fd607393f4aa57098c4665529813e457aa5dd5032975549e7198e69064e3732a92c0e11b7d543e0a981010285489ea878eb308ea3b12718ce31244e39029afc32726bd548e0ae81591bb154868d3951f8fba04aa6ccce0903163662a8ec043007e0ad2a8dc0e72a33023c05755179cd20ffc728415f82be043409c55158106085493a55138bda17ac13393650c914e061b3938106d938c6128824d1c61544601e803b1c71543e23e84791d5947ae0f891eaaa1b54340ce818d1b9154366e881891c11542e9b09176aa13039c0778d9ea77f)))) (q (q (ReplayFast.packedGroup 6 0x118426094091f6604540b28fd32afa034ca0bcf4500924bbc79d54098072156407793eca7e703bc2a98fb327db012c9f5d1a70ffa07aa9ecd03b0ab20adc82091f71f1600e49dd8fed01de4f643fd819f03d63fb29ddd3bb0ba240fa9ddd3eb20724eec7d982b7208240ec23e816f23ee3e2c29e84c327da121c81b840f089a21a43f587c2a7db130c29e804b0ab2008c00d955901123c3c06e80f527fa43cc7a291fb2acd4fae9dd8fb300960adc820903b08fa05bc8fb85590046006c241955901123c3c06e80f527fa3d148fd808d0ba255a481f53bb82de008c00d93bb2072120c0f78088a77704547e982b7208240ec23e816f23ee3e2c01c855901fe008c00d802f009e4eec81b8487224255640448f0f01ba023c9ec95210f8a140c05884a108714eee02781151fa611f401c855927763c3c0c8808f01d6481cad253bb822a3f4c01395bd2a9547de7c5815100ca054c0ad8fb3207a40ac08a8fd323ee3c3c0c8808f27d640dca609039081e4eec81d53eb822e00bc72a8e57090e4faca0e8519087a1cb41b553eb8aaa55ca9ddc4a92b4a1f1442c93baa3ef3e2c0a98fb302b640f40ac8fed00ca054415b9041004e008c01695590906121c81c90372076103c30095bd23ee218c42b93bb8a2a108a8fbc40f2ac2113cae890148c03130c262903f03a63d1215bcf8b0046180415b815902b63fb4a17903c856f18049dd82b71f1600e42ac802300364fac81e848b285e3fb4a4a80892ae6037407985311e8a40ec8fb87c31f6604542a98fd32072024423792ef2acd4fae9dd82b71f16156407f801b0a2204ac3ee885b2812505c25093f3206e11dca9893eb2072441495093eca82f3e2c15b93bb0c021444a7094098ab203fca0b53f381fe144409587df111e4eec2ac80232076558c23d80e501ba03bc7a2857323563fb429881611f664f5629c853b207e54cc81c46019f160adc9dd8f0f0c0250249f9903d01fe1564ae993d4a82f03749ea53f3a776156407f8023003600bc24585ff206e505c7d98153292a022406e93f32a4155ceac18584a82f122c9dd855901fe008c00d816501120374a0b952108da40e4a60d5832931505e08a8fd3011e006c245802302ca022403281591fda40acaec80f52b8a40ec7a285310aa640e42079416a8133e2c72a8e572812054c0ad8fb3207a40acac0941ca8133c3cae98f8b056e3c3c3009409095a40eaa04d3bb01fe1564a90846b02561f743e3802f1caa395c058808f1fa6047408d870d281240f49fd903908de40eaa04c0ff0ab24f56ab1903aa4bf186c23146019f1655cc2818f8b005e122c28a90370bfe525472b8e550916009c011801b005a161427f86010e1a4f5481546018c021bfc1a8925f205544060b894c0856f3e2c8809409056e008ca1795738a2240f2a17c48b0c4144067c591012813067c7f651019f164404a0482b783523c3a156c2ad0cda0adaa04c0232ab24a860b6902aa243008c08a8fd3031206447f68f0f02c25562880c08108d612142458489207240ec81e903702b644847d98115220256dc7e95121891640f40ad8485207211ac07f95b52541440601c8559004e04547e981911e1e06e405e8f4509425022300cf8b0c023ecc08a8fd322420654880540981ca55ca890c02f0a064f4428a9036a2033e2c3008fb32b5a4eec8808fed02c250bc2ac80ff004e006c8909521206e037488290392076502407584a12b5d56b672a8e5702b640f481595ad2b031554ae253bb805a5602890c6011f6644047f68161285e3e2c2ac80ff0046395472b93bb235640e406e804f2a4144063008fb3023200b40179121206e4f4430191012ba94486890903aab03013c02690392b9a4052890c6011f6604547e98f8b01de560481e816509164482ac0c0ef0312056407f8513225d44867c581592b0618047d98e551cae50bc08b8f8b0072156401694990b0a40e429885550a9e013ca0e95ad207e1ea49e39121098621843078452a85f395472b942f20724eec9f990368c03395472b958120724eec81b860127e711d481d53798ff207aa300d58120721214017860127f64de403e902b004e008c00d802d1caa395cae284ff06820daa9bcc01b292a4412300ce571caa560481c93bb206e3e2c81e85132bae180481585f302a6012c01c85592b9e01a442f842909424de49f955d980fa556478784a920754fce0a98559004e006c88280bd02da3c3c9f98fec8c03575c30085f31f16395c72a958120724eec81b851302a6012c01c8559004e006c191831d043650441a687dd10b6469c21480dd0942441405f816d1e1e039c7f655d79cae3954ac09039277640dc7c58153009600e42ac802d04420c8ca0887dd234e40acae7c01b01ba44140b693eca77712140138023003600b401793d10c064604110831d0e5e4eec38655819f16009c011801b005a00bca179581207a573c81b93d10c064604aeac2210e5e14a2ae9c0eb2075573e0a980ff005a103c28995cf28220c8c11085f3084e56d442a55cf81fe1f5cadac7e12a8d5606a4a836d205555262988584a92b05c4815542f88e211b481e9101206d4fb6ac68feca7d34fb42285101891600b401793d10c06088418e958122014a860a9804b0ab2009c244903b206e4ff4aa48f0e8ab31564815462182de55622acd2a120820944803802d048e) (q (ReplayFast.packedGroup 6 0x46622985ff2071045e01780091f66046408b82b7207517fe00494c11f65114e0048fb3000e020c043802f1caa395c229847108da11cc81e9037208217fcab985552839114e00384531e8b504480a445388a63d140048fb303a605340dc80091f6604547e9810d1f163fb40c4903f0c031624592445380123ecc2298601207540d60048fb3021a3e2c08a81951fa5114e003903508a61844acf503580123ecc027811b021a3e2c01c855910c24fcc3d4411b80123ecc0868f8b000e020c043815b207a0534ab94009800e020c04380090a62046c0ab8f0e8237002400380870a62020c08d8f0faae640f208ec11d279d046e00485310096001c0438559005e14ec29c9039207e1184a98953909823d1481d847b02363f4c0878f8b00721ee43e28871021e3e2c8fb8006846712b40d48015811a005208dc0090a7240fc29d9039005e001c043853108c240ec23d95391e8a1304a98804b0ab23cec3e787b90076401c12f902a82271a6486c401581be02c2004c11b1fda40ec00a81570011044634c8606802b012c003807f0ab203fc013802f002a3e2c0888113056e08cc0a287e70fd61f8489091a7111e4ff481b803b1e1e43f480395150a06147c2b9903c846700547c5810f1fa6046c7f6800700fe03fc01380eb01ca3c3c7a293bb21fa565481f86a1028a1fac4228233202a446c13a93d501b508ce07f80e51e8a03ac78780151f16046c7f681450fd621143f48813037e40d49dd903f021e3f4c1ac823327ab13042da460f881e568a119c00700fe009c87e80870ab200bca7d82b904ea08cc860860f04c2118c9ea401582363fb4003807f010e156407f802f27f6561407580e51e1e3d14a7d81c1037e0ae40a2903f206a1fa43f3881310ca525480a8359046608bc307801508c640e4ad4c4c32b45561602587c30fce00e42ac91a72b52001a9fdc0390096001c2ac93fb2b0a469cad4c47d2b3f4104133902aab0b046c7f680e51e8a56140d98fd2ab0b03947a284c102363fb407f81450fd621140e0903f0b6b16242da5495800e504612c902aa3ef47dc78784ad0352023405851f780fe56049d9411b80961564017815523ee3f4c08e811b021e3e2c01c903b01de0adc8d393fb8fce1f0a8fbd1f720754f5681c8611208147de07f818f01de5682890c03d08ea469a003c007207506060c080b0800f52547f68007021a3ecc0878fd3022604442ac80ff005e03bc15b91211e1e4fec01e903723ee03cca08903d031e568429893d4a823008c00d816b2b3d47de9fd800523ee410401780070222044c15b94951fda03bc0878fd3005a3d14ac29039254213143e788532822113aac2d3fb007a40dca4a8fed01de001c0868fb3021e3f4c07f802f0902063cad0853103b6560e2e18460a813120c04453fb8ab2001c0878fd3021a3ecca4a8fed005e044408982b702aa012c07791a70ffa4fb60c781eaa5430244ab351f7805e001c0888113056e52547f680ef021a3ecc0aa804b0ab203fc95087a90fc247dc0a290390a62551c81e816b091655ca950c007005a00bc01e803b206e401c9e88603026608828fbc48501fe1564003810f1fa604347d994951fda00bc0888113056e448478780ef02aa008c8fd87e1028a14c4230902b0982449479d80f31e890ade235847d08de410415b9038a243062c01b80ef02aa4fb215bce551cae11d423d9037207a17fc9fd870c8013561481e4007a0763e2c890903d0a224a8408a8fd31f160654950958302c2502415b9041224240f423f91f71f16156407f80270046006ca90812b009e012400380090fba40e47a287c710b603d40448481206e5694ae18422ab0750249509121207a47dc7c58fed022a3f4c0c480ff0a2244baa04d2a127b340ec07780e51fda06e47a252a1856e4104890903d08fe47dc7c5855901fe3ecc02592a127b240dc2899521281214e481f9531aa6240eaa04c12b0fbe223c23f8572a7b34a847d9804b056e4104890903d08fe47dc7c580390ab24f64a4a8fed0a22502481d53d9809600e42ac80ff005e14c429c853b207e40e4240846127b213043dc9521207621c4ad495818942138aab0c7e30fb24dfaaa5c86900d1525696e902aa823183c30895aaa5433ecc890903d254240e429d82b72082448481e91f71f1611fc2889494a5433ecc15b9041224240f423f91f71f16009c9508081090240ec81b85132b62525429c903f282254c607793bb1fd95046890903d1f16144c02582b7208211fc8fb80390ab200b48d387b50fba215ca088429064617cc2fa8221200d52562b988850fc21f0aa04c0ef0f754eee07281c11e894a867c5819f1fda4eec2988fb300960adc8209121207a11fc8fb8f8b0072156407f8023003605143f391a701ba4a8404453f381ca40ea9ddcfb32776012c15b9041224240f423f91f71f1600e42ac802300361f9c8d380dd0112067c9508feca7b354e481d80e51e894eee017846109823ecc02582b72082448481e847f23ee3e2c01c855901fe00b40a281430a7240fca9c903b1e8a03943d491fb1e76033c7e982b9047a40541ac81cf206944868fb82b720823e2c01c855901fe4eec7f693d92072120c81d80ef08fa4fcc8908fb300961ea43f081450a6240ac0b89572a7e70adc820903b08fa4eec7f680ef27b240e424191f71f1600e42ac802f27e6) (ReplayFast.packedGroup 6 0x181ab24c3a507462a52b23c4870bb159162448438ac87125425d530f8e5a4c3ab20c5e3294958fe33586d4a6471cec991563d8e9a4872b1dc0ad0d1a0a3ab1cc08300fa0c0ab1bcd010b2635eab1ac68d118558ce1318302ac631e843d1906eac5f12b4275562d882a127ab15c169277158a613c831907920e6a962c3c92589589e2498590ac4b0eec5c54fa58a2a3e92b11c4b1096619fab10c4172229587e2f28745045a54e2b0ec3cd04f21a7c1cd86f70ef5586eab580bcac33415481683ff1fe9585ea9780990569585624a9192ac2703ec06156118cca19c425a560f890e10f2b04c69d23593fb67f6839a96af58241dd83b716ad58361098032ac170fbcaf3560995920ed454b4f0190ee138a774cf01033e068c77456078e7215a43aa56058c5607ec30356039592165c61856018b2e3572837d06f168d117602b845d0065516ea2d8752a0df165c6bd4fbfa0f23efc29e906eabff029c04c84baabfb16842cb8cf2abf7014c02881e09acb35e469585ad1ac954c60179530abf31d8427888d4abef31d42cb8adcabeb165c589524386da0d3a10ec60d24860872af9c2f9229957c639a873f1a6957be34986b5092a497426b955b292612e28c9c6c3232557b613f83ef073957ae24a869324ba556c25d55e98132030241ac6950dad0b261ad82c9103a20d2a1bc6ef286d4af613b92bcabcf09fc89540d381a61372af2c741217a439c8a986592381578e34187190bf5578634382e9051e062c20355df920e21444808833080a05541ae538f8e6a1c4442488470f5a42f49c7876eabbb010c03c804100ee0db41a45381a7020d2aaedc20f03f1576620285672baf07942ec55d58d2a574e13c82aea9c70e840ff83a929c648d2ae8c3b505d209ac93255cf874e09bc92891c32381494e3169252ab9b0e9c3b788ef21ce0f7c3a091c10cb24ab2ae2c6b704ea0be434a82dd06a60abaad8c8ef0cb256c2a40c2750d2a19fa9cdc48508c12aae3508aab27360aca783c0ad07823c1aa24c0c1013652028dfc69f04f246fa956d2ad22a54c7ea1191c3263d0ea618483a9289156d639d8752ab570e94ad5526f8ed249ba89cc5e5227144ce3859132a1b313e486c512f82b244baaccc1552b3104ee0b4813aa5e31cd4978553582b254d2a3ec74128f956861d095b4a7e711ec9f95565820e56829dac0912769395e39a8e568cbf0244ab2414980ee05221bbc65f06ed50d63969434a74319549d055b7861e56da950c0e525410a4e0748292aacf0394ab3556981ca55a2aa3c1572a8d557e072955ea6bf09249af558982aa53a2a5dc03f29754ec606f93b0a80b0934a02546f8b2e51baa2ec5bf28b9515e2e19456a78b122c9e2528f8e6e4a3aab9c1652ae5530613094c0a83b1214a0e53fb84c24fea80ac3cb20294f1e13093c6aa3703ccac453c182d64f02a30c18b2a3523ae35388eaa6bb1a3ca305335879a4cd27f7c25d26b92a760728fee89cf03c427348db8e7a236a3e1c1530f85234639e88d0919f1d2c46748cb8d66232a462c763118904fe0b3813e9167010445946db8db62a72171c7a305c5556e04b955aab87059c9dc54938902524aa7dc0f329f520963a48824a5af1cb496b55bd8d3a42ea955c481255544d60f99134a263120489851238086448aadcc6c301b20b92a3ec3e928fa4502adbc26d07d20de2972c31d25c948d638b9234aa77056ca9d55b587ba4864aa9531985f24c62ad8d0e706f14a5e3229296ab5f0f3c98d55ad833e1012ad5c3df02f251f41be559f8c96194c9cf51d984c64762ac6c6bd0c4d561612e821caae715540a75545a8160e6c13f823caa732354418835aaa6310e4088843c8f5311ec07887a88c171cac30555158d3a1dea876c3a121d953062449544a95f14dca6094af0ae5530629b84c3089952de0438085047a00b40a754958096055c3dc544b810e020435b8302814707c410140a181ee036c05080a2a83b187c2315417898e033aa08c6b50daa4ff633584daa7f7180c110537f8206056c0ca937ea7e7131c27153d98d2a1b529eac13924ea009cabe821521f94f3e07d8f44a79b232427153c38cca19cc15753bb814e029433f52e5863600ca963c1f3278547de35a849522431a4c33f50ed8612554ca71832aa1b34f94294852725ca1582820c769258d40f61dc925125224a3a81dc3a3289540e607087cf07ca033a81bc5270a4a1cbc88642e38d2244f216dc2e30ce60b6a81ac697296d405689587291fdb19b43bd4e559caa12d27e9c5ef0bd610f27d9c53b21153e2e07c8f45813243f2787c69304ca46ac25a4e578e2252b246ec26f11b9395635090fd096d17fe85e915c8aeb112c31690ec8ab305f43f687d688a711d420784c32b25046e0a993cc8233469c4458574822f13748a295a7223a1aec26d40098872569c20a84d6800f001c0438083023214c478780091f6604347c581170a22046408d80091f6604347c5855901fe114c81c804f206a5484ac695b91fd9114e08c8531023600247d9810d1f1600e408a8fd3000e021c2ac802f08c21304229941708a6001c08d80091f6604347c5855901fe17fca90804d1e8917fe0048fb3021a3e2c08a8fd3031206e47f6445380124f647d94119823240f40048fb3021a3e2c2889035023240f408b811b00123ecc0868f8b01fe54ea15bc68f0c0d))) (q (ReplayFast.packedGroup 6 0x5dfe1b883d4aefb5df41e7839f0d221c541f4873b061e1e8caf286ed273e211c46f84f1080656d4173862b0da61a8c35b947d04da2d22bbec3670d221c541cf87a32efa49561f4877d06e2579483288df07ee56d435b82f924a95df61b883d0aef709b4355947ca60b117c982577987d24bb4adb817917155dde35585b10f0d5cf655c973d157d5dd639d9706aee71aac2d98786aed71ab4bb55707861e0fa4b8357719f423dfc0c681a11eea4ecc778576f84ea0b7abb6d59505bd5dae3558bceaed318ac36c46278d62189abb3c6b123415d96320874d0d62116431157638ace177aa16c26905ce50b2b8ac74d2e295d861f4974907522b1a46ec6ad11b95d7e2dd92baaebb1654574575b8d324594019842d09695d6613c8302ac1b1a3c396960ca0d315a48345757ab3e4ab2baac76907361c248fb57538d2a1b4aba8c22706b55d3e4158328a27f1ac489f543386320d44087943283b3014c02881d8ae9b0fb4b82574b87d20c3c39a87632df24e84b485749875e56daba3c26d28f95d16116883d10660d6ab9ec3e9061e16c4b9e5743ab2a0ac2ba0d45325815cd61379734ae7f39eca29534d879644ac336934cac6b1d8c136848f2c695cf627886ab0f0e23fcb6c973b873e1de28dcc71523715ce612d8242ab770264add539f87d61ab4137939eae6f439c4585667acce1642b9ac6af091e231ab4cc4932d315cce06c81e0a307460c48057318d2a0ac2b97c42d083951b685e90e728d95cb631688daa5634c9c958949aae571a5415952b38d4a185a47dc3b104da1a2c47d513f8e7215a42778881115a14fc959913eae53591404457278de617ac891834aae4b584c36b57238e961c32a26c69128994e8e34683df27455c8635596eeadff1cd4b7f53a384da4e8ab06d6452c194bf613582e925f95c7e85e8814ae3b1cd4b89571b815a3c7a9d1c6ab091e4e8ab8cc68b2b995c5e8c292caae2b0d740a0855eae270f94b8257118e9a49ba3bbc7290eed0c5e31e9326862b0c5c18a87a510020802b87c6910ef55156a2a86d0ae1b098c96e570b915a2144b5c57098d6a1b52b6fc4f10e6a1d7c38a95f92a72238411396df2b691bb63af86ecae0f567cae656e789de5b9cb6cc76321aa5b62b82c6ad22a55afeb5f96d0ae070eec13595e0ae03524c83556ff876a23cab7ec69d2db95bee1ef87350ebe0c241d093a128ce5be641e96f88ddb4e8437688d7238e5be6480946ca74319749d056f7877623ca43ec62d251e21f446d56f581aa02a2b79c1e103ba027c06d56f18d6e4652b77c68b077a4ab2a40c6b729015bb612b8302add715a47cc56e98ece1b048ca56e791c2581ab72c51320d9172e2e58796adc7519c47a56e182f2447ab6fc62b24395b763948772ad675acc1ce56db871a19fab6cd6af11a95b5e31e86d4adab1d2c2e59168ada715a4b6256d18d26590ab67c4c50a7d4b2e1de92e28973125425c44f3a59613ca08ed3bb02394b2e96596c4ad8f5b1c5c056cdad8a514c46f56cb87e24a1aa29c73b28a54e263b1830f0e764e24b6256c78e961b04b6348258b9a2092b63c5cb2d8d591602280430c195836b069644ad931b04b63c3f50f355b1639d8754a91b0624a4656698d164adc174826b2cd223dab61c7510a1e17e2b18c7a12d3e58c2971c3e125c55b061dc83bf15915afeaad84d8ac7709ac174963aad7b15bc2b893eaad7703b412993eaad7356d4201862b2d6f0b9c36a56b5874e1d741ed830f0e8e193c877876ead6709e41eb56b18b865852b57c65d0dd20de2b56c3e113c95aae1ce839906320f5ab54c5f508495a9e09389d0ad4b11f427156a384fe0fbc1cc56a1863257b2b4fc5950b462cd2b4ed1c3256d5a6e17988230fcd09ce2d183a70e365a6c13986532aa15a6e2d183a70e361cec18791c104e620f4aa888ad0c9e14143aa56998d5e230ab4bc59515a95a5602a80570c51204633e82b0845f08bc40887e684e723bc87388f5115a20cc39d830f09e64704b03875506ba09cc2b893ac8b7b1d2c2de9310ad231cecb48569381da1edab48c30728cd5a3e06c84dcad1b16542d18b30993b451426b423f83e608fa5ffcbff25fe3272b45c3bf15d15a262d1856916495a1e2af822702820d82a64c35d06c20c4402694c904615a168fe81ea8303023c073818b03015236081815929195a0e4388859084959fe0bc83a52cfd5a06896813cacff13cc643567d87ba09bc1be52978e5a4a5ab3dd165096959e691792cb2b6913ce1ed92ec86ef0e9438a873b061e0f6c201884b109220cc45690d506ba1d54b0391c125da15c4138827302ea0ddc0a284f3002e1f9ab3bc3a107b65964201567583d21edab39c031085a087289fc715227d59c6330837cac0f1c54b03565f8e2a597a91ac3a1246959be04c8186acdb009c09c566b8d86135a89fc739227d3c6e78d84a71e31047608e8186acd320641475219874648641d456678cb6235ab32c597197d4e461d09390acc718acada566189e232fab2fc5e50e6e57e2aedc31b2bb5597635c87490c49596e3b188951136235c8e3865d0701596639d83a106121d8c425884928ce435432e91c0a8cf1c54a334439890e10e2b2bc7b9280159562cb8c74aca70e9459955db84ee576ab28c66b0cfa0ad2b27c493223d09f613e964d847607e2b25c043007e0ab2b22d3ef2c8a) (q (ReplayFast.packedGroup 6 0x5dc85d46198d3e42ea217c3a507422afa002c00502130e9cbbd4005861e1cec1f4890110660d8c483885111fe4354456922f06b60424002964913122df49cf84032bbe101438a824b01da56d4b62847f0f6d0016084842f000a1c4c38a8d46800b2404456883307d20c3c39d835b044e04242178619120e21441d28405080603b4125835d11fe435497681072bbe4e8486c93ed06460d8c48192150ec656d4b6288d70c5611fc29a80050a0e272a30ccb3916421c4c94796072b6a2cfc594862b2c7910be08493ed120222b40bb92ff285a18ac1d295b50e2a2c82084c8ff21aa48bc08496492ef22a52084c90110660fa4187873b06b6089c47f90d5021210bc86c8b390e26186286cc3a52e95186645695b50c561cec18787631672178c94788d72efa13d4594442f861e1cec1f4890110660d740a093ed115a05dc97f942d0c560e943ac8567085e2ca429d936d0c7a2cfa217d0db12be4b5c02292ff0c5610d4217869b043617ac39784f921b24a0ca1b870525ca44e42b0827b167e1864ab582b4a1b34d9ca9b912521b1042608487131ada4fb40bb9653285b241c42888ff21aa0fa48a0942d08050426480883307d20c3c39d93ed0a060d7445687632b6a5b14315847f25fe35b42f188d702125d8629a920ca7db241c42888ff21aa240441983e90e760c3cbb0835b2f1e4e7c97684032bbe101407693ecaf1f0e941d08ac6846356d41ae835b049a08c2bc6c41308754c8686a9167264152ae39594aaaf1718ac186c6950d6e0c32bc4c6b70da55dfe1b3907caefb58f459f558d88865632b6bc6b12dad5d46344868315f951fe36a84b50c5651fa957c72b242610dc31592af0a494c1e35a9306a41b055c9064363809a012c1b1516b8e5614b4294843522d525ce39785250a5210c44b94231920222b43aa882b07564e7c19486ed065608c429a87e90f8559d6294852d0b0210ea990d3210b2156de8a9974d0d562f32a61c5e30d0a1d8c356826f11854d2e38b95b4a28712441b45107915a5be2528c5c30bb928ae243852c92e704d404448238c56204e38986850bf5198634f95ae84e31b0cb3a423183e2204a0bbc661046205dc1cf83e9061e1cecb7c88332ef64e7c4b988231456293447f827121aa5d2a526c5c307d21cec1879153239245dc35185af149a13e42bc949b24c2036413a94c2949b1cec5ee8d6101b20be4ba89106945725ccbbf4823873e0fa4187873b2df220ccbbd939f12e62f8c5c595e50d86036413a835b108e089c9a584028cc325cc1b8828707a9111639d830f088a2f72224c73b061e2f8c222d03b01b20d6c17384db044e5df20bbc39f07d20c3c39d96f910665dec11889732b6e5c540bb8271873e0fa44838851061e1cecb7c8833273e577c1ad8403080a03b44114177873e25cc118977b07d20c3c39d96f910665c5447f90d5228209c4330865904d24bb40b9890710a2240c4359789273e0dc41ea817702f205d45f195df06ba0d6c2018405044e0b9c12581e92bb611242df8445018a28aa224c1e5028229345288a53149e076c06280d5088a14c451394df02661f8c019840d0f4d11166908a4d14a2475c6ad84cd089211148a1571587d21cec1879153239245dc35585ab23ae5c54693578992e60dc41e955b7873e0fa4187873b2df220ccbbd823112e609b4adb947d238e1a9435589071a4e47242d591d72e2b13e42bc97149047208c0f5578784ea1adc17c82dcaf0b471c48388410f5e13d42d787870cae1642bc1cb132eee2ccabc0c55f14bb1d348984a2b8d6e0b7a513c4f90af215742af86ef0e9a44c429548bd8af2176a118c97314ba0e7c39d830f273e5dec5eb8a2714560fa4b7c88bd10661df41b886b72bca0d741ad8847044e100c20282e704960554076978116fa0bcc3db827510420b7c16e880f272a3434355947d04e208c4223863111a15e061f4839f2bca211c20182e7061e1cecb7c883306b6089c4b98a5d273e5dec5eb86b704da56dca3e91c70d56241c68693370b56464c06c977d8cfa0b7abbdc73b0e225c1a9f6d3ed1047092c3fe882305e5495627c9254ae9705e4976497385c625cab3ac0d905bd25ce1cf83e912e65794b4d884705ce100a684c2f92d3525ce68489730e2e29741cf83e90e7659d4355915311fe4354976974b079e2a240bc8b74ae971cec52e89730e2e1a441cf830f273e2e6cba586b70f465dd617c86d6aceb2dbc1e78c149a130e7c52e89730e2640ec173826d28fa1aac35286a305c659d4684969b8d221e8c91f4d099a1218f468356758d2213de3d186d2800b15cc3dd8885000a13da92ac579293525ce171897292ef537c076969a9027204c4048231251e080a4b9d775073e25ccadb90e7108e09b4a3e86a30d220fa4187873b2df222b4b5c4973873e0fa4187873b2df222b4419939f14ba49541e78a8912e625dcaf296c52b6a0d741ad884708fe09340ab84032cea101292ac69114ba0e7c1b38b510f464952bbac39f0e760fa418786ed2df222b4419882b14ba56d4195875506ba04040a9847f0a6a4832ba5cc152ef62d4252ec39f07d21cec18783710e2a5df4af286ed2df25d2c458884711be20cc20284032d8a56d41ae815501da15bc283862b07aa272e187873b07d25be4419835d00960d6c125959f273e5dd414387b70076272c2fe92ff14b9) (ReplayFast.packedGroup 6 0x25960028a2d05c611244b296451af61c441b1c3db061e042439d94230ca620c442488e106c60d741ad8405080656d40aa824b03d211fcaef95e492cb0a1c002844907b60c3c39d896112ca2d1c38894230ca620c442488e106ba0d6c20284032b6a055412580ed0c5611fc3db92ff2b9e2ceab24c7111af5591600284f30e261c446bf90db2c77166c68044f387b60c3c08487630e7643640bc883d1082439c2798833115a1ebc423836306ba0d6cada840502aa11fc12681e92bca13d429c9666abcb483400187baab5b0e941d18a9694635d0c16f4a2d821200145918a2d1aa654dc61193731a860e941ed830f21b220f4873882b108e56b41954a2d874a00140848a31145a0f6c187873b0e22194ca118831109223841ae835b080a100cada8155049607a423f87bb2bbf14d4b5a55af82f2350aa9bc72928c9548634986d6a9670404a904653874e194aa1dd69d245d124624888c2a85b13d4b5a54238e225b144708653a1aa1eb48e086530edd505e3849726a8271da4b7853f3877658ea9f6c4792d514f5e34c9672a75f0e9cb2453a181ca4fca9c9c0e5282d197e071865e829301bc0a452558b7649529c4c68f2dad4d5639f9772a5671cf495945cb8e96172a25cc69309714c963439324a37f0f348df5339a20a022402884dca60b0134a0951638ed2458a97cc71929654bb6389943aa54f18f4909528189f215e4940524d97ba2fac2258bcea4835bcc07b81e0a3930c3cba29240a27317149f150bb96d21984606503b897612dc9f084972b9246821bfc8951136235c8e3865d06fd3c3e34986d11e1e1b5a766c26106912df65be85930b422afa5becc0d0b2e2ada5a8c64d284529366ad8597165128de35991a094670b4cb7649778d2e5912217c63d0c110dee04893ac84e71e84467410b8b761762084c97706f60c3c39d83db021610bc0029631119e04241398d5a92ef28cc1d383a5085e0014b1888cf02121c54281830f09e22ca4b03856911c24e24b2f8e7b1d9a25dc59f4a3387460e9c1d0842f000a58c446781090e2a140c6178b8b1ab64e4c2b493890bc639ec7668d6d2b824bfa4bbc171254e16121bbc6952ee904264bb837b061e1cec1ed810b085e1e7434886b30b8a465c95c8b25021228dc5198d5706ee493497c4977885e1e74348973a904704049d7442f904610bc1bd83db000a09cc6bd48238d2210bc1bd80052c621c5441182e712ee0ba4b3c8be50c565e224bbc42f06f60014b1883db0ec605dc191965906ce101473d9691107a2cd40c792ec904710bc1bd80052c6240ecb3b8176885f001422483a5085d1dd6137837886f70014b1884f10b2e0f6c38a873b061e1d8c08596d910622124470835d080a100cb6281e501da159cab2965b06f620f42ed88d70b56196c2c8442fac620e841d1842e88930e941d38b46885f2a5c3308ac882ef2e343308c3082171c54b734109a7c62f6a002c73b061e0fa40bb800522a61954084810b0e2a112434887a324461dd431587292b6a0d9c470905d2bf210ba224c10b02120fa439d800522a61aac0bb86910f461dd439483672df641741d28ab8888b0be416f410b821205dc08586910f461dd4394836721764172138c47f2419042e17181098212042c38a83e90e7600148a986ab0d4619548bb91c9061e1d8c2228271089213c42d786ed2a720e8c9aa8227260a2e4a138c30f07d200148e491770e76454c32a86ab02165d3438a84450d46192c0bb827110462f8c2d796df0e9a2f72411c6950e2a1cec13a82f9055e4f64b6b81fb0c5656d447388e1242a57e42fd8d6c84e30fa418787631ae62fac278827505f254e41138270888b34848eb8d270e9a5b7a085c109021600148e485ab07d21cec8a986ab0d465d348bb830f104659244bb96f92bca112441988470b5e10140f285d90af211145c14449800a47242d583e90e76454c351974d171648bc41e883308910c5e23f87ba8217042400291c90b560fa439d91530d561a8cba69177104625dc5a885af02161c4c526883121aa436459c8b3f062e2ca25a8cd7317c609d417c869504e21b5406c861f09b925de084800507d21cec18797832e2a0e9441996f8904716ac6a58d4117ae34342d78d3708be5a3a085c3e90e7600148a986550cb247241878763021508c60fd882282eb0be49ec410b82160e0441e858711ad042e0028589239100160bb83e90e760c3c48088ff106622b486a8005021648bc1ad8227046205d481a8b5082eb240441983e9061e1cec1ad88ad04621c54ada824d2c0e0d7447f90d5245e241c42883a5273e4bb4201840502ea25da5a8c7152b6a18acb03873b151e2a2c2f1862d2c7a57e45974231800a05dcb8788ff21aa48bc08580050e1e1c9c3948b7d04622d425bec90110660fa4187873b06b60d7447f90d5245e042c0028363120e2144456882b0e1e1c9c39495b52d8a2d4423f824d02ae2df24c4c6910f461de2085c00502ee1a7c085870f0ef5042e00293d70e76240408588ad2b6a18acb7d80050d3e05dc1b387a3244641741d2973c8217001434f810b0f4656ba085c901115a5b14ada847f061e1cec1f4883306ba262447f90d521764bb4376810b2ec142ee1d283a1157508c648088ad10660fa439d830f04612df61d0933908061014376832b021603b4a9049cb87420ca24c4c0050d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f562ce86da976f12546a386832cf20b3c2d587350e5a1cbc38786f30de2454c48192150d2657bc8fb86b52c860a5ca3f456f8d461ab4b788bb6868716ac1d383df24ae4ab48bc8bd30d562f542d78bc925762f4219ec2cf2cf21cbcb588343000a0cf21a1d6b1059e1cbc1a183ef194a16c464b43438e5e0b3cb58833d07c60d0c682859d160d0d0e6a38683059e59e439a870f0d5616c495696ef077e0d0a19ecc5f0b62314a167d6790e6a351c396872f0e1e5c541678683067a5cfc2b79251295a23bc35586ad217a1e0c1ec83e31f565ac46294fab976e2f2496285c32bdd15be16783bd077e1c3c3978d472cf20cf4b9f8ae515124b14b1481cf036a2b442ec856725e10d0e1a18ae8867b0b3c2d1833d2d2d0d0e9628a8c867b0cf4b3c82cf0b2a1c3cb4492f0867b0cf41a185bf2cf21c3c978872d0e5e1bd437785670a1e14442ad94931f550cf62df833c868342e42ea9002867b59e4396872f0e1e1bd437792f10ace143cb80855a859f5c54b3c875f1a8e1cb4394872f0e1e1bd437782cf2a8a00141f192f1266e159c2b48903120222b4947856f194e35842df855b0abe524c0a5833d0a1e41aa19ec6f50e5235cc6a385e30e5a1cbc37986f10dde0cf41a094fd2c1657545f58b932bde1a1c13596991a4d15beb3c870f2a8a0f8c99b8901115a56d4315883325e2159c39a86f50dde5a1cb3c8d470e1e55141f19337120222b4ada86370c56241c42888332e2a0b3c97885690ae215bc39a80050bc61ca43778cb3147a29046ad86b1243a4a04b6f82272e960b9c189836117ba102486794df01c249f2aa2c7292bee0b3eb3c87350e521cbc167878307c6318a167d7150d2659e439a8d470e521cbc37b86f30de21bbc48088ff120e20cc8b388512cee18ac3168d4b0d624874940822705ce095c63182cf000a0f8c33f8cab06b6100c6a0848d0dd60e7c2c881732a8959de48088ad2cf21ca4397870f2ced5de665e9775800a31d2bb9c59f18955cfe39a83a72e7d5db637a86ef1ae6356cb43d21d0b7e5a1a8dcc8bf242a494c8dc8c4eaec3001462e574f800a314aba6c005189d45c63439170ae971c3cb3c95b50c561bdc34992812d720b4c1cf9286ae8b2f3c5ee975f17d54cf617c933cae87116c26b4bb58d561ab45da573fa4a223bc85e83df0f055cf62dd92b0ae77001456e5727800a318ab8bc2e72a415c56394872f24b12ef61f188b8975b2eb41f48bbcae1f1cfcb8956f1a2e657ba373c7850f061964373568d8b2a2c7ab3cd6790e5e5a34b7856f58f4251aab79c6f50dde16fc2b256ed8b8613728c4c5b1231143ae3af830f21d64502b3cd6790e5235da40fc81f24a159e6394872f2dda1ca42ca9678addb5bb46a756f19a7e5bb62ce8b1eadcf1d04b835299ae2e4ada6a3c72f0e5a4a6469d92991a8e1cb4397859d16354ac638786f525611b2e365867ea347468c0fc56d78d26504ab54d38f08094a666a385950b461cb45964b6b8d261a545b548db8e6e4a6446d569d87c64192b48c6ab0b621dfab47d2c5038e58a26a3c7290e5a2ce43978d470b2e35b2b3dc3f3243d59e62cb8b428bff17fc46f5677ab6a318ab39cae902122b52b33c48308c9598620f8524a3d71cacb024cc58e2e1d4a65cc7350efd329e65c8ca723d63312653c2e3194d2bb657685971971597e3958606994f329c65c565b860e1c8c46a4ca7994e165c5765659a17a5c4aa3cc74128f1594e22a84dca3d7167457642cf84ae07d4167823c901f09248f540118fca203c008564985424f3ab22c487008a014407b91d8ac0b1c5c41588ad272e58149a55603879a1862aefc167221951861fe9064a67b18ac940523184fe5bd273fcac91cfe48c461d52818d261b52918c59d186139fe34b82e3184523a677e81a91eed1a5e34b9602905f58c48fa4697a8c24a041cf871506ce0d8c18386970c5648c41e6882f259a4e5c54b81fb03fe453c59d482f860e1c5439d8827105e23a4b6296311cfe39ec28287bca4630c1c38a873b15e64cf441396311cfe39ecb3087bc8d2f1c541cf95b511c220a49cb81fb060e4b341b18af3079a2a5c9188b3b0d2e1c94303863d1682597c59a5461a8c230ec2d18ac8a8c3518418396310e2a0d9c3b084f10b2a2d1c966973f104d5186b4f8d7aa72335fc9ae8d80a5034a04b18836720ba4e441dc9435876e2d1a9c8d2812d8230ea966c3b726794a06b18882ca40f0304af4828507354446364956aa1a31a4caf68709239e504a285c27f22210416082850b2a6928c6ba788f4945b09fc9664965824214b24b0c6912b7a044c21b9435042613f4b3d48418d6e09d417c8a309043481ca3046578d6e09d417c976d056513ce0568f1486c70f6c00283710cae0d9c9c8884107a641541fb83630e2e1c4461d4363800a20841b184f31af5208615c83db000a0c3c39d8961168e577ca11865328760be4418884911c240ac1ae835b080a56d4076824b05e611fca4a882090830b8c5164657945a001439782e312ca195cb2480050892577c1b18d7a8caf001422483db061e1cecb2286df0e261c446bf8b4717321a3c86c817904da20fc41e8841103222fc41988ad0f5e0d74868862b0c7a1d646c086572502359a32bc5390a76164432b8612a1a3181c90981fb21a23402940d2812c755916002844909e6577e54b943b168d) (ReplayFast.packedGroup 6 0x19641635429876209b4a11c3eb26431ab434252cd86ce41923c3c72325990e062d784f52f0a4c841c088ff0cb21e1a9cec4f52c4d4c6641596f8a61f18ac47551478dc21dba3a1c743228d4aee24794c312051bb6277873f0dd947263a291c889bf0ea486b9354893b127406b84dea5630f7c2d7873f09ea0e940bc85912f0a59c244cc5e30d062264928529d8bda17ac3244337866e14b2941c7192b9920e61ef868590721a14370939c8d0b454c36e88388cc7178c342848f0cc549f63d789051136471c1ef86e6a4c318a431284172735490e130821ea3870c7c141839ca36355ac05d456f8d5a46c42b788470dba50a28dcc4972dad467e1678351069a097c96e5171833e0caa8a3c6a7228d450e1e4962906324c3c94190db2c55448604c8032a19f1ab41f2878690871bac37283eb1086467a835c6eb0dca1b7c1d3900387be567cbab95b10edd3eae2248af3077e332a6a5c2cf008601041a74d47859e01e4021804100ee490a63fd1c30ee928de3d08a368aeb1a9c2ba4c5b809a203a62ac3a72845290631688ea8e5f1714b6447298dd616422b7d2b7230a46c2167c2cf0dde5bd2167ca410e5e0b3c59187291aa615bcb3c8d470e1e0efc92888f5115a56d46324c498d6251c25dbc5e322e12e4e34a931895db1d8cb9a4a41859e1ca483782cf2d3d236e0848c768adf15bcb8a48d18212316a2b7cd472cf218b431582cf0e5e15bc6a18d750d6258c48d0456f8ade0b3c39788db11a1276e33e84b491b716542b748d18b3a2c8a396c739253915c66658109190d15be16787292cf2351c3168d810d6218ac3978d532c624684b1b4505821231421aac00518a90cf631688d08627315c0028c9a862318ac0bac6b702e90b3e19e83552cf20c4c6a386830622001416785ab0e6a1c3c1d383df22f249449568c7111ea1aac45692b118ad0cf6189859506790d56b3c8311000a0b3c1aa85050ade16c462a456facf20c44002835518ce1416b3c8311000a0b3c2d785b318ad0d56b3c83130622001419e82cf0b560d5406c925d0a0a16bcbb9450586aa1304b3c83130622001419e859f0a090d561aa9679067a0c4439a856f0d5a0fac8a98901115a581a2b7d679059e16bc188800517510d56189833d068f16542d18b24862759e41888005059e1ca418985af18da0b3c18985b10e5259e4188800518b215bc62796b10b561cd437986f123ee4aec13492612b562b72189d6790e525dd4188c7290e5e4964b3c835506261ca465e831117c6582c37b95ed03060d1c6a3870f0ae235cc3168c750c270f8ca8595b48ae31ca413f8a53149e1bdc37986f10d7a59348b2912086ab0c4c18882cf0e5216c42d783550ade15c4ba28bc48ae30cf416785af0b621ca42b896b12be915c666c8ce719f6036422f96ec8adf164c19e435586220c4c2b7833d059e16bc394835517ba475cb58859319cd0d5616785b12cf2351c39483550d4a1cd462c83e322a64d8494743559a8e59e4316870f0ae20d5413f83ef2b72089c46d43558ae2351cb3c862d067a1cd42f187290e1e1d4446d88e111be57e485e917706aa2eba2b8c6a51a8e59e431682cf0b561cd438786f50dde159c2ad84430c2622fc47387350ea515be19e82cf0b621ca45df8c9f2d62164c6494313867a1654189450598aa5ac46244313867a0c4c2d18ae886275c5418988f5115a0c4c47c885111de42f447b88bf2cf20c4439a870f0a0a0efc2b8960b0ade2ea22b8c3bf2cf20b3c2d587350e5a1cbc1e4857117520f8caf795b68ae30d1cb3c8d470e1e1bdc37986f12bda09fc0c1857113b2276c35b86930cfe45940fc822704765cb463845718e6a15be1f195b522a6100c31586a305ce4a02282c6db2c165ac41e48ad516162a341a1c3e32e410c4e188833d1a8e49442d1839f2c161b6a188c33d059e16acb3c87350ebe351c2f183230e1e1ab41a1856f0d065c4c1f296ef1206240448392ad0b2a485441988ad10a20efcb6186350c6e2b54b6296070ace15c4282850f11ae17f418983110076080440087e1028a0d84026880f05da575c204456f8ade0b3c2d785b1067a13c435685ab2cf21cd43af8d470bc61cb4394872f0e1e1bd4377971307ca240c4808907103a22fc41988ad11ae214457695b52d8a494c189862b0c6a18dc2b385711726157c51e8a411ac248741138361028a1f9c8d382ed081203841664b9382820d84113921d1a4e5a3c2f195ef172633ec343914295db59e439a9713120222b4481833d059e16ac6a3872d0e521cbc3798c6d18b24ac435a8c7f2de246e22b7c33d2cf21cd4394870f2e262404456856f0ad25b1463a456facf21cd4b898901115a20cc48188bf0e520f9463a96791a8e1ca438795b52d8a494c31585672ed90d0e16787290ade32f41f285b10b5e0d0a2b7c33d2cf2351c38783e50d061ab439a92ad0b2a5a2a1a1cc9f1966310c356833d2cf21cd46a391531206240445f88ad24a65cf4576433dae2a59e416785ab1a8e1ca4397833d1a8216c42d78d0d1a6e1254b58975f17ae352c1f2862d26da110c35a84d6867b351c34182cf2cf21cd4397870f067a0d0c35585b117a60f9495683bf16310d0e387872f2cf21cd46a38683067a0d0c5e486ad07ca4ab41df8b0686871c3c39796790e6a0b3c2d58d470d060cf41a1872d0de615bc5db83e517a6)) (q (ReplayFast.packedGroup 6 0x43c0194b57870e0f4a5a6c66f0cee0b742248ea885e70aec17989b3169a17ac5f485ed17d91f4e5a685eb17d208ac2f882230b1e2e82179cb57057617b42f88245058208ac1438ab11cd6394472183870496380c0c78e1d037e36d4071865f0fa60bca5abc2bb13662fcc2f58be90d061c64160839f17820c3c9548ab102f22f92537c66f0cce1b424d9c2c1136608ac33786671cd61e8c36887a3079611241fb822b0cde19d433b8a6f1b6a0b7c5cb8e71090a136473784c519420d8c6954a6f85ae2d5a4d9c9b314de1e8c5abc66f0cce1b5a537c22b2e8a539c1158b911cf126ce2f594e7045617c41118e33057626cc5378e6b0b1e2d5c5ca82e707de48646614b958cde199c27b4b578bd617c4a738223045619bc33b844916ae5accb904b9383a2047a5abc22b2e8929be5f481ff169926ce73f8c38889317b42f8825b04810b061158e6905821124a738b5688935b04a1a8c3a85831bcc1158709069617ac2f882c100e2087ca73935a85831c2415d867705820e6c224876b1f551126384867705760b041cd85ed0de608ac1a590fb0cde11245e08ccb29ce5df4a8b82df037e0b72160c2c113661126ad694e7089126ce11587091a9626ccbc48bc0936708ac3848d4b0de60d34087915f013e17b41a590fb0cde19dc16f82e52efa539c1f78cca858308ac38486f3069a52f41df83bd15622e4c54b42bb85720aec1fb822b1cd50aee11586770e1217b415d82c107363b4c1168b4113660a8470181971b2926ce16082bb0e1219dc1cd968f1da608b42f685eb1afa08ac5ca858f186a0f2c2f685eb045a35f46c0871925322e522c7c1ff1c650b062f685f1057209141158e43057217b44d9822d14de5e2215dc2b90bda3b4c4d9822d14de5e241158e510e1219dc1cd839f073a17b42f5822d1afa08ac16082bf05760ba45ca94e71b021d747018db503ae39dc2c78d749da717b42f882b9048a3b4a2c7c58f11313b4e1158e428ae352f40368f44856b15c46a9422b84560ad49be8fd2856b0d9ca89822b008a1c1c2f585ef26ce0ad4baf836d010a01bc4b9843a9d3317ac33385ef0de644f48fa843e9c9f2d1456f836315e518463088eb69beb130489848a5914a11fc23e8ec0914b229476546119d8a18447254ddf88f211fc757452b8bda17c4a4544459d5617d471d422b888a08ac38386f30a5658c42928df48a57111411595130cde1c1c33386f30da653f40b4852b1bbe37d62f585ed2d923522222d513056b05c43378667056908aea89866f0cce08ac0b882b5a9fa1b52115c2b526ca08aa1b2d7892bd90ad6a8982632e2908aea898eb31d9611dc01e85ed0be20904727804d2f263b4c14382b5088a3a641cf822b06ca4e1419183391bba39040ad8513101e28bc06e80888457013423b803d2a2617ac2f6815102da05a40b18e2f1bba37d42898d491a9a31946a9973704560d64b4996c29d3317b42f882412a26393c2228e9929ae05b40b48e2f1bba06742898b22888b19bc33b85ed00a211144d954d78cce19dca8e866f01120c049ec42b5af26544c38386770e12199c379852b02d24e141b28e99067e3eac9ad82b5297a0e6a769d5051da54d6ebc28a7a9da7544c2f885eb043e5e4c7658ed31d661c1c3798ddd0a56144c9ad8d53073e535abc9d5130f463b4abc8ccad14e331941b18d509367279c538822d13654d6e74c87090de60d449ad8ddd0a26308abc4c183030a457abc2c3bf12cd5cde6a6822d18c9456633b87090be217bc4d88bb113660f6c5e0915907390ea6992973707515e0e2458b9784ca4a725c8c5eb0bda2e5c5c8577d8bd617c4b45577b9b3612b475657738f5a4942bafc66f0bd617bc0438263250210eababc5eb0bda099cbab54d78bd617b4b1894d6aeaf122432454d79a9235346a8975724a1377ea6b8dde97db1a1c5f98bed17e20ef4baf576d916a263abafd5512eaf4a44947574b8e6e40f2ba2c6cf1cf95cf612b916cae6b01e403a8302ae5b58c46a957219ca238cc1448d94ae2b19bc33386d4ae03390c3088e6eadf30ef4b3451e18bd617c4021825d23c2087ab78c5ed0bde154c23256df8a3e5a625cbcb970c5a2e52b64cd4d0c5a3542b61d23924a15986b3085f8ad67556c16f56a784b645b2b4cc4871fa5545ea8b8e1cad2f1bec38385d30baa156ab47c5eb0be20a74b45c25d043d5a2633a87070bd6199c2f786f3090e12ec294843e904338946cd8e0b01ce05644105529822a54a21bbc6b706ed5a1eb538962acf32d1459d862d168159c6b388f7f03463bc2b38c19f2ce159de2df855cac6703f4b19567183523c0ab2cc68b2aa13e0e09381ff1f055936b598396a7fb19949fe50b787860f1c48d40098912002285ad65911bd3d9e7b384c921693da685c90b7098a3da2b1bc6b500ae01441664cb98d5632e235cc6b90e925a528abd19322ad56460219590ac57120c9de8553005e1182165c26b0595589e3a095f787c648b22b7c3bd0d160f94b8282e904d615bc48188192beb068c1475433859e083ca1955ef80a6015c2b255d787c645daae6c62d26e949fe93f80caab6f1a848d655b1817a030c34a956aaa8b12b426393b0aa170ffc1fe9086a813015ca0454c3861e0f6c3a3822d238b47143a154718d3e1dea967c3af259d1ece1ef83a88cb3554c3d995d0859b125426c42c7859a) (q (ReplayFast.packedGroup 6 0x6fc6f58dbb02a64bbc32f42c18bd617c41438289273238e2100c7d323e208046dd83391b360b0471288cd13225dec00a4991832206d470548cd858238941008dbb0672366c04687d3100614ac723844923e219bc33b82e52c660a1c0d480ae858308046dd83391b3602343e988030a56391c224804d169a47c401c81590582066c71c824927d50ce61008dbb04c61f4c401852b1c8e11240268b4d007219bc33b85eb0be21bcc7f780fb1c72092419c82a12c920c0c70582b905ca02444668e2502b21ee43e780c8919b4d241f7944707a90ce62f885eb1fde38e4131852b1c8e1f4c40187d902421c243798e8506a20c9c9af828728ee02647058103032604a40a988cd1bd508063e988030a56391c22487d900a20ce471c82011c4a05644c8803f012e457c07f82f31d0a0c9c0ce8128932314ac72387d31006112419c8b4d040238940ac91f11b362644143977b27e9264671c824901ee098c181935705723a844d9835902c637aa19cc05104c61f4c8f885eb0be2010ca63821f1fde0ce419182871b363a140d393bf2a32054c70595291bd5080613187d3100614ac7238449169a38e4124820126ae3a8401c81b30372382c6f5810302a60d6498242019c8e38e412481f102da098c14391df0401112675685eb0be203c407280eb1cb236ec6cd82f31fde11247428e39050e4d7a3e9c52b0072391c02689911bd6054c3e98b4d0f6a3ab407880ef1cb25c347124b4d88d617ac2f68b5c932326440b18e5893232d34750899101da2d924c8ce4704962d347508e47009a00e42f585ed172a1ed423589912ae23aca5cac15916cb06ec7124b5daae2489a5a6c3d90cde199c0b18e591d6a2d745a686d496bb0ff42e98e2482c7058ca7e4b4d9d623a8437d866f1d6a391c33a87070cee17ac2f695710d9e3ab4242848b1cb20b7475584d70ab63abc15e853709862f2a3e9c24b049a39643e98eb293cf013412687b49367013471c951103e24a2a4c8c46b1bbe11ccb788eaa91b3175475a47d38d9e3ad22c7c3d3037e0e72224c09728ed0bce04b80ba85835a3cbbe8e85050e068405742bb87c62e8a115c05100aa0b92111c2bb05821124179822304560f6c6038ccb07720f4c734444988920aec1ec915905e6088c33b8709072a0d9445a83d688930b041f082ba85e70b0415d83e105e60aec1ec915885e70aec1ec866f0cee17b417990fb05ba0be4bbe42f384560aec1ec866f0cee0bcc17c82dd08922e8473c42f384561c24379834f0696088c15d83d90cde19dc179805517d20b845c8839d07a90bce11587090de60d3c1a5822305760f64337867705ba0b9402888d8844726cca7382c105760f6411587090bd617b417989e70446352c1e58ca719862d941f08bc10b1e5a3c5f6458f8cee17b42c78be90d9e56e473c97012262532a2c7c66f0cee35f41704223a9ce088c16082bb07c21f4a111c2f304561c241118c3506ca301a111c5f129ce17ac11182f3169a19dc38482bb07b20e741158b5d0b1e26444c7978896bb17ac5318364969b08ac2f58cc30b1e2d924f3c2c105760f6411586770e1217ac2f8839519862d941f08bc113ce088c2c78c0693cf19bc33b87090de6505c1a5977d05b90bce15d83db05832d3464382bb07b219bc33b8c3917d22e545d882e513ce08ac17c8b5d2efa0ef416085eb18f608ac38486f306960bca160d77d0e121bcc160870911b32e4446c83d4969b30e45a686cf0de630e4a738b5d05760f64337867717d22e545d882e515be556c6d380ad23ea31425a6cb4d1872539cbbe8b5d05760f64337867717d22e545d882e513ce17ac63d822b0e121bcc72081ff17f60d3c56f955b172236940cb8e14969b17b464085eb169a31ea61cc5ed190217ac63d822b18722d3473c4c3985760f64337867708920b745d88b9593ca279c15d83d90cee1c24622978907390aee15d89b3845639f215dc9b30d9e0aec4f386770cce17ac63d87a3190e26cc3158b95073e494447b92152bc607ec61c82b11c6652f456f822b1c8639460c78e029c870aec2f58c7b0f46321c5ca839f24a223e442884049c670aec56f85eb18f61e8c64389b30c562e541cf925111f2214411587090de644a41e98e6b070e380c20281891b9930e615d89e70bd631ec3d18c87136618ac5ca839f24a223dc90a95e303f608ac38486f316ba4c945fd834f0cee19bc367844918720ba45d882df172257b41ea4c39936608ac3678e50972b0aec56f82bb0cce1bcc3bd8c870b3a31da4d9c5ed057632042f58c7b13662d363168c8493670aec4f289e71d522b7ca5f8e2f036a070c63b8e150b123b42179d22917f50b061a783d685770bcc16089b3057608ac2f58b4d172a0fbc7354be98bda17c412b824086cb0d9402a866f0cee0fbc8ee8364972b0b9c1cf8be92d862fca5a6c2bb169a2f041b18bf0969b0b0417989b305f20f52179c9b3058208ac33787070cee1c242f885ef05e6499c5ca8c3517422d3461c8e3305be072c06a81d11cfa380c019811f2c620f4c0998cad2b5e2c8a719c4492e2935f6aad972098730bcc33b866f24ce1c241158b95186a0d963848364986b352c4e84bed8cee19bc93387070e1217b42f885ef21f60d1416f82dd01aa07440e59368974318acb8a4b9586460bcc4d982c1045639ac1f783d2972301042f885ef013e) (ReplayFast.packedGroup 6 0x19bc06284d911b220142508bfb01ca11bc0de84e310e221b43f291fb2542559c7088de10016551a5f6c9730e0e1bcc218852902ce55f409b480581f2030ca7382c1858233642ce8cd08583166c2d28d20824b19d4059866f018a136446c8bed024a5b7c297880509420b02402c7070df6156c33a866f018a13644028eb71d7230d446493a0900b201476085370b123442402c0e525421f5443b95768a5f1c1c37d855b0cea19bc06284d91c22383429b8d110b3a175c3d18d18824b02cc5f688d901f201242f585ef1872121c21d84a118f638347078dc901ca11bc0d584e31c1221c44368877100a47ecab380390116003487e80bb050e0a9c6ff8dfb049e14bc092806898f706546eb8dd501ca11bc628d3cd254130e637986fb0e0e156c2948c391bb206547084c398cea19bc06284d9187238347078dc90a2253ca61cc6750cde031426c81950b12375429b8d1097db384c0cc8e951d763b0c23780e511b217ac2f78c350faa21dc27184a1087612245f64c3581ca3cea5f6c0f90cde199ca6c80c291b317b4260913111b22fb45fdc5d31d8d2fb62f684c1226213142e98ebe974702ec36a49b381f219bc2f586670bde10ec06184890332536474444e5818a02cc33786750bda26cc2728ba309b644c446c86fb17da222438385ed016619bc33a80c50132136c898856501f202f47c594e717f630e461a8223036a1e6a61cc6fb11121c1c2b28f8b29ce376c75d81ab1d2a59240da8e5f018a19bc33b85ed1d4a0b84161924d0b3a2f3261ac5ed016644c45e5816f0cea19bc2d78a15180f17547874bfb8cde19d406284db1a22167468c4bed816619d42f586670bde5a245f4c4bb0875236646c8ec3098a3aea5e5d4c5179614dc29c8dec97973ae429e8df0974713944d980c5016619bc33a8e2d09b638a426385ed2262389c6e58e2d0352363c4448de30a7a591c38386f31fa614a42bc8ba29113014c08a844889cb26cc05985ed09ca222489885bb2289222644487070de6174c2e885291fa601ccb448449022a37da444c6750cde031426c86fb0e0e17ac2f7814117963f4c21f969908d612842b085d31d323afc76380e5098a138c43888891d9e055c29d85730b4634625e5c7070de617442944b4d890e14a2272c9b3009202cc33a85eb0cce17bc6e58e2901ca2d3424396990a96072421d85032232389c6f184a1097657fc0d584c502a6040471080bb1c362f2c43884e4979700e42f585f10fb61ee40968247049e0c8c1108e16974717b468a85eb1a26345c3168e2f172b5d5c70e4b6590ce13925a6c9b3018a02cc33786750e0e17ac3798b4d09b214a4a494b4d9c5238ac4d98b6501661bec38385eb0bda44c471384c5169a112408a85611bc614ec6898d15172238bc3168d1697231c1c2f585ef0de614a4ae44b4d9366372c0d48d8e936702ccb6f89b3169a06dc5b294bd1b1e06b4710956d1c392d967148e2b018a19bc33a805300ae2d746f184d92416389a5a6c10f1c5a15c4a5d8da3035a3a54ab68e768ae3059c886810f0cea199c25d95ff0ae2061c0da92c4936716ac08786fb0cde19d438389b3297a026402b95ef030e135c46c9169141e28542d78222936716ac33a80b32dbe031433786670bda136c25d913111b20b0638385ab0df617b405991310ab60b042eb48d9898e132475b42c18bde02cc2f5843f058233442d287a31a410b06333859b0b3a333c66c85af287e088a059c6fb0cde19d433380b31ba62d941608dbb11b2382c0878b911d6226cc71295c30baa15e489e8ead096a136c3c984c72976088cbbd91d719a2167457a49b391b2382c5a682c11b762e4475880b31ba6043c33a86671d5a12d4aa289b2972302cc6e988d91c16043c5b286750cce174471284b5169a52ec5ca48d996ca2e4446c8e25031e0b046dd8eb10b1219d43378ead09b6131c58548d991b22d925d0d4b102f92e566cd82c11b762d942a58ead2ef63aac26293b085832d941608eb11723173c75a42c1972a199c33a84b500a202cc6e98b911c16065c1604b9580a202cc6e98b911c1616243338675096a5654bbd8afa972714ecab24b658de61c1c2928b650bc2199c33a84b50f4649625b2c6670cea12d40598dd30de6570ca0392591c16009ca7387730182174c6cd977b1d62065c2c48afa96bb1bec383805300ae15825a6c0b31ba60694742956d1cd926cea5d8d9a932304348af48cd8bd617b4a834821acda43f21b9c37306b22b2a3e9c1a302aa07aa295c051172102ce0598e6c889317c42f7803f22410ce612b82d522d90b06aca8d9a840305b48d940b38fa6200c09080390e0e1c242f885ef0a56391c02684490402396412580b31c4a05641fe8ea106720afc6dd8051119a0b0401f8097172600ca160c8cd016614ac72382011cb2092c0268b4d0072366c1608820919b080472c852b1c8e00e402687d31006112412580b31c4a05641fe8ea106720afc0e58dba86732d343dc87cf0cea199c3db82870582366caad8dbb1b32382c25a95e8816b12b405a40b38166080472c852b1c8e0ce475082bd0cde19dc16e81210cea1c1c33386f30a5a12d492c8771032a06a470593b31b3502ce1008e590a56391c3e98803089247c407c80f51b3636ec160808d2ef602ca19cc52b1c8e080472c824b0fa6200c224804d169a00e40da8e0b0376)))) (q (q (ReplayFast.packedGroup 6 0x469c01d8e3d254238ea3cdc24722da38c2300d6851b31163e07795248a5f36a46ea8dd7075f1314a0642cd8cde19d4a7d81d709ad0336765952d1d79004e05988d9075e163c06685d5059a1bec38385ed037206cc0e0855f228a229433386f30ef6004c5e586fb0e0e157c1a3852f1d223b240cc86008a5f2c3c6f98dee80272f2c37d87070abe38447068de11c26383c1a38157241a004ca5742cd97da1bec33786750e0e19dc38486670bda06fc0dc81b3038217542af839d0f3645141118bcb2e2a1e8c17984bb29fa0b342b8852f1c0515c6569800515cd14be33a866f09ae0b040cb8d9f1b3a130c6d142cd964e356465881791c05033605980cd11b20ebc2c782cd169a36a433787070bd61bcc2ea85d31b7e37042948dc3213a1444a498dbd2d2e53ca166c5ed2dbe370429791451b7a0b3429b85d31b8514be2979696859b3714b6f8dc108fe293417185ed228a36f46e296df1b8211fc52685030cde17ac2f78b0d087615c46d682cd14de36fa586c5ed228a36f428196df1b8219bc33a8073086236fc26c8a6f1b5a52f46c384ad15f2339c2ce8ce494df2c3c6d581bd161a370a526ca6f2dbe37040b386fb0cea1c1c2f586670bde10fca49813902be36f401380ff1b56158425d853b21fa539c9068347868e2932586c58909863442537c5eb0bde0204537458f819a02cc2c78b0c961f041c9064b0daeae36d22c7c8d9075e175405988d9075e163c5c8480da9820ac22c7c0f500a2122436785eb0bde10ecae480450cea19dc38486670be2059c29591ab0976556c130809729ce0abc01981330b1d0ebe06680b31b5e2e54b8a83af29fe38721d7ce2f1c5211f46e583af1b1e03acb8a880d02b63874b228e2a901b2c3470b83391c3201347178251007601142f585ef0f6a47c43ec8b0f1bf2555440693b6961f0ce470c80510be217bc04f95290066378c07f930506b2072c711480d8a06128421f43af9b9619bc33383af02b6387471596450da90ebe02885ef0be2011404b803301fe372c7148e2f161a385c38385eb0de62d940788e1b067238640f88b9705720b5c1d795291bf206545fa81290fae2034a028b0f1c4d2fd6191952b1c390ebe7118e170672386407f8dcb0e0e19dc38486f31bc6047c1ac964927fe38841a883950fae2004193935f02520ebc5fa4b978672386402885ef0be2011404b80331b96385c38387090de653ec5cb8de3023e59240e58e2106a2388c19381ab06b22aca5cbc66f0cea17b40e9814d19392d96aca8e2f161a385c128803b1c5211f45b287b910e2128423e84ea96cb1c1c2f586f3009e012c7138de3161f1204a4996f10a512c3670e85eb0be2097ca80821f0cde19d42f586670be22d3425d8fef27b12a66133912494df10ec33a8667153123660598a6f0912049633786671619033605980cd024a23640594b0d972e1b5a550cec5098a3af2411c92912ae001449042df82a6208a092c5ed098244c471384c51c51033609280cd05bd201633a866709750b7e06280b30a5e19d433780c509b217ac0598805091217b432480c50cde19dc132825b1cb6392416f82bf15412016062866f0cea17ac2f6852f09b22c3475e452f8cde19d42f68804819b049406280b30cde19d42f585ed088614bc71480cd09b23b14586cb0f186a2c324d9c1532965037e2c4853d2759033622180cd01be1224062866f0cea13646cf8bed12665564132825b1366397415f8e4a819b110c0628b65180e033404689b2819b03142218c0716ca17ac2f784890876128406687cd23e202c44d9c4890cde19d433b84d91b3e24cc5f68aa113665562603c489172d2d9624482b92d4e392c15f8b971cb914be221846f024a02cc2978c0716c92d3638385eb0bde1bcc21f8b4d0875301e33a84430cde031426c80b30bd6199c2f685ef161a2c3c60384bb08762bd424484ad186a3692603c0b30cea110c33780c509b2301c2f68b0f0bd62c347018b112eae18b470a4c3995ea030c2cc94e7162530d63168b10980f03e433a84430cde031426c893301661bec3838889297a4ecc6038b910ac22c245e585d32341301e0598bed126619bc33a8c0696cb19d433780c509b203942f585ef1bf230d44448de3126652f46e58c39090e5a6421d85030942046c5b287dc9873372c38386f30a5238ac2888b06986b03946c7808d095a02c478087c89367096c16f452f812211bc072956709cb1f5443b84e8824b02cc27281251bf214bc71480e5032a372cb6f8e2b08f626cc2508be91c4e13146284bfb8d061c648bc4be981ca17b489884c10f9526ce71480c50cde19d42f585ef0876020424080c309b2389ca738bfa8a5f37e40cb8d8e824b13940598125018a011433a85eb0cce17b42f789b322622fa4039846b090e5a2493684bb01fe043421f8503186a174c5e58c391c1a383c70984c50a5d30e60cb8d8b241a368261ac5030cce19d425d86f30ee630d40cb8d8b1b3a368429d920c986b38347078bfb898a0b025f4c6750bd6199c2f78be897db011438385eb0bde0214041806f00fa05bc7e98bed087526ce33a866f018a136433a85eb0cce17bc2408be8824b0314059866f0cea17b40928805a26245142dd84da824b02cc27288d9024a3adc70689b301ca12840ca8dd52dbe3ae423d87cb89c61f2c436412589ca049405985d10cea) (q (ReplayFast.packedGroup 6 0x7ac03284e317d213146ea486d81660334b6f85ed25423cec6fa8dd48aef02cc06696df075e59146e6452b88de595a1d7c0b308760334b4c8503002601141d78051012e457c07f912e875f02cc21d80cd2d32140c00983af0a5602cc06680fb008a121c8ec812f2c92380a295c103225d0ebe009815901660334b4c850300a6015c2bb879b01660334b6f8b4d0942004c6f68dab08de0eba097c0fb0be217ac7f780b30876033424396df0026011433786750e121bcc1a8852b025e59148ec858f00a6015c26c857710da37b46d58de51bd2131419389bc90db004c05980cd2d32140c3cdc101225d15de009858f01660334b4c85032b3237ba2b0c46f234d14be23991a6825f02cc06696990a0614ac21d801302b217c42f58fef2dbe549c09787db1ce25004009452b81660334b6f80fb090e0114295805323b23732295c0b3019a5b7c6e38dcd0026055405980cd2dbe375c07d843b169a128424380452c8a476402b8dd508de14ba21dc0b3019a5b7c0098d890876592422481a51ba111260cf8012887702cc06696df0ac2004a08cc267235503360668013016619d42f586670bde12ec21d848902321124765879b1b4111260098119016617ac2f78667019a19d425d843b09021224235843f0a062d340ae84490ae6222c43380ef09d612b46ce804f0aee2e52224c01302ba046405985eb0bde199c0668675097610ec240848908d6021c0428073169a01142f68449297e3af45378aff08965032224c6670cea12ec22482510a561e6e0d184ad119a2c02295c5771b211126298852b089200dc46c8577aa023652295d58b1a6511260ae80ef234e1ed43fe91f1089211c46c693871ca111c607781ea889314ac2388d9d089236f2238c1e50a7617640e48d8b1b5611260d18014823302cc2f585ef0cce033433a84bb08761204244846b00e610fc2818b4d002601147608d9f1d8a3adc0ae80370346039c027811908e21eec29d8537089237bc76181c924d911c61288e712a0238f2224c53b0a6e37bc098c1d31d850466087810d1726383a066c0130166011438387090bd617c437980cd01ba03bc076858f1d82397402880971fde457c05d8e3d1d1a069408c81310a52375c1a88511064e2aea098d55b29ce0144022809722be0ce42f585ed0262524c308880e826304c45fa41198bd617bcae48b9104ca04c48d540cd802602cc38385eb0bda1bcc23888a50aee2d3429484a11fa6524c03981190f363b2c7628ebd1bba144458e8449019a112c44484e31c2a21c43ed93f088931444a9d953d01fe112470a479b823217ac05987070de615dc2948b4d0bda21b43cd880f0c5a2c7c59885951685203e59f880f16391e6e3cd8b1a90db1bcca23480f8b2a2cba3cdd1e9167118be1a38b16823302cc38386f30aee14a47e9808100e617aca49847100260114a5f81190ac3063c0cf8dc882331e6ca9187070de614a445286fb0bd617b44448f450ac234cca73880f1a62168c6af8d61147a18bc3168118901f1e6c0cf94f68f37067c6ec457797da11c4009866f0cea1e6c29593b9111252f4281805716ba540c26c84a1101e15dc6e280cd1542283a2bbc05711122d94452857710da21dc44784eb1d823adcae58dee90db011c2f5886d0c5a18cc486806890db011c2f585ed14b2243c31b80688aef015c4448b65114a21b443b888f0aee3b046e08eb9098a138a436c66f00aa011c45286670daa22245b285eb0be23fbcb248e3100d2069401d8e36901f2d7402b80550bd617b44a9894f1286393430880cd0c5a23b23cdc86d06ce21b4009833b0f36063c603479b8cce1bcc436833b0ef60c8ca8087070cea02cc23888a50026011433786d504c603ec526879b02ba2d94760805302be26448928973012e12046e084d91d72131461c8b0a8f3719bc33380b30daa03ec13187090cee0cec1cd86f30ef60c8ca80801303ca01143cd8bcb101e014404b955b224a264417c8481059a53ec2e181dc901f36c46d9880f1b712f2e13194da949b098c3848677073617b42f88e111bf638240ae880f048237f2407c03b009a203c1de83a315e12646029899090db11c461a886d0026293433787090bd6199c2f886f30daa3fbc1a580bb012e2f2a61ac47117da02cc93a8bf5026d301e0d28e0897eb009c022866f0cee17ac33385f10daa2fd405d8fef28ee10c4a974bf5804e008c33786670daa51dc07d82ff01112fb60598471008a1c1c2f585f10bde1bcc042808300de01f40a88fd3087625cc2948131251253ac1108033012e21b45e5c8a51c061e6c6da486d9ca2004a238c0b3091211c4041929c88e302cc00981e50bda2f2c23847ff88f6138c8f2857288e302cc2448471253a099c7374471816612245c88471253a01c413394bd1c0511c64368013031e02cc2448471253a099c738447188e2004c0ae85eb0bde02cc244843b09421ffc275486d97da21b475c4bed8026079405985ed179744c4085914490db02cc5c884890bd617bc21d8b97297a384476084a108de13ac43691fb2542370407991ab04ce39ca5cbc07125392e4e5c98dee972b23646d28da11b22057412887ba96cb05740aa8df0961b013c0268e4894df3b142568da4802b12b400a4a4d82ba39ca46cc03b006e36423cdc049002602cc2f6860103d60ae43fb87fd23f63cec26091310f36) (ReplayFast.packedGroup 6 0x17c44c1894d008200fc05681271dc921ce1b5842100f201dc1b680450f4641b21b5c7310c16133c03b803f0086011403c8a251442275c00289eb14b226fc1b588b512ea07fc78284af201d1ece3058a2914e61c5426787350ebe01dc020803f008a01e44f0878914b227341b587b31e323b946c9850d0a265d023d9c60b145229cc3c48a5900f201dc1b589cd0082011425792211f29182e4be860b0f66243439582e314be07fc167887312b602b403b803f008601e41b58f048f6726f4267860b059e1c3c439897d0d1a0a1c9a9876f11de439c2cc89ed0f6627024dec60b059e1bdc4be828705c60f5c1f792868c1728044de871112fa182c95b49bd85c621cc527859b12b5182e30584cf14021cd4a1c88f48c1718ac4de897d05c62804267860b146a293c38883bd256e23bc47c90bd10a245744ec8a1310da03642e182e72821182e02280430c56182c17184cf14021cd4439875f147e16bc27a859914be178c38989e1000a0f8c4fa878314b2240499189cc947f0b8c4398599147d26f60208045137925f6171887312fa22d42cc898a92fb22d44be4a0190e629242cd895490e721cc9248a0890e721cc9248a4d140521ce92487130bc6133c39a8a550ace15e496089ff099e1d7c85e88731402201c27a85410f061ef41ab89d494b30c646a34a5580820114293490d859e1c9c4e64889800a25b2436c3e30805133e267890d10da4924506486d899e2434bb6807700f2295453c888913a20dac4364a55899e24342cc8a54949b010c022872b0d1e183251ec5e323fd2436486872e941f0f54aee49bd89f214b24c8c041008a14b24bbc041008a0b3c6a5870b0a59243e1d3978e921b010402288a58dde1bf429644cf899e233445248ed8082011446ccf9d0a2a41b2466c7a122711e264f0810913e9188e31181090d8327c439889f48c47277439889e0899f2334267916f0f3a188a267c3f104fe23643ce84ce8c4723b4267c8b5099e4c448c586ff1a8e0f5a267c27f07e22364360801d00f201ec3c481cd05ca0b8412094db0d9a1b3cb7486232daa133a476c3f104fe22d4b5545f1879a17c246cc6c100ee01d403c807b23961e6487b81cd05c9233651788c793ca29dc4448696914b27945178a77021227e2444ca7713ca351c1b1831913f121b601f80430e62298c4b181ff015a3c12403c9ff0b5e2802400c5e3118e205493247db88c61592398c72512ed17c613a869f2a39163e02a80510cfa19c41724577859e1a3c32297288a971204bc6452183060c84af6451ba6a20b3cabc44498106021c93a8139059e54c221dc7650ed20f4a1d7c51b0a421c32179d73b16850b361678ab50e1e2bbc166873505e62bc4393872515ca2bac2f18ae90b260ebc570928f0ea61a74653862b0f46517a1d7c8e10ebe13c4b2d8aca85e72bbc16682f315d61cac1b9d75d15c90bce1678ab507721cd438786ef207a494465388f5106622b43a9862b243a089cb138aca859b2bcc1678ab50dde1e8490f86b315d20f641798aeb059a2b941718af107721664b61971715c10b3616786f30de2140c2c9873115c21a44166915a867346c4a9042f38e4a1cac578859515c90b36a9091b1207504962ea848b024908be292925883e30a841eb418d872a061a02fc05f2a1102ce9f487c280bf10ec077858f05e6014419c8e8d1c9602cc0c6805f03a20fec751418d8be217ac7f78e3d297a375c9af8287279d017e0778def0876004c2f885eb1fde38f402f85f51d8a163c19c8e4b00a200fc04b915f05e63a3406e87070cee1c24707839b023e06340f883731d4507c6132803f0df61c1c2f685ef05ae0b340eb95c7220a05ac2af40b381de004c2f8843b0bd63fbc71e805f0bea3b142c783391c96014401f809722be03fc179805d01ba1bec33b87091002201c3ee80b31bde07c475182d70d9e072c06d91e707364e52059ce8d007e08ba02fc0ef0be210ec2f58fef1c7a163c19c8e4b00a200fc04b915f01fe0bcc746805d01663a8c02f8801100e1f740f88def045f22244c8950d1bae0c9c09441f180ba0d649ff405f83e2017c101828728ed02ce21d80b304c603bc2f885eb1fde38f42c783391c9607c4028803f012e457c07f805d00be0374383870905ae07449ab81cb059a37bc08f828703ae44941018ec30906200476087e1026314e40a240b381de39c2030c05d00c202cc0a2412f881e1132066c22f028502ce3f388650899004e3378667025e1b5405997570892004c0988159007202cc06684870bd617b43248071048e096c1d79131161a152c3dc8e6f08de39c22a5c44901660334b6f8b4d094221c473884eb08de39ba224c12f002610ee07780ed1cb90ebe05980cd2dbe2d3425084c1075e21c42708e70875f199c05980cd2dbe2d3433a84bb002604c40ac96990a06011433787db075e136404b915f01fe112409543af8fb6199c05980cd2dbe2d3433a84bb002604c40ac96990a060114337854b09b6025c8af80ff033e04aa098c0b3019a5b7c09786670cde3734bab86d4825f02cc06686672dbe2d3433a84bb025e5924059843b019a5b7c5a684a12d32140c00980450e0e1c241d780ef0b1e375c7078051012e4fc48af87df023e228c2d3858902610ebe0979649016610ec06696df169a128400983af1bae37242bb8da910da1f548fd88770fee))) (q (ReplayFast.packedGroup 6 0x18e61e186ad07d64e9401f8309273e1b7439a895521da3c740cd840489ef0f0c03589f30d821cd438990b50ea5128e4c383c306d65cd4035871f078e25ac39086910e6a0f3eb898901115a1d4c947862b130a1ac427b43c7873e0f0c35683cf079625bc137947d12d90f0e035836b13560f0caee83cf12d201ac1b589ab07860a1cb9a83c70796265c251806b06d626ac355969b133514360bc89a089475d1c4ca43c7859e0dac0208043073e437c4ca8997000a269a1e1c06b06d626ac4c98691078624541b583c1078e25a21e1c36b132601ac4d5804109460b8c4ce87a307863e82251c36b132601ac4d5807700ea01e403d84a312d2534c28682e3133914361b587311346010402187a31f05128e1b5806b13560f3428684a3133914361b58947134d128e035836b05c626aa1e3c36b073e0eaca8e8279132d0f0e093891485230fac403406b8c721a24444836b115601ac4de82910be629344be8a25133a25d41e187350d5a4ab41f689d6852301ac455863906d60a444c98969134607fc1b5896913261dac01f8043122a0f5c7834291915601ac148898312d6143492888ef217a45fc4b6429180d62224148897d21a623bc85e917f13b90a4603b807500f201ec85b826b0d5a18e43af807700ea01e403d9251113223dc90a8291015a128c866891a8523494447790bd22fe23dc40c863904d61a2414881ff136901ae455863909420dac00c897100d626ec4b4406b915618e4250801912e21a24356806b130627c413583b10d0901ae4558639094200644b886890e3201ac4b783a724ad01ae38c88fb00d60f1c492406b8e3223ec92888ef217a45fc4e9401980d6006c00c801f149a58324b8c63906d625c416780410086437c1cf863912f2260c4a688f3015a1b74b34497987ca1ab418c82cf0082010c86f839f0ed218e434488890e322fecb6192ad05d21cfc4ba8985265625e2455c041008622ac16789b30792437a4d9c8ab008a4b5c31c868906d626cc4ea899713e21ab41f28719255a1d044e949d5808a4b5c31c868906d648f440389a3250626524d9c39f2bb922ae31c8689111222ac4d989bd13aa0e9c9c149d58d2a27541cf951d04f20ee44db49d5911226f44d986ad115618e434492ad0e6a26fe3a089de937b1c6438e897c936718e41b589718b322682455c36b248d18e6444836b0c7226cc4559249133226e44b883e513fa2934501868306d62664356803f00864c7c4f4827905620ee4173954f13a926ce31c836b0086011445593ef24922664501897107ca1c6434195dd073e0f249c189e8900f09bc99046399112201c31c8a4d059e0dac0208043137a437c1cf9249133226cc50149bd937a49244f449bd8d160ec4136942313791a161f58684937b0dac01f8045133248f425c86850d56266a4ddc9a3132e265438c97188c730b3c4fe863914420dac4ce83bd13670ba41f296c2900f22241b58807133a26fc35683c305d2553c4eb4807900e49244dc480787861a2c1b592491412266452a86ad0af2201c72b497d937e29344e2442f8d1e10ba4a3c36b132e5bec4c9490d8c563bac770442f8086011421748ed845a589a45ac3b9255922ae349869512e122262ca85a3128d21ce1838a3c8f6724b409389b88e3f262c39889828c73010c02286990c19182e3a083a72e0d17c68ed87848b3f0edc4924509a17a209a267c04b13650dae267860b06d621cc388859f0be214244eb800513d629644df90d3078607fc1838a308a1314241b5859513b114262cf836b00ee01d403c807b0a1242dc2848a5906d6167c1e38873099e0014492450990e617c41b584cf24a223d4456875f0e6a167c2f186390e221d5428388d7060a14246a585951381142603b807906d9141e03b8041008a01e4284850706da3e5231cd0d307860c1cb7146239442277408489f08c131a3c30445f1899e0dac439859f0e224adc47c885111ea22b441983bd0d161cd415c80350be20f8cada96c510da45e4202847f02ba094c1788639299222ac02580688be3010c02289dd0d1e4324304459f916a133c1b588730e22010c022859f0be2260c304862b0c7a2614309896c8be30dac34185e3116a17c426788730e221cd43af896d021225bc52c896b07720c1cb71876e8b3f22d42f8836b0d26167c4b845f18c1622d44ba450d878a24421b5c60b0f661434311807900ee0dbc38f85f106d6182c4ba850d0f4623b238fc60b06d6188c38f8889116a25ba444c4cf000a5bec4eb471f916a25aa311c50d06d6133caee83cb079e22244b7450d86d622d44c5436b899e0dac539860b14520a1c28689f52df6283c4e6450d86d6143452c89cc8a1b0dac539860b14520a1c03b807906460ed41b783d70e2a133c3af8041008a399c82b8f9113c2144c28696cc86d70dac311807900ee1c7c191836f03fe182c020803f008601148078f811e0a14540d4893690e7182c3d9ca251492165c4aa471f8bc6182c26787b3144a272438f95dd07960e7c4f9826d149213c44ef874121d51ece03b807500f201ec3d995dd13721a7443983bb12351ece26787b313720f2c4f4800513a91ece1cf869d0f6621ce26787130e6a00fc02289b507c61adc25c89bb0d56454c480970b120d1ece16794468c471cc41b5924914050dae3d9836b0e6201dc03c836d10e6296c3118a59138a) (q (ReplayFast.packedGroup 6 0x51847fd407782ae051203acf3d1fd20afc7f5406b882e571a022c0e5098a033a021cb010b3a33ba01ac69300371ac432086d080330dac00d80190086268a00cc06b06d6006c4cb8995061e00d400c83a70d061c64954850d122900d6035836b0036265c1ed8994803701ac03b807b00ee01ac022801b00ea25bc96b89f1003257741cf925111f2214447a88ad106623bc4f987190bc6242c3ae80351a8e274c182873b06ba0d6cada96c50f7a100c0ab824b08fe14d428382ed0f7501de0358019003601dc0228079074e0f7414792d7055a351c1b683050eea471c47c925112ee188a156c28f008a006c96b8a5b0032573c4ef428f80d6006c1478a0e80eb01ac03a83dd00f70f844e9407580860ba400c83bd0d1648e4aa8925114b5010e021804500361a3c9f7406b94b2006a01fcf311f0a0b147c640198036296414789f500ea00fc0218019073e0e8c156898a80330a3c4fa89e100320dac4d5826f2382439c42383e70805006614789f506d626ac4f0826f00ea49240358a7900360ba44c580192c96297c1cf91c114e620f438984f680eb006c03a828f2bba0f2453982cf1a8e1e243858991145101d61b59734803f12a484c401d9e9a0afc80d401b8036272400d828f139a00fc022801d0d1212dc4dc401d803601d44db828f139a0e9c388801d003e554203ac28f00362734388801d00ea007e47a88ad003d01d600d828f139a4adc4b5869504f254741cf92511232168c4be40418d2a445200fd5b51369007600d89c9003618ac00f89c500d627441b5801d00f218b425289c680370a3c035836b00ee01d403c807b06de006c4d88a7907720104315801f14ca18e4928898f11de1a54873955313f2182417396ad2d8501060358a770cb2298c2178041003d1966147806b14f20ee438e925111ea22b4ada89e4808301ac020804500f201ec3248a4d145e58c446c4609807e010c927401f80860114304401b80f201dc1b7807900f6006c2f9801f0036010c02287a120fd006e02180450036182400d86b3007e01143d091a120da3c742578a02803701e403d87a104e6006c00fc6490e925bd200dc0411f3a011483680770036007c03d8a4d085e1614232907b0a26053c8398a1889ef22b4147928f14d613dc31595b513c118e61b58043050e0ba40ff97352009167e1ed91c889ef0dac00e8079094b08f4b2e44a38e424c4a1e7c22d0e850a3e398876b00d601dc03a804100f201ec3d1828f14ca296c4a6924905c609cc5018a21147616142b483cf015a1c7c33089c506de049c7cc43cf8e622884020803f1dda049c4e294830c450a3e3d1836b00ee01d403c807b051e534c4d083cf13325214a37899c879f0dac2cd89a0851f0a3c524924905c628242c98a24878f1bbca26428f8f4601ac1b58077008201e403d83c72e6a4924171866106de0f3c50689fd051e09cc2c296eb13fd0f3e03c80770f460dac1e397350cc20dbc171806b008a01ec1e78963126e09cc210858520d224fa1e7c7a306d60f1cb9a866129ce0b8c348806b007e010c1e784a30b2628bc4f586b3079a594488a44a385c601ac50e8421118e0b8c50e80770082011403d84a2879f1e8c1b583c72e6a1984171871300ee0104022807b0b36287421083cf094709cc4e08585146a049c2b48fa8879f01ac4e8968721d90f1e1e382e90d221e8c03d873100f20f3c32486b10dad0f3e03586d31dde1acc4c743c78f4601dc02280790d2249241718773059e0dbc8178041007e3e2478684af051d0f0e343880086d30fac13796e0851f1ecc4fe418b86124e7a035c18b078601ac17483c7079e1cd4b89890710a20a3c4e695dd073e21b44f0428f87860f94356818b079e1cd4b898903103a0b2c483885111fe43541e3828706d65cd4174806b008200fc398828f138a57741e5839f129a1b0420381a325a20384a468ee2851f0f1c0c5807700ea01e403d828f073e0eecaee891a851f0f0c1f2818b079e1cd4b8989030bc61a1c1b4869104d60ba448388511032101c14781a3091a00fc02284bd094a24b21e7c3c70786062c1f2826b00d626fcb89890311fe241c40c90d510a229cc3988a5b139257741e5839f12aa27ccaf092ce878f062c143836b2e6a0f0c17483e504d61ab4035875f00860ed4b7f83c70e7a29cc3b287310d22296c53386870cb207fc2f686b1100227cc8039009091a0e1433f43c78786062cb7f806b2e26240c40c95d114e61cc452d418b878601ac0c583c70d22577425183cf2c965474173827913e626dc39a83e52e26241c428859f08050f3e0c5806b07860f1c348836b0e3e261c38987352e6a0f3a251c18b07865774251896b130e0c2439a939f07562442251c18b2c96577431c82e72b420f0a1e3c98b2c961a54173951d2bba09e44e695a113e9062e03583c7131629cc34a839f078601ac01f80430e6a062c4fa827905620f94b8982e723b5062e39a839f07861ab40358041007e010c02283eb04de4e7c3c093a52e0a1b8418488df11fe273486a92d706fa297c4ad8403080a1d4c176818b291a24321e3c3c709461e8c1e6839f078613dc173868513e61cd41f291db2e091a161e186ad04de51f431c8309273e1cd44ef4639878609bc356868489ef01e403b836f0d220f0c356803f00860ac477782690c5613dc31c86859232272439a95ab1381) (ReplayFast.packedGroup 6 0x11e4a674b8582b2054c7d74b7788ea109a5b5c25906d903de02880f696cb0974131834896bb16242d34b4d82aa3daa54ec05101e60222273ca9d09ce3d1a59cc25d04c60d3a586d2510e32483a584d05d07fe3fea547c0e31e7d29e602b8481011129de08394ee8a5f013c2974a73857a0b0c7974a6f8d2646b208dc7c3268e046a535c03d253d0eb625085032b4d064e3e181930fc60b7c3f783ad02fd29a61898d1e825f14c426292a1283204ba533c51f02bd2996193900c94c74f7c28642f385e62bc252fc2d514b7095c11e4a5981e6556c13b90c094ab4bd4019435d86ba055c3aa43a3a6b22ad41d18a7e801b0afc006471f88de130c38f4a4f949e12b42538f28949f42bc2578f2a94773d24262904a91733da426384c31ec922c637b94648bf30d8c56f458795be0d8c5a2433786320cdc57886f7288e0b8c5708ae50b262ba219bc31906e6293c18c870b0dee161c5758113086e0cda2c3c319149e2bbc388831d12520c6c4be8acb14762bcc3ae872f060a178c341858711621a4c25a841f085617e44cb45878e8242f43de88b90b0e2ba22fcc7090e0a17e43168ca70d261ac4ab584ba949f0c645708319149b16645744a49885600ca51dc7a10dfe51aa397c31914762b2c37f83e107c61b6c3978af294771bfc51d872f07b60f7454d4a478d4e513a51dc3db147528fe209912694770f7c56f43b18666442a1bcc1951efd09b61d8826d0d16451c1bc4a3592fa4552518c3cd22b50ab638482ac945f1a2ca1448a1a5f645fa44ec5a71142227442c87ed0846003c0be4a2d88de564a515c6f70e16149226cc6750cde1362514c4c52542506422747bb88fe05743dd4a2582ba47e23e9c0ef095a1f4c0d187f70ff21f848f8957529bd1b0618483a10e3a1b02511d27d256128863a38ade943b096c0fc438182f20e020fbc1f704812866333877293a3021409b89d094271d0439e873f18d1283e06989a081ef03dc0444a0d80aa096c0444a098b5e16c45844a03966a2ba4500c3e915a922de25188b72199199637f8394845719b4332822a93ff43d40fc49fd844e0d6e3a0835a93f355ecabe818693eb300c1838c3e93cb2a3c5c289e50b2e2dda4f9c2cf06320f2c7f649e593ca0b8c5c749e593ca2e124f8c71d075a5b9a4f6c735198927ae1d5818a93d318ac662437d84de0fac1be49e58b3a2a3a4f0c2530f75277e386852513bb107c00949d9833a3c0a4ebc32103060e5a376c72306121bb241cc3bd04da20e24eac26104ce0d3a4e9c63d0c0927465158528939b308461987231a89272e1a5831b047927260759554938f0f8c9228bbc819b0e6ca05870906422672008c10702f9003612580110f9e0324005800d019904c60838130938b0fcc97349c187d64d024dfc25d0695187630e90fa89231d8424849bd8182030c013932893770fcc35985c50f3126e61f19354936707b40f7808892db23ac8b0915c87db0fb44b64951948e26cc511859712a126ce4d982e314d126de38e9396936b1a6c13c83c92c52086c8a196169367291c2ce895086cb090c12280870062118a00cc01906c926c600c978893570064a0449a7803243424b9c01912e5268e00c916a9343006499c499d80324c1a4b0c01912c1266e00c975a93330064b88445d803211724cbc01925c9265600c91d8932700649614991803249ba4c7c01926dd13fe00c84fe931700648b1441b8032106a4c3c019239d261600c9132930700648bd497d803245924bcc019230125de00c915e92eb006488749718032444a4b7c019220900ce00c803281130064044496d845a12724b5cbad07da0fac6204807a696201c46f49698ece5c8a4b2c0190e0a0c8418f8279260d12763a1916126a90b8635a85bf093a464c06c867d05c20b9426e82fb05fa115487b81ed02960782224c5e30e420c1c46a42198892020c043813924ea00bc10c843c8fff055c29d84c50ffd232626384e31192567218ac03b0629158602785608513093c144451b82d6146a3e9c0e70fa522663ae889887031cfc1c049638076316a4adc73b06b92556b4f906e90831a5442046578d2a195a455c6b5115512762e4849c929b1da451649478d064a0a49fc67124c1210e3568842926f1254a6e492d830a48c2094c153025104be236812e924b0ef4b2c49198bde46e248ac68f16d5244616792d8921b0b3c820434b859e0d2a1a8c2cf06a10d36167834c92170b3c9e348fb8d2651fa18ac3090629231e349903a91571254b5f48898612272a403c71728a5200638b93228f670f6c86c47898032122c13291ee8eeb5a14ab44129820204a2398c2cf2a85158607785608e3f054c080853d089a53e2304c3bf0c110cb634d872b086e044c0fd8211065a2594369c019086e13f48c09165016e12f2360c73f20051a160ae87548cb30be4aad463987aa0f5c1c5834f859e0d3a149c64322750a261448293001a080a1d7c16b075e146a300c0e10c01188e0218b431aee166c67e4043808616942cc8b308c130ee41de8a7e889b1f4443280cb001e1132286c40f08da109a283c76906324caa27bc0d90d860fbc949449d80321b0c3a6845f0c5259ac24e823b22f613fc0a68564894b1cd439e8d70885f1c4438d8d3e86d711d423e90aa855b006438291cf23290a3e18384a2819f3e840cd8f2280f700ac017818680f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a8e29e908a8cd719ac33886d09d4319e426d4e999e2a3e440c88fd687ff0ffc82d4e958de61c2438389de9d23152c10b8a789d1b0cfc1b74e898c8e19140444e858cd619c436a4de98d2637a273fc15702b63daa1ffc3ff206139f681f8f59057e408273cc66d0ce61b521fcc3f91fe539cea85904307f6411a736c01129623cea735c97925b600ca734c10f0065397e7fe81a31e4139768fe8f3a8c1b3bfc0cb8fca88831a6c306443f888210fc04395409cb73e9484b4e59854a556a728c4932939393637e85248ae315c45934e4b8e7e1d045694e49a22251da723c20b06951f6e34587da856b0ad46c14e438e2e320a720d74d19f938365788e0d1685320e39a94250ea523766638bef11ba320a71dc7130ea538e6bb5873525a61dfa71bc30907425b626c6cc252df6356241cc68b1071344e6898d8c9c6709dc01943f9ac320fe47f54e31a3ee5b443398297106938ae0c19617041e2672712c7192959388e24992792eed3886b1481cf258904d60998135006637c495e4e1d8d2a45f270cc66b0ce21b5a70bd55b0182027426d4e1598ee0d8c65f4e13816e1072708c0051895383e0028ad49c1b5cec5a34e0b87ca4914b894c498e9a31226d8cdb1057a0b0c76a4db19b623b6a539ca731f0e0afc79a4d9f802612bc2538d9e9c131cd41ef8309220e430a701c54b271244c26ffc48b0da937f66bb97791af537ee6c18ccb06c6321a25fc693097d2fee1f18bfa9bf3014402b84dc9bef37c41eb4df586420e244ce4df38d665b5217ec2fb05fa02226f8c2ff060202226f7c6b52c7e135a6f6c1e1070e076a068c6b701a24c5a6f5c3e3187d37a69f086d49bcb1a4cb8444bf897e1b5a22dc45b1b85212e42584049bc70c3c1848bf69bc312345db4ddfa1ae27023edc68313c91e5e22d803285b318943ed42d385b20b4c314474b8e961e5a6eecf63057a0b0c7a140b388de02ca514c46f1451376e58a8b1115c600145674dd9881e11b42284dd7a8c240ca6ead55b1e8a078a6e9c10729bd374638892ac92cb1c244b24dcd81c207aa3bac0ef0ee902d607580b49b474ba46d149db8306276a6c9c5c51b252c363418b0c9b971ad4a6e413182ba04c26e4c3b7267d36460a9940e849303e46c840a38492028a6e3c4972e5d370e35a921a93170e3c4c54dc182ae57926dfc73725f115de13285769b7b02244cb89d4853755ac14d4a198de628626ddca93150600145404db98b9213742a981e280f301e48194db58906118a6d9c7692611004604880109b630afc7854da19e220b147844d0d8df61be414dc29b21f9332633e81f9130532167d381951fcd2fc66d08d0d0b461674682496b8e5650821f3c96b17e233241f38c8497e325ac5f848239046259a5d2c3e5174936be153910300fe087a6d6d03120c60ff47fc4b259b5a282458585b3164936b65958b350b5a2c526b2cd651b5a16c42d78d169b5b347c2d98d589b5700146374da98a9618fc8a24da7ab2a56dcaad4da59e3612b4257906685ef05640954217842e2fb217ac2f705ea02226c4c05303b535166d28d891a8a06647b64da59b1235147bc4da3a58e091418d834a9b17362c6d18ef303523db26d1c197032a3b7a6c3c1951b0d07d601481f521813646a709406917322e47b38f6897972f2c6c88f7e9797067c5e5460d84221832686cda11a1a165c6904da1960e2c4c2ca8b0a9b3b03940788f489b3716942cd8c749b2b1bbca7240e981d203ac82640cf819e3ffa3fdc1bf0ff5364e1f98799acf61e6437f9330945b130c51641a19a4e124c6b9419d834206747784351932e0d426c8c1a51f412f2e0d58ffe93b7061418f803286d70dac9f58bcb13b536260d58d45032a3f2a1bccd8906f2063c7ba4d8f896e1a748dd84bb092e10f26c6d3af15060ef45784299816e0a6414dc6a1053619fa6c5c19f031e068c76e4d89833e0de61bc8fce9b0f06a40d58ef6914b1bec4524a8f82aa3f0a273c4e7151d2d3e9ac83bb169d2c2658490329afb3e3c28a90489a970a84b094d47ad560f526a2c19f034a063c7b84d33892a4742054c499015134c618c92069a2b06640d68ef2986b069461a41f7a1f607dc1a74d13874a0efc1dd8b62999f099c9ed4cc38cce19d425a4a498c122a541da8ac6883b25f4524841c94ab51d44eb8a54993b0e1c1ea411d8ece0fcc08e42998e121c1c14c4c81932e0d3263dc16b27712f2e1b58bcb27d5020e04380830b090a56151829498d30ee45784c5b84ca03da628c4952b29310605b80b91ca90a9614b82a50cfd0ebe0b5912d27920eba61cc099021e061a61ac1a3031e3bda619ce550179301eabe9169030d2e166038b85035606b476f4c07834a067c0d18ee6970b3bfc0d48f78969b0fcc0f04977969a25da452d62311491d6e0cf8b848eb31a8425d46dd8eb21b743ad4bf5ab2e07825f6c72b28052fa67db905506b24062408c66b10211076019897908392f2e23c847321512eb60ac8f9697230594acb4b8597223e224edd0b308da42b24bbcb851eed1fee26e84830ff50aa633689da8533047c4bb420985520a6410489830cfd2e5612a94ab06a51fee35f84db0f73137424d846486d703bc0f587fb0ffa1ee42b0836a89cf03b42734a8f951e139a5c9c0ef01c23d3a5c8c3fd1f252d360ac8b4c951f03c45474415882a00ca5c7c03b0bea) (ReplayFast.packedGroup 6 0x23762e185d8918b5dc44ec80ce8f67068412187b28ff71ad4ad895951d411ece3fd96b11bf61ecc2cd8e4087030f7c1c0483183da26cc17a82392edd206e6e1914514dd1fee6fd87b31ba209bc0bc86ad11ba4e2cad547b39aee5dd46bd42438342090c3d8c5c30f421cce95c91870bae1fec528436987b60da2121cf1903421ccc12185c30f6258542ce85a519191ec613687b1244a0aec2ce83bf177632ec65b86ad0e221a0c95647b184da1ec42d28ba48f630efc2ce8bbb191a32ec3568cfe8e671ccc0d047578f12175a399c7330b3a10bc2d1860b18bd1cce2e187332c2a16742d28a2e8e670ecc399859d244a2e1c341894705222ea2399c3b30b3a1ccc5d480051e611cce13786ad052251f43448c4a8c2f1c443a845338b3a35721b0c59d17c90aee1f282ba84db1cd439f8cb0848716742d18ca4834309b42e287a12dea44e48c392b90e660f6440d81a11966327c5df8cc71886329c353844b045a185c78088c1117e1b8418387b1106e239c60292fd06c22d8c1218cc10c5a1d5c2b385d684874b5c97f92ab0c56191c3ab82430a72409a0d0c1a117ba31b46b083a50b3d06861ec83a503421ecc1d2826f0b3e14ca40dc5c50f42461c1ec92b922721acc41888c51772329c64c8c3d196208b41df85a5191654848d082e721f218ac40d902909924dd2462c8c51e6a0ecc2ce859f18cd23162ce8d56906317143d0918707b25bd437d92b922721acc3b3859d10622eec61f8ca7193632ec1df844b0e224a64780937516c227d4315862d25fe32da418c831118a0da42d28c4b0d2654848d080a127ce22e2462cbe118e6530c6b848319a3e315c1b4c711106109b61b4826d118a3c846b348c5a3ae23144e08cb3193e13d42498c43137223fc8b385911dd606644e349c1918a05e48eb89c11a321aac2498729874a49f43948eb49383475c77748c59e1a32f2136c26d1e3616746578c9b0e7e16cc35583bf13de32ea136c59d04da385241dd2131aea18ac225937484db1674136435586aa345a136ca691e521adc4e0832307be4d54483885111fe1eb486a85b3076620ec13685a324a216940c7840705ce28bc940862b12da2e1c31e88c4970f36ac6b54a2f9c22010a4e0c3b31bc61cfc8ae88ff07be1b043d6959f2aa230b2462cb871a790da65178369199632cc64f8cbd177e475c39f84f50926433c47f91671e210da6517836917e6359c6968d7b1e0e05e444d91c7118a321a1b4c9c102f2475c7958d1917ba124c42183a506d13cae39f8f2b1e0e1ebc48283df26a93cae5e783a521c127068eb8d5b13822f8a5dac5830bc127061d2873f138223fc86a826f228231d2517ca2f1e3616745da8caf193632ec39f85b3077e27be388877f11fe1eb42d28c8d120222b44f78e5724a2168c3458cb7194a3d0c5b04a2f8b3a28bc70a4f0b893225e2517c59d07663cac3558f0b17b6356413783eb052228bc2d187110e6a1e043448683170234bc4f588df19ca355486d89c29e1716cc2d185a522ba3d1c5e188ff17c23c2c5e987ad2e7e24949798bde9e8f0ecc39f85b307d634ac4e0890710a2063c20249c3981a270c6168b531e87044c95782110da53cae1d98d11179a3d0c1488a2f17e21a0c7954f438d82167460b4d4fae4e353a784c76306121c8c9c64dd1975e00145f74cff8d123742282ccff0a0a338a685d74f1a153aae39a97049a570fac75548d19a56234468747b3975e2f8c5e78f090f6514ce63a8c5909ea05e429941a19a4e06846b98beb09ea05e42d6932e9e7f16746ac4f358b3a2f6a798c59d17c120c6187883118a93cbea618bd2970f33b45c38c2b21b635a2795c2c116e2436c68d4f299ab200146334d35aec234d2790cd2d199635ec783889b238e59fa576d0e707ba5abc5764f1b8b3a32fa78cc59d1c2b38546bc4f119dd616440cc89c718853c36bba8d769e171b045ce4f09a39a3c1e2d68ede9dc313d40bc85ad1dc23b7a4adc3ab11a51b4e35086d290635ad432985351062256a465c3c711953c161838f008d330be48ea97872902565487d88108a6716b4b27437f86120dfa25cc4b9228a370a138c72b0c09048e4158833115a20040919333198a14cc138421d8d320872780c747045a0f848e24eff8266047a328c90311fe241c40c916710a2101c77586512be913ee27d92da9def006429083ef2dae51d42c7897c843b10dc395821c8f9703943e54ef3a1223f1429c90929ddf0e94511487589de21d2776c62b12d93bae0c785909dc707ec0894ee186121c5c1bfc76306fd3b7e0bc939c9d2b1bec74a4edd8ad614e4a64433d8e7e494434188f711ea52b445f88ad06793b6e928876f0d16279219ec62d067a14dc3a848af8e3222bcb304ed58d061c649564ed38e4e5132768c0c321fa588c349809d09693b3e018868f042619fc089849e9d971eb44924ec9892649e24eec6910eca352c05d82a1290a027472489dd09693b1e13f97589d8708ec4c149d9834e276271bc3dd223d21d63918e368c7711f431d887509d5377e7d08fff03123f8a469c3eb1bbe234a760c3cd269d3afe11c94149d730f34a384eb587be53343c24eb3a29a13dc02a82fc9d63433cb8f93f29d573aac9aa4eafac6e540a756d3cf01f64eccb1b8df087ff0ffc7fc4eaba1ae0df2754cfe3031e3ffa5facbf503bd3a96141831f03f1)) (q (ReplayFast.packedGroup 6 0xc84153839a86170c2c5ef47518226464490982110c5625f46628a4a86170f9439f8d6b148a290c86184571c1615b42b582ed05d6067c3da832b065e200c18582028e5345746ac971d17b51bb61a98a151a46305c688871d1a3e1afc5e680190a420fbc17c86b72f0e4a0451a862b0476315c3098d1c8d7f1cfc38e86ad07ca5c4c70583c717e224040cf868310560cbc7718d1a8aeb0f8c62b43538d1a09e42ba82c10ed2137c34a82f90d6e00641f795ed01a2474c33f82dd0d321bdcad880d52c5a20444e983528aeb15d4346c5a519e5198e1f08c768aeb0614160876909be0064a40962d07de4964bc382f923aa565400c8769290220441a98b950c7a1a6228bc5b31b59137e28284df24b114162d28ce489bf457439f890111fe20ac45687ad07a316949288cef181a2f0c6758711198a382c395862b033e4cb4a0143c78e7e4ab21e0cc3b07822e621c0c1fb022635fa1aacbe7043a2f5a136ce571859090e61383c11705068627a923b0b5e3b24160406b8342020c121800980d6020c0d0800909be0f441aa81a1010601ac00484df04da0f44645859b195d0d5665f8355195a164c64a4355997e52141c0426d8106068426f806b0012170c1e882e306aa1b0c1e38e1704da02b479685af0cc50d56348835489bf1e8c0d043c7878e3232136cb610b262d7a004c69f001232d4658826d0f4619846008d0917725c4c4809223115a27a222bc3b70805002634f87a30cc244f426f80090b2e32b2004c69f227a0ce42e18d090d3e1984136913d29ce1d949118e310d6a16bcad8800921723cb422b84a92161115e22b8c8889bf300c6528cbb024e1c8c27785692c0e238443d85170b42107cb048c8c88af32445fe8bb30ad22e94b829361218501ae04181a100d6090e121879f22721a441718355ad36488c19c8c1084871e7c2e186bf1b2a1e4a035c0830342090c17187a300d60d541e8859b0a090d563d182230eca38c403585970d3e44f41aa806a84870684041806b0b2e0684041806b05c6090c69a43d1adfa0f448ad4243874a16bc511406b848605e412185030b861a443d1969b244637e413284df06720c0c06c919309ba01ac22b89b314a1137e3d18691244618acb4d866105f2363439f83a507be1bb46168b9d0e2a15a43a8826f0d5a1e0446f424385c6090a1bed4ed2766231219cc2d128ad090e69f836318bd020e0d0824301060df434681a101060df419c85970672328c64b8ca90f4616bc35584df288e5bf48ad91bb0e1e231c1e882a12ed2320a19cccaf19361d942d98ca509de1a443d1872922b646ec50c8cbb118e32dc2b48575194e1ac419c47298b423232346d6651959198e2d08ca489bf166c1e3c59719110e062cd8c9486ff23fc0cc88928107068404182438b8a0f1ca5c408383420df40418243059e29c441795fd1a860d562cd8ce28487020c1218d3506aa1e8c33096fd0b2e2e0467283a52745090e041837f0702165c2d083df26aa23fc86a87a32dfa0c8c12143818b661aac19187a32dfa0e941ef9355120623fc8b390d51dbe5abc40d963519b90dfe685859714d1090e85d97491895020e04182432c0234e2121d3730f464ddc12185970ec630c46bc83090e721e1c41387bd0bc646ec6b7417991b635e2041c0830cc605e42cb8d8c82f31aac3464083810605e42cb837e82f3305460e86ab02f10dfe616800517ed020e04183810b2e137c39f83df06fe4d5226fd6fb1a3d0e0618487290f460e042d986ab1a7e0f7c38b84df19065e2c5ba4729870234121d5cd3f000a317a121cc231aa2350c68783ab04851a360bc8d2e8cc7340c2cb8d1086ff21d447f437d85c606820bcc179092616c439441778e6a1d04635408385c6020c49b81770b2e2f6c5e683a507be1e8c39f86ab26aa240c47f90d510ea5abc5ce96fd0cc22f0cb1a8b4882ef2f245e98bd11e0e1ebc4828ba726a9020e171808306fa1e8c0bb96fd0b2e198c61841778f460df41bf83a50f62164c1d286630d1a05da331c1270e4643b21bfc7b319b50df66878d391a864ddc0bc8f070f46226c3d791c706fa338ca2396fd22b635443878c23073e1ce41bf437d9a8605e468786af04de1d8c3318d4921e20e7cb3e408385c6205404187a323ea5bf48ad91bb0dde0e7c1be859707d6363439f85b326aa234c4818901185a30a445f8a41227e30aa1bed5f106fa05e44f58c1c81071e8c41696fd23760e7c1e888c70542548436c86b12c22122432480830bae16ac6858a130b2e234c60b481585c61e8c8dd88151086165c2d08ce50d221cfc2d9877312b60b3c606484387d609bc4f78179092616c442183a5223d27be1f58cdd1a5e34ec95d9354902b2054666859b1a0920562cb85a119a11a369f9868d15da20521bec3eb06fa34ac8e38d2f120e5dda49bcbe50b2e2f6240dcc1d0cc22dd23d9cd230b26343a3d8c26f19b633cc674817909ea124c2d68e3684871ce477041a183421ec412187b30342206cb588c930b3632f240dc2430f66332c5df87b30342090c65985c3197a24dc2cd881b192524de65e85af09ea1ab439f85c30bda1aec1f290cf1206240440e88810b36324c24a8937213a486c0628443059614fc5b185670d421d642ec81bf03663a9c7f2829b033242123d9c1a10f621eca4eccf23032e3f8a4e0c1971fc1239e5e2859b17c5) (q (ReplayFast.packedGroup 6 0x22b48b388510b221b7c2cd8ce718da0f8c6b186b70d265ae2370d1d7177a31b2331c3bb0d56124c3b083e50f0a240c48088ff120e20645db88ad22ce21449f98d5f0b2e127c6738d371dd613b436f86e5255e358a328c493063213d48ae88ff120e459c42885911dd605cc0cc95ed08ae127c4e38bae893f0f948d74457938e2d6a1a2d1d7063234645b984f503420064af68173058231645de88ff22ce164424696d683430eec27a976b179e48ec1f2826b05d2194205cd1d7258a3884b1483d907de06d40e581732ed61e1448088ff115a459c05c84930b221b7c27a8c6d0bb2159cb628d628173475c96283d92ed61e1447f91672c5205cc68c8bcf09ea06842c886a1091a02e40d281ab1efa17649e084b4817358a41e482791cbe0d1405c82e72afe4b1c73e433d8b3a0b76136806b067a35ec22b8d211ab62e2c8ae83bb1202241c41988ad10a2127c13f83ef1aee1adc331869318ea0f8c43696b905ce1b844fe82dc8cc70c64af683ef04fe2e2c1dd91d719e257a40568c7507c621b479282e7039a474a24fcb8b07761cfc4798be2891f339c5b6873f2ded115e9628e21136a58a41f781b523ae35b46bb87131c72159c2ec437f8d2a585c24f92c7082e189a1a2d2c507b217c219ec06b04da0c643b4833d04460efcb18837f1a46295c5c68d431af2249438888f711ea22b41468be504fe1484b0595ed0d6e06142d28cf32dae25f463b8ecf2d8a35bc94785671aea09f411d834527ca24fa146c8190d160efc3ae82e904d65be49f9828d015633cc0fd8693022612ec6f08d6e86ff4b144da83d918ee348c6ae8d6f0e8e494447b88f511f222fc45688511af21a545208e3b080635d431582e70dd90cf6035826d06fe0cf422b848f0adb1d04633448f86fe01ac136833d08ae1aac5c08d590e225bbc1f18c6688af457447f87ad0b46115c5ba842f256d115e18c873f22ba23fc3d683bf24a2240445687690b4a0f042b7892514962f846778d6b003209fc29095ed0d6e5b5c0c28ecf12f90f064c089e517122da448a8113086e1c4495782131e1612d219ecd11077e0c6439f8b711a3e15bc4928711179a23d447788f900321484af68833115a42f4428818507820cf45f843c194221cfc62b83e310da5b145de82f105de15b476e433d96e21cfc2b78bcd0d6e09fc3888a15077e1da4352833d1a361a3c767941312fa0b021bfc26d00d64b144da83d907de0efc18586ab06fe319c6aa87411da90dfe1df915d120223fc48388ad0f5a21449288bdf18de0fb46b48d6b0d2a1ac438896b8861734445e68d1b0d5a1a0c38c83c684db01ac136876106fe0f5c18584571ace30ec69683c109ea321c3a383071b060d9c38b8e670f7e123a22bc3d723ae115c5aa8c2718320eec27a915d0cc6124c3c3c8ff120e0f8c3a8d16710a23bac2024457876e475c1eb845709e631b4331c49309ea45742cd890311fe241c2cb881922ce21442c881732d46502c5ad8c4f18c62ebc10e83e52e0631e222bc3d71a322dcc39f8c5907c65bdc5e7836707de41521bfc06b04da0c2c22b837f076e30ea1bfd1d7076e309c60c84f522ba124c1bf445784da1d8422b8d672e5a30ec69684f51b061a5439c8717190e0c1c2478895147a47ac6bf448f860e124c2d684f514f61644775859b02e6065468089a706562fcc41583e11095115e13691d708ae309c60c84f522ba124c47f91671dd6271c5fc445784da475c22b848f0cb731b4279c493060e2ef44e3890111fe20ac8b38eeb0dbe45c2247c49309ea457439f859b11fe459c775859102e6271c4f18c4f134e382c5d7445784da475c3b08d1909ea34a462c8bbd138e240447f880122ce196c775430b80d61674136c30b04da1824b12426d86160f5c1368b8b185e35ec6bb96ff17c60fbc22b8c7484db09b46918c311aba2e34b188d431af2123c5f283ef1dee0d9ca2484f319e5123e86988f710324fccae88cf30cc635ba136c48f0d561d445a98c250d1616cc13647518d561c74394915d17023564345873518ce0f8c95647298e3a240447f88ad0f5a4adc76d85a50b462e045c48b6916ea1cfca218cc4891f34445b8873f0ade2f341f78c5708af0f8c1b3905486170c2c1df83b7185d0c2e1858c2f1af634846ad91d722ba1cfc4818901120e22fc4568851091e33c46bb9607198a350431592131ada29046b986b125020b9c17c845707ca2f8a247cd7b22ba2404419873f1aee1a541a98be307de5e1c63a82272bed0d4e39f915d120222b4662862b091e241c428890310d60f9422b82e706a635cc376c6b10da90d4e355844b093a0afc266430b86a61bb41858c311aba58c46a18d790e72198c6b792512e9623d428b8d75115a2f94358933d1989198e953883a8a2f35e461888f511f222b44288cc50ea218ac6b7974b1aea1ac494082e70cc6115a185c2790ed20c2c00c852107de0be435b948112324754bc392672502126401989a70c5608ec1b381cd0366145c6128d5918ce355c38e86128617128414387291206240447f8907117e20ac45687ad10a249442d180a3185230946168c1d0e7e1c444e140a38b461c740518d591aaa34bc39a875081470a1c39f830b0ea22f4c69f8a1b143e0f9486184571c1615b42b582e705da0bac0cf93890f6a0cbc69e880301461d0a3a8c279022610dc3a884b70306) (ReplayFast.packedGroup 6 0xd618580a30ec202e4035833d0342359c6968bf309ea124c2d680350b223bac0cc83411732321c17483e10802213440e8bb7051a4e4201acd2d17e61abc2d684930ec2225c44a886b117e220401a8b990b362edc6808d7f26ba360422588eb018e1cb431592131aa500d644b88bf242a2fcc53d8d2d044609e41e489b52c521a546bf8183030a321c1e78d810d6244546c18231006a50cc51a42318d2a3404a97823106fd06860d08bdd06822e0c63687412ded06868eb84f50682068424983c316960eec5d7878713710f0e8eb83410342124c39f84f5219e23fc483916710a216447758199093e115a1aac673050a4fe4a3b9520867b0c2c051876101720cf46b38c3b1a5a2fcc24986af12aa166c6a98d01076e0d545cc826b05d20f0c6438d7f060e4d747808d8086ab359c5f98a7b006a36047828c86867b0c2c051833d1a32309c8eb83b70cb50cf618580a323ae02e403584f50e7e165c2cd833d179e2f5c5e28493078a0f5c1aa88ff22b90d565cf876122ce16440b9940b175e11241aa43c5978a26a44d78bcf2ed600d45f5924d078a0f8c5d743c58e7e4d5424e8903120221ac45f88810996133447585430a7e039423f824d07835254938433da3ae0f943b084f50e7e0cf4249935511fe241c8b388510b223bac0cc8404806b1ac401a952105fe37c44d98bb4867b3064867890111fe20cc62c9627089208b4693935d1a4906860d08b7286171674051428d87c21aa497e40c78b5a124c22588eb0e864c34265824d018e18ea051c0b900d6028c6bd8d211ab60a3418c830b07de582caf692c5073e061419e86b72a4231d417389b9120e0d4e428886c867b2e2c6bd8cf1018202b463a83e31e4d0c2e1468d7b1ab61cfc8eb8d2117c6433c48088ad061631d41f68d730d624d746bb91a11ada18ac71d430b9af61cfc5f190cf120648545298d2119e23ac45c58279079226d4b1486952c2e35b40c289b103f631d41f68d730d6235dc88a830b10250a366bd91d71ab6348414683ef04fe30bc1db8d7b0e7e31d41f189b9120220cc91682270d6e0ddc17283d72d560734842428d985e0edc6bd8d5b0e7e34848eb8be3219e241c4288c7507da35cc1468cf10d62548416ec2e710d90a366bd8d770e7e3ac45c5869506a5028e05c806b01460b7414683ef258a2e341c083192bda23d44568c771af21c44b62856724b50a363468be506822e3419e828d11ee0e064928d78851b09ac1748819260607ec089828d1add0d1634984ba851b1c641468d2286834b147109629036a177219ec9551a850c2e315837e85bb01ac05c80a306320b741858341077e0cf42d18d2f16ea1cfc2d9856f17a60fbcb0595ed030a0d141f18c5e8683168c682430b86160efc19e834111fe1eb41c08b81124a35621c0c4a106160efc19e834111fe1eb49288901115a0c643b4873f0702006413f852107de57b40c289192dae1adc1e0858f006624947678d6a87031cfc1df925109420f04492856f17c10d063558340867b4b1471083c9136a0f64849833d0b6623fcbb98d5486170efc1858b7118ae0e0447f87ad124a347a1c0ca1528f22ef435185ab2a4217743ab91a086174b144da83d907de0c2a16ec06b0172028c16082dd070216945b489250c450e0635588ef217a0d068ae834085bb38841e4919d0b66141210ed15d19723562051c0a3017201ac6188d23078a1a3410e8be506ce417414583d6843b30c463b83070b46350c6ae87470e3a0f1478092991aea2e349538d6f0a2e4942051c0b900d60efc16e821d07b20fbc19e88ff0f5a028c1eb8381212616cc61290d317010e060e181cf1d510d5e0c78fe281470efc19e88ff0f5a49441ab89011056028c6128a3918ce355438e85a3060e0cb469740a3877e0cf447f87ad24a20d5c0518c2917ee2e742d183ed183a4a9c61540a3877e0cf447f87ad24a20d5c4838851120222b44158903117e028a1abc8ff0f5a137c136433d8d5645742b69152843b087463383e32599087619e83bf05ba457447f87ad24a20d5c1eb9475210e168c1f183811852087460e438191fe1eb48698b5886af0efc8ae88ff0f5a49441ab8c2917ee168c1f18c1d210e10dca54811286af4574480882b0b661c741ab8381060e45c44e3438185162ea21abc3e525990d1685381b72002068c0cf8f271f4e02ecab68078867b0efc16e833d0a090d06a3c8c66867b457447f87ad04da0ddc26f42dd877e0b741eb8d1116e21cfc2b78bcd07de15d484342dd877e305c68882c10d7e2f34145c2f90d6e5482136c5a5181a434c5b440b980d61da4136831905ba1d8419e80b90446359cb968d2d14f613d42d6849306822e641dd828b17e609fc29095ed02e606142c88897112a226c45f8881115a21442cd8d01190e1d1c35b86931232360c0198ecf1afe178c3898a411c76235cb5c8d810c560d5c11d958d0a850a2e69684930ec2166c680828b112e22fc5db8d7f242618ac47592a71b010a2e27a8d2d0b5a166c68082e90776124c3b085911dd6065c64383e1080e213440c8bb707020a2a1a0cd2d092616b427a92c51c420f24b1481b5039605cc64385910e8e22544408345034a3d042ec85672d9e0d021a2c7470b5a13d47ac85d90ace14fc262908c81730c648eb80b9068a124c3288b830776198c5ee95ed02e61b8448088ff120e)))) (q (q (ReplayFast.packedGroup 6 0xbc63d183cd237e4cd4518955d036a0ce41be41f79af231dc34b8d42835f06e426d41778bb24d446c583871dd1048eb188d42803302b400c80cd8b8601ac1f987a12b0d02e61f29705226e485a056c06b0032010405c8319059e170c6fc80cd04da0ab409182f102ee0c2c29080d9229a13dcb0582fb2bda090c8c984dd27fa0b9c3678227073e05cc24d8983047607cc2328607010a2fd4a7e81e503ee048419e80ad19fa33ec43e8cf8815b02b40d787f5109e166c196433d97062e2c2d7845686172f745d78b4b178a2f8c1f180ad0b5e3c92091c5c31bf2033415683ef024605dc47342ad8b8657aa0bbc2ad05d205dc247830b1d610ab61568b8a82470fbc2e18df9019a321c5f98b990776088c971884d10324fcc0918d00861705dcb89890710a20cb42d78c6d06162e0a196cc7517160c2e1dd886c85e358ec6bd42ad8b362db2136c6b52ab6497470b42318bca1aa424840b9808200642e1806b046202e40bb8df9019a090c1df826d055a16741e18b4917c22ea43888925271e23d420288ad03ca5d8cb6242ad877e5c4c2b788ff2ee62792136c6b50b8617acaa6868f26ba191c322923f065a58e462d87b88487170c12140b9846200642e1806b0172090e06c84f723261374884866a8173006405c8040846301ac02082cf0032170c1188df9019a090c29080d9229a13dcb58960b2326137417386cf044e0e7c4c18443047607cc15b859d04da0ab449288f711f222fc42892b310da31c2156cc731ae22fec6b5426d8b4a2da2121c06b00320104118859d0b8637e406686b502ee0efc1218be107862d245ed8ba9133e1c44492938f10da1a2c8bc88f511de0bc41778405106622b485e81e72d8a3b743c14243877e05dc35683e52e2615bc480890716b22e245c088ad10a21c44b5c8681078d0336b1489b1019908c60358041059e00642e183bf1bf202e429080d9229a13dc8c984dd0d9e260c221823b03e60adc2ce8d791aea57346b740b980d6088c2e180b917ca048c2cd8bc6817301ac11185c31bf203342ce8d7918ee02e45c640cd8d6a1da413c83c92c521a548b98e2a8083033400c806b046205dc2e186b504da01046b18c2718da2f7438b83b72dfe0f8cb898b831202090c48340418d6a0d9c18583e52e265bdc0208901120e39dc45688510b5e0ab2185c75f17de2e7c5d78be30e2e0c1c1f184f50b5e4cdc73a929480831ad41b383e52e265bdc4808907115a214415684f50b5e166c02083b7182645cc5aa4041ae2623fc8b38e0b20b63bac1eb848d00810ab66bb8c2f18ea2e2c38b83b70d2a5ae2118c0cd003201ac11185c31af658ec091c6b50d2649748b9955b2c85033609180cd046109b66fc852109ee0c2c1bf40cd80d600642ce83bf019a0d9c82e83d704da57cc15641778e7e05da118c123003201ac2ce8230865b136c88a915684fb0f842014231877e0d9c82e83d72be635e463b82310d2e0cb2091c123003201ac1bf833d0b3a03362e183bf06fe1ad41e180cd185a2e745fb8c2b0e224e3c450917910da18ac34096b6819b0dfc1e18df9019a09f41a98709136259321e1c3e507c62ea2066c37f1bf21ad43b483d904fa1a4c92e8dc309720d4c06b81cb0bde19dc06695c7174509f625283c322ee09f439443c38b4a33b21bfc3ef2be6453427b83d705f64314943433d80d60064091859d06790d4e35a925d097245ccaad433dac620cb611185c31bf21d743b4874f1af235d45f28c3118ee350c388974b060e0f8494c8d6f2c3e2e34347872b09da259438641238032170c0358df90246148427b830b9d86464a091c06b0032048c299826d0b3a0b765ed8d59184a5bfc5c0426d8d7617b48b9859d0a09090e34a970a8247090c2ce83670b860efc15683d704da23d447790bd05ba22b439f875d22fe2f845ce87112da65b141f188f11cce048a136d5eb04d90ab639f86bb0bda45cc13e82ad05bb5c3c5d442ada2fe16945e1427d920223fc41588ad0f5a0f4492c42438b3a08c46bc8c77171a02e45f242318d7617b48b9868c83431d1c439401980d6028c00c40b98e224a62051c3f3006b17143d09186803301ac05c80a3061600d429083ef0032359c6968a7b09ea124c2d681a106324b14af68b9902e606142c88897242a22fc35b859b1a0224648d080330c5623ac6c0863d04fa360c1188d7e834330ec6b38d2d0b5a124c27a8a7b07de09fc3b0859b1a0206841eb96ab250e05cc64386f713b616443a393d7112a21cc6bf41a19ace30ec2cd8d01076e13d453d8761190e1d1c18381a1112a20ac4398dc91afe354c6c18717065906863508d671a5a16b424984f514f60fbc290859112aa05cc6a995ed23861bdc3858987055a274435e84671c2624b420e401980d600d418580a301720684b05839f0d6e0064370890710a2166c673952105ba31b200cc03500d602e4051830b03420c64af6817323ae13d47288018846307ec34387130bf5006627a86b7063257b40b9960b073e475c00c82c12dae54842468c5905ce16441a9889a83430c2c05191d700d600d41f780b903420ddc1218b8307ae3bdca248c6d0462339a0d0c3ef04fe13d42cd81a109260ddc1eb96ab1dee05cc627859121c626e20d0c3ef18320edc0d083d716e63bdca248c5919b208c61f1971a83430a2c2cd8cd8818f3e747fd90e51e39) (q (ReplayFast.packedGroup 6 0x1c1e9838b071a0a9c0c18383022200c40fc9611283a4a02003c11f03ee06c42d08019036656ec92e85d50aba015c27995df144e07b407c8f8b036a001c0c194750705001e08f81f71f161a540d881b301f202640da91d503ea0d9caef85d5067259bc00390592032038c5f48f4b1f6e39fc00641f7823e16841e28019057a116c1048b5706ce08343ad8ff507c607dc2ce972c841300642d0811f078a0af422d829904120e5a22dc5790bb10e5e1b383ff076e0f0a104c1830ed21ad4757826d229a26c434a82792ba617649ec899d258e08242be821122ea192215ecaa30bb10a6608f8c3906ce0f4c19c83c2845f13cc96f411f80320af42d0822f07ae1a541b382990baa07b40f7811f00a60534a5381bb2c9a470c37b814912ca449c25c83d724b20e0e05b81110995047e14c81ef03da17541b382bd045e0f5c13c85a10ed200641cb84b900320af43b485a1045e0f5c13c82990baa07b40f78397023e157402b8695054e0e0c35a896508aa4f64b268a0d037e332426d4383845e0f5c15380190b420a642ea84f3057a1da413c81ed03de0e5c96f811f0aba015c92c89a7016e53ec08881e32c22132c96a838323464f621cbc4f30aba53c409e813709f2149474a85170e9a009c89891f701790a661b3822f07ae168415e8299065b529c19642998032076c0ee83d9053205de2ec857902ed0a6602886950ed25654a8d91ad08b612546f286b50216452414c851f2b9108be2d082bd003215d42ea81ef045e014ca5381bb2c9a4d3c1cc839702924afc336867d097a4962117c0190aba13cc02b849d0dfe1bf43a6964d073606fc339867d050a09e426d90fd22624fe411745758032126c6a294a7027a076c37f928d2ab512762af84f30e16264215ec01907a617ec2d082bd0baa07b40f7849d29e2145ea5384f90aba13cc02b813d0a4a1d3489886b52da2152c3478e890da912761b384b8857b0f4c19c8367057a529c1be42bd87a617ec2d08339003203e43038a7d06ce07b42ea8dd50aba078c34a9595012e15d4a7d81f50a2e116c6f28a7904c22964019800720322fa482a82bd0939181e1b385d5078a00640dd81bf07ee1adc1be85ff89e6157407c813f027a13e429286f90df61d34ad8925d226117ee00c8d450b7e17642bc93508b4316fc00c45758d6e571474493d88adb3a249094569a7f212ec4c3839c894b475495f91d287cf1cd43a084a4847f0aec1f38c4517620d8c5e041f583ea39e49ec90c122361ac411f40e381c603c47ab41f5a5464b1c0fa45018ed25b6a08fc5010642047a2a1cdf90f2e1372299c55d00ae263a28bc4b72c22369c84e4397872e28fc52a4509836a06c40c6855e8a0b0d9c1be44f38dde1bd42af44df836a276c96444cd81ca131c79d44cb896e25f4620445980ae116435e8830897312e40cb81951dc912e677a81a91edd129639e8c7c893f012c6e0411180ae569c240841314f244c421e899b0c7e0442106c20d18be1674631420d8b465952088c20d022112765d7859d1751063638585010319126e61a8d150c1912467e681951ef5123e34f869d2bd1115e2a8923688934c5c89a82da827b463c09e444391a23282203c9ff05611006963913522950ede1df83b7240a5cb21e8c3e30e82480ca3c43cf8c1248021e3ca651f250aee1ef82ba878b09cc00c4339876e0ce21e1cff3033e3e420c6c099031905262bc918c827b49d409e935102910e96a3a93f686ff0e945a7437d9fae06547c840419fae4164a9e8f908033006402089bb00d50d566c9806a803301043cf801883233e747ef81911e3905860b39284824f0584a0f4041824e010219cc3a5077e3012093c339024e20b21a9c1b703863b0219ec7351c150b7639a830907be51b49ee42b387ca127c85f9704851f353c6554243ac6e1ad413c9173136220141509754843b46fc0e79334835f06f40d7412780320b8c00c833900d60e7c12182b3078a049c2cb821d2376519437b870f051e16c41bf84932be21d7c16e8c1f2d22166c4818c09176e231c5cd833d2bd90b7627a85b1092657c416e8355118e0cf41ce83d92eee23fc3a8890685bb16c42cd84f3188d0a3eaf8875f182a340c68384f50bc65294629421da37627942cb8c2116de2dec35585b11906166c315862d16ce5d9c5bc4127a3760f1c10e828f06fa47d437b870f118e0cf4af683c305ba4d54480882b115a049cb038c2c824f049c1a9832f03fe31ba1bec3c7051e08741be85a119c90df639f8b7d06fa1684677428f843a346c68f8c171a2207fc61081272c0e5144197421d983a34bc6828d3b0b660874480882b051e317a1e3cb5317122dc45ba8b810e461cd42b485b325a608721e2c06b00320ce41cf91bb056607dc3b083c50b2e4dcc6a88c231a723524632873926ee59021e2c59716fd0dfe60d84f318b90df62b485ff21850d4e6e4850913710cf67a282d124b50ce63d1801885e30bc40d1818f1de90bc61788fc8865b0cb40cf818f1edd0cb67e481951eed0c2e474819f03463b92178c1971df90ace1e682790d3e18643d191bf266a28c40e781b505e20acc180837c85e34ecc16885de8487006403591bd00d600643d182f104860c2c0f786910d6a5a6c60886d0861701ac00c87a3048601ac00c82f10f46170c34886b505c65a6c36885df067258e4132848b1341) (ReplayFast.packedGroup 6 0x7c62fa861119e905361118013083e17ac0a68ebb088a47b4675414d8026103c0a693ed1c7e3594261862d03e111ae1e2866f0cce116c2e786d0878b116c2f68013083e330c2f783c52cce10562bc9258878b116c24585ed0bd65e0cab883c50026105419c85031ce2129c231887110b2108c2078e6e8673004c20f833888c7129c275445b8026107c66184598e023a5492c4443a9fa0d2a20ac01308da11d475b43c580be38a40788e1a875f16fca44439787c62b4219cccc324b10cb62df806a858b123c3bd42b1853e51ca155c02300de04e2151c69128f50a5e044976504810a4e0398b96848b0b3c09984152549090e1679462841b4d1c6c841f78d8e1b2a0f8c46f089e4ad427441a79b0e3b9c0cb8f7083231ac4324418da22e118a0bcc73528b21d520a6c4752d0613aa063c179197d0106126852e800f0d9c0034019ad361a44911945d1bf209942ee81ef0f1225bc2ae81b92dd9001e2d08007003201040d382c529e205347c580c6829b069c00c80070b420b140a640418b42010400380190d3e06348df913d034e53c40c881f1036201ec8dd877309e6583c8d695bb018d06460d381f1036606c400c800700821a7c89e818d237e172c2d0807b0ee65bcc279848308c611640c841f180821a7c003913d034e0536a78814c832341f48328f5320ee0aec2638442831b010434f8007227a069c0f69275036a053614b8f9c819f0fbc055c27f23a50106003818d294e010405581b1019e07c40c840cf819e063405581bb0362010407e94a7048a0e641db8e988157010405583d70542001c0c694a72ce1033e003818d019e06c41e994a706f1033e00c8007031a0534a5383d30672377cb3780ce81570634a5380aa83eb52d41ca418d8082001c00c85bf034e07b407e818d07ae0bfc15181f5244637e44b787890ab907d6020818d07ae0bfc00c81a703ea03f40f680070b7e289c2eb857d135603dc1cb418d831a069a0fac1a70032001c2df832c834f006400385bf0bb902ae0038bca8083069c0558041294e06c425c40c79f3a06a478e40418156090c1e9801907ae09e4003843b034e16fc34a8041247e0ac40638a2724b1031ea7881f7027a08342bc86ef03e902ae12183d3000e10ec0d381e501560a4c0d881bb2c9a1bdc37f8709018e0a5e0ca8fde8527006400385bf034e0cb412183d705560f4c0f78297247e289c41a8e190d620a4c0c295bb1caa44c41cbc8b917e10a4e00380190b7e14c414943838b7e175a149d07720fa36747ef82931ea5090e0d380070486529c0d8837886fb3e7c0ca8fe08487069c0c6c00706fa063412195df075e06b40d58ef084870064003818d0b7e0de4a7883970af20f3c13c8242831b00640f781ed0b7e001c19683b7078a15e41bc81b5036606140c18f8b2b7651d41ca818d0a861bdc37f95ef070615921bcc379033206ac7ba43c5876e090c0da86650a110ede13c92be875f3c8c0d48fa0872f001caef89d886fb0ce4003905c86f33f8c0ca8fa0865b53c4162c5790bad0af612181b5030a51d41ca86ff0a65090e2ae8057072d069e12181a716ae001c03c41a78032001c1bc85bf117a069a14bd55b2b2a0a2c93b94fa8527131c79d87d5108a16d2122c339269e0f3a121c0071611083637b86ff0e120ebc2af419d833a033a0d3d45d24e906760ce8f03034e3dfa104cf8f033e3fc20fbc6f50e061bf438384f92d0105de6ee9047202e0b147a44041aa421ac40a58040801b003411e414b8cda48aa020c6d90d2a203425f400d85260912003c3670032001c00685d50b4201040d8855d00ae1b34364814b02ee07dc0c18185071626c41c68501082e00cc3d186cd07ae07b417c829d1bee5d9420341f78f460f4a0bbc041001a06c42d08019000e17542ae805709e61b34364877b02ee0ce41e789b12c42137a0bbc00d0082052caef81f682970064003800d0baa168402081b12bbe08bc27981b5279e0a5c15082f928e2142437f874d259243d419c8be90419003602085a1000e00640a5800d0f4617645ab857d0afe57ec6fb414b8082168400383c500324f3c15087a30bb20af42be857f0af23ab41e183b704110106020814b294e12e20a5c041000e05dc2ea80190b421b3c0f684b909e6157407e813d29e21be437f92a503ea29e4b68825d056e152a020c00702ee175400c85a10a62090c1968053029606ec3d181f100820f3c1be40419be24d3c020432d8032001c2d081770486175407e83c50f4607b40f8845b0aba015c29882971be20cb41cc804188d60ce4020445b879e1412196c55d00ae0be417f845b07ed090e2ea80fd0d9a1b24a53813d29e213cc37c86fb0bfe4a94b0d84b11cb105de00c85a1000e0f14121849b1b16529c86e81dd07b205dc1fb42438b42001c1e2832d0485116e7638397a8621272121d0dd03ba076c1cb955b2b2a090c1fb43978cb253ea14cc251171d08267cd819f1ff1001e3d1800683eb13e44ef852514ba157208fc4b12c59003615e8b84800f006408f85a1000e0034aef81b103ea0f5c1e9838d0d2a0ac42ea81ed03de08bc2ae95911bd249620fac11f001a577c00381f506ce07de7c881a91e2907d619c83cf01c709e4b95400d800e168408f82bd06ce0c2a003c5a1023e006404c81f72bbe06cc0d88f8b2b7603e492e85d503da289c2ae84f300ae))) (q (ReplayFast.packedGroup 6 0x1fb48fd85671cc6398495080910c023cec825853f02f61abc13784c109064aac230888310fe0c3c824840d1186235425384750bee10920c0c5dd03ae411c819835902e22dac80b40c79fe205540d2904d08e21fe444f87f70fda3f54077953f03023c4c2ee801102fe3d241b895950b8a075c25090470b4e0fa406347ff81d2065c04784ad275202c23fac0151fa90ec629c87f4802b20143ff9033034a20340e481cf039a3ed48268f4902aa11c43fc91f10fb200540948f131f1e4f0461c956d07624b241ca82a9240d20360f285dc900b07942f047ff86460d9c81943879b762a5a0d2c1e50412063c7ea81a5208655b40d18f131bae0e1c61c47fb81de413231bc16d206510a60a98101099e04ac12387dd0fbe25bc53c885b111e414c82484290c6e48223dfc10f0eb302647c592c5030d1d5e133896e8e5b1efc7df42a58d26125435a92770cb60a94a3b42b181f60ac20c0c4ad03011c06288857286ab0d5400446c3820e0d640a146bd8d861af48984685891602241338ecc82130da408446318d0a1012223c4470c624db236dc1010a2a04aa106c20d0f85192e029926289470ed4ae8924b0945002600480ac862f1b6c18b8ce70c9646f4605464b95f20d761918006862f33942ce8af885db0ee438e954f0806192ca4b884884fb06d4b144109874e09bc8e090e7108e20f44568833061e0f7413e871118aa0424ada835d05da0bac18b46db80d62be235fc2e3288e548439288c72c221b6435895c9091200ac324807f21f9182e17186910eca511c8ad95210e4a1a8c46343a987522b5c0848b1a8753182c0848ab307522a02305cabb07522a2219ac335294d181e30586071549182e29887710e59181e30382731561181e36d9469288a182c54d432d800e171419691bd0a85171e39f923b0b5e13d48c143b39c96288459542ad8eae2ad2004c00713e600220d7c1af092a1ad417182ad07662efc3038b4a876706bc1d98bd517750ece35a84950c0e2f545a442ad850e0ab20d7c495068a06bc2e184950f7a1ad434987670f421c0491f41af85c60dc491282ad050e0ecc2e381af00d62a94a348ab1155216bc1d383df103e23c20d7c2cf0b8612543de80d714de10ac6e18693222e372c1a286b51bf213e42bc810b25be06bc09a83c50abd171e003946915622aa44a38a9a8767170c6fc8371244a12545f18bdf16921c64adb8759016e2a9c2158007076601ac167899709f21afc5d496e717c9119641285c708c909ee13d8e32889b0394262844c8feb055c08095610f851efe29d853920e11ef635a84da8f772bcc1ed8ade8f731ab41f285f08f6731d46bb810919791ec616793808f5f34f46978c5f1a0a3cbc65245ff8d2a17fa221d6392d16110a3cbc6490da11e4e4c1974300651e1e1ef8dea8f0b0e9c148473b8e764cca1d5c3ab19491d6e562875786c62aca2e5c5cb15c11d4e66f8363188d1d461b6891086ff0e7c98d837e89732c8c25c8b448e871cd469f4737967a2b6c5778b1129862c9a396caaf154a1b6ca228a9b285a2a9a0fbcb2715a62c5c0848ae68027004c0fb45018026140222bc01308ad05860098160824f004c093472980261fea387c01325091c360098ed08d33004c34c470980263922152c01305491c1e0098e1c8e03004c72c46fb802637d214dc01305351bce0098db28ddb004cb0d429580260a5208ec01302391b960098a348dc3004cb1146cb80262532363c0132dad1afe00989688a37004c28d46a3802646c2346c013133919fe00991728cef004ca09467580264eea337c0132835199e00994808143004c0504665802647da331c0131219196e009956a8cb3004cabc413b802604ea2abc0130aad194600993448c77004c98a45198026146230cc0131315184600990e48c1b004c8654607802645522a2c0130a8917fe00991148bf7004c33f45f580261c3225fc4bf163d17be4da8d3a8bdb103c22845eb87ca51022e5cacd000a2c022d0c7350e822b6a2bac66d0ce61b422a1c5bf015914be579836915bd14961de83b9152e388456445178d561362284c75313c21d52282c7370c661d4a26fc2ef0f750c4e1898d2289b3315ca4d8c7089af2b542d78ad2897f2b440028ae4897b2c8c25cc69715bd12761ef8aca891f42042638f5488d758a4698445bac622c8a006ca5b00190b761d082dc81731ab405c44599d22569a19cc4ad0671034617c80d087470e84704437f86fe0e8a08fc09d023d1116abd8c0686bb1cec1ae43c59a1a02f219cc0eb11910a4e07287fe844701446c441f18df2229202fd4851b1d00a60148a588027004c02f4125a3e613aa009c013083e330a02fc05f0cde199c0f885d5024a1b420f8c6f328ca1162092c12500bd05365808421166d017e02f8013083e330c0a681f12a06367a0f8c5eb0bda282c503862d14090536028805709b2004c20f8cc305263b146e284a7154227ea02fc6f328ca116c2f685ef00be599c2bc833880bf0f14009841f1986116c33786750bd6199c2f6805f1c5e38a471384a70da2173c26b8e2d09863354669862d19ad017e1e2801308b619bc333805f08d6177419c85030af2160c2c087a10daa478417e973d029a367c25380fb132a39c20a6c6750cde135c009841f244e330c2f585ed029a3b140f88e3c829b004c231887110b2108c0a6840f1d79) (q (ReplayFast.packedGroup 6 0x8602a80230042017c0c381d880bf017c02a892900ae01441b785d30b86259c49983df213e428c262815a80bf01540118021030e29f202ac04712be01b4010807300aa08ac2e9835321fa252c02f82e307db24c42c9893a84570fb4115858f0ced0fb64a5806d06de259c023895f00ae0144038860707ca1e8c26e91bf1266244c18185b108510dbe02388cb12bd0156023895f202a01bc03895fb06de2484023895f0b8a1e8cb4e8966808f015c02883ed09ba24cc023896712421aaca3c8901115a1abc4a185b300a91abe32589570ace4c2a313c5790c950fb62d585bf0b86250c4998055808e259c39f805700aa0fb44a986270c5618f44ab894f25da32e21f6c921008e259c037805700e2112c1f6891710460db41f783e320bd011e3d08909008e171489c8957230e248430383f3021224a231bc6ab1071180634582910c0d17de9f292df0a4e156c395854a81a71d3435d9175264e5a5412d848b0afe034c04445b98c7a59722d4c4f11e11169e3d092110b9a1cca2c6cc4d0b3231ca2b1c2cf132e17d229fcad50b322b32279d151186e13cc2b18ac50ee61c9c8db44f3985a2b142ce87a3186d138e41f89030dcd12ee2ae84f309f25e04952442985d2411220bc6b107d31e8c30543c1893202dc25d430f98fe1dba16fc683077e554212ac18f2ac904960868125029d08263778e4c834b298c095415b9ea601bc038836c81d30cfc12a4097a07216e200ac0070c0d002604b8fb501d20544004904f02b63e3c086814f012e3ed40748009209e05747f881bb037a002404b8fb501d2413c81980151faa41442c4815b1f1e411c3a594a7067604ee97b87871c29002607480971f6a39940048ff102b240cc7c7810d027603a40048ff1012e3ed40ac8f8f021a05440a74009802a3f54074805d012e3ed42e8904d20a216240dc81bb1e92411c9da84c71e761df43e687d50fde21142da85310012064e500817e802b025c7da801503623fc209dc579024b15542a4813a81d304947f880e90fe906060708e5d1b9903a60928ff1034a03a482780971f6a41342ee80ef08e2153c3fe8867030213040e98a3b25564124253847509d506060928ff1034a413423887f723f603bc2ee80971f6a3cec0e98f48824b03a482780971f6a17448269051024a15e42a9904b098606c40dc81bb1b72057c7ea8f8f0b120654585412581d2413c2e89051209a025c7da81b11faa16240928f8f032a040c0dc8f491b3a02442638ba10195049604b94891f6903a62b385d7012e3ed407483af1f1d03a6074937f1faa049404b81b11f6904962b385e081d304843ec87f901d23fc410487fb03d503a604b8fb50ace06f42eb40c780d602b49a68006812f031c82680970bae03a40e08d9c81d3060404b904f0bae064c7c780e9209a11ec7ea81250a060e0c16f830f1e26065c058c08f01610c3e281816701f204fc4108661068d0b7e25084ad04923c4a092c47b161e3f52074d04d08f63f5416f8f1301d2065c04784ad0163049405842df8a76412c29881671faa03e40e08f491b3a0b7c25084a701860c3c82442df8a76412c298847b02ae059c02587cb09824aac824850f05be25bc829829920160f041269033202e0cfc5ca94f0878300f423d83c086b300ac20b8c3285bf021c1238461081a29aa04bc1931f1e059c0c08fd5020e41342e890510b121ffc78980f905be412c24189ab07d20d642988429012e5652214cfd50b123d246ce93b51cda1df400440978906447404b8c330a3e523a1f4c0f9209a13042638f49012e5654aad94fb037e09d475f913124d239521acc1070b6a229c45487e510ce1f440a2806500ba3cec2718f490942565216fc10708de130c29e85b5114e22a43f28867089a05147a4805d2b0256520c9c1811faa41341ac8511209e174482881932096130c29e85b526e21f0a0c9c1811faa0d64288904f0ba241442c4816f024235f428181952b4e524c25091bb291e14c43e182df0fc60c8c3f7889f02fe16a41b8819307a6410a1acc1811faa06540a98107209a04ac3eb87dd23f61f1c1ac904f0bae11eca9d85310a76412c1f49049094e272478980f90382367431b842887d354cc9558f491b3a130479d435982a606047ea8107032a04ac3ef88a30fae1fb4826816f0ba241442c493cb16ba1ffc00885310a7a12842538f131e92412c9a1904901f20c3e53c8da908b106068268181209206cc7a48d9d061e0fa47c78359036e41442eb871f20964aac2bc8bf12376524a1f4c18107d24122187c18120920c3c7c783e9a782496a187c4c1209a06cc6ce8f49061e0604824804b0072054c08082331e2603e4add8637094206dc26e8a79048e478c23e90530eae40ca187c1b30a06570c7c78511209e17448288181209241347a48d9d0e3e412cad384a10302412428195c31f1e144482784870ba2104c1878531022e566a187c5032b863e3c288904f0ba241447a4904d098e1f0c3f3886709c1060620f830f1afa06cc8268359030211d47a48d9d2b1d0d660d98f49098e0d62119c1a9267608ca187c30f06b306dc828430fab86140c826818108ea06cc7a48d9d098e563a0c0c4a1095256ec78940c78bc23fc43fa8ff1034a41342ee85ab01de05cca9f80c70b1a162c18781811e910c3e07795652a7e1d1c298810702aa11c43fc88570fee) (ReplayFast.packedGroup 6 0x1c641ee8683061e09bc354862d0a0a226458695e3012a104418a44b98bde165c25c45ef800e2c8a00bc0172a3d17262e495ea8b7b556cad981da872f2afc54696ff166108768de80198b7a00640038abb163e1e8c10e8a892dfe1dc41f78367072e419210ec21d2efd00662de83ab0b5616c42d787a3000e2c5c00c8b068b7b16f41d589891aa22c8c61183cd16fe166c67187a323ea182c20b87250d6e35346a48bd90c5a205a2dec79d137516e624a86ca8b3f1c5438b8713183d1246388949f256d10be1719350827b529c09e43f1a36a12421d1cc8f2df6303a0fec3f103fa338434883a319c61e74b6e43a383fa3384348842f0a3a32220fec3ab0b3a2bda0c5c7130e6a0f7c1d0830905ba0e8ca71818b28da167c0ae884711be07f42018cc501da18d43db442f8efa1d4a1f8c00715ed0eae15185b90756350a16fc1fb24690a8e58c800707e22f4c69f82a31a861cd4b8988ff0f5a10bc6a0856f05be17bc5ba442f9a7e0a8c6a1873507e22f4cb8989031032001c16785bd085e2dd49f9951519b910be00382cf1d710a8e00382cf0b7a0a8c21745bd9632001c2de8d4307e22f4c1e583c91a822dd43a1856e8b7b317c2de842f885e35022dec3f117a60f2c1e6879f183a2dd418384a3237634ea217c61704e634ba1f8c42f1a860fc44658619085e16f46a146199a82185c697442f96320fbc003960b07920f2c5ba877d1632317c05687411a820b8421783431a09185e2dc85310ed602b458c45cda58a4b322dcc5c50f424f8c2d388cf0b8a461c95c83f30f5d167e18483df07424c6444444bf8e3a1a2445a40d38b76034a1bfc57906fe09cc591437f8af22c7c2b38735072e0dfc25f859f11be42f48a991770f062c742d586ab01a62c1a2cfc7352186185c55d91bd1641158e39a861711c2237c86a87ad217a23f42c4878286ff15e41cb8b1f0e6a159c315856322a6167c481890111fe2c8445690d521862aec16791bd15ca1e8c34894470cc20dfc9118af715125abcb1a8b068b3f15e458f87110c56158c2c7c56702f1158e35286ab163a4c9c58340d388be034a010c0210ac515de01086848adb00847a1427b804209ea2b4c0210f2509160108244852f008414b4545804215b2265c0210995150e01089b28a33008474444ff804239aa09ac0210269119e01086fa85fb008417e4445804237c217ac02105e9110e0108dbc88530084664435180420d4220ec0210839106e01086e48233008408c42e180420b821f6c0210da50ede0108620875300843c4439180422a621b7c0210aed0d4e0108972855700844d1426b80423c3a118c0210d1908ae0108960844700844cc421f8042265a109c021132907660109558823b0084a1740a58042264a044c0212355020e01084fe80e7008430c40718042106a037c021130d01b6010898480bf00844c14057804225f202ac02112f100ce010803280a70084044400d8f420032028c3b727f1003600683c90d661a4c36b86d104ca014407e8303234a06dc8b7405186320b3c3b385e100a215148cb40518bc200341e494830632008435986930da2122c36b82650ece1a8c9ed8051239619242b484b70c064f0431c40518d661a4c368848b0dae1d9c1f896390b0a177425b87910a31003602888cf001901463599520801b0c64b6586b30d260144a05962907360034b1c84430cfa53f42dc834b04ba0c0c54f94c10da1014602882cf0d261acc02987490239014e01087670d661a4c1c885fb092e19d418c96cb059e368c02995db0dca0bfc08e810f0f2232049ed81b50bb5014e01086932c7253f41a6834b021e09740198303042602043cb40518d6623943ca80a5243e1bf4a3a91cb258a461c18c96cb0b9a00842219639252e53f4233834d1b8e39a2012c5c50a850086028805f00aa00943b5802100ae014c2e985d50aba02b2028c021065a0154012876b0042015c02884dd117202b4325857917e1017e0ec8055004a1dac010806f00da0144029807100e6001c19680ad0c4e0aac4fc8ded0ea101562e2802100ae014413987a109ba461c023c3f301050096012821f004201ac1398054804b087c010805700a2009419684dd142e2ab4010805700a2014c056855d0baa22e2012c21f0042015c012805100a60cb4afd84dd169a294c1f78a1714f602b44f18c49135e011c2d8874114da433c4718a7500be263210fc0212a6e001a0ecc02100a6014419681da82b71acc2fd405f920220cc48188bf24a623b453089b5139d015653d89e313ee001453a4047935e29b411689e2804709ac1184021808e257c02f802300421e7c4114021808e257c171893b00de0154023895f0042070c4a5805700a601cc2eb8593126247d4b79858480bf011c4af87a3008e257caae915b07da252a02ac04712be015402f869f0ef2011c3d1895e80bf017c4b38913004201bc036807100e6255c411815b12365bfc1f7891682b701c4037804712be01541b688b1008e257c0128071069640d410f405f804201bc036807100e6017c3c7878d0f161114111405f80e201bc1b689570d72254c02a802107b2011c4af806d161243c4181894f07e20a8caae862d12520b3c1d44055804624a41cf89211046008435c83f512a6167c30340238042011c4af806f00da01c403983f307de0f341e589670c0e244c48d96ff12ad))))) (q (q (q (ReplayFast.packedGroup 6 0x569c250940d098216fc95540658bce179429d8450804b068c0c78d971c0e53b416782c5004901262f385e30092019474784770301019674585e70bc601240328dcf0a2a2dda032c04900b236142f385e302d6019474b8479084a109c2508503012e387c7338e8b095203bc6cb813926a2146c4de802d004e0c8c19f8287017a0b4471a896300fe1d341208e44812f178c2f3804900ca3a5c23c84270a0610942508249095e365a032ce8b00ca3a1c2f185e7009204342138503084a12840b584a91b2e4ee470395951b6e04bcadf40658bc6179c024810d084e140c0b58d85278a146a024c10d0091018e1c88e668093012470f8065012e373c01e885f00c63a3c0228de70096016403480e91ca6092c129824f1cce391474b8e3512e20cfc9bd40e9808a379c025805910be00f4034824700c63a3c04b8dcf02d6215c74580e91b6e03dc2458e9713ce09447228e3505aa4b1a074c0631d1e025c6e7816b0092387c42c87c510aa218401e80e71d0e045407d8d97011a068cad240e78bce1794262844e812f012470f885f0fbe01146f38059033e1b6a02acd850496094c1278e671c8a3a5c71a910103e61cc4ae0861d066201542fa40638092387c42f87df008a379c0318dcf0202144c0cf82f680c7018c0b48e6680c700f442a885f0092387c0318e0710ae221c20f809701ce365c04c85030ace01146f38059145640dc02a956f0ae60a0c29c81f51d25039e0248e1f10ae1fe402c80e7034607aa04bd3b91c0d018e3f080451bce012c02c85e90bce374c08381310a6214ec3d28e931d0e022c048808f1b6e365c26980f301b6075c74086c31c8a0b548848e531d2e03b41298068809300f408680490a06018c74785131b9e059c9dc94f1012e381a031c10d10b21f1442f8855007a01146f3804b00b217a42f38e8b02c6037407e80f501f201a47298db71b2e018c127955f011a39147338e35050e1e9407481011b9d058e745816f021a2154430803d008a379c08a8e8708a61744749411590be01146f3804b00b2120c4d5824700d203c472982131ccd043623a8e8a809301242c140978646215442e8809008a379c02585e90bce178c08387a50122023c6db8d972ab60a1c1038e35067e399a024c04900b73a4c2e98e9a8093215c44380451bce016429c8572808b01642f385e3008a3a0c0248dcf021a522429881151d0e4ef47478477292201246e7810d00b6025a08ac0970092373ca448531021a011474185e50bc6376443188570a1a016e28194068093025c0d88e07008a3a0c01e85e90bce040c0dc8db7009202443d288550a2a016a04bc1891c0e072474981151b9e52240b18531012e3a1a08ac1891c0e07146db80451d06045474784771c3e016428288570ff2067c6e64189808a3a0c08a8e8f08ee387c0c48dcf0a2614149ef93f08313011474181151d1e11dc2f385e50bc6522429881631d0e17b443188570303143c21341639c3e0194a448531008a3a0c08a8e8f08ee387c6c28541059e155c1998e66822b059408a95971c0e387ca448dcf0312053c07f802f008a3a0c02c81631d0e58ac24184c1030236dc0e880d91d02275c232823e82c701642f18515034904560228e830bca14c42a785531d263a1c23685ed10a6229c04b8e070b6a3a1c2618e8a812f0114741846d0bca17b442988a71c3e07140e38db71d02132404b404582c6394c0228e93037a07543058e1e808b3a2c0228e8f08f6058c72980f1022a06ec0dc8e811b6e0b0c26384e52725045602285ab0bb101160228e070c2e1862022ce8b02c6394c2f381c9022a071c5c881c51d264ef474085311b6e3a1c16195a92832011230bc6211c3e058c72986270122185a313c1030c42387c0c4803902c6394c74580f100b217a42f38471225e1fdc28187a5009e526474346219d16058c72985e90bce17940d881bb037a06e47038e811d2636dc51482c3009202447439393277a1f3407f810d0f4e00e46e7461994ce373a30bcdb703a2182e1fe8e808bdf1f649bf457180b21c020b1c1631ccd150687480070a062892044c265011114162f385e30a26109a032c0ef1d15018e125824d1ca60ea474b405b8bce178c5bb8e8a80b3016470f81551bce05646e7810d1cce0574747806502a236142f385e50bc6522409293bd0a62140c28f8e872aae3a0a02cc06500c6179c2f180590362379c0a98dcf1cce570c2a085031016217c2b840599cce381c2828dcf06ce054c6f3810300ba016c02c80630bd2179c2f18323037606e47408db701221e9c3d587cd10123664a438205057239149638e348a0b01946c285e70bca141443185ef1bce5224a538531059e0ccc22885571d0d17be0ab85839d1e175474d450580ca018c2f385e31006215c28294a729a2379c281857182ae109c747851f1d0514162f485e306460cfc28245418bd2178caef88b3064614161028e34835706ac7b9443d915a56d456f430da7d605740aa85408027352c34e80bb093200ac07d82a1257e004c4ee84b5229e10f20bec589032a040c04780eb095a05f49d3955483ef07dc594857116562b9c49e894115a61e845938711021250ec329860715162384b31830c83ef0b8c0fb44118d6a125469989dd11f50c561dc8cc52522431a187c6950b06160422286d4812b494447790e72cfa23d445688f7242a) (q (ReplayFast.packedGroup 6 0x423a02dc1b11fc501062df8fff0092018c020908b03923f8c03281d31eb6022c0ac805a811707ac3fb91fb1e761304b154041a0ba01940e48fe3075e3e840818fff02b200e40b285bf0092018c0f5912f0fee1ff428191fb2b82423c84a92a10ac201041298f5b048e408c82180f705aa52da032c5bf291242447ff815d0092018c7d081c91fc607ac2f787f880c73ffc0e4835680b752247d0405988f6423a02ac18f27723f8a024c0ef211d0116133909508fa423a012c47d08f642541d49090801713e42fb400180923a0c6c285e500023a3c243800b007225446e7816b0a3e146c00bc74d0b09002e745800b1c3e03bc0008e8f00923a0c0228de700b2179c02a8d9700b63a4c00b8dcf0202066c89781eb0a061fdc3fe88610fc2219c51694df1d0e14c40324017804a005a02dc00100c63a3a02ace8b0016387c00b80491d06016c0008e8f2782373c0cf80451bce040404f80ef00b211c4a9a87f70ffa140c3f0886729be543c29880551d0e019695595a709821284b528e972b82399a02dc0170016387c0128dcf033e01146f381010016387c6db8e8b01de012474180011d1e121c02c84712a6a1fdc28188610fc2537c298805b1d0e4aac08b80638b9e3a6a02dc46f01cd00960008e8f00924f0474140179d1601146f38e07020e005c6db809101d1005e0058e1f008a379c7038e8b01de012474180590caa1974012808b011e365c0c780170fde0954238953f0a621fdc43c80551d0e54cc9558e93098216242db947d02fd0156745800b1c3e016423887f710c203bc0248e8300023a3c24380451bce012c2f385e508de14ac227824700aa130454e8e5329f605c416b82d517d1005e00580171c3d00960058e1f008a379c083804b0bd2179c3d380178ff2063c0058e1f1d160164238400b80923a0c0008e8f090e3a2c0228de7009601642f485e702de009470381070016365c01b80eb011e1e9c3d287d70f82016c6db80f500a6091c00b87b51b9e11bcaaa93b7075a3a1a02dc0451bce041c07440178bce17a40228de7004a381c083800b1b2e00dc025808f0f4e3a2c07580491d060004747848700b201fc12387b500c611f474b400b80023a3c0b780491d06121c6c280f9076e002c6e7851f027e4f5410c851b023250da005c0491d0600047478487076e03e40228de7004a381c083804b00b217a42f38039032a002c281812b002e1f7c04588a300b614c42e88e930a7a2d7474384a10a9602fc6d4821680b701149e58de68017012474180011d1e121c1db80251c0e016c2e8819500923a0c0008e8f090e3a2c0228de700b23a4c2c487c300160dec3f58e871b6e211420994930b6a1304acd94fb2262151c2a886bd0c7e08e416c405b82de012474184872a9100960008e8f004a01946cb857900b501960008e8f00923a0c0128503008a379c0018dcf02023a2c02c823300c9016e0008e8f00923a0c0018dcf0072121c74580451bce012c02c83b7036656ec25882471b6e039402d8e8708de552c073405ba556451435d85d109b500960248e8300023a3c24380451bce009429885d11d2614f474392ab0366045a012c0451bce012474180011d1e000c6e781010072012c2f485e70f861f8c3f387a7004a016c6cb808d00cb06cc6db405b80923a0c0008e8f0006373c01c84871d1601146f3804b00b20edc0d982471b6e03948d3402580923a0c0228de71d16000474780031b9e002c74395a70942104c3e187e323e21fa440485e90bc6019c23e8e9707524f447298e3504060a241438f8b1b2d002e2f385e50165000e28f95c28003002c70f8e8b012e373c0b3847b008a379c02c80010006041c70395c32bbe140c191802500b615ca012c47b00923a0c0228de7110a222c430886700ca3a1c240802503b229e46cb80dd2c5d00964468809111e01146f3804b00b217a42f1824700d208140788e3504ba394a000ce8b0016387c04b8dcf02ce11ec0248e83008a379c0258059019236dc07a802500ee483407987e70fc2140c00088652b8601947038e87011e29e4a498d97048e04fc3d4821906de394a012c0451bce14e40128e9281e7059c0248e83008a379c02585e90bce01dc90687e30fce140c3d38865007600dc0328e35021a365a064ce8b0016387c04b8dcf02ce11ec0248e83008a379c06480e9007600dc71a8d9701f203cc03b920d0fce140c226810da7aa120474340f38016387c0228de700b714e402d40e981ca012474180451bce012c02c85e90bce1e9c07487e3098213140a28e870a624aaa064c0971b9e11ec2b380491d0601146f38d85011602340488d971c0e570c08795bb1f16140c29184ff094210c421584b3241a0a4c13b85310ca23a1a04bc0491d0601146f3804b0072040404b8e93019214c429d80251d0e36dc95580e5098203a404881b71c0d03a62f485e724fd03260228de708f61f0c3f5888f0ae1025e0228de7020211ec29c85112419002e74580ef0016373c28880452b32379a012c0491d0601146f385310a7654cc743400b9d1607942b385d901de11ec0248e83008a379c0128503001614c429d8e870b864aaa005c0451bce016437486e30caa197412a920d0ae6127c703800b110a47ec3f081cd028e36dc06482eb04520f84164402581de11ec0248e83008a379c02c802503d61fdc43080651d0e) (ReplayFast.packedGroup 6 0x157a007c6fd09f21962001c48b14190006007800100923ffa000c00f00c6000484880411f8a000c7d0810103663f8c0e08ef300ee17bc3f1400f8002003c001925b06f1003e000909100063e840078511000242440208fc500063e8408080592a75003e000909100823f140018fa10202012c00780112ac6423a008c0411f8a000c7d0810102a6003c09587dd10ce0004848853b21163bcc0088fff20ba019c123816d002e4254129904301fa29e48448463211d005e0b680411f8a000c7d0810102a6121484781c103b23d6c1198f228023003c0208fc500061e6c7d0400f8002424400185111f4100060208fc500063e8408081531d3a00040078fff0092005c008912f03d6140c3fb87f90fc21f643e1950f025214c42778723060e528482e88272b820ca41289094802f003c0018bcb001e3ffc02480411f8a000c7d081530072012c9f5908f001e3ffc02480411f8a000c7d0810102a611f484a8011225e07ac28187f70fc21f0c298805a8023003c0018bca801f1744849908f00823f140018fa1001e1f5c3f087c30a7a422c2418017212601047e280031f421f5c3f0950f0fda150c12380251fc61624008817f1eb60f6c0df9086804b1f5c8fd87dd00823f140018fa102a600e402581b3036a3d6c84380e52726469c16180252085005e0208fc500063e8400787d70fc21f0c29885d106f201ac0da8016801f01047e280031f4204040a9802d03de05bc0018fa10a2a42242438053001e001c2bb8b650db1003e0b781ef00063e8428a9089090e014c12385d12126423c0208fc502a600e4025800f03663d6c07284c72a8a3c8cadd84a123c6011482e400f82de07bc0018fa10a2a42242438053048e140c2e89093211e01047e2810102a63a7c7f1817d1e46003c84595a72926104c25984b1054a4d740c6400f88de037c261853d001e0184879402d82560d740964017938a031a001d08f000600f47f1802f01ba00b407e800901ea3d6c07c8f23006e005c848847b00ba130404084c521161184018807f00aa366432f82b9047a408a02ac02d005e03e4791803d1fc601543e6405d80823f140838f3b0f9e1f94a4a954704a6092c84590952212408a017c05d002f00b42e89093007a3f8c2c480411f8a041c00180170a06147c8448475094e0d5444e4017800600b40b380411f8a3a7ca0394f10a360eac0178777002e3a8c1a3405da12211ec01e8fe300ba3c8c0cb84ad01d602c202ec02d00ba04fc3bb802d280e00bc2eb80030b8607045f88f5b098a422c230937d20b90176001802d0bae424423d803d1fc6059c281805d059e04dc017806529ea417202ec503000600b42eb909108f600f47f181671d3e017409b870f005e009c10480bd086201960208fc50b862c3c2308fb280bb140c001802d0bae01047e2909102ae00f4025805d00d6170c0e081f71eb614ec072908b08324aac9cd9089212a129c14c9013067e417202ec46b063201441cd403d805a06dc849810f005a570caef81b50366496c7ad851f211211d419c87591e45000e016800300ba00f4aef80b32b8500f6001908900ba424423b80411f8a3f8c01e90930a1e29da01ec0032112017484884770a1e00f202ec5791d3e146c01695c31fc6000c844853100823f142a685512126422c207908f145a130c42988a70b69000e298802d00823f141c1851f00063f8c08385d1211e424c03285512116130c2da88a71152214c3f288672b520514206805d08721284abb406587063a7c28f851a80ab47c4047908f095a03ac9d5403d8a6200b40208fc5161e06dc7f1402da11e00b42f0851f2112129c2bc85811ffe012428185dd007a10342079583211500f623a842310ae21bc275402d8bc23ffc0b5805502d63ffc016908918f63f8c243804900823f14aa48254805b177474f8069211e129c23a803d083e3ffc024816b00823f140aa804b1d3e04e428d802f005a56fc00b909506d6422ca068253049a131403240698a9a146a00bc483002e599a02dd5c120b90106045804100d2016c7ff8165013e52240a78fa101fe012489740659eb6410c52f90228083010484885032932016c7ff80490082424404f850300ca422c847846f012e07ac3fe886709d1027e034805b17223aa2020c05b00825d8a034c53100ca016c7ff8041211e177c07785530af2422c027846f013e3e8401c81590192478c03484a110d202fa064c05b0082177c2be8165048e014c02d8fff013e3e840ac80410bbe154c8458579211e14c40648ea9033a071c07d8e72819311bc032805b1ffe11c4a0687f70942218405fc60f2b4642242068438813f010402d85df0af2155474f851a812f059402d8fff1d3e056482e81251f41019602d84c10082424c84785df09860192045c0410bb6016e02d80970082424c0b9858901160de4a5381bb210e1d2c09d408b8082025c0b990930b12022c848809f1f42529c0dd90870e964bdc50140b3859e4a9204fc589024214449bf83ab0fbe002c45184a116b9025e0d88fe301164244020909303723d6c04894891fc63e84081837926fe16242ac408b8082424c847808b03623f8c2c481b903760d547ad90870122039426393b501961f343f7819281170104849908f0aa6422c2618579037606c40dc8db902be3f8c1bc93d280cb58ac8454041837a0102031cf5b01ca))) (q (ReplayFast.packedGroup 6 0x17ac1f08ade81cf50ac94d40e3800e025a06ec20d06ba046a065c4c709863d7204cc099032e065477840999eea06a477d402d81c6032c13c839b0dfe00b404c96290dee1da4308870b0baa4cd4aea80f9017a00ac07392592cea085c155409984f21a8415785d501ce1b62016c0cb04f20e6c37b947104f202640dd82bd037e0fbc0659629000e0fcc1cd86f701c61da437f86110642502c07c80e90d4202dc20d80650c0e0abc019913501ba03ac592802d09b903ae37b870b0a5239f483c83b9164214447cd40e984f2032cb14839b0dee038c3b486ff0c22463492c40dd82da43fa065c1b50133038c07c8279269e4b140d9957f08921004003860702ee4b2438586f701c64d3c06580990baa14a204cc0e3269e06cc07c82792afe112496280992b764b2419080070c0e51d401986a100de06c406e80070dfe1bdc07c845b0baa5454299802d2dda2fc459283e51ec1039e130811c81cb2c941ff40df851e0ad206ec76702b503362e58b0481971efcaef40c9874633da052d12b036a0e6a03fc15d27d501b62f18721060e54e202ec4452ea5015e0d395b31a8900360068a9700da015c21b805c80db1704af54057801a2a5c02b805d8d661d9c25b807701f600da02bc9e5001a2a5c7698a950d66107c21887a104e601dc51b92ab04ca18ac3248b0d0e9218a48e5839f22460b4c519860926ce272a006c00d00ba015c4f29213254e2a4c3158a910d4a01b454a822b1c86025a036c05713ca10dc5378a8715261cd49538a91242618ac006805d0e2232e44b68901151622b427c92ae80af003402b805d8b5616c4af58a8680af36ec02b8a8714de10c4215841f11565b4435a849515261cd42f986930ed21b1c2fd80c90cb600dc3038283014a017403f86ad00661dfc6f28321120618ac324861b242a17d494d87270d062a5202bca930be6178c349800d0ec2124c355805705c612d454a841f0fb6395c65c8903242a230c94d82690c5a2a4435885fb0ed2344a02bc67d00ae1aac006849315261c4c39a85f30bc61d841718a950fb6395c65c839f1206240447f88c322ce01b454584f5284e235c1ba830507362a0a036c39f093219f4281837f1b7601b41cd40578d56003424984c1152617cc2818173019a0b8c54a87db1cae32e41cf88ff22ce509c2c88a8b09da0dfc06e805701960e9206ec10f0a520b3c30440cd8d562a4c38985f30d260b8c1a284b5152a3d1420f87db1cae32e403f839f120648542fe860903f60e9c19b87b081930a94b6840b18d0e3892006c00d166a2cc454680c9092a464459686872bd616ac34980dd019a02c457483970b72181a06ec39f077a56f459940b1892a46445968693019a2ba428e80b11cae2cca066c7132e7e0f7c59984e32b7a485420840c981920b8c59940c9951a2c2c0068b3516621c440318ad4801b1a4c54687a1287e2ccc1de800107aa00341eb40bf8c56484cb3c40b18ed21ab435286ab0c0e2cbc58586930a15027e03280be812f01940588ab480cb13cc04b80c90c0e019455c8abf013e2b2439a9691120223fc45687ad019a2b1c38886b7124a29fc17c90c92501033604b80c90c0e1adc1f44097956e025c55f40c980ca2ae455f809f15920f940648ac7231223fc3d68901115a165455d8599156e1d7c27987350e22249453f82790ada2b042f19251073e03340b9858b294503360328ab9157e027c56483e501922b1c8c48901115a166455b84f30e6a1c442ca8abb11fe1eb44928a7f0ada2b042499251073e09e434991670b62509c55e8579019a502c1cd8aab016e01b2066c5792bfe01b41ca80cb8b7e071c00b40c9813e2b2455f8065157216c424986ab0ebe0f948c4890301922aecb018a7f05d22edc5609035073e17c2064c06515722afc04f8ac907ca462447f9167120616c4249875f09e216440b9961d14fe2edc56080b38f4646ea058c09f0eb501960588765158e02cc53780b10eca1da455a867b0cd2019406583d30c0e0be406440cb81621da455a8a6f2da21d9433d86690de210ec563809f1592032414f890f0f0a000434186cf28062b02064c41f158e1ad49ec82af0c56180c560890f161902c603286950d6a2afc04f8ac901622b1c0648ab70cca125433f863b04d213cc55a86070e6a1c441ef890f0d5a1e143c085950d06237c55d856d158103262cc8abe81631ad4b4d89890f460fa417191bb1a96032a032ca7f0d6a019456380c9157e02c434995eb08d222aa064c4f301923b2c47f40c9957e027c56480cd1576495455e923b0d5a032430340cd8b2a2afa032d4650d221e8c1f482e30e4a0194065d455149e2ada064cabf0b325ac455b40bf855a027e3d0809e81672afc058c599156d027e5598273157a17144dd913925722ad43038ac30b4e530c55c40978b262aec2cc82e3158d022e0b9939c810f0ee41d082cd0ef62bc203bc7a12a41004e1f482252896004a034c243000d019e121842f0bc10196b0980c32e4a1b64040807f0321018e3a0834280c30504396405d8d9a1c2202dc70508cd00e63958038801f1bd40074047819a011a02cc3e305d901562cf89cc809709dc20340498d0622ba022c6950269010614d86ec807b1a4c25a4039886a14643024037a57e1c32018c3a90bad00be1e39054805b104c1ac4025810e15ec1a940178af212ea008c6f90e06) (q (ReplayFast.packedGroup 6 0x5dc63b922f197e0a6c18c85071aea35e414687112b6a2f94947862b2c1657b46b7818505c21adc347926b04e258b4280429b82ee0ef4345876907de2f9463b8b35000e0c6414d800711ee20741468d7526560532152c38102ed0a6eaa88d78853329e42a591310c7e116206fc48524bd004e00980de8257004c095429380262922147c01308290a260098e0c84f7004c3d9427780260a3a134c0131bf5099e0098dfc84cb004c1e742598026366a12ac01317e1094e0098d4684a3004c317424b80263272123c0132c99090e0098b568483004c31c423d8026188a11cc013101d08ce00982c08457004c7d542258026255210ec0132ed5086600996aa842f004c92c420d80262562103c0131351081600989ac8407004c1ea41ff80262f8a0fec01317d507660098b4283a7004c69441c98026358a0dec013166506be0098a94835b004c56e41a580262ca20d1c01315e106760098b3e8337004c589419580262c0a0c9c01312b906460098bd6831f004c5a3418b80262eba0c4c01318b106060098bee82fb004c5e7417980262fca0bbc0131af505c60098c4e82d7004c5a5416580262f9a0aec01307a5056e72d850f0a223e8a05dc013012e243c524934f18d1026e00980bb0542026c6a341558026344a0a2c3090eba240447f88d70f5a2d4207dc5952ce502c6359807704ca28da056c01307ad008e36486cd0ce9002e09f80ad077a1a2c005802315b6395c35286ab15b249545674023827e02b400585bf09f215e41de868b0b3a31cc72b86a50a2d002e09f80ad001616ac2bc8007004613042d88637097630fc28383e70ade2ea4b5081b10bb1008e09f80ad0af2002c2d584f90046315c26c873d0ade05540a24023827e02b42ce800b8b5615e409f83bd0d161df456a85b115b62b3c388892524aa57ac47b8ad900162b342ec802322f2059c07d86071d6603aa056c0130efa02c405684d68163004c3be80b1015a2b4a058c0b10d5a1aac0ad815d0c0e5ac4567415d80261df4056415b8efa14fc0a6c013015902c639f83bd0d16395c058811d0b1a484c912862b15b6167462b896d254e31c209fc013027e2d6a07dc57d08aa594c0dc855c81e7004c07940cb959e4bc458a40c9829e2b52006c00d150902ce58a8b4108962caa039c27b257d01a67b080cb1ebe132484d406781d25a84075405d8d62014c321805c80ab0b3c96280732c51006683d85111f39004e00c80130f46019c2e8805528c9019e3d180130b8a175a02ac6ef233500663d180130b8a1772009c2e302d654dc0ae87a300aa47d48ad839f0032165c04b8067002628c416683df082e0ddc0ad8606802754dc02a80b30025019ea9b815d02d6015400c8597012e1e8c8ad91f501665bec16683cd00250066171816b2a6e02cc3d1801900d101560b2953702e2032403382e302d6057405987a302f2000404b805501f60c9c808843f20da053439a817682f354dc1b340fb81f63e72033c2e32a6e1e8ca78806682ef39ec19283272bf24044470843f2dca1d520b8c15d0b2e0596171816b2a6e0574059801903fa166c0b840c985c605aca9b80b30f460594064806980d205c604b8ae516362c7c49a8939031503260ae859302ca05aca9b815d016603242cb809715c224ac580892f031505961cf80b32a6e0b8c02a816b02ba1d841e6821d09e205c40b28065150a2bf458081ff0bc61cd49758acc82cb0574171816482e305741718593043905ae0ae953705c612e20b2c5970439004e17187a30eca004a0b1c3bb076a025a009d15b0d7e004c46340318bba3864018866a82bb0574a9b80071669057605987a302ba54dc0038abf165a1a4417183ab15aa0c1c0b18a8d14620f3413c933515f6585c1b38421087e41b20b1c2e307560ed425188b70c0e108435b83e915f505763d18243000e057459882e307565bec071415daa6e001c574415b967a2bbc58f85e50e7a16a20aad6b1035d05360a68b1e82a7155433140f39a2603ca0a7c3e302f1051e1d387110ec6193c8779550828b1694625413f950216745ac413b8b3a0eaa09ac31b2bb6083c1a582590f6104c6909862b100d01860308fbf1f8214dc7dd412f87f258641fd83fd205504b618c919e825704ac3d08e0c82571e840958599019904ae3d08ae9166a383c311400d801a2a22094c31b1c8d020e041855a824b049478f81991df104960d689c0823b047408d8c78823b31bc1718c610b2e2b5a08dcad70b3a31ba069c5bb08be034c26e855d0372176208ccdb11b423b5a08bcec7022b098c4df410d8af231ea07dc24306cd03de0b6836725ba53f418c825901f502960b694fd0efa02ac05281e50e6a03dc0868405108e42f48a986ab022a5a6c57141158f460b741218096821b03dc3d180f706ce0e7c3bb40f78efa02ac07b80a582da079439a836725ba53f418c8259014a0e7c705860701f757b41f781b305b502961b3831902da4b74a7e82671cf2029207bc16d03ca4b74a7e82f304be099cb54839f1a264f0c9ec40ab81d60d9c1ec872f02da02acaf3833b01ee2ce41b640f786ce0f6405595e707964b1413f8d470366474a055c5eb06ce1cbc1ec80e901d609fc1ce81b301ee0b9c05540f786ce0f6407592c501d22a5caf381e5168a0e7c1e58b470e224adc8c2840a81e70f5400040eb8f760f8c24e40e98c0e) (ReplayFast.packedGroup 6 0x1243159281008502864f88ada80930b3c598859523122c7c1bf88ff008613e4024926b166d02561ef83a70d824d5404b88ff0f5a494459b92ff0c7a0282043c8cd00db01b4139808700da1e8404a92b90c0e169c39b408780da09cc0fb808700fe01b43d08045074e00040ae92ff0c56025495c83690d66535428c8ad915aa07b42d384f50bb62b3c2b385ad148d02562e2806c810f01b4043808984e607da043c06d0f42181c03f8287008a0e9c29885c50b4e4ae439b8369023a247c04a8ad880db01142c38607010e03ec388804520d61cd41ee8eab028a025c48188bf074e037446f826f0d5a51f4044853f00da029639a871100fe01142b692d725fe0eac219862b0c7a191c2b182390ace23ac2a181f70b7e1762044c045074e0a44344868100fe0294095975115ea48fcaa6902514a24b5c0f68088814b01141d382910d0601fc05581f7014a0dfc5838b1b02164bfc94b86470a8502ae1d382910d061a0429880a5160e2c6c35a91ad25fe10b431e85c32b8e486a052d0db00d9021e02283a70c0e021c02240a19dda2cf2043c26f0d5a51f456d407f80fe1e84079407f870e03cc02283a700a218dc3008ddb00ef5ac4095406d874e09bc3c286ad0d0651f408d4045808a2b8452681a2808b01140368af2808b021c0d1807715c64894575868314de10c4215841f2d62181c2e18aef0e6a01fc1cf871124ba57ac06b83b92e26025c4818045242a49ec1a8407795de1cd403f81a30e222ba4b48859502aa240457288ad00ed01fe577806d15e61cd457481a30e2201fc65380a115c61aac2d88595295a2b9434192a715d502860368af315de1cd40d187112d62181c15d975d0d5a4ab45728683244a2baa03fc06d15e61a940d18aef0e22249c4918acb01d6184c0a7938f08fe18cc201840501da01fa03bc56d00ee2baa043c373034501de47f87ad0d260b340d1806d15e62bbc39a9251073e021c04b8dbf25da329c31586b125020c3c17f830106a613f41e0813509fd01b603685a715c501b63d08693034603cc14586b300ee09cc0588a370ece130405080a500020ee404b833700da0ac43d8406d868a1a4c3d080f30d660a2c03b876709820284139806d146d029626087a101e61d9c14a806d892e4e6c2e288b8801b2a340d785950b320032033c1ef0156029403382192d4201b2052c0ab014a1e643b48279073a1bdc37f812703c641f459280d901d24192055c799018d02963cc80c70f3202ac85380ab1fce162459a80a5166102fe05f8b2681bb09bc1f586ad0f0102fe79f81c881670c7418d821f0826107204fc27b0755022e2ce8c4a80db052c608857480cf02b4149800080a3063c59a805100c316645824051966a116cb18818f168a1c440898b2b15be0d8c579876900c201442b396c511c2459c3d6892501ba2a5c1dc8279012e1994b148b15164a022a030cb4515be0d8c579818f0a4a116c5a2963102262cd45958adf0b8601849538b3b0d622c5424985ab09ea1a4c0c787110eba037447a88ef11f222b40d0889110a25ae404b942702e6019a030cb150766063c5a28711168202cc35380bf28b501465a2963108b6044c56f836315e61da41d9818f0e2217640f681ef0a8a01443328b1500c22d04b3c80b30d4e516a030c45b168a58c40898b3516562b7c1b18af30bb207b40f780510242063c2a28b3b0d061da433284f507661a4c388875d0d6217ec0308209096e24fc01b822704e2027c04b80e900d90186332841f08624aac37080e70a86018431582631bd10486a449597037646341ce411386fe16fc56f85d906c607bc57980510ed2199400b81b103760e741cc8335029103765a2818f124a494454b8b3b031e07c404b83b902ee2d14089862b24262c1486388f5105604c406e8af28227063c1dc872b0e721c44662831511c22c144148437022611040fd83ed065e04844b541f1968a063c4da852e82ef0894591413182ee2cac5a289b5097a26d404b869b166a13d456f872b031e0ee4388875d2c0a23d43b790c70c9a04c458241778d36063c5a28e4f136a025c56f83b90d2e2c8c395960511ea431c9358b0481bb4bfc5f682df012d027e04f80dd15bd027e0ba82f90d6e027c41a40dd8ed207c433780dd02ed027e9c4809f167507c60f880970792582a0f8c695031e2c1434482f90d6e09e438e83b90ede23d447c882b115a21449cb81fb2e6256548ea83d92d722d1206ec2f916821d142f28279031e1d7445d88c1105220dc0f88b351dee0fbc1cf83c92332165404b82270e3a0c1c07b88d506be13d406e41f1918220dc45d882905f22d043a28769031e1a641ec81f1044e43ec91695d50792025a0f8c65710820e7c1e481fb136e025a0bbcb410e8a2c5435382f904f20fbc8cc82270622185204fc45b031e1b143678b4502ee0e7c1d3822b07721da4aea82790bfe027c107972b059e0cdcb148b3500e216642fa8b0503e204cc20d4177968a18ac0c7871924a210f447a4123863a3bfa07bc3070655006659a827d00320cb42ec4019829a00642bc81228033001c0bb83bf003203dc5c6427d800e00645c68e1504e309f496240f780020f2470a401982ee2cd4003814d054a23dc40e88f5115a23bc873827107561c6c09188f910a20cb41438d7901e60c6463b96c52596159c5f285db2bda570c07b801884e3)))) (q (q (ReplayFast.packedGroup 6 0x2414f808d1e3900b602285ab155a015404b80770b421ab4b8289011066016401686cf0099016603b9705120220cc35686c5009b01342ec87170b1d014602a8006808b0154003803b80aa0dc41b380a3007641f402280e90b9a073c0e181d503ae3f7c7fd8fc31ea6041c547809101c246a2022c3770077028c02a8367012e09e401d86b705f20fbc001403b80ee168400a80e9263a24044838833115a2144028862b0076013411387170eaa11fc91681ad123e0112028d31d11fe1eb448088330d5a390c027c1d915b6013491980490d9e2cf49289389166d00ee03b85a101d2005498e89011066013c315803b0099013e80d901d039e070c0ea81d71fa23fa47d88b93245a54fa026c6ad03b22b6c4768059097e2cf417380cd160100ee126804d0c564c744838851120222b42d087170eaa11fc01d81ad008b247402480dd0c625aec705403ba63a24042d088330e76011441988ed115a1c5c2d087550ebe067435886252c7a1bfc0d28535007620041cf81f51ce90116183871711fe1eb4480882b0ebe021c0578059009203b432680f728ce133a01dc6ad0efe241c4288901115a08340ec819307ca1c5c19e89ed0c62430c2f8856b2d75000e02a800700a200b41b393d9008a470c0378ea50076453406780d1039a06cc2ec80030afe2c946d6403b84b6001cb9c80e90c82187c830902d201a150c82f80f10076093c7fa804f02a205648868f9280df470c13c8287054e07cc8cc80eb01d23c5c830902d016a12b400e87c9039a07140d9887720c63ee47fa84e10b661f4a022c05506ce001c028802d0bfe09e4022973100de033c290841b2b2901be95180eb01d240b400e8c5129f501163158367054e09849fd8221096e36949c48195159a2bfc58080450c2500b613c972b011200b41cc80e72b7604ba016d5d527b218ac0fd806f281608440e7802d0bb2159c1ec8055000e0fbc00a80510b425c144818901242a22b436e81d92bc62cda037c2792e5657543b4869527b2196c2ff805527f6242c038839b0e160c8403780bd00fa04dc296821680e31da4aea93d904c201541109389121617fc1c780710bea073c0c181b50e9e176420d828e81130d9c02ac3410d2a0f2408492bd00aa575410a827104f244acb148769038e073c0c1808904624f6c4888c7b002e011c0724109868209e41e4912b2c520bfc36786c9039e02249ed830f18f6244202ec59d04d1006e34a801b00b903ee2bc92a50412149c167813c807300e4347851900a6597c12e86d4819b1ac494040458e221c7427940158c0e005405183610c0e005404f8015008a03341f1800a819b181c00a8f31002a011404a80150c0e1c4434580cd00924e3c3be8007002a027c0a68503124a23d44568711009214c42838bab134a2544043886d2b6a5b140f484de808b1df43038007002a1da413c80eb0d2a58a471083c90306071c09a8231029a005c04f40158ed200540b5827901d61a541ec83f302f2060430380072c5238844da83c904e204d40c1816504621764389821d0b1d005600a8607008a0cb45564045829a181a00ac015063237cc0bc818b0ed201140c081ff059e181c1dd80fb03fa4cac2cb819081f7181c0bc80fb03ce07a40f287410a62081c10295d726c6240447f890702ca22b48b3885108060b9c084817d0b62124c2cb84471dd61b7c28441098d1e16fc35a88dd0daa37fc2bf84570c8e283a07dc9c7080a16c4423817d217a034caeb81fc81d74b1400a40e7a8ea4b24190841a80db182403640818b62388a012c081004900fe539803e81bb01243dc40cd809245e204dd6490135016e18f805a816305a405840cb89fa048a042c265052500e60428038801f1c0c0074047808e0532057c0492aa1013e027852a810f0f8c043408daa3202bc7ef808d03963d4a017c02f0692025a05dc39f25ee02ea041d0fb03e61d3422e808280bf148402f919281930f8c4808907106621441ad8403044e0b9c8cc40c78a8615f40a640b184be3a32055c0f90e51027e04f859d0b460a8a052c5a30275027e002809f027600142d1809f84ee165c04f408984e21762032c089012a019400c4095812a01240448b890e222a34196814d0b4616941d58b6924d63b6c47c885111ea22b409f96c507c65762050c0350f4209cc4dd80470009025603280898b3a0032043c0492d5101fe003800480db02b40004065827e25ec4bf8b8901462d8408483692d8e2d22024c06d077e01dc02483b900ca0ef41a0800c80db1db41de83bf001a0ee40248065073e582c1388e210c0e1ab42ec856700da0324598406d873e01241dc83bf00ca0ef400682711c4217642b39629030a04d40c180330eda16642ca837f0b4204d43be92c507b258a40b982790ed21a541188b2500da13d471180cb162101b612883170856132a024c3bf000901161f1818a80870534002c049000a0114036819b01121e8401a83f50b8a010c0d6406d8b4e0126002828880874ae430394c303390016022804300da1cd41ef906b028e0c2404b8005074e1df402487111bb61aac8a992ad120624043448683117e22b4066811d01f60292036c043008a01dc2fc913900d901de3d08050809301fc036869505f20122021c07f00da1a5417c8043009301dc91f404380fe01b417c86b7008a021c5a283df162202540fb80a1012e) (q (ReplayFast.packedGroup 6 0x207444088ad10a20b2c0ec840901c20c342b586dd08e6171a00fc00b037a069427a80a1031e16bc39f802f2bda0fbc0b980810336170cb0a805f09ee036413684dd2142065411d8f25228a007a021c00b0359003601780ad001606bc0b180970142063c0ec81ad06ce5bfc1f1905507de181a005c00b000a000c006400b80920a1c0218ad500161654568404980960014021804d00920f8c0278711124a4e3c4779299080642f430382e7177a4534504404f8092010c02580bf0b5e16545de8b1f047a240c47f88bf0f5a494459b9225254e484c588930f1679013659880430e221d04043806309220794585856711b9012e021853100960014024894512922b5400185a116620f8c546938f010e21b4028849101da0bbcb5e404b800a14c402180030b42012404a804f0a06002c028804d11fe1eb4025404dabae5a440268b3c80a30f8c34580490e2202bc043938f11ea124420180ed115a289423f95b4809f00140018043012a1a2c2d0968d015e23bc85e97132d22181c1f782e10b2a2c1a026c0d31621012e9288b3724d608f2021c043000a028403b834100ca2cd45a2804b0e2223d44568adf2b6a4a6431586070d6e4684030404b8d1602840578b4480870014001807700d900be001800480030004100800100fe06d4021839328ea577c0db81b3005e000cac2402f83da001c01a807f28ea03f4017905b01d21adc02f82fb05ca0a5c592404380fe51d4aef9287259258ccac280a1000e03a40174001836a03f40008319022e44aa000c1ed29fa06d401a804300961754000404b836207b40db80fd26d659dc1a6811514f2570c0079036808b098450e403b9672275436c403384b2022c0b840298072152a00ec01d00523f940ee81e301ea00cc0cb8f251baa000c035403380523f1c0ee81e301ea001401d80671baa3f941b881071e4a023c0bd87f10fca07942ea8077017642940ab89c7028500a60f181dd03ca00d400e814d000a02ec0338b2501b200541d9800300ee0acc04a81ae803b0074002801d006a012c01681dd03c60074022967700fe0b3c0f684bb045e106406580d7067602c4a7e803300520492025c1dd03c601149b5967700fe0b3c0f6803501ea00b425d80fb231e495420c80cb01b2035c26884d514f200cc094820b0072080c1e2804b0d42152a022c0350af20014016c0a504ce165c009401d83ba078c07a80031baa08643368673050a09fc06d9643051e07740f180f501b6470c9b582470ad2032c10b400980fe000e02285ab00aa0d9c0048007155a00b4026801501d2419403b85a10006077c05d81e51c15000e02a8009008a16ac556800706ce01340749065009e000c35a801c809f015400380450b562ab402680e900120d9c832802d1e9a013c83095451e2d007602285ab155a002402a8007164a0d9c02680e920ca01dc2d08015005a038c001902d0d62016400e81b10baa0d94b3b404f81360c0436480e727650136016800923a900b602285ab155a002402a800706ce00b40dc804d01d20364027404d801209e401681c5073a0c149a78055294e050402285ab155a001c1b390651fb21a5402d8077164a05242c4825515aa1aac1e8402d818a01142d58aad00aa001c071800906ce01340ee818300a200540749065005a01dc1c585a12e0a016448180030bfe20741739241053a10a411382c680a301142d58aad0012015400383672e66013e592804f05f21adc001404f8bb615f42bf82f500f1013602285ab155a0154003800906ce09e43b481b301ea4d3c1ce86f70dfe1c2c1908161009a03a406a80d9164a07b49b5918f0aca17541bf811111b1013602285ab155a0154003800906ce419434a805b0baa4dac592400980aa00241b3804504f20dc400383ef002a013c02881e5036a059c09b80ff06420e6c1cf804d000e01dc2d08e0a809b3f7c7a980910099014602783ef002a01142d58055000e0024a5383d903b637b4551802d0bb5013e1f7801500aa001c02285ab01c600241ec8367050e072c0df805100ee1684b828059120223fc41988ad0f5a17649a8830f0c5627b40274051a94e3f7c7e18ffb0bb656249a8851f1e3a369ca8d400987b2014400483ef00de07440df8071002a01541b382790ed20a1c03e80891f863fec383958929f63c72044c0450b5600c403ec05506ce25dc022837100ee00b42d09705073e241c428807d0fee0224705407d8fda01f2044c1eb24e6100a038c05506ce25dc00a80971f5a38147b78e011f923f7c08080770b425c1447f8fdb08e203bc3fb912f020a1f84b2d950e80df0fbc00a8051008a16ac0048055012e0f641b3837100de01c40448e051ede38047e48fdf02b201dc2d086ad2e0a016448185ff091a3f6c6e687fd10ce1dd4263809309c212ac4614089808a01541b3837100fa1fcc3f787d10ff213347fb8bad1b9901c6022805506ce0dc41438f3d1e723ccc7a98159005a53a476c8589054205fc3f784e726f101be0dd807100de3ccc7a98f370baa0ec47a840719f5a3dbc7ef85d507623f72037c06f0baa01c426687cd0fde01f62c4817e80e341d47cb83b11f7901be0488f9d020601360bd87f30fa2133483b4009839601541218367036a071c4bb83ef002a014402a809707b20d9c143802d1ff63e747a98001064e03846e690110ff24b1c8f8901f057e) (ReplayFast.packedGroup 5 0x3400e81ef001e007c0568203071209fc0108283003a19cc33681ed004a275436a4025a5ba014c73c834f0c8a490a010cb390605007e00e80210016003c0d3801f0109008607c92be803b003c6a2801d001619cc0078203015a0e24141828500420d3c01280c1013636bc9408603055100960078d8a804319f4339867b0cda003c9b380411b15007600580110cfa19ec006c0030cce028411f400b801e028400e800b001a001c0968d44801b028400e867d0cf6003c1fb800d0502015a005c67d0cf6000c005401d870a0fdc13a8202802319f4339867b0cda003c00883f1008e1754003803503de0b3c96f804100330d1410b4011990a003e0138167014205341968007003203e400780ab0492565406180fb002e09c414c81bb23aa08fc0348232801f009c0b380a1029a003c1968007003203e401785d5002219e43388497092a126408f8021006e03ec138815f2cee007406f81748023009c01785d50942059c050814d001e001c167832d003203e401e80110266009427d835300e600cc2e4955b002e06ec10c825302aa00e411f82fd094900e684190851eaa42047f0847b091e1f2a019c0f9000e0b3c27d8073064609c405b8445016613fcaed8235008a08dc113801d07ee08fc6f281b9226201a40198313007216740c4403986c6329c5ff887d194100ce68f859d03a50046013832d01420534003801901f2059c0af8821002209c4333801c805f009c19680a1029a001c00c80f902ce175c018826b0af21adc0af882104e20072013c32d0bb20cb4050814d003215fc2bc813902be009c01785bc8033012400380192da2059c25b8345065a00d40f786790cfa19c424b8499001e00c410f80210baa1d34898967702be09141a9820b03f2011412b9280803301240b3804b000e0b3c10b8033065a00d40f78579254a00a400b823303760cb401a8579000e0b3c95280290142175c01c912700d20f8c1f0801900ba57b400a40399c06152c3648038805300a426e404b800e0b3c024816701ea06e40e08217006a005c2bc92a52cee00a635a80288093001c24d833b05e1011e1be81990355010e2bc822e803b0fdc11f801c806b0534023803480275e4404f8012805f000c016401fa5ee0552006c1550017199c1fb4005800a003418c800b0142063c0de801f0b4206b41f1802f0c0e09fcaf683ef2bce05cc170839f0336462404086eb019100be00580a1031e0f8c18c82cf005e06bc05c88f3045a0e7c0ce874d01a6088c331819b02e613b4040401f801606f400683190142063c01781af041a064c0d2873f0b5e010c1f1801f0c0e1ab417488e3219e08a44818901120e))) (q (ReplayFast.packedGroup 4 0x15946da801b01e5003e004800b036e0024005800f0366570c08781b1029a061c05387bd0975003e004800b036201fc167832d036605340da81ed03de59dc9b592df233e004c10191d5047e056ca498a790436191c15b400d836e0022005c0a10012002c1968035021a1762005c00b00060034007800926ce3d145c2838d04964df418c82cf0ed20cb40c28011003a084c2ec401d806a0cb42ec857f08ae333c4ba8def2332036a008c00300124d9c7a28b85049600341678010801f002c001800d00122444120824b001d0046004832d006a060c0f085d92ae61524379400f80120e3418596492ab610048e98015007e067c03a400d86ce02b404283c2801701fc167800c8013003c00580a100120b3cb14800d801a00d2004c00900150036970802c801700340058011015a080c12987690632028400e934901f256cc01b8665037600ac04e81c30d621a4c007818d006a15742ea803b018d0076008800f003a174c04c401d801a080c05683190016094c008800f006a57b40dd81bf03de07b40108043042e12dc1a280a91bd2122424b84428023003c6c5955b001a02b4101832d1bda176401a854902a500360078d450016001c98080a1001e07bc8cf8705001a18341fb823f008d0036003800f00164c040aa81a6801719f433d800b0022) (q (ReplayFast.packedGroup 3 0x3c00480a10006000418c891100420d3c01d838d0d6e06140c181b7036600d4063808305c900060088009015a02140004007802600340078007063200ec96e401380225c343648009001e1da401185d501fa00340038271030606dc0d98aad06322444010834f071a0b94041814c8023003400780090022001c13881b3019e005418c8f8b069e100401f81a9023100460078009000e05b4a1e92c51d0a3e2c00c816d001206dc008400d801a00240878167027200460d98009036200d40f7801701f61ad484e8028801f0284005800f0ba200240b781b3036201fc2ea803100f607bc01a80c70f7a043401d86ff0e16) (ReplayFast.packedGroup 0 0xa002c00481b5002203f40038013001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38930 : (runProg 6 (evenMask 217) (s38930,get4 s38930 0) p38930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h78 h79 h91 h96 h104 h109 h112 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38930 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7460 u64 64),(R u1 Z4 1)⟩,⟨Z885,(R Z4482 u109 109),Z885,Z885⟩,⟨(R u32 (R Z1627 u28 28) 32),Z5331,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨Z2601,(R Z6249 u28 28),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z170 68),Z3719,(R Z7735 u104 104),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R (R Z4753 u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z5502 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z6533,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R (R Z4846 u78 78) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),Z5707,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z6784,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4160 u109 109),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1473,(R Z5157 u109 109),Z1473,Z1473⟩,⟨(R u112 Z2279 112),Z5868,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u64 64),(R Z7084 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3547,Z7594,(R u65 Z24 65)⟩,⟨Z914,Z4566,Z914,Z914⟩,⟨Z1729,(R Z5379 u124 124),Z1729,Z1729⟩,⟨Z2659,Z6310,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z213 65),Z3745,(R Z7784 u104 104),(R u65 Z213 65)⟩,⟨Z1116,(R Z4773 u78 78),Z1116,Z1116⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨(R u117 Z2789 117),Z6570,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,(R (R Z3992 u78 78) u91 91),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z4866 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,(R Z5730 u109 109),Z2178,Z2178⟩,⟨(R u57 Z2955 57),Z6845,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z666,(R Z4222 u109 109),Z666,Z666⟩,⟨(R u32 Z1501 32),Z5207,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2366 46),Z6010,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7136 u64 64),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,Z7650,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),Z4615,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1764,(R (R Z5428 u91 91) u124 124),Z1764,Z1764⟩,⟨(R u120 Z2698 120),Z6394,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3792,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1136,(R Z4793 u78 78),Z1136,Z1136⟩,⟨Z1977,Z5575,Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R Z6654 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,(R Z4015 u78 78),Z493,Z493⟩,⟨Z1329,(R Z4897 u78 78),Z1329,Z1329⟩,⟨Z2212,(R Z5766 u109 109),Z2212,Z2212⟩,⟨(R u57 Z3012 57),Z6943,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4282 u109 109),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1517,Z5234,Z1517,Z1517⟩,⟨(R u112 Z2435 112),Z6082,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3372,(R Z7245 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,(R (R Z7699 u28 28) u104 104),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),Z4688,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R Z5467 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R Z6489 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1179,(R Z4814 u78 78),Z1179,Z1179⟩,⟨(R (R Z2051 u48 48) u56 56),Z5670,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),Z6734,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4045 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1366 u28 28),(R Z5107 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2239,Z5809,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7006,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4362 u91 91),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1558 32),(R (R Z5289 u109 109) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6170,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,⟨Z3422,Z7353,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7503,(R u1 Z11 1)⟩,⟨Z891,(R Z4502 u124 124),Z891,Z891⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5353,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2609,Z6254,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z174 68),Z3727,(R Z7747 u64 64),(R u68 Z174 68)⟩,⟨Z1088,(R Z4758 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z5522,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z6542,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3894 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R Z4850 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z5712,Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z6806,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z653,Z4181,Z653,Z653⟩,⟨Z1478,(R (R Z5169 u109 109) u124 124),Z1478,Z1478⟩,⟨(R u46 Z2299 46),Z5958,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3243,(R Z7107 u28 28),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7631 u64 64),(R u65 Z29 65)⟩,⟨Z922,Z4582,Z922,Z922⟩,⟨Z1738,(R Z5391 u109 109),Z1738,Z1738⟩,⟨Z2665,(R Z6326 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z225,Z3754,(R Z7797 u104 104),Z225⟩,⟨Z1121,(R Z4778 u78 78),Z1121,Z1121⟩,⟨Z1937,(R Z5548 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z6594,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,(R Z3996 u78 78),Z461,Z461⟩,⟨(R Z1310 u28 28),(R Z4874 u78 78),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2185 u110 110),(R Z5750 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2979 121),(R Z6862 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4245,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1505,(R (R Z5214 u91 91) u109 109),Z1505,Z1505⟩,⟨(R (R u46 Z2372 46) u48 48),Z6030,(R (R u46 Z2372 46) u48 48),(R (R u46 Z2372 46) u48 48)⟩,⟨Z3323,Z7147,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R Z7666 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4638 u109 109) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1776,(R Z5445 u91 91),Z1776,Z1776⟩,⟨(R Z2716 u124 124),Z6422,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z302 u15 15),Z3803,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1151,(R Z4798 u78 78),Z1151,Z1151⟩,⟨Z1995,(R Z5585 u124 124),Z1995,Z1995⟩,⟨(R u120 Z2894 120),Z6678,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z523,(R (R Z4019 u78 78) u109 109),Z523,Z523⟩,⟨Z1335,(R Z5065 u109 109),Z1335,Z1335⟩,⟨Z2219,Z5778,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z6981 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4302 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1531,Z5258,Z1531,Z1531⟩,⟨(R u79 Z2445 79),Z6106,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3380,(R Z7296 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R Z7707 u28 28),(R u4 Z158 4)⟩,⟨Z1023,Z4701,Z1023,Z1023⟩,⟨Z1817,(R Z5476 u91 91),Z1817,Z1817⟩,⟨(R u117 Z2739 117),(R Z6494 u28 28),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3864,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1184 32),(R (R Z4818 u78 78) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5679,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2927 57),Z6739,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4122,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5130 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2245,(R Z5823 u109 109),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z772 32),Z4374,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1566,Z5302,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6194,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3428,(R Z7412 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R (R Z7521 u28 28) u64 64),(R u1 Z15 1)⟩,⟨Z897,(R Z4521 u109 109),Z897,Z897⟩,⟨(R u1 Z1666 1),(R Z5360 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6274,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z186 1),Z3733,(R Z7762 u64 64),(R u1 Z186 1)⟩,⟨Z1101,(R Z4763 u78 78),Z1101,Z1101⟩,⟨(R u53 Z1879 53),(R Z5529 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6550,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3978 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R (R Z4856 u78 78) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2149 46),(R Z5717 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2947 57),Z6820,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4188,Z657,Z657⟩,⟨Z1487,Z5182,Z1487,Z1487⟩,⟨Z2321,Z5974,Z2321,Z2321⟩,⟨Z3256,(R Z7118 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,(R Z7640 u28 28),(R u65 Z33 65)⟩,⟨Z940,Z4587,Z940,Z940⟩,⟨Z1749,(R Z5396 u109 109),Z1749,Z1749⟩,⟨Z2674,Z6350,Z2674,Z2674⟩⟩,⟨⟨Z250,Z3775,(R Z7816 u64 64),Z250⟩,⟨Z1125,(R Z4783 u78 78),Z1125,Z1125⟩,⟨Z1957,(R Z5556 u124 124),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6618,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z470,(R Z4004 u78 78),Z470,Z470⟩,⟨Z1316,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1316,Z1316⟩,⟨Z2189,Z5755,Z2189,Z2189⟩,⟨(R Z2998 u124 124),Z6889,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4250,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1509,(R Z5221 u91 91),Z1509,Z1509⟩,⟨Z2415,Z6046,Z2415,Z2415⟩,⟨Z3339,(R Z7216 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3619,(R Z7686 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z4643 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R Z5453 u91 91),Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R Z6450 u28 28),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3830,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1158,(R (R Z4803 u78 78) u91 91),Z1158,Z1158⟩,⟨Z2016,(R Z5655 u109 109),Z2016,Z2016⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6702,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z546,(R Z4029 u78 78),Z546,Z546⟩,⟨Z1339,Z5078,Z1339,Z1339⟩,⟨Z2223,(R Z5787 u124 124),Z2223,Z2223⟩,⟨(R Z3073 u64 64),(R Z6987 u28 28),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4310,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5268,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2487 112),Z6130,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3386,(R Z7321 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3691,(R Z7715 u28 28),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z4708,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),(R (R Z5483 u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R (R Z6510 u28 28) u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1196 32),(R Z4824 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2089 57),(R Z5685 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z6747 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4142,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z5140 u109 109),Z1447,Z1447⟩,⟨Z2258,(R (R Z5829 u109 109) u124 124),Z2258,Z2258⟩,⟨Z3197,Z7058,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z814 1),Z4398,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,(R Z5311 u124 124),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6214,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3445,(R Z7433 u64 64),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7578 u28 28),(R u65 Z20 65)⟩,⟨Z905,Z4554,Z905,Z905⟩,⟨(R u65 Z1700 65),Z5371,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6298,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z206 65),Z3739,Z7773,(R u65 Z206 65)⟩,⟨Z1108,(R Z4768 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1907 117),Z5533,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),Z6562,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3986 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z4860 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,Z5723,Z2164,Z2164⟩,⟨(R u57 Z2951 57),(R Z6831 u28 28),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z662 46),Z4206,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1497,Z5192,Z1497,Z1497⟩,⟨(R u46 Z2356 46),Z5990,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3261,(R Z7123 u28 28),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,Z7645,(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,(R Z4592 u109 109),Z950,Z950⟩,⟨Z1760,(R Z5416 u124 124),Z1760,Z1760⟩,⟨(R Z2689 u56 56),Z6370,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z270,Z3784,(R (R Z7841 u64 64) u104 104),Z270⟩,⟨Z1129,(R Z4788 u78 78),Z1129,Z1129⟩,⟨(R Z1973 u104 104),(R Z5561 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2843 117),Z6634,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4011 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1325,(R Z4892 u78 78),Z1325,Z1325⟩,⟨Z2196,Z5760,Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R Z6921 u28 28),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4266,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1513 32),Z5226,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6062,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3353,(R Z7239 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3635,(R Z7692 u28 28),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),Z4676,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z5462 u91 91),Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z6462,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3840,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1164,(R (R Z4808 u78 78) u91 91),Z1164,Z1164⟩,⟨(R Z2026 u104 104),Z5661,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z6720 u28 28),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4041 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,(R (R Z5094 u91 91) u109 109),Z1358,Z1358⟩,⟨Z2235,(R (R Z5793 u109 109) u124 124),Z2235,Z2235⟩,⟨(R (R Z3077 u28 28) u64 64),Z6998,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4338 u91 91) u109 109),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6150,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,⟨Z3413,(R Z7344 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3697,(R Z7724 u28 28),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R Z5497 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R Z6526 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1212 120),(R Z4840 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2112 121),Z5696,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2935 121),Z6770,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z609,Z4154,Z609,Z609⟩,⟨Z1469,Z5152,Z1469,Z1469⟩,⟨(R u112 Z2269 112),(R (R Z5836 u109 109) u124 124),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u110 110),Z7072,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z859,Z4418,Z859,Z859⟩,⟨(R u32 Z1608 32),(R Z5325 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z6234,Z2581,Z2581⟩,⟨Z3470,(R Z7441 u28 28),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7476 u104 104),(R u1 Z5 1)⟩,⟨Z887,Z4490,Z887,Z887⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5332 u109 109),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2602,(R Z6250 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z171 68),Z3721,Z7736,(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R Z4754 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R (R Z5506 u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),Z6537,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),(R Z4847 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2136,Z5708,Z2136,Z2136⟩,⟨(R u121 Z2940 121),(R Z6792 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4166,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1474,Z5163,Z1474,Z1474⟩,⟨(R u112 Z2281 112),(R Z5872 u124 124),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3234 u64 64),(R Z7094 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3548,(R Z7596 u64 64),(R u65 Z25 65)⟩,⟨Z915,Z4569,Z915,Z915⟩,⟨Z1734,Z5381,Z1734,Z1734⟩,⟨Z2660,Z6314,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z214 65),Z3749,(R (R Z7786 u64 64) u104 104),(R u65 Z214 65)⟩,⟨Z1117,(R Z4774 u78 78),Z1117,Z1117⟩,⟨Z1931,Z5542,Z1931,Z1931⟩,⟨Z2806,(R Z6578 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z446,(R Z3993 u78 78),Z446,Z446⟩,⟨Z1288,(R Z4867 u78 78),Z1288,Z1288⟩,⟨Z2182,(R Z5731 u109 109),Z2182,Z2182⟩,⟨(R u57 Z2956 57),(R Z6847 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4230,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 Z1502 32),(R Z5208 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2367 46),Z6018,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u120 (R u112 Z3304 112) 120),Z7137,(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R Z7651 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),(R Z4625 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨(R u120 Z2699 120),(R Z6406 u28 28),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3799,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1137,(R Z4794 u78 78),Z1137,Z1137⟩,⟨Z1982,Z5576,Z1982,Z1982⟩,⟨(R u117 Z2848 117),(R Z6662 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4016 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1330,(R (R Z4901 u78 78) u124 124),Z1330,Z1330⟩,⟨Z2215,(R Z5767 u109 109),Z2215,Z2215⟩,⟨(R u57 Z3013 57),(R Z6970 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4284 u109 109),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1518,(R Z5250 u109 109),Z1518,Z1518⟩,⟨(R u112 (R u79 Z2436 79) 112),Z6090,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3373,(R (R Z7247 u28 28) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,(R Z7702 u28 28),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),Z4690,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R Z5471 u91 91),Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R Z6491 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1180,(R Z4815 u78 78),Z1180,Z1180⟩,⟨(R Z2052 u48 48),Z5671,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2920 57),Z6736,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4046 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z5113,Z1367,Z1367⟩,⟨Z2240,(R Z5814 u124 124),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4364 u91 91),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1560 32),(R Z5290 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6174,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z7361 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z7511 u64 64),(R u1 Z12 1)⟩,⟨Z892,(R Z4504 u124 124),Z892,Z892⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5354,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2610,Z6262,Z2610,Z2610⟩⟩,⟨⟨Z175,Z3729,(R Z7753 u64 64),Z175⟩,⟨Z1097,(R Z4759 u78 78),Z1097,Z1097⟩,⟨(R u68 Z1864 68),Z5523,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R Z6545 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3919,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),(R (R Z4851 u78 78) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2143 46),(R Z5714 u124 124),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2944 121),Z6809,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z654,Z4182,Z654,Z654⟩,⟨Z1479,(R Z5170 u109 109),Z1479,Z1479⟩,⟨(R u46 Z2302 46),Z5962,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3244,Z7108,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7633 u28 28),(R u65 Z30 65)⟩,⟨Z926,Z4583,Z926,Z926⟩,⟨Z1743,(R Z5392 u109 109),Z1743,Z1743⟩,⟨Z2666,Z6330,Z2666,Z2666⟩⟩,⟨⟨Z228,Z3756,Z7801,Z228⟩,⟨Z1122,(R Z4779 u78 78),Z1122,Z1122⟩,⟨(R u46 Z1938 46),Z5549,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u53 Z2820 53),Z6602,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z462,(R Z4001 u78 78),Z462,Z462⟩,⟨(R Z1311 u28 28),(R Z4875 u78 78),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2186,(R Z5751 u124 124),Z2186,Z2186⟩,⟨(R u121 Z2980 121),(R (R Z6873 u64 64) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u46 Z671 46),Z4246,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1506,(R Z5217 u91 91),Z1506,Z1506⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨Z3325,Z7149,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3616,(R Z7672 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4640 u109 109) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,(R (R Z5446 u91 91) u109 109),Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R Z6426 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3806,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1153,(R (R Z4799 u78 78) u91 91),Z1153,Z1153⟩,⟨Z1998,Z5586,Z1998,Z1998⟩,⟨(R u120 Z2898 120),Z6682,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4020 u78 78) u109 109),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1336,Z5071,Z1336,Z1336⟩,⟨Z2220,Z5781,Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z6982 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4305,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1533,Z5259,Z1533,Z1533⟩,⟨(R u79 Z2446 79),Z6110,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3382,Z7297,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,(R Z7709 u28 28),(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),Z4702,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R (R Z5478 u91 91) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z6498 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1187 32),(R Z4820 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5681 u109 109),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2928 57),Z6740,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4126,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5132,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2250,(R (R Z5825 u109 109) u124 124),Z2250,Z2250⟩,⟨Z3158,(R Z7042 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4382,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1568,Z5305,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6202,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,(R Z7423 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R Z7530 u64 64),(R u1 Z16 1)⟩,⟨Z899,(R Z4522 u109 109),Z899,Z899⟩,⟨(R u65 Z1689 65),Z5361,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6282,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z187 1),Z3735,(R Z7767 u64 64),(R u1 Z187 1)⟩,⟨Z1102,(R (R Z4765 u78 78) u124 124),Z1102,Z1102⟩,⟨(R u53 Z1885 53),Z5530,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6557,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3980 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),(R Z4857 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R u57 Z2948 57),(R Z6828 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z658,Z4190,Z658,Z658⟩,⟨Z1490,Z5185,Z1490,Z1490⟩,⟨(R u46 Z2353 46),(R Z5985 u28 28),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3258,(R Z7119 u28 28),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R Z7642 u28 28) u64 64),(R u65 Z34 65)⟩,⟨Z942,(R Z4589 u109 109),Z942,Z942⟩,⟨Z1750,(R Z5405 u124 124),Z1750,Z1750⟩,⟨Z2675,(R Z6358 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z251,Z3776,(R Z7821 u104 104),Z251⟩,⟨Z1126,(R (R Z4784 u78 78) u91 91),Z1126,Z1126⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6622,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z476,(R Z4008 u78 78),Z476,Z476⟩,⟨Z1317,(R (R Z4881 u78 78) u109 109),Z1317,Z1317⟩,⟨Z2190,Z5756,Z2190,Z2190⟩,⟨Z2999,(R Z6890 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z733 79),Z4252,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1510,Z5223,Z1510,Z1510⟩,⟨Z2418,Z6050,Z2418,Z2418⟩,⟨Z3341,Z7228,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R Z7687 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R Z4644 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,(R Z5454 u91 91),Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z6453,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3833,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1160,(R (R Z4804 u78 78) u91 91),Z1160,Z1160⟩,⟨Z2021,Z5657,Z2021,Z2021⟩,⟨(R u120 Z2907 120),(R Z6710 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4032 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,(R Z5080 u109 109),Z1340,Z1340⟩,⟨Z2224,Z5788,Z2224,Z2224⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z6991 u28 28) u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4314 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5269 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2490 112),Z6138,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3388,Z7333,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3692,(R (R Z7717 u28 28) u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R Z4722 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z6514 u28 28),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),(R Z4825 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2091 57),(R Z5686 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2932 121),Z6764,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,Z4149,Z599,Z599⟩,⟨Z1450,Z5146,Z1450,Z1450⟩,⟨(R Z2264 u48 48),(R Z5830 u109 109),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3205 u110 110),Z7059,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4410 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1595 79),Z5312,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2560,Z6222,Z2560,Z2560⟩,⟨Z3446,(R Z7434 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R Z7579 u28 28),(R u65 Z21 65)⟩,⟨Z908,(R Z4557 u109 109),Z908,Z908⟩,⟨(R u65 Z1703 65),Z5373,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z6302,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R Z7776 u104 104),(R u65 Z207 65)⟩,⟨Z1110,(R (R Z4769 u78 78) u91 91),Z1110,Z1110⟩,⟨(R u117 Z1909 117),(R Z5534 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z6565 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3988 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z4862 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,(R Z5726 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2952 57),(R (R Z6833 u28 28) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z663,Z4210,Z663,Z663⟩,⟨Z1498,Z5198,Z1498,Z1498⟩,⟨(R u46 Z2357 46),Z5998,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3263,(R Z7125 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,(R Z7646 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,Z4598,Z956,Z956⟩,⟨Z1761,Z5417,Z1761,Z1761⟩,⟨(R Z2692 u56 56),Z6374,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z275 u78 78),Z3786,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1130,(R Z4789 u78 78),Z1130,Z1130⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5563 u109 109) u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2844 117),Z6642,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z490,(R Z4012 u78 78),Z490,Z490⟩,⟨Z1326,(R Z4893 u78 78),Z1326,Z1326⟩,⟨Z2198,(R Z5762 u109 109),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z6934,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4270,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1514 32),(R Z5227 u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 Z2432 112),Z6070,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3355,(R Z7241 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,(R Z7694 u28 28),(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),(R Z4682 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5463 u91 91),Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z6466,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z330,Z3841,Z330,Z330⟩,⟨Z1176,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1176,Z1176⟩,⟨(R Z2027 u104 104),Z5662,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z6722,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4042 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1363 u28 28),(R Z5100 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2236,(R Z5794 u109 109),Z2236,Z2236⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7000 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4340 u91 91) u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1554 32),(R Z5277 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6158,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3415,(R (R Z7347 u28 28) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3708,(R (R Z7726 u28 28) u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),Z4732,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R Z5498 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R (R Z6529 u28 28) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1215 120),(R (R Z4841 u78 78) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2936 121),(R Z6778 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4157 u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1470,(R Z5154 u124 124),Z1470,Z1470⟩,⟨Z2270,(R Z5837 u109 109),Z2270,Z2270⟩,⟨(R Z3209 u110 110),Z7073,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z864,Z4472,Z864,Z864⟩,⟨(R u32 Z1609 32),(R Z5326 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,Z6238,Z2582,Z2582⟩,⟨Z3471,(R (R Z7443 u28 28) u64 64),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7501 u28 28),(R u1 Z7 1)⟩,⟨Z888,Z4492,Z888,Z888⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5338,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2607,(R Z6251 u28 28),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z172 68),Z3725,Z7738,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R Z4756 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z6538,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3885,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z4848 u78 78),Z1235,Z1235⟩,⟨(R u46 Z2137 46),(R Z5709 u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2941 121),(R Z6795 u28 28),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4170,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1475,(R Z5166 u109 109),Z1475,Z1475⟩,⟨(R Z2292 u124 124),Z5914,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3235 u64 64),Z7095,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R Z7604 u64 64),(R u65 Z26 65)⟩,⟨Z916,(R Z4578 u124 124),Z916,Z916⟩,⟨Z1735,(R Z5382 u109 109),Z1735,Z1735⟩,⟨Z2661,Z6318,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z218 65),Z3750,Z7788,(R u65 Z218 65)⟩,⟨Z1118,(R Z4775 u78 78),Z1118,Z1118⟩,⟨(R u46 Z1933 46),(R Z5543 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2817 53),Z6590,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z452,(R Z3994 u78 78),Z452,Z452⟩,⟨Z1294,(R (R Z4868 u78 78) u109 109),Z1294,Z1294⟩,⟨(R Z2183 u110 110),Z5741,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2977 121),Z6853,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u46 Z668 46),Z4235,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u32 Z1503 32),(R Z5210 u91 91),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u46 Z2368 46),Z6022,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3317,Z7140,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,Z7657,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),(R Z4627 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1770,(R Z5430 u91 91),Z1770,Z1770⟩,⟨(R u120 Z2704 120),Z6409,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z281,Z3800,Z281,Z281⟩,⟨Z1146,(R (R Z4796 u78 78) u124 124),Z1146,Z1146⟩,⟨Z1984,Z5579,Z1984,Z1984⟩,⟨(R u120 Z2890 120),(R Z6666 u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4017 u78 78) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1331,(R (R Z4902 u78 78) u124 124),Z1331,Z1331⟩,⟨Z2216,(R Z5776 u124 124),Z2216,Z2216⟩,⟨(R u57 Z3014 57),Z6972,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4290,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1519,Z5256,Z1519,Z1519⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6094,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3375,(R Z7256 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,(R (R Z7704 u28 28) u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),Z4692,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z5472 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z6492 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1181,(R Z4816 u78 78),Z1181,Z1181⟩,⟨(R Z2053 u56 56),(R Z5672 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2921 57),(R Z6737 u28 28),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4047 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5114,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2241,(R Z5815 u124 124),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,(R Z4366 u91 91),Z758,Z758⟩,⟨(R u32 Z1562 32),(R Z5291 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6178,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,Z7367,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7513 u28 28),(R u1 Z13 1)⟩,⟨Z894,Z4510,Z894,Z894⟩,⟨Z1659,(R Z5355 u109 109),Z1659,Z1659⟩,⟨Z2611,Z6266,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3730,(R Z7756 u104 104),(R u1 Z176 1)⟩,⟨Z1098,(R (R Z4760 u78 78) u109 109),Z1098,Z1098⟩,⟨Z1871,(R Z5524 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z6546 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3950,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z4853 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨(R u121 Z2945 121),(R Z6818 u28 28),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z655,Z4184,Z655,Z655⟩,⟨Z1481,(R Z5171 u109 109),Z1481,Z1481⟩,⟨(R u46 Z2304 46),Z5966,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3246,Z7109,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R Z7634 u28 28),(R u65 Z31 65)⟩,⟨Z935,Z4585,Z935,Z935⟩,⟨Z1744,(R (R Z5394 u109 109) u124 124),Z1744,Z1744⟩,⟨Z2668,Z6338,Z2668,Z2668⟩⟩,⟨⟨Z248,Z3757,(R Z7806 u104 104),Z248⟩,⟨Z1123,(R (R Z4781 u78 78) u124 124),Z1123,Z1123⟩,⟨(R u46 Z1939 46),Z5550,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2821 53),(R Z6606 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,(R Z4002 u78 78),Z464,Z464⟩,⟨Z1313,(R (R Z4877 u78 78) u109 109),Z1313,Z1313⟩,⟨(R Z2187 u110 110),Z5752,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2981 121),(R Z6882 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u46 Z672 46),Z4247,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1507,(R (R Z5219 u91 91) u124 124),Z1507,Z1507⟩,⟨Z2412,Z6038,Z2412,Z2412⟩,⟨Z3331,(R Z7177 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3617,(R (R Z7677 u64 64) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R Z4641 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,(R (R Z5451 u91 91) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z6430,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z3808,Z304,Z304⟩,⟨Z1154,(R (R Z4801 u78 78) u91 91),Z1154,Z1154⟩,⟨Z2003,Z5653,Z2003,Z2003⟩,⟨(R u120 Z2900 120),(R Z6685 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4026 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1337,Z5072,Z1337,Z1337⟩,⟨Z2221,Z5782,Z2221,Z2221⟩,⟨(R u121 Z3039 121),(R Z6983 u28 28),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4306,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1535,(R Z5260 u109 109),Z1535,Z1535⟩,⟨(R u79 Z2447 79),(R Z6126 u28 28),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3384,Z7298,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3689,(R (R Z7711 u28 28) u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z4704,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z5479 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z6502 u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1190 32),(R Z4821 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,(R Z5682 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z6743,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4130 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5136,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2252,(R Z5826 u109 109),Z2252,Z2252⟩,⟨(R u46 Z3177 46),Z7053,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4390 u109 109),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1571,Z5306,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6206,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3441,Z7424,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,Z7568,(R u1 Z17 1)⟩,⟨Z901,(R Z4524 u109 109),Z901,Z901⟩,⟨(R u65 Z1692 65),Z5363,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6286,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z193 1),Z3737,(R Z7768 u64 64),(R u1 Z193 1)⟩,⟨Z1104,(R Z4766 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1900 117),Z5531,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6558,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3982 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z4858 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2154 46),Z5720,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2949 57),(R Z6829 u28 28),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4194 u91 91),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1495,Z5186,Z1495,Z1495⟩,⟨(R u46 Z2354 46),(R Z5986 u28 28),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3259,(R Z7120 u28 28),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z35,Z3577,Z7643,Z35⟩,⟨Z944,(R Z4590 u109 109),Z944,Z944⟩,⟨Z1752,Z5411,Z1752,Z1752⟩,⟨Z2680,Z6361,Z2680,Z2680⟩⟩,⟨⟨Z254,Z3778,(R (R Z7822 u64 64) u104 104),Z254⟩,⟨Z1127,(R Z4785 u78 78),Z1127,Z1127⟩,⟨(R (R Z1971 u104 104) u110 110),Z5558,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6626 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z482,(R Z4009 u78 78),Z482,Z482⟩,⟨Z1320,(R (R Z4882 u78 78) u109 109),Z1320,Z1320⟩,⟨Z2193,(R Z5758 u124 124),Z2193,Z2193⟩,⟨(R u57 Z3000 57),Z6892,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4254 u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1511 32),Z5224,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6058 u28 28),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3351,(R Z7237 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,(R Z7688 u28 28),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4646 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,(R Z5455 u91 91),Z1796,Z1796⟩,⟨(R u53 Z2726 53),Z6454,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3835,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1161,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1161,Z1161⟩,⟨Z2022,Z5658,Z2022,Z2022⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6718,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4038 u78 78) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1352,Z5086,Z1352,Z1352⟩,⟨Z2225,(R Z5790 u109 109),Z2225,Z2225⟩,⟨(R (R Z3075 u28 28) u64 64),Z6992,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4322 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5272,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2499 112),Z6142,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3390,(R Z7342 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3694,(R (R Z7718 u28 28) u104 104),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R Z4724 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R (R Z5486 u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z6521 u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1209,(R Z4838 u78 78),Z1209,Z1209⟩,⟨(R u57 Z2095 57),Z5693,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z6768 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,Z4150,Z605,Z605⟩,⟨Z1455,(R Z5149 u109 109),Z1455,Z1455⟩,⟨(R Z2267 u48 48),(R Z5831 u109 109),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3206,(R Z7067 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z849 65),Z4414,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1599 79),(R Z5313 u91 91),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2576,Z6226,Z2576,Z2576⟩,⟨Z3456,(R Z7435 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R Z7585 u28 28),(R u65 Z22 65)⟩,⟨Z911,(R Z4558 u109 109),Z911,Z911⟩,⟨Z1706,(R Z5374 u109 109),Z1706,Z1706⟩,⟨Z2648,(R Z6306 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z208 65),Z3742,Z7779,(R u65 Z208 65)⟩,⟨Z1113,(R Z4770 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1913 117),Z5536,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z6567 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3989 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z4863 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,(R Z5727 u109 109),Z2176,Z2176⟩,⟨(R u57 Z2953 57),(R (R Z6838 u28 28) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,Z4214,Z664,Z664⟩,⟨Z1499,(R Z5200 u109 109),Z1499,Z1499⟩,⟨(R u46 Z2358 46),Z6002,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u120 Z3292 120),(R (R Z7127 u28 28) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,Z7647,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),Z4613,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1762,(R Z5422 u91 91),Z1762,Z1762⟩,⟨(R u120 Z2693 120),(R Z6378 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3787,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1134,(R Z4790 u78 78),Z1134,Z1134⟩,⟨(R Z1975 u110 110),(R Z5564 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2845 117),Z6646,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4013 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1327,(R (R Z4895 u78 78) u124 124),Z1327,Z1327⟩,⟨Z2207,(R Z5763 u109 109),Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R Z6935 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4272,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1515 32),(R Z5232 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2433 112),Z6074,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3357,(R (R Z7242 u28 28) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,(R (R Z7696 u28 28) u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),Z4685,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R Z5464 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2732 53),(R Z6470 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1177,(R (R Z4811 u78 78) u91 91),Z1177,Z1177⟩,⟨(R Z2028 u104 104),(R Z5664 u109 109),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2914 57),Z6732,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4043 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1364 u28 28),(R Z5101 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2237,(R Z5795 u109 109),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7002,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4346 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1555 32),Z5283,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6162,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,⟨Z3417,(R Z7348 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3716,(R (R Z7731 u28 28) u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R Z4751 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R (R Z6530 u28 28) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1218 120),(R Z4843 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2119 121),(R Z5705 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2937 121),(R Z6782 u28 28),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4158 u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1471,Z5155,Z1471,Z1471⟩,⟨(R u112 Z2273 112),Z5856,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,Z7079,Z3211,Z3211⟩⟩,⟨⟨Z879,Z4474,Z879,Z879⟩,⟨(R u32 Z1614 32),Z5328,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2585,Z6242,Z2585,Z2585⟩,⟨Z3472,Z7450,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7502,(R u1 Z8 1)⟩,⟨Z889,Z4496,Z889,Z889⟩,⟨(R (R u32 Z1630 32) u64 64),Z5339,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2608,Z6253,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z173 68),Z3726,(R Z7740 u64 64),(R u68 Z173 68)⟩,⟨Z1076,(R Z4757 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5508 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z6541,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z4849 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,Z5711,Z2138,Z2138⟩,⟨(R u121 Z2942 121),Z6796,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4178 u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1476,(R Z5167 u109 109),Z1476,Z1476⟩,⟨(R u46 Z2296 46),Z5954,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3237,Z7098,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7615,(R u65 Z28 65)⟩,⟨Z917,Z4581,Z917,Z917⟩,⟨Z1736,Z5388,Z1736,Z1736⟩,⟨Z2662,Z6322,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z219 65),Z3753,(R Z7795 u64 64),(R u65 Z219 65)⟩,⟨Z1119,(R (R Z4776 u78 78) u109 109),Z1119,Z1119⟩,⟨(R u46 Z1935 46),Z5546,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2818 53),Z6592,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z459,(R Z3995 u78 78),Z459,Z459⟩,⟨Z1305,(R (R Z4873 u78 78) u124 124),Z1305,Z1305⟩,⟨(R Z2184 u110 110),Z5745,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2978 121),(R Z6855 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z669,(R Z4242 u124 124),Z669,Z669⟩,⟨(R u32 Z1504 32),(R Z5212 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u46 Z2370 46) u48 48),(R Z6026 u64 64),(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,⟨Z3319,(R Z7144 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7659 u64 64),Z88⟩,⟨Z970,(R Z4629 u109 109),Z970,Z970⟩,⟨Z1771,(R Z5444 u91 91),Z1771,Z1771⟩,⟨(R u120 Z2705 120),Z6418,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z291,Z3801,Z291,Z291⟩,⟨Z1150,(R Z4797 u78 78),Z1150,Z1150⟩,⟨Z1986,(R Z5584 u124 124),Z1986,Z1986⟩,⟨(R u120 Z2892 120),(R (R Z6670 u64 64) u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4018 u78 78) u109 109),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1332,(R Z4903 u78 78),Z1332,Z1332⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨(R u57 Z3015 57),(R Z6976 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4294,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1520,Z5257,Z1520,Z1520⟩,⟨Z2444,Z6102,Z2444,Z2444⟩,⟨Z3376,Z7262,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,(R (R Z7706 u28 28) u104 104),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4698 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R (R Z5473 u91 91) u109 109),Z1816,Z1816⟩,⟨(R u117 Z2738 117),(R Z6493 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3862,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,(R Z4817 u78 78),Z1182,Z1182⟩,⟨(R (R Z2054 u48 48) u56 56),Z5678,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2922 57),Z6738,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4048 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5128,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7026 u64 64) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4368 u91 91),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1564,Z5301,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6193,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,(R Z7369 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R Z7514 u28 28),(R u1 Z14 1)⟩,⟨Z895,Z4520,Z895,Z895⟩,⟨(R u1 Z1663 1),Z5357,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6270 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R (R Z7758 u64 64) u104 104),(R u1 Z180 1)⟩,⟨Z1100,(R Z4762 u78 78),Z1100,Z1100⟩,⟨(R u53 Z1874 53),Z5526,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6549,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3954,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z4854 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2147 46),Z5716,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2946,Z6819,Z2946,Z2946⟩⟩,⟨⟨(R u46 Z656 46),Z4186,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1485,Z5181,Z1485,Z1485⟩,⟨Z2310,Z5970,Z2310,Z2310⟩,⟨Z3247,(R Z7117 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7635 u28 28),(R u65 Z32 65)⟩,⟨Z938,Z4586,Z938,Z938⟩,⟨Z1746,(R Z5395 u109 109),Z1746,Z1746⟩,⟨Z2670,Z6342,Z2670,Z2670⟩⟩,⟨⟨Z249,Z3763,(R (R Z7807 u64 64) u104 104),Z249⟩,⟨Z1124,(R Z4782 u78 78),Z1124,Z1124⟩,⟨(R u46 Z1942 46),(R Z5551 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2822 53),Z6610,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z466,(R Z4003 u78 78),Z466,Z466⟩,⟨(R Z1314 u28 28),(R (R Z4878 u78 78) u109 109),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2188 u110 110),(R Z5753 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2982 121),Z6888,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z673,Z4248,Z673,Z673⟩,⟨Z1508,(R Z5220 u91 91),Z1508,Z1508⟩,⟨Z2413,Z6042,Z2413,Z2413⟩,⟨Z3337,(R Z7191 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3618,(R Z7681 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R Z4642 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,(R Z5452 u91 91),Z1788,Z1788⟩,⟨(R u53 Z2723 53),Z6442,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3823,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1156,(R (R Z4802 u78 78) u91 91),Z1156,Z1156⟩,⟨Z2014,Z5654,Z2014,Z2014⟩,⟨(R u120 Z2903 120),(R Z6686 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4028 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,Z5074,Z1338,Z1338⟩,⟨Z2222,(R Z5786 u124 124),Z2222,Z2222⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z6986 u28 28) u104 104),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4308,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1544,Z5266,Z1544,Z1544⟩,⟨(R u112 Z2486 112),Z6129,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3385,(R Z7306 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3690,(R Z7713 u28 28),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z4706,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),(R (R Z5482 u91 91) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6506 u28 28),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1193 32),(R (R Z4823 u78 78) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),(R (R Z5684 u109 109) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z6746,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4134,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5138,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2256,(R Z5827 u109 109),Z2256,Z2256⟩,⟨(R Z3180 u64 64),(R Z7057 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4392 u109 109),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u79 Z1593 79),(R Z5310 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6210 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3443,(R Z7428 u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7577 u64 64),(R u1 Z18 1)⟩,⟨Z903,Z4548,Z903,Z903⟩,⟨(R u65 Z1698 65),(R Z5365 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6294,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3738,Z7771,(R u65 Z202 65)⟩,⟨Z1105,(R Z4767 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1903 117),Z5532,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z6561,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3984 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R Z4859 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2160,(R Z5722 u124 124),Z2160,Z2160⟩,⟨(R u57 Z2950 57),(R Z6830 u28 28),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4198,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1496,(R Z5191 u124 124),Z1496,Z1496⟩,⟨(R u46 Z2355 46),Z5989,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3260,(R (R Z7122 u28 28) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3579,Z7644,(R u4 (R u1 Z36 1) 4)⟩,⟨Z947,(R Z4591 u109 109),Z947,Z947⟩,⟨Z1755,(R Z5415 u124 124),Z1755,Z1755⟩,⟨Z2681,Z6362,Z2681,Z2681⟩⟩,⟨⟨Z264,Z3780,(R Z7831 u64 64),Z264⟩,⟨Z1128,(R Z4787 u78 78),Z1128,Z1128⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5560 u109 109),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6630 u104 104),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4010 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1322,(R (R Z4891 u78 78) u124 124),Z1322,Z1322⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨(R u57 Z3001 57),(R Z6906 u28 28),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4258,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1512 32),Z5225,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6061,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3352,(R Z7238 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R Z7689 u28 28),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4648 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1797,(R (R Z5456 u91 91) u109 109),Z1797,Z1797⟩,⟨(R u53 Z2728 53),Z6456,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3837,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1163,(R (R Z4807 u78 78) u91 91),Z1163,Z1163⟩,⟨(R Z2024 u104 104),(R Z5660 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6719,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4040 u78 78) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1353,Z5087,Z1353,Z1353⟩,⟨Z2230,(R Z5791 u109 109),Z2230,Z2230⟩,⟨(R Z3076 u28 28),(R Z6995 u104 104),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4330 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5275,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),(R Z6146 u104 104),(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,⟨Z3412,(R Z7343 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3696,(R (R (R Z7722 u28 28) u64 64) u104 104),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z4726 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R (R Z5487 u91 91) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z6522 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R Z4839 u78 78),Z1211,Z1211⟩,⟨Z2105,(R Z5695 u124 124),Z2105,Z2105⟩,⟨(R u121 Z2934 121),Z6769,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z607,Z4151,Z607,Z607⟩,⟨Z1464,Z5151,Z1464,Z1464⟩,⟨(R Z2268 u48 48),(R (R Z5835 u109 109) u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3207 u110 110),(R Z7071 u28 28),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z851 65),Z4416,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5319 u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2577,(R Z6230 u64 64),Z2577,Z2577⟩,⟨Z3469,(R (R Z7438 u28 28) u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z7587 u28 28) u64 64),(R u65 Z23 65)⟩,⟨Z913,(R Z4559 u109 109),Z913,Z913⟩,⟨Z1712,Z5376,Z1712,Z1712⟩,⟨Z2649,Z6309,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3743,(R Z7781 u64 64),(R u65 Z212 65)⟩,⟨Z1114,(R Z4772 u78 78),Z1114,Z1114⟩,⟨(R Z1919 u109 109),Z5540,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2788 117),(R Z6568 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z436,(R (R Z3991 u78 78) u91 91),Z436,Z436⟩,⟨(R u121 Z1279 121),(R (R Z4865 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R (R Z5729 u109 109) u124 124),Z2177,Z2177⟩,⟨(R u57 Z2954 57),Z6839,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4221 u109 109),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1500,Z5206,Z1500,Z1500⟩,⟨(R u46 Z2365 46),(R Z6006 u104 104),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u112 Z3293 112),Z7128,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,Z7649,(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,Z4614,Z966,Z966⟩,⟨Z1763,(R (R Z5423 u91 91) u109 109),Z1763,Z1763⟩,⟨Z2696,Z6390,Z2696,Z2696⟩⟩,⟨⟨Z277,Z3789,Z277,Z277⟩,⟨Z1135,(R (R Z4791 u78 78) u109 109),Z1135,Z1135⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5565 u109 109),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2846 117),(R Z6650 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4014 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1328,(R Z4896 u78 78),Z1328,Z1328⟩,⟨Z2210,(R (R Z5765 u109 109) u124 124),Z2210,Z2210⟩,⟨(R u57 Z3011 57),(R Z6940 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4274,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1516 32),Z5233,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z6078 u104 104),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3359,(R Z7243 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,(R Z7698 u28 28),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),Z4686,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R (R Z5465 u91 91) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2734 53),Z6482,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1178,(R (R Z4812 u78 78) u91 91),Z1178,Z1178⟩,⟨Z2029,(R Z5669 u124 124),Z2029,Z2029⟩,⟨(R u57 Z2917 57),Z6733,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4044 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1365 u28 28),Z5105,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2238,Z5805,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7003 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4358 u91 91) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1557 32),(R Z5286 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R Z2505 u104 104) 112),(R Z6166 u64 64),(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3420,(R (R Z7352 u28 28) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3718,(R (R Z7732 u28 28) u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R Z4752 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R Z5501 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R (R Z6531 u28 28) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨(R u120 Z1221 120),(R Z4844 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2123 121),(R Z5706 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z6783,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z622 u15 15),(R Z4159 u109 109),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1472,Z5156,Z1472,Z1472⟩,⟨(R u112 Z2275 112),Z5862,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3232 u64 64),(R Z7081 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z882,Z4478,Z882,Z882⟩,⟨(R u32 Z1620 32),Z5329,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2600,Z6246,Z2600,Z2600⟩,⟨Z3475,(R Z7452 u64 64),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38930 ok38930)
