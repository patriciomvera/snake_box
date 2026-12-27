import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32659 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 11811668016) (lf 90117)) (node (lf 2617548835) (lf 1026943867054456837) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 8265060181606887161914) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 811070) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3359083) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 9371729702649489375262) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472097415308) (lf 9371909873022863589454) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389500973) (lf 6936768482219049484300) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570224147) (lf 1116979577932939294) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 9371729710346070769708) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 693631315072991244) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 2214813709) (lf 963872583764852794) (lf 2214813709) (lf 2214813709)) (node (lf 1126003273486450858) (lf 8486466139891008454702) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8523620431) (lf 1044959918455324698) (lf 8523620431) (lf 8523620431)) (node (lf 14020088509751603462204) (lf 8117414153830718210074) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1335435) (lf 3211583) (lf 120958627840056) (lf 1335435)) (node (lf 125905692598437) (lf 1080989262411497477) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 9371909862027747311674) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 1022438076188426328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3020038157) (lf 3408249) (lf 3020038157) (lf 3020038157)) (node (lf 90673421238059478307651596) (lf 9371783745845017919518) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071970524325265550) (lf 8486511197877514797142) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 9395896332) (lf 7584211023) (lf 7584211023))) (node (node (lf 83572884127876) (lf 1026915281966759980) (lf 83572884127876) (lf 83572884127876)) (node (lf 3959840803) (lf 8265060173910305767468) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 1022407284896333838) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 8117306064141126238228) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241296397) (lf 1026932874152804428) (lf 6241296397) (lf 6241296397)) (node (lf 12685107373) (lf 9298239972726016966702) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 1022418281489170468) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 96767761055776) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3375437) (lf 15570108478) (lf 122887)) (node (lf 8486285992611741450374) (lf 1144040757645852677) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 630859) (lf 9150512914241415659596) (lf 630859) (lf 630859)) (node (lf 909421) (lf 78074720927756) (lf 909421) (lf 909421))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488486564) (lf 9371873817837565493278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 679955) (lf 9298276023513268551766) (lf 679955) (lf 679955)) (node (lf 17114718383) (lf 6936669404126758780942) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410071) (lf 1026916381478387758) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 9150593961442522431532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272217) (lf 1022425976996937748) (lf 15101272217) (lf 15101272217)) (node (lf 2040055) (lf 118757188632596) (lf 2040055) (lf 2040055))) (node (node (lf 2214846479) (lf 1026933973798649934) (lf 2214846479) (lf 2214846479)) (node (lf 12617973936) (lf 963883575726948404) (lf 12617973936) (lf 12617973936)) (node (lf 1892579) (lf 1022438072832983078) (lf 1892579) (lf 1892579)) (node (lf 3293455) (lf 6936768495413189017636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 11879653541) (lf 8264916051025648255006) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 8855464088253328293964) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 693631313797922828) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 927828393583034398) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510351) (lf 9150611968144450551838) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832672917) (lf 9372081019704308629600) (lf 14832672917) (lf 14832672917)) (node (lf 958547) (lf 8560081961807954444302) (lf 958547) (lf 958547))) (node (node (lf 14563942553) (lf 123154362794036) (lf 14563942553) (lf 14563942553)) (node (lf 1405154423310975000) (lf 1135002771930906670) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 761933) (lf 15234940950) (lf 761933) (lf 761933)) (node (lf 136905641238745) (lf 120956346138646) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 720663361889681550) (lf 1026938371710943318) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 97926681079912863791333380) (lf 1144037459110920244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1022435875017654328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 120957285662756) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 107763951239216) (lf 286731)) (node (lf 11476983971) (lf 1080987064797626464) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 7896134307331279798330) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500754985) (lf 124807857963078) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 11745452171) (lf 1080950779504132126) (lf 11745452171) (lf 11745452171)) (node (lf 5436465223) (lf 9298167932724164952142) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 96766418878476) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 1144001175697211422) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 963864884029063212) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 1022407284762116108) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 6936669407425293664276) (lf 2056371) (lf 2056371))) (node (node (lf 4093861909) (lf 1026922978682372154) (lf 4093861909) (lf 4093861909)) (node (lf 1126002723126591642) (lf 9371909855430677545006) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 712735) (lf 1022413883174158368) (lf 712735) (lf 712735)) (node (lf 1139548161054703804) (lf 8560172040397571784730) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597603) (lf 3350935) (lf 1044938474622795836) (lf 1597603)) (node (lf 1026915284114751620) (lf 1117018059967332359) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973352521) (lf 9150593969139103825978) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 1044959922884509788) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460059301) (lf 8486421095098641645598) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434513) (lf 9371954913417183887446) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 120955675049996) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777027746147745798) (lf 1116987273641295877) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466515) (lf 7896134299634698403884) (lf 1466515) (lf 1466515)) (node (lf 103972048137830297584074776) (lf 124804099866638) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072821) (lf 96766955749396) (lf 2072821) (lf 2072821))) (node (node (lf 10478164998020239933452) (lf 1117004865827602437) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 138551150198956) (lf 9372080992216517935150) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555735073) (lf 1022425978070679588) (lf 53332555735073) (lf 53332555735073)) (node (lf 3383707) (lf 10737926176) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3457359) (lf 127556503011396) (lf 1171591)) (node (lf 3825541159) (lf 1144046255673950320) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 8412679180088710447180) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 6493920523659648335884) (lf 811083) (lf 811083))) (node (node (lf 6420178585566483398790) (lf 95666437472263) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 8855401012569777553438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 8855464099248444571744) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 6936696425724523053070) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 1116988374025961518) (lf 5972893717) (lf 5972893717)) (node (lf 16577405079) (lf 9371972904725949218860) (lf 16577405079) (lf 16577405079)) (node (lf 136904298930329) (lf 1044959918052671508) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781975) (lf 6936669408524805292054) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 1080977169327194190) (lf 2080595991) (lf 2080595991)) (node (lf 103366442483872) (lf 1144027563506122804) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139018789) (lf 846773493613166640) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 96768029491236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646727) (lf 3539291) (lf 1646727) (lf 1646727)) (node (lf 15637815465) (lf 9150359766565317345310) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 9150621000632472748108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056363) (lf 6493974566855176880140) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 963857187447488519) (lf 9731956877) (lf 9731956877)) (node (lf 792729753094504590) (lf 9150620975343705309214) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 990910679371776148) (lf 9298276031209849946212) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974899) (lf 8560136005003482988558) (lf 974899) (lf 974899))) (node (node (lf 3959676955) (lf 126450682724357) (lf 3959676955) (lf 3959676955)) (node (lf 2039993) (lf 8264979110216524578862) (lf 2039993) (lf 2039993)) (node (lf 8389402717) (lf 1022413882771505178) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521802424) (lf 720660608143589402) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87971601760398) (lf 1035945571099918422) (lf 87971601760398) (lf 87971601760398)) (node (lf 125907840311491) (lf 1135032458745249844) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 16845832248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 96768163708966) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 118759067680816) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1117015861950873696) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 9298086856935755857978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 15235334214) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 7527109338470707314718) (lf 1417261) (lf 1417261)) (node (lf 100949364581849158054887438) (lf 9298194954321929224270) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676909) (lf 103363488743436) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 94566925893676) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1135001672419278892) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 1022435872064864268) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 84672327663636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241624091) (lf 1116994970222804997) (lf 6241624091) (lf 6241624091)) (node (lf 68723570860085) (lf 9150593962542034059310) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523538511) (lf 1022435873407041568) (lf 8523538511) (lf 8523538511)) (node (lf 8523800639) (lf 8117540254620284813338) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 172037) (lf 3227973) (lf 12617121852) (lf 172037)) (node (lf 11342766243) (lf 1144039658738401380) (lf 11342766243) (lf 11342766243)) (node (lf 14564270279) (lf 9371972912422530613306) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803273) (lf 15571116136) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 9371864810638310735902) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 9371972927815693402198) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 8117234003248553295886) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 95666437521454) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579221) (lf 8265105209906579554348) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 16845488142) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 8560136008302017871892) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022454295) (lf 963883575726948357) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216607263) (lf 1026922976333217844) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709823844512) (lf 1022438072698765348) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260681) (lf 990879885126402080) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204807) (lf 3260753) (lf 14496235600) (lf 204807)) (node (lf 7046766629) (lf 1135043454465704056) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 9298122895628379537484) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 8117234002149041668108) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574514024582) (lf 131950455947269) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 8412724190796216795166) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352149) (lf 9150621011627589025888) (lf 14564352149) (lf 14564352149)) (node (lf 132507124990184) (lf 87970459942926) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893333) (lf 1144009971319816199) (lf 10268893333) (lf 10268893333)) (node (lf 135252279705766) (lf 9298239971626505338924) (lf 135252279705766) (lf 135252279705766)) (node (lf 680011) (lf 1022405086409916438) (lf 680011) (lf 680011)) (node (lf 66528306077785) (lf 6936696430122569564182) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 34636696838159) (lf 1144027563506122757) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624713411) (lf 1117010363385823284) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1022438073504071728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 103365099356196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3391845) (lf 1646725) (lf 1646725)) (node (lf 3020251171) (lf 7527055295275178770462) (lf 3020251171) (lf 3020251171)) (node (lf 121509793800333) (lf 9372062994310682837068) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194661) (lf 720652911562194956) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 1008893184392282119) (lf 11879456909) (lf 11879456909)) (node (lf 1071952929991475342) (lf 9298239963929923944478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854576788) (lf 9298276032309361573990) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13651122103079349665842) (lf 7305793436785970806798) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 102815008776331) (lf 136348368306228) (lf 102815008776331) (lf 102815008776331)) (node (lf 1531963) (lf 7896125293534955274286) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 124804905025562) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072827) (lf 8560027925209495666714) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164884619280) (lf 1117010363385823239) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369609413) (lf 1117024657037197364) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777063) (lf 1022438074309378108) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 11140579366) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 12348538936) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1144037459715145824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 8486466146488078221370) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 127558583386192) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 8486340030305348829214) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813011087502) (lf 9298276019115222040654) (lf 113813011087502) (lf 113813011087502)) (node (lf 9298240007367613317292) (lf 882782498147827724) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3556941843) (lf 927836090164428844) (lf 3556941843) (lf 3556941843)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 15234859020) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121131061) (lf 720657309608706068) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093911053) (lf 927853682350473292) (lf 4093911053) (lf 4093911053)) (node (lf 4094074925) (lf 8855473078959908634670) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 15235022880) (lf 1843297) (lf 1843297)) (node (lf 17114808566) (lf 127553684439066) (lf 17114808566) (lf 17114808566)))) (node (node (node (lf 1220741) (lf 3211591) (lf 13288128574) (lf 1220741)) (node (lf 11745419427) (lf 1117019160351539302) (lf 11745419427) (lf 11745419427)) (node (lf 15638143177) (lf 9372062984415078187066) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 639588117061419020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812884133) (lf 8486430102297896402974) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901350691461164236816) (lf 9371981935014948159574) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718439) (lf 5903633721598635327502) (lf 17114718439) (lf 17114718439))) (node (node (lf 7895918115861830975622) (lf 963865983540641797) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 9150548925446248644652) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509721) (lf 1022407285298987028) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 882786896194338836) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022421519) (lf 1008919575154917454) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685090977) (lf 927853678659469364) (lf 12685090977) (lf 12685090977)) (node (lf 123709823844512) (lf 1022413883576811558) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162383) (lf 120957017227296) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3227993) (lf 127557845188696) (lf 598033)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 9150593979034708475980) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 8117243009348296425484) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 783713205506916382) (lf 3288473615) (lf 3288473615)) (node (lf 34637770743823) (lf 9298167906335885885470) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832836757) (lf 9298240000213807661152) (lf 14832836757) (lf 14832836757)) (node (lf 132507124957360) (lf 747675608838094862) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10805780629) (lf 112159112134708) (lf 10805780629) (lf 10805780629)) (node (lf 135251876954262) (lf 9372080991117006307372) (lf 135251876954262) (lf 135251876954262)) (node (lf 6510321741) (lf 124804636737558) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466033208) (lf 96767089967126) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521357615255) (lf 1008923970718318597) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 1035951066443415604) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 16845766704) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490077) (lf 882795692287361060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384601) (lf 3359079) (lf 1384601) (lf 1384601)) (node (lf 3959775267) (lf 8486285987109820284958) (lf 3959775267) (lf 3959775267)) (node (lf 990904631520952460) (lf 8486466157483194499150) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389501029) (lf 738667308863750156) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 1035914784640122910) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 9372080983420424912926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401671) (lf 9372081028500401651824) (lf 5973401671) (lf 5973401671)) (node (lf 2007251) (lf 9530114062) (lf 2007251) (lf 2007251))) (node (node (lf 102265185853578) (lf 918836583665713157) (lf 102265185853578) (lf 102265185853578)) (node (lf 11584825526706189451290) (lf 8265069182209072152622) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794703) (lf 137999044706330) (lf 794703) (lf 794703)) (node (lf 1711436585663037532) (lf 8117396139432208695322) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15100813471) (lf 1135024762163740679) (lf 15100813471) (lf 15100813471)) (node (lf 56630687899719) (lf 1144050653250650164) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 16845865020) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 101166881374256) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 882802289357127728) (lf 155653)) (node (lf 11208532131) (lf 1026943869269082208) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 8412634134196832010298) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 2056254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1006739467) (lf 3391851) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 837756396002246686) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 8412724217184495861838) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 7231916387398939181068) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 1116979577059786759) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 837764092583641132) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151175) (lf 1022401787203895308) (lf 5839151175) (lf 5839151175)) (node (lf 2023603) (lf 8117243013746342936596) (lf 2023603) (lf 2023603))) (node (node (lf 4093911067) (lf 1008908580038639674) (lf 4093911067) (lf 4093911067)) (node (lf 1126003273486450842) (lf 8855401021365870575662) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523620383) (lf 15234973722) (lf 8523620383) (lf 8523620383)) (node (lf 139104664395965) (lf 103364428267546) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597579) (lf 3244351) (lf 127555697705016) (lf 1597579)) (node (lf 774711505958748292) (lf 1080989263820882020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416069) (lf 8412724206189379584058) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 1044959922616074328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5167521805) (lf 3424633) (lf 5167521805) (lf 5167521805)) (node (lf 90673421238057828838834188) (lf 7600977379558972555294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 8855446079352376918102) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 8117540246923703418892) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 1035922479140667397) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 8855355984270085161004) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 1022413881966198798) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 8560027921910960783380) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241624085) (lf 1035940071326973957) (lf 6241624085) (lf 6241624085)) (node (lf 16980091067) (lf 9372026949020989390894) (lf 16980091067) (lf 16980091067)) (node (lf 6510288929) (lf 1022420480512458788) (lf 6510288929) (lf 6510288929)) (node (lf 3227907) (lf 8117414157129253093408) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3440973) (lf 891820483728162884) (lf 188423)) (node (lf 1384489) (lf 1144040758115811430) (lf 1384489) (lf 1384489)) (node (lf 647243) (lf 9298086866831360507980) (lf 647243) (lf 647243)) (node (lf 893003) (lf 5682263784414951669772) (lf 893003) (lf 893003))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 8265105202209998159902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761491) (lf 9372062999808240975958) (lf 1761491) (lf 1761491)) (node (lf 16040714415) (lf 693632412101591054) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893719) (lf 1035923578652311557) (lf 5972893719) (lf 5972893719)) (node (lf 12416606375) (lf 9298167914032467279916) (lf 12416606375) (lf 12416606375)) (node (lf 16711885001) (lf 124804502519828) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 120956211920916) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128799) (lf 1035941170838618117) (lf 4228128799) (lf 4228128799)) (node (lf 12617973920) (lf 1008919572671742004) (lf 12617973920) (lf 12617973920)) (node (lf 1859779) (lf 1044959919260631078) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 792723698531827748) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 12416524453) (lf 8412490003615593103390) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 9150611993433217990732) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 8117261023746805940236) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 927828393717252126) (lf 3288604689) (lf 3288604689)) (node (lf 97318524477583) (lf 9298185920734395400222) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482261) (lf 9298194966416557129828) (lf 16443482261) (lf 16443482261)) (node (lf 958515) (lf 96766553096206) (lf 958515) (lf 958515))) (node (node (lf 14564139161) (lf 125353251864628) (lf 14564139161) (lf 14564139161)) (node (lf 1405189058262794264) (lf 1144009971319865390) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1024093) (lf 16845553686) (lf 1024093) (lf 1024093)) (node (lf 136904835801273) (lf 127553416003606) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 720663361889681550) (lf 1026938371845161046) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11953940559313576148996) (lf 1035953265466703924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 1022438074040942648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 127554355527716) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3227961) (lf 108863462883376) (lf 548875)) (node (lf 8338730055520019054755) (lf 1117015860944044037) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 8265069188806141919290) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 1022435875957178438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 12550758563) (lf 1116979577059967006) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 9371954909019137376334) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 8117396131735627300876) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 1144001175226662919) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 1008900880973856812) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 1022418279878557708) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 693635711844433940) (lf 1859795) (lf 1859795))) (node (node (lf 6241345557) (lf 1035930177802911802) (lf 6241345557) (lf 6241345557)) (node (lf 1548349) (lf 8412724199592309817390) (lf 1548349) (lf 1548349)) (node (lf 1040463) (lf 1022420480244023328) (lf 1040463) (lf 1040463)) (node (lf 1139548161054572732) (lf 107762474844186) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 12616974396) (lf 7158066364012550996100)) (node (lf 1026915284316102788) (lf 1135032459349426276) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047094345) (lf 9298167921729048674362) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 14764761180) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8855355976573503766558) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 8486529212276024311894) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735119) (lf 127552744914956) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777031044749778950) (lf 1116987274514333740) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550824099) (lf 8265069181109560524844) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987383320) (lf 1022435872199081998) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007269) (lf 8117396136133673811988) (lf 2007269) (lf 2007269))) (node (node (lf 10478164998019837231116) (lf 1117004866700378188) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 34638576082975) (lf 927843783054671924) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332287299617) (lf 90166597910564) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 882793493264105504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3178833) (lf 13288210502) (lf 1237127)) (node (lf 7046766631) (lf 1144046255204073479) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 8486466156383682871372) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 6936642381429482881036) (lf 811051) (lf 811051))) (node (node (lf 7600770206283894702214) (lf 113258757996549) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1433647) (lf 9150548917749667250206) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150612004428334268512) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 720654009865863182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 1135002772535476270) (lf 3825475609) (lf 3825475609)) (node (lf 12013854871) (lf 9150620983040286703660) (lf 12013854871) (lf 12013854871)) (node (lf 9150593986187843141784) (lf 15234924564) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023655) (lf 693636810148102166) (lf 2023655) (lf 2023655))) (node (node (lf 34636696870927) (lf 1117005965339246597) (lf 34636696870927) (lf 34636696870927)) (node (lf 1597507) (lf 1008923970718318644) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 1022425978875985968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 8560118002699601379364) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3318163) (lf 1187973) (lf 1187973)) (node (lf 15637881001) (lf 9297933719155262193694) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 9298194953222417596492) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 6936696424625011425292) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 963857190736281630) (lf 10805715087) (lf 10805715087)) (node (lf 1071953480082866342) (lf 9298194927933650157598) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1098999269854691476) (lf 9372063007504822370404) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 811091) (lf 103363622961166) (lf 811091) (lf 811091))) (node (node (lf 253979) (lf 131948911951877) (lf 253979) (lf 253979)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 1022418280818081818) (lf 8389369933) (lf 8389369933)) (node (lf 9187586568371679461560) (lf 8117288053041151606810) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 87421510402190) (lf 1080981567239487574) (lf 87421510402190) (lf 87421510402190)) (node (lf 15369543875) (lf 1080990361923141684) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1022425979681292348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 8560118003799113007142) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 120958090969136) (lf 1138821)) (node (lf 55528894308389) (lf 1144037459110920197) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 9371873833230728282170) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 16845946950) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350181) (lf 7600896314765679738910) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 9371981930616901648462) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 76971183161356) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161240211) (lf 837764097616855084) (lf 14161240211) (lf 14161240211)) (node (lf 16174686377) (lf 1144008871808237612) (lf 16174686377) (lf 16174686377)) (node (lf 135804116066455) (lf 990868890479984652) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 6125039689778361270292) (lf 2007157) (lf 2007157))) (node (node (lf 2214764557) (lf 1116994971095728186) (lf 2214764557) (lf 2214764557)) (node (lf 4094124077) (lf 9298167915131978907694) (lf 4094124077) (lf 4094124077)) (node (lf 5839118367) (lf 1022438072430329888) (lf 5839118367) (lf 5839118367)) (node (lf 1720444884563640382) (lf 8560262112390119358490) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 303109) (lf 3293509) (lf 118759872987196) (lf 303109)) (node (lf 11745435815) (lf 1080990361923141637) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 16846225512) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511117) (lf 7896134291938117009438) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 8855473100950141190230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 8559955861018387841038) (lf 17114734831) (lf 17114734831))) (node (node (lf 118208171532435) (lf 837765197128482862) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286629) (lf 8412679162496524402732) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384921) (lf 1022401787740766228) (lf 14564384921) (lf 14564384921)) (node (lf 8121147479) (lf 103364025614356) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022454287) (lf 963883578881130574) (lf 18144022454287) (lf 18144022454287)) (node (lf 1432179320012783646) (lf 1080966172666970164) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123709823844512) (lf 1044959919126413348) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293449) (lf 1044923081460154400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335879) (lf 3342673) (lf 14764703824) (lf 335879)) (node (lf 3825606697) (lf 1144050653250650117) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 81373255860236) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 139646903238663) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 8486511167091189219358) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832787605) (lf 9298194964217533874272) (lf 14832787605) (lf 14832787605)) (node (lf 1085498367919587504) (lf 738668409583337486) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780631) (lf 102258474123269) (lf 10805780631) (lf 10805780631)) (node (lf 135252279705750) (lf 9372026947921477763116) (lf 135252279705750) (lf 135252279705750)) (node (lf 614427) (lf 1022407285433204758) (lf 614427) (lf 614427)) (node (lf 66527500640313) (lf 720658407912374294) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2080563215) (lf 1144027563976278094) (lf 2080563215) (lf 2080563215)) (node (lf 13624729795) (lf 1135024762163740724) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 1044959919931719728) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 90165322694692) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3424613) (lf 1253521) (lf 1253521)) (node (lf 3959791659) (lf 7600842271570151194654) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 9372081008709192351820) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389533805) (lf 8117288045344570212364) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 1008893187010068510) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 9372026940224896368670) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9372063008604333998182) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 882783597659455502) (lf 2023669) (lf 2023669))) (node (node (lf 837756402512576650) (lf 136347495333895) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11584834534455804051498) (lf 8265060175009817395246) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16980353229) (lf 137999044558874) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 90170288537626) (lf 2089211) (lf 2089211))) (node (node (lf 10805829785) (lf 1117010364392734806) (lf 10805829785) (lf 10805829785)) (node (lf 8412634141899923931268) (lf 1135039055815114804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 1044959920737026108) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 120957419880486) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 107764488110136) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 1035953265466703877) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 8855401027962940342330) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 811088) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 8855274911780210950174) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071970524325265550) (lf 9372062995410194464846) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999))) (node (node (lf 3556974613) (lf 963864887183458348) (lf 3556974613) (lf 3556974613)) (node (lf 3959857203) (lf 9297996777246626889772) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 16845471756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 8117288049742616723476) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241394701) (lf 963882479369502796) (lf 6241394701) (lf 6241394701)) (node (lf 68723570810925) (lf 9150620984139798331438) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321753) (lf 16845635616) (lf 6510321753) (lf 6510321753)) (node (lf 17114808558) (lf 6493992592248802672672) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1351813) (lf 3227975) (lf 655422) (lf 1351813)) (node (lf 127005338427555) (lf 1117019159478976519) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044953874296258756) (lf 9372080998813587701818) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150634525732254580904) (lf 7305550241306580729868) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723245044590043142) (lf 3359103) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130303739076749) (lf 8855364983772758523934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 675618013592076302) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 963865986695086126) (lf 1253401) (lf 1253401)) (node (lf 64324987297813) (lf 9298122878036193493036) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043033) (lf 1022418280415428628) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114800375) (lf 8117450179329202356244) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636831121431) (lf 1008919575289135182) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685025441) (lf 963882476215304244) (lf 12685025441) (lf 12685025441)) (node (lf 827491) (lf 1022420480646676518) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 127554087092256) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335897) (lf 3277145) (lf 127558113624156) (lf 335897)) (node (lf 11879653543) (lf 774706000816341022) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688525) (lf 9298167931624653324364) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958115) (lf 82472767504396) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 86870344499230) (lf 5435957263) (lf 5435957263)) (node (lf 34637770711055) (lf 9371954882630858309662) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 9372026976508780085344) (lf 16443449541) (lf 16443449541)) (node (lf 132506990739632) (lf 8560036925811680657422) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12416393365) (lf 113258623778868) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 837765192095268910) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1022435872735952918) (lf 8389402717) (lf 8389402717)) (node (lf 113643491687329514818043960) (lf 103364159832086) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521357615247) (lf 1008923973201428566) (lf 88521357615247) (lf 88521357615247)) (node (lf 55530505150531) (lf 1080987063388209204) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229124) (lf 1022420481854636088) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 107763145932836) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646745) (lf 3424615) (lf 1646745) (lf 1646745)) (node (lf 3959775243) (lf 8855220868584682405918) (lf 3959775243) (lf 3959775243)) (node (lf 1062962225558880396) (lf 8855401038958056620110) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 7231862344203410636812) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 1035914782559158279) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 783720896652492844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7986683991) (lf 9372081032898448162936) (lf 7986683991) (lf 7986683991)) (node (lf 2007219) (lf 118756785979406) (lf 2007219) (lf 2007219))) (node (node (lf 102264984453258) (lf 918836587491065914) (lf 102264984453258) (lf 102264984453258)) (node (lf 11584834533905444192282) (lf 8855364992568851546158) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1040481) (lf 1022435873004388378) (lf 1040481) (lf 1040481)) (node (lf 1711436585663037500) (lf 101165404979226) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15100813465) (lf 1144031961552699397) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 1144052852273938484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 6644432958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 7231970450385677025328) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 7969876242132420296752) (lf 548869)) (node (lf 11476967587) (lf 1026943869403299936) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 8855355991966666555450) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 15235317828) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812062219) (lf 3457387) (lf 1812062219) (lf 1812062219)) (node (lf 11745452195) (lf 927828389891833886) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139655) (lf 8855446074954330406990) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177957) (lf 792710505600253964) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 1134993976442454046) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 918828887084269612) (lf 11879702697) (lf 11879702697)) (node (lf 5839052823) (lf 1130488178260787212) (lf 5839052823) (lf 5839052823)) (node (lf 2056419) (lf 82473304375316) (lf 2056419) (lf 2056419))) (node (node (lf 6241394715) (lf 1026922976333217797) (lf 6241394715) (lf 6241394715)) (node (lf 1126003273486385306) (lf 9150548926545760272430) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 712783) (lf 16845586458) (lf 712783) (lf 712783)) (node (lf 139104127525053) (lf 10335272986) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3277119) (lf 882808885621538876) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1117018059967332357) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 8486511182484352008250) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 15235481688) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5167751181) (lf 3449251) (lf 5167751181) (lf 5167751181)) (node (lf 90673421238059478307602444) (lf 7896125284738862252062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843434573) (lf 9150593984532266614870) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 118756651761676) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256524826167014998022) (lf 1035922481221517356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532083) (lf 9150503889449974857772) (lf 1532083) (lf 1532083)) (node (lf 66526426882073) (lf 1022425976594284558) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040053) (lf 90169885884436) (lf 2040053) (lf 2040053))) (node (node (lf 6241624077) (lf 1035940073407561804) (lf 6241624077) (lf 6241624077)) (node (lf 139100906021037) (lf 9298276001523035996206) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 124805576114212) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 103364830920736) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3457357) (lf 13153992772) (lf 319495)) (node (lf 2751782949) (lf 1135039056419192944) (lf 2751782949) (lf 2751782949)) (node (lf 614467) (lf 9371873843126332932172) (lf 614467) (lf 614467)) (node (lf 892971) (lf 5903624713299868942348) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 3506559) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488486540) (lf 8412679154799943008286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 9372081014206750490710) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 84671925010446) (lf 1974385) (lf 1974385))) (node (node (lf 2214797333) (lf 1035923580733145134) (lf 2214797333) (lf 2214797333)) (node (lf 12416606359) (lf 9371954890327439704108) (lf 12416606359) (lf 12416606359)) (node (lf 16711884953) (lf 1022435872601735188) (lf 16711884953) (lf 16711884953)) (node (lf 17114783959) (lf 127553281785876) (lf 17114783959) (lf 17114783959))) (node (node (lf 17044242358287) (lf 1035941172919189582) (lf 17044242358287) (lf 17044242358287)) (node (lf 12617908384) (lf 1080977167783411764) (lf 12617908384) (lf 12617908384)) (node (lf 1859747) (lf 15235072038) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 792723699739787300) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253511) (lf 3473755) (lf 1253511) (lf 1253511)) (node (lf 15637749925) (lf 8486276979910565527582) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 9371972922318135263308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 8559982881516640485388) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 963857187447488517) (lf 5436088337) (lf 5436088337)) (node (lf 131403519221927) (lf 9371972897029367824414) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443285653) (lf 9371981942711529554020) (lf 16443285653) (lf 16443285653)) (node (lf 974947) (lf 8560117990604973473806) (lf 974947) (lf 974947))) (node (node (lf 7969822190145161576596) (lf 125351036878855) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515689) (lf 7527109347266800336942) (lf 1515689) (lf 1515689)) (node (lf 68725987057741) (lf 1022405086678351898) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531563521933528) (lf 6936696432321592819738) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 87971601793174) (lf 1035945568885194757) (lf 87971601793174) (lf 87971601793174)) (node (lf 11953940561512800755716) (lf 1080989262411497524) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 1044959920468590648) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 6789194543922755797030) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 1044931877553176624) (lf 286739)) (node (lf 1351717) (lf 1117015861816655968) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 8486430117691059191866) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 1022438074980466758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 1134993975837884446) (lf 12550758539) (lf 12550758539)) (node (lf 5436465167) (lf 9371972923417646891086) (lf 5436465167) (lf 5436465167)) (node (lf 16980484325) (lf 101164465455116) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 1144001175831429150) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 1026915279751774252) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 1022425976460066828) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 8117261028144852451348) (lf 1859763) (lf 1859763))) (node (node (lf 4093861901) (lf 1035930177937129530) (lf 4093861901) (lf 4093861901)) (node (lf 33539064504365) (lf 8486511175887282241582) (lf 33539064504365) (lf 33539064504365)) (node (lf 647199) (lf 1022425977802244128) (lf 647199) (lf 647199)) (node (lf 1139548160517701820) (lf 108861986488346) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1089541) (lf 3178821) (lf 107764756545596) (lf 1089541)) (node (lf 1368103) (lf 1135032459483644004) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 9371954898024021098554) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 15235514460) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059277) (lf 9150503881753393463326) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192781) (lf 8855464093750886432854) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 5903624714399380570126) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671562903) (lf 1135001673023848492) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 9298086849239174463532) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 1044959917650018318) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 101165002326036) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239884300) (lf 1135019265209892940) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 69823216705583) (lf 963872580610506804) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 124805576261668) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 8117450185926272122912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3211601) (lf 120959567364166) (lf 1368199)) (node (lf 3288670245) (lf 1144046255808168048) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 8855401037858544992332) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 666609714825691148) (lf 614443) (lf 614443))) (node (node (lf 7600842263877932630150) (lf 125353386082309) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 9298122870339612098590) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832836819) (lf 9371972933313251541088) (lf 14832836819) (lf 14832836819)) (node (lf 13577312605488510992432) (lf 720654011073822734) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 1144009971319816197) (lf 5972959257) (lf 5972959257)) (node (lf 16577257623) (lf 9298194935630231552044) (lf 16577257623) (lf 16577257623)) (node (lf 761883) (lf 16845537300) (lf 761883) (lf 761883)) (node (lf 2023639) (lf 84672461881366) (lf 2023639) (lf 2023639))) (node (node (lf 2080595983) (lf 1117005966212005966) (lf 2080595983) (lf 2080595983)) (node (lf 4765294659) (lf 1035945568885194804) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 96763667677232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 101166076067876) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3514795) (lf 1253509) (lf 1253509)) (node (lf 1400875) (lf 9371720695450234617886) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 9371981929517390020684) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 720652910354235404) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 1008893184392282117) (lf 11879456911) (lf 11879456911)) (node (lf 1071953480082866318) (lf 9371981904228622581790) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098997070428668052) (lf 9372081021903331885156) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 811059) (lf 1044913185855356942) (lf 811059) (lf 811059))) (node (node (lf 483355) (lf 131950321729588) (lf 483355) (lf 483355)) (node (lf 16711622825) (lf 9297996778346138517550) (lf 16711622825) (lf 16711622825)) (node (lf 15101305037) (lf 1022420479841370138) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 87971265249306) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1318945) (lf 1117010363385823237) (lf 1318945) (lf 1318945)) (node (lf 13758963909) (lf 1117019159478976564) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 124807186874428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 101166210285606) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 127555160834096) (lf 1204357)) (node (lf 55528894341157) (lf 1144037459580928096) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 8265105217603160948794) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404901) (lf 124809065988176) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 7896044219945569435678) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 9298239990318203011150) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 990868890009976844) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 918828887084204037) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 7896044227642150830124) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068102) (lf 1022438071088152588) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389599349) (lf 6936696429023057936404) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093911061) (lf 1135009369605242938) (lf 4093911061) (lf 4093911061)) (node (lf 68723570860077) (lf 9371954891426951331886) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523538463) (lf 1044959918857977888) (lf 8523538463) (lf 8523538463)) (node (lf 140204511772910) (lf 118757591285786) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 565253) (lf 3342661) (lf 120958896275516) (lf 565253)) (node (lf 127005338443943) (lf 1080990363332509798) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 9298239979323086733370) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063176) (lf 5460875833932270125068) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 8265069173412979130398) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 9150621006130030886998) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 81373390077966) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429642899) (lf 918829990421299246) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286613) (lf 8486466138791496826924) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509769) (lf 1130488178797658132) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 990873288056487956) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121435) (lf 963883575726948359) (lf 34636831121435) (lf 34636831121435)) (node (lf 1432213954964701214) (lf 1135009369000722484) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101296800) (lf 15235055652) (lf 15101296800) (lf 15101296800)) (node (lf 3326217) (lf 10738073632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598023) (lf 3178841) (lf 15570108496) (lf 598023)) (node (lf 7046832169) (lf 1144050653720461432) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056429) (lf 5682272791614206427148) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 774706006252159006) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 8855446048566051340318) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836805) (lf 9371981940512506298464) (lf 14832836805) (lf 14832836805)) (node (lf 1085498367919587504) (lf 8560027918612425900046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393367) (lf 102263507337268) (lf 12416393367) (lf 12416393367)) (node (lf 1107986675349635222) (lf 9298276000423524368428) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1558296054108602394) (lf 1022418280549646358) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 13872496543863466164312) (lf 8117288050842128351254) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228112407) (lf 1144027563506122759) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1144031961552699444) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 11811971120) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375389) (lf 1044925280483262500) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 3020251147) (lf 7895990176750040891422) (lf 3020251147) (lf 3020251147)) (node (lf 130306960629901) (lf 8265105228598277226574) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 87970325725196) (lf 7584194637) (lf 7584194637))) (node (node (lf 792721505079378060) (lf 1026907585385365534) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 62125695688749) (lf 9298275992726942973982) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973401683) (lf 9372081023002843512934) (lf 5973401683) (lf 5973401683)) (node (lf 2056437) (lf 107761669537806) (lf 2056437) (lf 2056437))) (node (node (lf 86871821664394) (lf 138547391594548) (lf 86871821664394) (lf 86871821664394)) (node (lf 11584834534455804051482) (lf 9371864819434403758126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 138553499295948) (lf 1022425977399590938) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056379) (lf 91269800181786) (lf 2056379) (lf 2056379))) (node (node (lf 10805829777) (lf 1135024762163740677) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 1144046255204073524) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 12617277500) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 127554489745446) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 12348686392) (lf 1204359)) (node (lf 125905424130211) (lf 1035953267547095140) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416071) (lf 9150548933142830039098) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 1859664) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3020005387) (lf 3252619) (lf 3020005387) (lf 3020005387)) (node (lf 90673421238059478307651620) (lf 9150422816960100646942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130855776895118) (lf 9372081009808703979598) (lf 130855776895118) (lf 130855776895118)) (node (lf 7584211047) (lf 8560172032700990390284) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836929063844724740) (lf 1008900883457245228) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 9371783753541599313964) (lf 3557187619) (lf 3557187619)) (node (lf 1108004270018969750) (lf 1022398488803180558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566517) (lf 87970862596116) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624097) (lf 1008918475643289676) (lf 6241624097) (lf 6241624097)) (node (lf 8389107765) (lf 9298194936729743179822) (lf 8389107765) (lf 8389107765)) (node (lf 6510321745) (lf 1022408385884373028) (lf 6510321745) (lf 6510321745)) (node (lf 140204511772910) (lf 90170691190816) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1613957) (lf 3260743) (lf 14496235582) (lf 1613957)) (node (lf 15503515811) (lf 1135033558256893957) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 7896134317226884448332) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 639588118269378572) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884109) (lf 9150512888952648220702) (lf 130304812884109) (lf 130304812884109)) (node (lf 712787) (lf 9298239994716249522262) (lf 712787) (lf 712787)) (node (lf 16040911023) (lf 82472901722126) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 963865983540641799) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 9371909854331165917228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272265) (lf 1022420479438716948) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 107762072190996) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846487) (lf 1026933971449659397) (lf 2214846487) (lf 2214846487)) (node (lf 12416589985) (lf 1008918473160097844) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598057) (lf 3342681) (lf 598057) (lf 598057)) (node (lf 12416524455) (lf 6862963501421172195358) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 9371954907919625748556) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 5903651734897633214476) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 837756401035460638) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 8486529181489698734110) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 9298276029010826690656) (lf 14564237461) (lf 14564237461)) (node (lf 974965) (lf 91268994875406) (lf 974965) (lf 974965))) (node (node (lf 14563877013) (lf 117656670355508) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119913) (lf 963865983540690990) (lf 66524279119913) (lf 66524279119913)) (node (lf 794717) (lf 1022438071759241238) (lf 794717) (lf 794717)) (node (lf 136905775456473) (lf 10066837526) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88521357582479) (lf 1008923970718318599) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505183301) (lf 1117015860944044084) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1022425979412856888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 11006509092) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646761) (lf 3457383) (lf 1646761) (lf 1646761)) (node (lf 11745468587) (lf 9150368773764572102686) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 9150548944137946316878) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315693613) (lf 738667310071709708) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 1080950780913909790) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 7895990184446622285868) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401623) (lf 1022398488668962828) (lf 5973401623) (lf 5973401623)) (node (lf 2056439) (lf 120955809267726) (lf 2056439) (lf 2056439))) (node (node (lf 837756402512576650) (lf 918836587625283642) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 9371873826633658515502) (lf 103916399648923) (lf 103916399648923)) (node (lf 794655) (lf 1130522264061280282) (lf 794655) (lf 794655)) (node (lf 1711436585662906428) (lf 846761397710192666) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 15100813457) (lf 1144031962022789206) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 7600977394952135344186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 124809334456382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 8560136023695180660784) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155659) (lf 3473717) (lf 8560172052492199690288) (lf 155659)) (node (lf 12013838499) (lf 1035951066443415557) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 9371864826031473524794) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 16845930564) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3539307) (lf 9597722763) (lf 9597722763)) (node (lf 12550791339) (lf 1008893184392462366) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 9150593980134220103758) (lf 5436465227) (lf 5436465227)) (node (lf 16980517101) (lf 8560081960708442816524) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 1144001175226662917) (lf 12013707411) (lf 12013707411)) (node (lf 11879702673) (lf 927836086473228332) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 1022405085738827788) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 5903651739295679725588) (lf 2056403) (lf 2056403))) (node (node (lf 1812111373) (lf 1026922978548154426) (lf 1812111373) (lf 1812111373)) (node (lf 9224218816401005428890) (lf 9298122879135705120814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1040471) (lf 1022408385615937568) (lf 1040471) (lf 1040471)) (node (lf 1139548161054703836) (lf 8117450182627737239578) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597587) (lf 3309887) (lf 103359462228028) (lf 1597587)) (node (lf 1026913085091496068) (lf 1117018060839911524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028805) (lf 8855446063959214129210) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 16846094424) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 8265060166213724373022) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 8560280119092047478796) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517438318590189256710) (lf 1080958477495304236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 9371864818334892130348) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438467608) (lf 78071970005006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549861) (lf 792714903646765076) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020239933460) (lf 1080976069681348684) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 16980091053) (lf 9372062977818008420398) (lf 16980091053) (lf 16980091053)) (node (lf 53332555800609) (lf 1022424878559035428) (lf 53332555800609) (lf 53332555800609)) (node (lf 3514795) (lf 990879885126254624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3490125) (lf 120959433146436) (lf 581639)) (node (lf 3288670247) (lf 1144046255204073477) (lf 3288670247) (lf 3288670247)) (node (lf 614411) (lf 8265105227498765598796) (lf 614411) (lf 614411)) (node (lf 909355) (lf 6051198665889813790732) (lf 909355) (lf 909355))) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 8486466131094915432478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 8486529217773582450784) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 6493974567954688507918) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825410069) (lf 1080959577006932014) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 9298185928430976794668) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930377) (lf 1022438071625023508) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089207) (lf 5903651740395191353366) (lf 2089207) (lf 2089207))) (node (node (lf 34636696870935) (lf 1080977169192976462) (lf 34636696870935) (lf 34636696870935)) (node (lf 12349472928) (lf 1135020364117164084) (lf 12349472928) (lf 12349472928)) (node (lf 1876069) (lf 1022418282294476848) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 8560081973902582349860) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384583) (lf 3490139) (lf 1384583) (lf 1384583)) (node (lf 12416589993) (lf 8855211861385427648542) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 8855473095452583051340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 84671790792716) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 963857190602063902) (lf 5436219409) (lf 5436219409)) (node (lf 96218744414351) (lf 8855473070163815612446) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691524) (lf 9372026978707803340900) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974931) (lf 101164599672846) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 125353386082356) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 7896044228741662457902) (lf 1515673) (lf 1515673)) (node (lf 6510321741) (lf 1022407285701640218) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933496) (lf 720660606935629850) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87971601793166) (lf 1035945570965700694) (lf 87971601793166) (lf 87971601793166)) (node (lf 13758931139) (lf 1117018059967332404) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 15235219512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 8560081975002093977638) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3309881) (lf 11811815472) (lf 548883)) (node (lf 55528894275619) (lf 1117015860944044039) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 8855364999165921312826) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 1044959921408114758) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 1144001175226843166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302181903) (lf 9150621001731984375886) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 8117414146134136815628) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 783720902088310828) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 1080958476085526572) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 124803965648908) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 8559982885914686996500) (lf 1728691) (lf 1728691))) (node (node (lf 6241345549) (lf 1080966174076698682) (lf 6241345549) (lf 6241345549)) (node (lf 4094124085) (lf 8855446057362144362542) (lf 4094124085) (lf 4094124085)) (node (lf 1040415) (lf 124805307826208) (lf 1040415) (lf 1040415)) (node (lf 2089087) (lf 10335420442) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106501) (lf 3195205) (lf 108864268189756) (lf 106501)) (node (lf 10846892702916925472774) (lf 1144039658604183652) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 8855464078357723643962) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 16846127196) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511141) (lf 9298077834343338311710) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843418129) (lf 9150611998930776129622) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449731119) (lf 6936642382528994508814) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429659287) (lf 1144008872278605868) (lf 14429659287) (lf 14429659287)) (node (lf 31339638579237) (lf 9371873825534146887724) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384969) (lf 15234875406) (lf 14564384969) (lf 14564384969)) (node (lf 8523817079) (lf 8117414150532183326740) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 1144026464464650316) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1008908577555300404) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101296856) (lf 1022435873675477028) (lf 15101296856) (lf 15101296856)) (node (lf 3227913) (lf 107762877497376) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3244369) (lf 127556637229126) (lf 1630343)) (node (lf 3825541157) (lf 1135043453861691397) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 9150548943038434689100) (lf 13893198019) (lf 13893198019)) (node (lf 13355938164704931299370) (lf 666609716033650700) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 7600842271574581174406) (lf 126452897726469) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 9371909846634584522782) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564352197) (lf 8855473106447699329120) (lf 14564352197) (lf 14564352197)) (node (lf 13577312605488510795824) (lf 8117288046444081840142) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 1144009971790233646) (lf 5973155865) (lf 5973155865)) (node (lf 101167016493206) (lf 9371981911925203976236) (lf 101167016493206) (lf 101167016493206)) (node (lf 6241738779) (lf 1022401787874983958) (lf 6241738779) (lf 6241738779)) (node (lf 2039929) (lf 6125039690877872898070) (lf 2039929) (lf 2039929))) (node (node (lf 4228112411) (lf 1135020364721520718) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1080981565829988404) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 124806381568048) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227927) (lf 846766894060372004) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3375461) (lf 1384581) (lf 1384581)) (node (lf 3154485291) (lf 6862972508620426952734) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 9372026965513663807564) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 7231844329804901122060) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 1008893186875850782) (lf 10805715085) (lf 10805715085)) (node (lf 1071953480082833550) (lf 9150666011339979096094) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269451923604) (lf 9372026979807314968678) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 679987) (lf 9529966606) (lf 679987) (lf 679987))) (node (node (lf 102815008776339) (lf 136347495333893) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 7600977388355065577518) (lf 16711622809) (lf 16711622809)) (node (lf 16980386013) (lf 1130506870898262042) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 8117306067439661121562) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6509830175) (lf 1117010364258517078) (lf 6509830175) (lf 6509830175)) (node (lf 125907840344261) (lf 1144040757645852724) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 1022435875286089788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260711) (lf 103365233573926) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 103366441533496) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1144037459110920199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 8412679170193105797178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 124809334456400) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624369291) (lf 3359091) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350157) (lf 8264979101420431556638) (lf 33538393350157) (lf 33538393350157)) (node (lf 130855776895174) (lf 9372026966613175435342) (lf 130855776895174) (lf 130855776895174)) (node (lf 15906480301) (lf 9395748876) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 918828890909671468) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 8855274919476792344620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 972895731106496662) (lf 1044959917515800588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131109) (lf 720657308400746516) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241394709) (lf 1144016568860000314) (lf 6241394709) (lf 6241394709)) (node (lf 8389107771) (lf 9298185929530488422446) (lf 8389107771) (lf 8389107771)) (node (lf 8523472927) (lf 10738229280) (lf 8523472927) (lf 8523472927)) (node (lf 140204511772910) (lf 120956614574106) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1155205) (lf 3162439) (lf 127555966140476) (lf 1155205)) (node (lf 15503532199) (lf 1117019159478976517) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 9372026955618059157562) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 5903597691702104670220) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915460010125) (lf 8412643126002923978782) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 9298194958719975735382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194287) (lf 5682272792713718054926) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429708439) (lf 927837189676056622) (lf 14429708439) (lf 14429708439)) (node (lf 31339638464533) (lf 8855401020266358947884) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930391) (lf 1022405086275698708) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 9932619796) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 963883579015348302) (lf 2214846491) (lf 2214846491)) (node (lf 12685090993) (lf 1144016568389681204) (lf 12685090993) (lf 12685090993)) (node (lf 15101264032) (lf 16845668388) (lf 15101264032) (lf 15101264032)) (node (lf 3195149) (lf 118757993938976) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335889) (lf 3211609) (lf 120960775323736) (lf 335889)) (node (lf 7046897705) (lf 1144050653250650119) (lf 7046897705) (lf 7046897705)) (node (lf 51132458688581) (lf 8855446073854818779212) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941707) (lf 5903633720499123699724) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 783713199668314117) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 9150593953745941037086) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443482329) (lf 9150666047623862812768) (lf 16443482329) (lf 16443482329)) (node (lf 132507124990128) (lf 90169483231246) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14563877015) (lf 112155286732805) (lf 14563877015) (lf 14563877015)) (node (lf 135252279607446) (lf 9372062976718496792620) (lf 135252279607446) (lf 135252279607446)) (node (lf 1810525) (lf 1022425977131155478) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 87970996813846) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228112399) (lf 1144027564110495822) (lf 4228112399) (lf 4228112399)) (node (lf 8338874188302428700867) (lf 1026943867054456884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 15235153968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473693) (lf 11006361636) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646737) (lf 3539301) (lf 1646737) (lf 1646737)) (node (lf 3959808043) (lf 8264925058224903012382) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472097464516) (lf 8412679181188222074958) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194605) (lf 6936714439023520940044) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 1035914782559158277) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 9372062969021915398174) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106587207) (lf 9372063014101892137072) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007267) (lf 108861181181966) (lf 2007267) (lf 2007267))) (node (node (lf 102265185853586) (lf 139646903238708) (lf 102265185853586) (lf 102265185853586)) (node (lf 11584834534455803985946) (lf 7896134300734210031662) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 794711) (lf 124804905173018) (lf 794711) (lf 794711)) (node (lf 2072701) (lf 96767358402586) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954577) (lf 1135024762768031830) (lf 123705863954577) (lf 123705863954577)) (node (lf 56630151028807) (lf 1135043453861691444) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 15235252284) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 8560118009296671146032) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3162431) (lf 118759604551736) (lf 1204363)) (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 9298122885732774887482) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 2056272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167489035) (lf 3375481) (lf 5167489035) (lf 5167489035)) (node (lf 90673421184014633310388236) (lf 9297996769550045495326) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130855776862350) (lf 8412724221582542372950) (lf 130855776862350) (lf 130855776862350)) (node (lf 8523751535) (lf 107761535320076) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268876947) (lf 1026915279751708677) (lf 10268876947) (lf 10268876947)) (node (lf 3557187603) (lf 7600977387255553949740) (lf 3557187603) (lf 3557187603)) (node (lf 1108003719927611542) (lf 1022401787338113038) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564533) (lf 7231862348601457147924) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093812749) (lf 1026932871938015237) (lf 4093812749) (lf 4093812749)) (node (lf 8389107757) (lf 9371981913024715604014) (lf 8389107757) (lf 8389107757)) (node (lf 6510321697) (lf 1022413883442593828) (lf 6510321697) (lf 6510321697)) (node (lf 3162371) (lf 792721500716531744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3342663) (lf 14764703806) (lf 1105927)) (node (lf 15503581351) (lf 1135033558861054054) (lf 15503581351) (lf 15503581351)) (node (lf 5302231115) (lf 8412643151291691417676) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 8117206980551277395980) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 6936768500368374268044) (lf 9298086841542593069086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 680003) (lf 9372026971011221946454) (lf 680003) (lf 680003)) (node (lf 17114718415) (lf 5903651735997144842254) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797335) (lf 1008901982968873006) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 8412724198492798189612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950553) (lf 1130511268542185492) (lf 16711950553) (lf 16711950553)) (node (lf 16712130775) (lf 9932767252) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636831121423) (lf 1026933973664432206) (lf 34636831121423) (lf 34636831121423)) (node (lf 103366442483872) (lf 1144026463994478644) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876195) (lf 124805710479398) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 6789194542823244169252) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 7600833264370896437278) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 6936669403027247153164) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 927828389891653637) (lf 3288473613) (lf 3288473613)) (node (lf 91277957880799342247591950) (lf 8855464062964560855070) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16443449493) (lf 9372063005305799114848) (lf 16443449493) (lf 16443449493)) (node (lf 958563) (lf 792711605111881742) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 123154228576308) (lf 12416458905) (lf 12416458905)) (node (lf 66524279119897) (lf 1008901980485484590) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369933) (lf 1044959918186889238) (lf 8389369933) (lf 8389369933)) (node (lf 136905775325369) (lf 10066984982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421577519247) (lf 1008923973335646294) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953832472922519257092) (lf 1135030259721961524) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8707908163813707907236) (lf 124806918438968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 118758262374436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7379454317793767374980) (lf 3342697) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 9297942726354516951070) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 9298122896727891165262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 90169349013516) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422740499) (lf 1116979577059786757) (lf 3422740499) (lf 3422740499)) (node (lf 11216124826914660876304) (lf 9150368781461153497132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 65426915254343) (lf 1022399588180606988) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023651) (lf 127552879132686) (lf 2023651) (lf 2023651))) (node (node (lf 2214813717) (lf 927843786745823290) (lf 2214813717) (lf 2214813717)) (node (lf 103916399583387) (lf 8265105211006091182126) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523620439) (lf 1022438072027676698) (lf 8523620439) (lf 8523620439)) (node (lf 1711436585126035516) (lf 7969840201240773361690) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1008894837821472912) (lf 1144031961552699399) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217821735768226848774) (lf 7896125300132025040954) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 127558583386174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178801) (lf 103365904662576) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p32659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c24d918d0ec6464c8ca91979c3e384c2458d30a32b1c1c025804f0dfa146c4db8e270a02384a8c9c04b1ac545f68be87ce8f8b22ac3e251919626463e1c88b1c8f83200443587c0a31b013402586fd0e120d528c5c0f9024d461e8c391898aee15e42bd8c80a30f461c64585851951461e2c3858b18e946165a38ce0a307012c0268358a3031c7c44cc8a511321bc28bfc89d10b11ee645487b8a2fb22743ef5173a2d645be64e8585198945ae2c3916a97630da43b447b791561eda5a3c587194d2c360b08a2d81e601fa502c395072224424e0c6f50dfa0da43b3436f8cba0dbc31386d086df0dbc4c4c65d12cf18c4368436f940a0dbc4e08989145a1dd46fc831512cd262632e86d692cf259c1b689870722258a4b3c9890722259a502c36f13821bf437a87670c622812516ca2b145a45a2502cdf9176228141c68391161a2d1a5d8c65d0eea45f436b4b0d8cba0c3c36b4a05872e2fa21b7c9c10dfa1dd437a8a050c4e37e41b787691bd205840ae8d4d066a2fa45d883c9072a0c3c5864a058dfa1bd43b281630ecd270637e86f506d21da450289c102c2366a4e0ca050dea1bf41b487670c6218cc8b78d9b0cce197436b8e1f22e603cc03f90b70092384c24d8d3109162702502c36922de28148bf86fd0dea1da429f85310b0e327a8bfc5a51c3d28c62a28768940b1bf437a83690ed215143b9916f0dea1bf41b487670c6228c4517865d22d21b5a501ca03140a01fa8bec989130e45a23f2c7e50f5945ee29587b180be1ec442d5175a2ea1eba8bcc429029a16ac29584b922ef21648bac89d109d45ce70f8667007a00dc23d8e071a36117c4d047e7913a1f9a8b8ca2f146201fa8b7c6fd0cba1bd431386d3076e1d9a8b6c16300fd05e6298851882ef05e400f8176a2d7162c63f5169862a0c4c03f516786b20d440858155027113c6126821689d313a437c84f0a2cb0f541e784e68f2f1dcc3a186b90f2d43863b890e0a287450c3cb516382da158485551619056207243ec89310f9457e18c8710917722ec409915d8f261ba41b9515ba13622b28acc6cd05e60baa8abc0ed019545561439104a2a70a1c83bc775074641da3c4c6870f1145462248476a29f10dc03f514d8f62017a405c89d1015452e132863c901f21ac40751498a5a44c28a3c5f50c754516096807ea2871c0c1c051418ade1e2a89fc6b70dad1e2e1d1878a910b221432747958d661e523c5c7750e521e2a457c7450f291e963d288aea27b1294367513b864a43ba3d4c7a9115a1dea89cc775050e0e1289bd10d0cd944d6063849ca2670fc423b51318986146242fc8bd10bd44be03b807b03fd44b6206905ca0d71dd4835512b851a05c488250618eea4182894c4c5098e00aa1c4c7750711449e09b81e495ff1dd457f51258eea1e72891c74d026e0d6228ec1370a2f14743808516a2431144227802aa23f1de4876911d8e6a1a943c945ed8b7a17b288dc5c10d7610343a485fea1831124860511984be09642ee48678d0e219a88bc5c10b8a0902433c7750746219a88ac6eb11031ea4440864ea2271e04888c64f115a22f444048678e521e223d3c7a710cd21864588860a21f0a0483c510d889a112c015510b804e05d2884c6030bd5441e2e185c5005544163ba83250711440e45a884591262112880c5710d261e3287fc677094a10fc0528466a1fb1b3487dc8af11622232860c697218143e634f8792a1ef1a3c33650f59f523cdc0c98e96a1e7031c878c28705d943be3a6813706a543b686e88baa1d71c3c28f487b914a21ea874c26f05ea0b72441c8830c9d439e327886511262212872c6610cba0e02871c30f058143862b787290f0d437e42f90dd917a22b23fec8930ff9436e06880cf003e01cc09c480d86c6017c40687b191121ec286cc3290e22043c1a950d7879e1042172c04d0be20b9412050d5807609641018226815b00dc15980aca1a704240838710a1a31d3409c50cf80720ca4090505d8e964172866c42d08523eca865c5c10bee19b2864c04f07a6112420750c7809a09f413f8240a18b363420e8d8e851f082414750c3885e11da860c775050219b27cdc25504a23e6a85fc04d04ba01fa85ec105024142ee1298360a17304140ad8120a16f013c219807ea16b3eec3648fb4a1670adc85750b1a15e02bc34b82c0a15f00dc05647e591561f9241bc8a9106d42b63b9873b0d821e5a855c37921531bbc2aa50a781e202ba852c7710d1a1c9c3c4436d86da428e1b7807ea1430da41e1509f8fee210c838864d08d1427636184a0a13722f44095099864e0d941188350a12f07cc09681e8a12b04dc0f550938eea0a041d08384a0ff1dc4394907ea0e31a0c83850918af633ba847c729211d41a62dd871f0cfa41a2847c3250eea0e8c3c48659070142363b886950e520e9c3c4508b826e1462844c5bf0bb5421e3e7889d0f7942163a68710a1070c9438850818ee21e2a83fc6950f1141f62df83f10bc541ee38e868107361dea83cc77520ef0c941c050758e4a1da2839c8bf102b22c440a5071814a0a8a837c31b06e541b63b88788a0d70c941438380a0d308542e85067886e18f2832c6010ead418e3dc88a9109541861928382910722c4441479b8ee61e6a82fc8bd117541762e086bd047e17fa57fc7470f3918de13b827315fd18d631a807d0c6d) (ReplayFast.packedGroup 6 0x1fc643587f08f4322ac3d0481f915620ba3cfc8a90f3d1fae454881e8f6b22a43f546f191361bc23d9c8970de1193e443864e80bf1ed402f47ad8f66017a3d5c7ad00bd1e8e3d5805e80231e8c00847a18f420042884c69d0b7a44222e6c5bb0b99173e2dd85ce8ba316ec2e851ff809e47fa8fdc04923f547be34591eea3cf170c8f351cd8ee647328abc04922ad484634491a8a3871a248e1436f8ee20dba3c4c7710f111e563b98794915f1dcc45750d180964342172c25b05c902b607880aca23316fc88c50d7809e435a879c6c321e544063b89100a17300e485c50bd807242f2907c0892165090602682408827013c2094417809e105a208c04f0821103e027840e8f331dcc3cc479d8ee61e72112c03b044902c601b80b0815f00dc057420b8b8a082a1ebc5c307ad048601c8120819b012406640d1809203422ffc5c10bfd04e60258138819f012406740c980920322065c049019502ce01b80b28bbb16fc2ee45e18b7e17822fec5c10bf917ee2e085fa844700ec111422b807608aa113c03b044d08a601d822887e700f41f943818eea0e021c1c77507050e163ba8384870f1dd41c345df8b7e177a2f1c5bf0bc51e363b8878c8f0f1dc43c345db8d0a176a88bc04d222d0a4e14b82931cfd1e7e3cf8010a41b0324048920b812619b2904c4130b860f5438852078cca0a341458711240b1324265802aa40719943318099220d480635285eaa3ff0f4c20851fd8dee1bfc3b251fb8126032a8fcc67d042a0a728fbc325224547d62bd858f15b147ce0278516a3e317143328227058528c63928a30a3df0c448d451ed8e6a1cdc65b4ff19dde0b547f851eb8e7e1c948f4c5310ed13e9e35686a51739270626184ec8edf1c944e0476d8eda1bcc3b74f359d2a3cd40c98fa6a3cf10c421a83d6a3cb05fc0c98e62a3c7055c0aa8768a3bf1ad48ebc4490939473e8c18025021609041ac51c98e8218cc1b587669cdb39b478b81a11f4d46c600d801d02e944fe39285430ec9259e35a8966903b207441591b080c3018443ac309227d01861b78875239e00f42ed91db239a0184498896312aa25dc33c871b236f09dc86351b38e82466a863c3ad23ad01861b78875239e476c030836905220ea48e44061806e00ec03091b3121d01868e691cf006e018400c803b00de01c48db91df075a0eac49789090e820da418782c3232e469c330866b218e07e41ab813703ba104c8f0c4a1230d477e8e68037007601bc4898997061e0b0c3a083690762469c86383c711ba0d5c0fc8137130615fc4c051dd83f20f1a8edc03700760e2c8ec8a0512aa0e6c48951d9861e0b228ebc6ad1175471601c803d238946de8e791b70e3a00f42ed890f1226248483786790f51473e030806f002e473a8eac5bb10de200c2e6833d0c020d6c3b351d38e3619e43bd518d8b8246328e8c30f05020b0a8e7c741064a466c120861d2329473639d8794a397201c3fcc8930ff1472601c803b238f3f447998337202d471629f84e8a38700dc01e8480a383061c6b2506f84ee41ba8dfcf1d030e39d28c6c61d0e7a46328ded1a7045a0bcc16e51bb9e3a46e673a81871ed946d610a8fd0a3531ad436b51a78c3a437635886d2a05308547e448bb8ef6437445d5025a04a40a2424c893109140962e49024a15b204c73581871ec9204e0bf81931cbd1ea63d4881290eb465430e8a3f0c0200f42ed8a2b236a1adc8d3892d061242b452c91a912ea1a9439a867d0b761c7c2e6886f10e621d445e88a51126204c43c87f7100e17ac11682eb04da0a1c4ca831b071a46e28dac97506d21d044a5806f00c2465430e8017048246d4300803d0bb628ac2dd871f06a20c64192899504ee46dc496867d071a1734437887310ea22f4452889310261fdc40391b986f20a8c0c38340a36f00dc01d91b2a36b00f42ed8a2b006e00ec4ba8215125a46ce18791a3058546c6463911ca35f0c248cb51ad867a46ae43a8893100d46a610a8974a34f00dc01d830304fa0b0a8d2c873114a1fda8d1c6610dad468610a8da2a33f09146e1519b86d20d428cbc369078d46563928626a31b1ac42fe51758d6e0c24369462786d21d043b345db8b7e1c8c31385daa14f162c48c4db78a62145268dc89310e90dbe1b78039006e00f43b987070cce1bd423d89c11a3626bc4cec57b1339346e01b803d1311270629f84ec9313387c703845f1a35216635285e88f5f12dc0f8885111121f8229dc89d0f5e017a294c4b7082b45d402f436f882a1bd437e8989138218cc32e86d706de46348ca861d0b8e1b143a78e1f1b36039429487631bd2052c18a807f0a76055c0ae8d631a9a010c01888591c261074187822b1b6e093c40647e580be1f9410b50a390e622944594859882600a418487090dfa09041aa45299c3e1bd437e91951b3603943a78e27085205342d584b7109e227442c852a882b1bd437e8989138218cc32e86d7231a465430e86c50e9e120c70f8d9b01ca466c3b48e27029a16ac2948415232e03b485145299c3e389c21484830e0e1bf4279852910b2227442784b9214e465c28d80ed233b055403f50a788a6104486b80231c0e117c8538d1aa337387c8cd853b00fe03b42468d30a337387c24184150912384a8ccc50d03d146565868a2d0ed1464e42a87cb91521f2a516c15f1459463632e86670092)) (q (ReplayFast.packedGroup 6 0x4d6e34885dca6b317bc24a8410a6af1964335847ca6ab009401081d902e54d4e3db881f014e0f9414885c704554cce21b868926654d463b19343093f1a1431d44998932127a9a7c0790a954d36039854a801b0494006822ea6971bcc38084eaa693194432f847ca68f1a5c95a534582c2152a1f0c60307c14d0e3b1863ca1fb19cc87e5341884214ea99fc7470f3143ae3a6813721d6448a99ec74b0d7a08fc2fe43578cae19ac160434f86ae1c0c1a7533b84d610e43b1863ea673152c392873d0e214cde26784db0e214cd6088808906fa05ea378c87d0de14cce2e983f2a6630444388532f8bae18fa996c349068a1c42995c34b0e214ca604480aea64f02540ba5325865200aa985d30b0f794c8e04380e90195457682f909b22b94c86990887f1032230c8ae53218dca1bb498fc793263b41cc1b9531b84c2089a87ed0fd0ef14c663a08350a62f06e409f930d01fa1ef43e78126a29f00f48a74529885216ac07285289a7f00c401a8d3ea62b21ac3ab53138f66227a988d0a30b954c3e06c80d71f3d4c3604280b89d8f039406d8ec6a00b10a42119004a6171f3c09253098e9617fa983c6ad04ee22ea982c4291c314c0e9028518a6031c3c28c50e9885e43a2158c2b104494bfe6a483391b654bf6658857b193d4bee01e803708f54be61cf92f78d021dfa97ac775064a42120d6c0a50359473e8e782eca5e703bc05952f181d6033a977c6bb047a17fa976c6bb0cd94bae0448174a5d3023c0ba52e7838a3b2a19fc805067d4b96128914ca5c70e8c83052e18e2a1df2967c325259e2bfa96fc6610f394b761438388a5b7110423452d98d5a2e3a96bc23f06b14b5633f877ea5a7042c09c52d1917a09040108174a59f19841c452cd8d2a41b2965c69525930e9c83652c78746196483c52c58d761d2420685faa58710e431f52c1842a1c7c2e652bf872241ba959c74125654a4e1d0928491470e8c94988a320d94af61b487210ed14aee3988898a5730c9c12052b784fa0bb295ac27d0cd92c8e33f8b22a5671c945d852b186fa1c42957d1210cd943963cc879b0e064392956c44924f71aec93d52a58e3a1a0495252ab8e761e625ccc6ad17314aa618083c4a4d71c7493552a78d020e7c14e4b238d022c8a952c39b0f01450e3579142a5470a341c252a18c0217f294fc39d253b1c743be529b8f6622b294cc66b058930d6077847a97e74a645f9838f18694a661ce839717654a5e03a807903fd4a5630085dc9147194432c88a2a5271bcc37d90e50f392d46949839d07322d42949cbf3073e2c3a948c07707e54a3e26184eaa51b05a41ba42b9857219b23d5c7c50f554a2e34885e2a5130c6c1bc52878d8619b2942c28107014a0e1398378a50319e438d877881a30244068527f85160a34894527d811642ba93dc40d092d486e30b921aa4f320ac42752778a421d52876d0ed0ef549d61038222a4e70f3c20752318ae248c2938c4c309cd49be0d88f5ca4db042c868526b873a1e02414c3df1052017a934c68d0e4e1e1a933c7170b954996428889e87df1a3c1f79088a4c70a1c17852398d1a48e2930c08f0191497e39091e508721da292ec7250a861da292dc7a51141496621f9112a4af15b42d7525583fa0db2929c26b0c71494638b86050ead493e2b784eaa49b20043d6524b82b60482924c2870701491e04780d0a4371a3c90d52458b7e0fc42769243a1a60482920c7ad10020bf291fc56d0b7148f609487cb0f4548ee3959088a4731c9c84452378ada0fc4261852d0e56139a91ac44922671a3c2b69132a4671a3c89952318d261e1a917c08f019548b62248496a4571cec3ce5229860e0c1403f52278d8222ba912c6c10f35488e18d837aa443159490fc67f0ef14876347872b24370fc484452198746429290bc68d21c148568ad8376a4271a4c836520d8d7e22ba900c6930ae61e1a889c277072e444a8f8ced103763af28f2c7210ecd47661348638a3ab0c34185807ea3a31eb440082fea39f03ac03f519b8cf21e028c5c2690c7945e639d91678d7e1e728b1c0ed019d450e137887e8933197c24c50e9879e104a86dc79f0f4542c638f91d4a11701249064a2d8b7e47c245ec329239d22c622091629157460c8b348a9806e42c2452c0e522f1228e3b99142913b16f4900489b8e9a422a44bc19723c9204e0ca88129127010c8c548598b7a2162448c68b23b1222634591d0910f099c5164885864a466a278c03309e121e635190e890e3012c86d45cb8b76172a2f4c5bd0bd108660198218842f00cc10b43e1806a0f821efc03507bd0f8e01a83e2814f00bc0534129808604a2093c043024d04ae021812a824b010c092411d8062047205bc041016d02e602080b88177010405d422f808a08ba1f2c03507c9086e019821a87fb011c1fe43fb808e0fea1ffc04707fd17ae2de85ea8feb22c43fa486d916221c23d9c8bd0f65214645e88788fdf22243f747e991121fa23dfc8890f7d20f644488509077222441e4011913a0042418c89d10611fb644e87ec8f9f22743e747c7913a1f1a415c89d1075202641588088ff720ac3fd484790da211a3ecc86d0fb121fe449888490e7224c448486b914a228a402c8a5100920d64528872905320a441a485d905221fa429c82910b920fe4148852905f20a441f482790d6209a400c86b1001) (ReplayFast.packedGroup 6 0xa42048240854b01e403d85f50c790a6e14d864505494cbe21b932e8bab175486a54598f5a0d864078360a8af00cc0a18043085a4b92a2ac24f06c1514e13582630bb9514626185310e4a13b29f9c83b229a00141fd4e4381c64fca170c09105c20332409c8131c86060c725544f8a02357aa26c08f220d4c5e06b9316a89735ec2d58d769bb71994a254da79b4e36846ed83391a7534a606b8d28a5931a5437b92c8a8970b1c5f882c4a8931b246c754478e161bdc1ec84eca88b04f407c8124a33f180c6344be78b7e17045f1cbe317ce181c5f24d9d9b3a467c6d9544381d2021c064531b807600dc1634bf18b7e171498d4bed97e22fb26d3cda71a7a0ccc69c4da7866a0cdc6d14d9d84a2092c6ce47e5806a00cc6d3420184021f92a20d441032a060c69954419a7a05fc6b6543f81ba0394687543d8036018c057543b9c3216ac71154399dea0b02a1bc0870199370e42784b29b7336e46e982471b8536e612a824b1b7150d62d285a31c2950ce6a285ab1a8550c63e88126a85f363c0bf8d76a85b21fc40c8378a8571b246e85429827e05146ad93f91a89509e6a7854d1ab950960a184fd2847049ca10d1930a4d2fc63018bf0a83f03548a6541d90b614aaa0dd0bd00ca1ec29fcc15127f150663dc80b69deb16fc2e28ef4a82f378c3a98e20999f3324663860b199d332630286071991200e84d8802a82b007c0575413827e049aa08c0470086355aa07c0af281b007c090540b9c6238943a98de6a81310e431d45a9817e12722d3c5a70b5616a471045a79c2e169c70a540786f219342aa54058b7e1714132822686230c4436b54039c4a38742d58d988f6300e43d853fd8b7e170403480670c7120761d6881d20dd4fee7148d95030a065c4088d811a92019485e53f7a7ee34540c98d46a7ef065c0cd8cfc902338a40c28810a7e714ec9fa524da49a0be2904d0d505d5451e2c88ab49df7165c63a4ef584c6089a4b9c78f230d259618186d290bb096c12048119b0238a40cb819b1a92345c3d8c1050112441a3afc07b00f218e2309c69f0e5e1e4a289c5870af63052288c433228d014602180511d7913963d88526869b49e425940558f5a203c85d40538ca219641764051808e011477b8edd069a17d42fb85f909ca01443b2875f0ecd01466978d31008a3b740238ef7069a17e427285f50a22014477d834b046e4cdc84485e10d224fba028c5110b8e011476e83471dce011c77b834d0bea3bfc2f2805100aa014c3a9861310ba20441b14511808a3b741a38ee71a5e34c40238ef7069a17e427293670bea3bfc86a8ed70a223bec3a9897327e60cdc0908eb48a23011476e90d51dae34bc69880471dee0d342fc84e50bea3bfc1a58711266e134428844e5808e3bdc0228edd069a17d477f85f91a6234bc37d872b068e43547738ed709ca3bec99b84df0a233bd42898eb4869b011476e80471dee012c6988d2f069a0d2c1a38ee712ca143428891eb1df61cac86a93f71dae139477f49659dce011476e80471dee43a477a92090e4a1cac86a8ed727ee3bfc27285c91df6259426f93faa7ef097c9fe5209808e3bdc8748ee7008a3b74698920900fa10c4219925d1df64fdca00d0d527de4ffe3489088a7ef3bfc77a8ed70bc24fda9fec4330c751396395872527ee1d4c77a897309ca4fee19b8eb4a7f3040c090514784be451a9fbc7530b9228a2289c3370b922592288c5110a261c429fac7df03e14cae868932aa7e705440aa93f19d6a0cdc77353ef8406088a900c72924014fb6192874b06a54fae195828b07014fa60ac8120a7cf178c132908896df12b42538b6ea7cb1a5c16353e382ba42f29b9c71726e54f86077847ca7bf03ac93053dd809601240f553db8db20ef43b653d983f24f5e29685b6a7ab130c97a53d38d62187436853d189da11c427553cfa49613b29e6c74106a54f2e39487888db745a436cc6db0ca21b629e4c6890da12bfe3598afea78f054c09c50dfa1be15529e2c77924b61d529e1c167259d4f063a28798a77f17a43aa83f50a4214529dec6bf0f354eee42888aca77322d443986caa76f1afc89253b5881a1d2428a53b38e82420a9d8c60b0ea94ebe394906ca75b02241c253ab87b2172a9d4c61d0c4d420e3ba9082a0fb1cac83e53a785020e8483c53a584820d429d1c40d0a394e862b9878ca73f1d5493285e8a73b1d5c435888ea7371a1c87053998c2a1ac436853978e8e1e529cac6b3115d4e4e44087f283ef07dc2db539189ce13a438084c7271f492c3b444c58e0213143b2938d886e0fca9c5c6170ed54e261398372a70f180417986cca70b0fc42ed53838e961c429c0c72921014dfe0fc85b495f72bec9bd937d873a0e5c5ad537b8ce64de29b5d36b11852bee3398afb07164de62b1877e95f7158c339877f253e0e7c57d5315a62a23029bbc60b0b9a4dc43ab53758986152a9b9c60b0b954dc643688a0a6df417c3c94afba21e2bea44ac7fb11294db630185caa6d721cc36653698e3a0e443bd52ed87e213ba848d091199d043e086810f0ebb1d843ae8710a193104c20790c925d91d7e3b1875f068e17f29b3c10f021a1c429b2c08701d242bc057932301924d1e22486c3268d4d8e41787c2a6c30a1411d935f8d7a0baa9aec0f902391206328865f08f511e6240865708f111b623a846d0cd9))) (q (q (ReplayFast.packedGroup 6 0x19fc3579258ab0f1abc43f5585809a013c2ff55838cd60b0a3f7c22f0fde1f42aa4c69d2a91560603e8240aaff1104233557d840609022f5c69d0c0e1cc42f553c3a7861552abdc6070e621d5aabcc68f0bbd55862de9560aaef1294a655575817a03d2ab9c7310bd145160f381e5017a4512ab8c5bd0d4e21fa9d1c52127450fa601483e92a4155be2aa864d06ed546e99e951b20b9501e42f909b280d55b64279478aad74cc40bd55698cee085430593770b9a1ba48d65567904e1f4aab2c4a50d95558e2aa86491131558639c8898aabf1ff443982dd0d9a4a8611692a0aabb1afc8eb555b8cae19ac1635559807600dc15f55538046554aaabc4350b615556224847caaa7009c0be55518dda21faaa7c0a50d060a82797cf2f1d1e064c7d1554d8d0621faaa5c19f03423e8a89ec6a12279552630386ccaa8f182c67853778ce24ddaaa2c4410aa9550ea3880aeaa830e94887553f81e202caa9ec6512a77197c23b510b87b24dca7bcc6a30d993cd6011910a9e57017c41f84b29cdb3cd4736819703363932745cf2b1ef2061c7455539809e102c015553784ba0902873d0e70aa948be17582e90d8648baa9ac157027154ce11f935ea5af1d2c96b55318c0e3392a97c04b009207a2a96cc970b0a32fa9c9c0a52725455e175915705e154ae19594fb071154a611c82e8aa4f4f9c31e9088aa4b4464120526584820d3a833c7310d3a181c2f592650ead17762ee90670bc50abe34882af0bba178c21b918aaa47031c0f355218bc64f9c11151358d8644d2a8fc4410c9e21fc8b088651161547604480b0aa3709ac219863eaa330c3c34586d6aa2f3f5c14c8e9682ab055409c5515847e1d2c99e83510c02544e1ad8756a70f1af417593870bf9544630086ccaa1f02fc24c550d820604e2a85c60105e61b62a84c6790e361732105c23d0415541e3458281058154163059315a62a184a9b5c69f0ce2184c305936aaa0709bc8fc55018cf616ec10a826f073222043f99070a2b31af499e823f0c024562a76c8ad0c8e53b28ded1bd231953fe82e933d29fb10cc20754fb804200940ba54f98ca21bcc3ce50a9888221fc34d879c86f71ab413b83ad10fe206443290a906f54e4e17a826f27260a829ced39d0d994eb605283991ced022e058808b275953de1cd826f05ea41eca7ad1f929e71fec45c50eda1da1e4aa71d36922b64afa946c31b071e4a32a6ec1f907894e2618d838d27114fd61ad83c0a673170499c52458e5649129f9c1bf27e920a620d8828899f011c9f944c5899e1312294c14d0a51481e3ba9206a9b710a4a6e530b838a4c2a9c1d117270528b63298a2ca93f10b4a6d546f81b6527aa36c0db28d950a606d946e814f036c0535419829a50a29a8c43926a14d0e1359342a5530e8495452518e6249429ccc43329c5175e13285d6a65f099499753738ce24dca6edc6531bb54d662199358a61f1a149cc52ef8e964bba158c2610561486e06d930e9d8f039c7634b238ce62c8a44ec7232435224e39a889c910b04f444948598e6a21623ffc74111090bf606c82fd28321ffaa72c0e929c9518e043946280a30104028543781d250da9d0c693274149ce217927286df19541b750d7885e435aa78c6c3018e0bc2a77d16111721df2a76d09b06e519063208645263d45b6133916ca9d709a431f54e98852039c3d154e78e561782a72c08726461b0c064520b8e461772170c0ed019a0b8490554e38bea1042a70c48d03a602eaa6fc6570939175e2eb8226a9bb168424684b2a9b7053c3a9852aa9b303c4a5a54d781da4982a6ad06309650b9601082e528e1534e330866b09411f263e4811ca9a3194433082c0a99f025c04a866ca99b1ad422486890cd9119633f84410abe1192a65c43f08c9532687d86cea4631c8491854c78df21c043b454c5a98a2b3c2c28ac0a98b16242c68c80a7eb035c9fa534da17a13a2985d46b01fa4c2a177c07726990ba6177866105d1530e2de869d110153065ca905d19a952fe30e876ca95b52b423b54b1864a52c29b6c67126d952f6075922ea9771bec1a954b9871e0dd2a5bc0ef296b022485754b38d1209a48a78476a9630da41a954af8ce64da2a56c697215e11e2a55c40f28e6104a998c113266141f6347907ca953041c87754a7855619b2a46c3cd291952963e88128a94700d4211914ca94310c403f549f810a51b2664ccc9212120be417805ea8ab0cdca2a42c98fa2049215fc2bf0cb20b22a4ec16128bd4e0e012824106524e0aa4dc1db26c945f68be81f0a93310cc20954978e56089aa4ac22327fe089aa49c471015d524607780aea91f03bc857548d883a0fea1b1c14104ae04941b1948b901e1f4aa44c1d925a5521e04180d5017152169b38138a90710c42075481810e03a4057547f84ca42da486c4b3109e212c41887b907be002c05c4909921a242403f5341808e4d02a3ec015003a01faa3dc013003601faa3cc41d091212ca1e8c3d107e551de090872521a520a602383cd105151d6135863aa8e71aec2fe547181160234336546f891a070405c53ef84b24fbaa36c48b017151ae0e2930ca8d307749b240a78106117c05343118d160c42a33c56f270151960ab92d2a8c703a485754618986147aa2fc03701de01fa41cc41b079a0fec1ef881f1071517638a877a892b124c24a866ca8b7) (ReplayFast.packedGroup 6 0x1a8c5be56a78c0e180c67456a58a7e41d2b51c53725795a8635f8496ad3f125cb4ec43108255a6e1ec84e6ad33490412982550ead5a56328879ca1d7042c0bec08f02f930961f88478953305ac2b181771f2d08c661282310b1e2a62619c7410ed508c61188c25a67e30ca60cc3690e821da2606c12d06ce0d4a118c2310b0e30624c6c3a70f11262e29892bc846308c49e08c328463162c60693bd186604dc4c5898d046243ac891840706520c9c6124231a77a30cc09b874d13162634b4a825d046243bc38783290a3e101c612c02b018607a40fc857b18495a564c6898b2be604dc3a682410042009419394610e9a04dc1a9898d13161004b4a81e9017e0d9c03f56958e9a04dc1a9815f00fe03ac0bd81eaabe704dc3a686c3018e42540f495f32d2a08e411996972606147428c809508021c3c176888706a55a5e0b0807f08621262b4ad0eb224653c42038289264957ce06386c301e657ca265c4cb02f55a4e9a484d5090105e626181788fdb0084012817a84030914100400d8f9e1fb40065691810602dab47c2b329b15a363908786ad17110434180a508ce108c96d568982b242f23d5c14901f61eaa84fc0a50d06427ab43c01f00e60482b11d2a507360854b1188b2a50f0a1c9435685aa12428c9405683884a10a423256819032206c42287d92cff159c0b685590b4a06a296dc56125b559f6a11800309c959ee34486d6acf3110443f55db8cfa576ab04c5bf2c11552e0c9954a87d31a3c1f4552b851654aaa6dc0db29b5538606d94e08bdb1cd42f656778d1256aaacbc6652b2d082e193820aa58319f4960534388724d0a95ec741257959d685b807f00921262b39c0750c7d1566220855908cd46b633e92c1042a46b230ac6152439442e68d910aa6e319f430292c126e24942b38d5c101da07a23a1c38f07262c4a35cc7430d71218e4318869113245843258378a9971a34ad144a38946532a74ac0a51d2959be35084a70d9559b6575860715e14c4e2dd931327610dce13b8372a27b19d489e56438e92590ab35d0a30ef159a61e783f2a7ff1cac9ff49658d161adc4b25065a0ca4b12b33c69f0d954eae30093aaaccb1cac90e83f10c0249dc27352af8d6a4abaa11c1432845598e17a8b96a97305b4a5c56618406175aac4c67f2b11597e187868b2351597632f847eacb709cc33b887eacb312ac25784e4a7631c5c9d84c3f894e12b461f4bb9895a2ee295ac771256954ee3448439086a54ec9e4535184d64d42b2bc52d0b5d59561c9838f161d594e06383010d864adab28c1f92a45593e18491dc860709f435b830305d559361fa8858ac9714643a490d6ac93130c29685170a321bcc3a490d709d91eae3d5811cac8f130c29693b4ac8b05b4aa2c5612a89558e0b69562ac87103428f56418d6a4f22b1fcf331e3a060c0cc8f112652394ab1ec38f151958ee1c78b60ac731a2443a44058e92101428a5637831a39d2b1ac68b10e958ce30f87490d6210142fd54dd86125372b18c69f0d562aeab17c7550a4216c2b16c66905d958ae3038858ac530e64b13c26f05ea553ab12c64121d94ad636192b4853f09bc17a829ea2b70dcc8ad8780ab5f1ac4ad7478d8d2a1e32b11c80506794bee34492faac4354e42ff561f8ce61de2b0ec073062d586e20383d6ac330a54754561782be07fab0ac03d006e11fa19fc33f1165544e4359512abd757ac3095613804a05ca9c3c285270d56be34295aeaa9b10fcaa656118c0e17a2b07c30f24215836a67817aaaa30e4c13986772aa1582e8398612ac13170431a8e30a34b19c417a92c1234a47e2ac9c74b2b25581e0449490ac0b0d6c1e35603875a184a8d5c215258246ac1a0560187621e4a401c31b04e608541bc8803068157fe1c78393161557f618d872f263f0eb43568277263d57ee2e6832f0ead57e641e84b2abef19dc33a8b20abeb031c36195f3a26a57c633582ecabdf0de484d886eabdb0c6c5f055eb917e20549c455e98d5e10fc44055878886561aaf3c30f0789579606381e8abc7198416250898d0a4222af0c68b0585577e11c8350abbb0c0416155db8c0a4b022f6c6a50bd9431e1ca82730d02431aaecc5871585575e1d69146abab41ac9f58240a42b48543be47b58f6a53a2ae9c31b2ba309dc1bc4cc78c16331aae7c26d22b14a6e18d929b26d1573613e83012a65572e338887e819703ac06555c981e6571e12d8316ab8b57145de5325864e4c92ae2cbdb094a2f0aa86c3272a4105460a8950c864702c4a8e8321851a441210bc32306421e7c3f18216ab871ad436a51478d5a1e4a77dcefb0b2a451a77dcefb15854dbe9b788acab7756ec2c7858d191557060f481e5011e0332adfceeb03823e92adec443228556ee56d95b98b162ad2adbc6f90a3d56d67dc8f4303263aa2ad9ceeb03a63d6aad8c37f0cd956be30a86d4ab5b1a24aaa55ab889211eaad4d4cf2ad5569e0cf8e5c8d731ae42fd52b58d2a4b2495a55a58d1a178aad1c03d0076178aad0c2030585567e2de86a7088621faacec13509960452acdc74b06a1566630a933ca57716f495d4809901222e2acbc6ff064a44140b8918302de441a903c74d240d5656a3880b0aaa355441bc55938d7617ea9c3c23b270d5646347847aab1f1c8ca90558d885614eaac5c73d0bf5482e300868f2415562621f887ea4b3)) (q (ReplayFast.packedGroup 6 0x13c02484490935489e7508f8f030e3cfa8a9c431092d454630e958aa2230e7497c4809873a4a7c40483409d2b00eca3f4cf78b0e15ec6514cdf8096013c28f49c99392271c0154cdd814a31ba66bc69722a1332e3a683270e2132ee39292f4990f013ca504c598cd61964b0a4aef8af615f457b4a0b94162bba614c31b29712bbe56b857b19ed2b5e5a08ad70b1e2bba5eed0d70a2d2b5e56b83728dbb1ab436e4b41a67e33da56bca0b19ee4f642c38cba9423157c90f4a0b8f1e1d1c5054a0f819249849514a0b8f3233da2a9c31b0e3a456a1b9c3731422335a1b9c55318522b5c66e8e95074e2d04139838b02da2f7418d837910321fe43948c8719be0dcc42387d9141e282c34392010f0e31642ab954f014a41c4b45858f035606a4108811b1c85284656b8cdd1d2a0e9c5a08c8719be1a7c33b8a1119953a5656b8cdd0e52321c66f93a10f12316466b869f0cea28462208c8719be154c61483730f4e05b4b22856114221bac5a082730726547a668c38f02da4a22652c5bb2b95321e9de8c870b0a4f046524ccba40231625c8c5bb0cf244448e94ad78ac6154c6148ad717ba0e4438e831b02da53bc1b987a70aa630a41bc86450c9a09dc50885551722337c25e922719492b5e56b8b408f531ea41bc4ad795ae335c2a786810aa630a41ca827306e61e9c0b68563277a321c22186a10aaa1bac377942c95af4e5c2a74a1186e61e9c2a98c290aaa162c375858f190e0dec56b9653172128362e085bf0c7522ee33f855f2afd153e66f88bb0d022d045ee854f1722163c74a454f8aa630a41c8831b117619e4665867f18b2153c66b8cdf263e1cd430a8cd09177154c61483970a9e335c66f8553185222ec1d68b91141a33449bc855318520eb45c886b706120ebc56b88b5142209b417680c72dc9284635285bd0aa630a41d68b91075e2b5c9bd887e941b5734acc933d1682332c30091d317ba22d468d92c09177337c45d86ab190e1a9466886ad172244b4b6d48bb99be154c61486dd04ee09cc5c88b41117622b482f911d2b9a334245dc55318524da45ee454f99be454c2a78b408dbb22ec36e86e32639153e2a98c29072a09cc34f8673141a230c45f88150f4a1dfc3bd86df0dc6596c2a78378941b154c614839504e61a7c33986dd075a28345c846dd8f261b7445d4a0d8aa630a41ca82730d3e19cc5088a0d075e2b5c96788b5115a346c439909b276e334499e905d047e180421986cd17ba0bcc18d92c105d20de466580bd02ce186c03f81f322894ede2a98c29075e2b5c34f85bd2cb64dee21e858b226a321a967c55318520e549bd515399be19cc2a98c2917ba52bc1c8871d115a46dc82f9153172123163cb824086e7154c614933f19be0dcc1d78ad7075a2e445088a0d0b0e3294af996e486e74cfc66f88c5223a33445ee92cf1036154c614838f27120dcc5a095cd17214be6339877aa50705b494152cf8aa630a418d8bdca2a75734668911d075e3a5656b96532dc90f4e2ff85fd07a653f22a9ce950aa641827e7c26504493806195828b0711154e5ee83a319ba4e9c5a0907b116a3f3c5c88e9522a63e147008553259e337a2a9d3a7168209bc34086ad0aa621fa7e7d1551d2b4be466f8167274e2d043ba88a319ba3a5462c85631f9e0df45ee93c3254a22d4456885f276e1bcc38096d4a76f228c66e8563274e2d0434095bd276e15542218c86adab1d1c3884fcf91463374b6a93eb274e3f3c34783f12a415b563958fce9d2b4be466f88a319ba157c2299153274e2d04a8e85751d294be65088a0d0b1e161c56b8ca502de05c488392f926df1ca49ea52f98b1e2b5c2c38ca50b16321c8a98cdd0ac640fc66e9153274e15d422484c32daa3344352873526de4be45a04fcf99964fac8a993a716822f74114839b042a3f3a9e1cbdd22a64e9c5a085c50b7e08a466582151b49454e5ee915315ae4f0c2c78cdea787454c3a396df15ad0b7e17a82dea2a74e9c5a0915319ba1a042b192a5116a22b442f96e319be4ef4ade8c8708864f0ab71d6e32dcb162c64356e3a74e2d0495288b510fa5b6c09b874d23ee130c28f822d2c860fd42f68cd0ab7b12f465286eb244e48345c895bd190d454e5088a0d0746228c9f58cdf22a62e4435683b115ae41dc83081710cb205bc0158bdd27424e9c62c844116825404665872707d6548273bc2151ced5b862b5867f24d55b7e2c69167190d5b76044802aadb7161c6525625874e1e32a76c20d022e0d02320c6412c4a53b43bd52a183ca023c0f448798d4619cc3bc88b50ffa0bd443c92a121f95b6631a9036aacb1a84ab256c38b765b0a9dfc731277d5b5e1369104a97b40242e48fc8a8bb076ca5e525ba4b65172b6ac6bb081a590c0ef84a0ada70fd4b68c60510b15b3e1d68a7ea73f18149cf56018d5a5802ab2c60b2ac95b3635a8496ad970eb49b556c98546037c14e56c781ce0384150436186c21f4ab62c7130df654523d7c14d01ca1ebab61c67d22855b06203849680ab039c02a56bf81e24ca2977c40d2c8649ec977813522415af6335849305e15aee13b9586ad7318ec36c5025a04a3f3a93cd48d24f251e2b5bc60315d149662b59258a2130b4c88456b5808e01142f656b3880e147ab58c87d0bd15abe39886730c0e4f12b56c6730bd64eec3bc56ab94fe0bd453556a98d42) (q (ReplayFast.packedGroup 6 0x1b5a2f6c3090bd946861898309222e0d428c1c601044a196c32986d09487290c3028a54a27715b41f9513190ba2d641c68da290bb33b410a8b58844b217411291310e1a33c48d9485d844a1bdc313422590ba0892898c22506d2217642e9608a22b59ac2e550678d3a1a846494fcf8aae5a6a19ec31b07220cf26f3d42b1c51369e6da8dd7052a3462675cdb51bce0cdc6a54c9984be445a648c5bf0b82293603b80750c71292e38d90fc90bb170442e860b0c0633ca42ec5bf0b8254c467543c98d92375a19fcd9528923622185c70b0dee0b0621a84ea844b16fc67385c119de199432985c505820cfc83c8c37044a0f241b28a4b044e3242112c30b0cca0cfc83c8c370b7e339c2e28305060208945a98bf5071a4682185c665067e41e461b85bf19ce170467786ff0e1a17141858b53149621741a84a4b86b60da45058bf50e2e18141c6831b23590c2e5258665067e41e461b85bf19ce170467786ff0e1a4b241858cf9222e0d441b48bf514160e443028df2949717042df863505820cfc1b485c10b7e18d437f86f70792291e3b4843923b10cfe2e085bf067e18d41b486ff0e1a33c41a8433f87160b042df8ce7148e292c52485c119de1c34526835b06d232641db8a0b1dea2fd439887170c0a36cc1098dd3042a038c5a99293259230dc67c831b27f619e42ab8781067e22d4459811b1a3621ac8e885cb084a1d6a647c10b289929362df8ce70b8233bc37f86f70ece282c3028e30858316fc6738a4d1492170467786ff0cca1c3437b81ed19320b041dd835306a2054c678876714161814a058de51bfe369c7e7807504662e8c64781dd24c22bcc1c483ab186d3f3e32d8665239e445a6d3c3bb0b8233bc2df8ce70c0a374c1298a471496196c332807d0832445c70c82cb05da039c92081dd028e35240a88535225d33c637f85bf0b821bdc31a825f0ed210e431c42c183da3264332907919e230dc50590671b4e1bfc33285bf0ca61704a0282c124ba47626d3c6010b7e339c2e28b531f9e19f45fa871f1b4e0c6c1c681172355419e0f68c9919e2282c37f86f70ecd33c63329079186e16fc67385c119de194c37b874f0c0a18d46f9906d072e33e264cc5bf19ce170467786650ca60da431a8a0b1dea2fd43028db31b2a08541dc83bd19230b045a94c8f9a5a37fc16b8dd290c316fc4304c6b84de46925cdc3b70dad2d36261852d0e52493a5a5c6590cc21b4a2f6c6b721e109768958325227609749e1451d8a3a3db40c78e748a3b06140cd8e6684bb4e8c8fb825d047a1d341929183240a04dc0b795390a3d0b7e16f8f1d0336394a16fc1972b7909768fb913b04ba57541d185ed0a3a0b7c89d91f704ba57541c593a32b2e0d6c11693a7076e2d34430856327821df4459886b173633945f78b4f0efa22cc43593c12ad2588c67786e916952e6e9e0873120ce49445a58ce6969b44ec9e093a70bda147416f93a32b2e0d6c5ac8bfb19ea4dc4676886189861cac97a45ed8a3a0b7ca7785ed278233ea2f6c51d05be0c948fb913b04ba5754a7793a3026e1d342618c0d07724f042f68c9b0a32147c0f480bf190d17b62bc96148a3b4e8cacb871327a90b7e89d835b0e9a04dc16f87350a3a2184898451da9de2d3450582df064a47dc89d825d2baa0e2c9d1874d230604dc60683b90bda07a405f807f080214bc28e45ed8bda162c64c45ed845a04dc3a692f90bda22d25a6d1f722760974aea94ef2746565c3a6813709864bd428c872b0a5e51d41db86d8913f130c28d486185be47dc116874d026e229c2f6c87d0bda0fd4a3042df864a47dc89d825d29fa059caea837f29de4e8cacb835b0e9a460c3ba82df173633c49d383b70e5e2d345a588a1113e21842c58c912be653345ce8fa718d609bc22095450d0644525cdc2df0f1e47dc89d825d2baa0e2ca77835b076e2e6c459886b2c321cbc5a54b9b8ac61df25a5c7570c021b6216fc78f2b8244ec8fb825d2baa0c941c594ef27460d6c116874d230604dc9d383b905be2d2c2bd93d919a52d2e39792f92b9622ca16fc69f026e33c45a592f9116a323c3fe95f303d22e6c05a826f05bd58662bd9615a7b2153aae5c86b22631d642909130ab834f648484c8f8b16323aadec1a11ce9562e7dc85a520a555fe7dc90570b56414aa7ed2dd1c020902a6fc65129bd53be1b4913a9977130c65d54b9a54a428caed53a38a2241ac89d83b72745528668c8d4b032636629d1c137064a144496b801900e243cc20890658e9a51827cec039006e00ec7928e7f03263e72288c01723ee44ec12e835b222e09043cb93a706d21444498894f1292243c832936f12954196397871920f6162c459893710d64192288d13b06d24e9c00b91f704ba09043cb835b0a2224bc488892b0e321cbca50892d0ac60e743be88b30b1621ac48c93a30eb1144689d91f704ba445c288839f26de0e644ba54a1a27647dc12e911726dd144689d8369002e47dc12e8241026e1d34a5086f90e5652e4288851ea97301ac00992c5019a57041dc83bd20563bac16b8ffea95f162c4e754a1a3ee44ec12e911727a951fe01b803b1fc2586480953c3826e0e0c1dc81e4867f0cfc3c047658a621d92842d32521094ede33f87150c0e4ee490f537b8c6218cc03f53799df24c76247904aa59f1c54b5752a38e9a130c66f52898d6a) (ReplayFast.packedGroup 6 0xcfc6c9818b1a6e13742788453016a2b5c6c640b5816a14a2278cd8f016a196c33185bf0b860fcc03b842f0166126c6c692c920c50cfe6c780db008216fc2e184d509c211c46c892411a6e0fcc86681491b2a00c40c480771b1602cc14882b7056636247cd833f23a112866b28d0710ba063c2708d92861712d470284f1061613842504cffa816282c1e4ce3107923872250ce05016a0c2c29484a11b06198c32d849b19fe381426a9203030e344488a8d0ea407381426a8d431a8a445624583809b0714a426a86ff0e16145267fcd0d030e3502294c65b0cc617046c144a19c0a0c2c6bb80b51aea122c250438189f216841c044a19aea198c702865b093635dc26a8d7b0dfe1c2c2d0851509f20e02185c0b5007a170425090d70a5201a420c84350616480c07b810325221664329866308fa1bdc3c391151c5a063c67f8d0d1a220714a0ac50128454a46329866308fa1bdc3c38c5b1c5944566ba8d771afe418e24587e68a53198c2df86530b8614a2250c6630cb602d425086630b7e194c2e1842f0a5113c605a8e050cb6198c2e084f11b07127486b44f1896a13c26b8c55d0ac63222621c70b0dee0fb4275815928fa04823f3c5610ac6310a278ce05222a03bc27884dd02b213843f38d7108a6503a6b8c70b0dfe14546b88e091c164a4483194da9ae32b5c2a68e1695af073406d946f0f8620fca6d94790b3a38823f3c70b0dfe1454331865b016a126c6bd8d751aee35fc27c859d0b5e31d2278ce050cc6196c05a849b222a03bc02085bf0b862b5c6c1843507e6114ca0a8d751aee34cc6bf80db0b3a10740d184b31ada213c425883f0fce1ee4278946d03ae35c2278c0310102002485780ad05220adc6b48d67049a13c408d805ea82b38b40e6818b1a86350406d859d083a5354a374d838dee1c2c2754ad78dfe1c2c70280ef0aae1354238851501664b242ba85991c2238946c18d4b09f2062456b529181b64c34a3581af02a2509a88ad1151c3944963b48dfca22b170424190d7091638426fec65b0b7e194c2e086350da61b5a25ac0b51c0a196c33185c1224a12d424e90d7282a1bfc88a94550e161704702865b0cc602d424e90d70a3e25cca5b92c9007a37f42c3942a9bfb196c33180b5093a1bfc4db8c7f0ac6351c70b8d5d03a6221455987d117361efc3ce8dfd181253841d68224a22b381433185bf0ca6170c88a830b0a51445605a8e050cb6198c2e0849d21ae505470284d50b82435c38586ff0a2a35446ab8def0701431638d8679222937be70e85a11c490e0670284d50aae31d46f786650e1a31fc56b839707160e046044d57a18a13e427e8d56a18b382c2828d5a9aa3054ca444ad78cb616fc32985c118ee31e463f86790e361e0445a8d1b0b96180430186050da247f456b44b5a24a02d470286ff0cb6198c38585c1093a363c86b80db091a363425a84d51b22500c28a84f90b6e31d24b9c5bf0b8602242389291292512d62e090d71b1a34dc6c78d930342068c2ce8d071b165a3c4b994551aa21414aab85c121ae43146c68d370e161bdc275853f09695156025945492e71bfc38589731376147ca2ac10b238151360b081fea83b03bc0ff44b58b7e03e409e85c307e6114ca528d8f0b7e170441e84cf096a090c31d833ea4831c2c2df85c30dee10dc92051259c0a138471681050dfe196c331870b283a1ec4044804f19be05ec24b9415224a26dc2c38224a89307640ff49738dfe196c4b9942b8f3a0892a0ec6630aae38142df86530b8611f41f9807b21795056246848f1c114f5637f870b0096013c28d53c3818a0bb29b8d45728394c1616b82fc999f16fc2e08cce98b7158c62d52ff8ca64bfa62dc55d0ac2316a97fc6f70f0d496e38586f709cd44c60249130a4a32cc40528c46a49f03ac0ff51c18b8a170c01b96dca35b096c1719116a323051ca2a518f891a05049854cf18dfe1bdc6788766a30718143018a0aa2931b3487d92f8948f1bfc2df85c10dee291c3b35131807217142e1808f020a00aa883d0e317f60e5c5db50e3873a0e3c61d4df3a7f245226f7c65321c136fe2f38e089b0f361c6c6442d9b7e10b42158e149b7f4c1471145e79c32179c6df4d879b0e179c6ca4dc59c6237142f38e109bd738c470285c91b692e6e0b78171220d0916925856d2829089637b8225048a1e245cd91ac9b771fec1514c9988721b4a42ed1c10fcb064c0c08d328da709a4506452988fa0fca122d1ad0da609ac11286c50cb619942df86530b820da431d91f71dea10cc21c87e51736438c83c885d2322368c6f68def1bd6011c43a86d719320ef46dd8d8b048a12242944b9b8cb6194c5cd485da35a2fec77a82250cca16fc871907922611b4e8d69183044a21748c786d3249e37ca8c7d1ad23060894332918f0da637cc83c9190a31f46b411286650ca60c3c369943890bb46b4112885d0da7196c32983b70da521768d69183044a199438685bf1be63bd46d9918f28360e1c871919110ba2fea8c8d2512321438e332865321c549461cd8395176d463e8c191ad1dea36cc6f986650ca6345c163829916b22c4c83c918ea49f3bd497f8bfaa3ef16fc2e0826b23ed49069e883f2a3ef10dc31d51d9a4b61d5a8e7c25f048147068e08d36a35b08948d091aca26344c461d51ada34a08928d0c6ff0e1a46828d2c65b0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x170c86b842f21d2120c1f984f309c2114c2388609287e053428d84f19a1e064c6a14047816a053470285bf0b82170c70c943b01ca011c86b842f21d2120c1f984f308a6146a023c11f008e204468b40479c1e011c05a8e05023e3864072943b029a10b42708d49006213c208ace05023e10b405a85bf0b8634bc4658529022a388c70c8d172876039427084711a920fcc018842f1c1e011c278c4e517da51540bf8d80822b381408f88cb0a5202d4697842d0b7e170c27081151bc2377c6858d3b0b560394238803107e610bc6ee804709ca14046aa817f28aa35aa08ace05023e138427888cb0a521bfc37b876b016a34bc2168115023e381427080b5119a38546a28d1101ca25cc429817f2895233608f8e0509c202d40f68753119a16aca198d0f12e650ba466c11f1c0a138405a885306e60394634856d2902343a278c6ff0dee1dac32d85bf0ca617040188c431a8a2fc43a986d509e10456702811f119614a437f86f70ed6196c2df86530b82010408a8753145228ec3689182822b344408a8d2a90a7047c05a8e0500be214ca4f8d451a2205fc4b98d7a9197232c12a825704a2371c5f88da091973794129824f1ba62fc46d94529823e14a4408c0b51c0a064c2708d488a53047c05a8e050a52064c2708d3a8a53182405a86ff0dee1dac6978e05023e10b43d8852909c23512294c0b501ba00bc70285bf0b861d4c1b9852909c245ec0238d408f63064c05a4609a86a02d22d3ce0509c2047a278ca372306289208fc11f016a13c4710819b1a2113c605a84f101ca38142df85c30ca6047c331847d07e610bc20c807b0582169c0a686090a4e216c3d888110336061485e8d0290233454706802f0302011c6bf914d2172095c6f147b1816a38142df85c30ca6198c23e83f3086e01a401e88108c1302d470285bf0b86194c08f866308fa0fcc2178609058118366848ef51a151826304850127f23582304ce0d03363432278ce050b7e170c329811f0cc611f41f9842f086e106405a85a71c2a343c70c8e09029a00bc06e804709e213e427244f184ae09446ef8ef51b59047e05a811f01ca038c6348e171b9e021c056819d1bd9047e38586f7023e13aa19fc33f1afe05fc6a3433f830a065c69942c99c2e065c6a1411f867e02d432d8663023e44c4a2a87b1009e4f54a1e849b08a60b246968bed09e226da164c04f28aa356c21685a70592232c01f883f10a612e470a8e091ab21404293403f807e16fc30686050c12233402f460d807e16fc2e08a1f119e183402f48cb8b7e17043058607143d0b2602794551ab610b42d382c9107e214c2958e151a56382c24584b28593198c32d804f0936013401f94551ab610b42d386530b820b2436a8db900be232c46888cf1a4636fa164d4551ab616fc2e282b12d1e36746b4805f033a00cc6d1411f823e0cfc5f38ef527f2048407b80b5283210b42d381ed1c0a00f49fd8d67030a38846d88d5d28ae06c41644d678b8235ec6b38d4f0066094402184e509e614048748d7497cf02d4697833f085a169c2df85c527f22f9c6bb8229056e35fc0ce8d6c9aef02d4697833f085a169c2df85c517ce06140c18229056e37c208fc33f085a02d42d3870b0b7e171437b8079027613ac08f93f92496506c1138be7816a07b4702803d27f62f9c6b481851af6359c9b88d4e9ad338846d893711ab92f9e5f38185282d26ee38f91aa867f16fc2e18e05086e0fcc2299241016a169c2e089bb029a0cfc02790d721d21ec424184f30a36385c2a68d768a3710a425991770a4d0cfe05a89bb0b7e170c702843707e6114c920833f1c1238346c680670f6206146ba433f937616fc2e18e05086e0fcc2299241016a169c0f686ff0e160cfc6b48d8d1aee51543d8851b1ab214042dc89de9ad3107c023814d00ce090c13282690f6235a46b380331c8613940d784f30a0205446a7433f9376107c02380b5029a16fc2e18e05086e0fcc22992410b4e061470b94051b6200cc6c68243229a13943f084f3067e07c40d781509b1b16fc2e08a0d0c721d3c36288a4937716fc2e18e05086e0fcc92080b50b4e07b44dd87b11af615347104d89836651ba4ddce150092013c9fe92891a56382c24585b91375356e0a6813f1ab5348e3648d230916372a6c1c047008a36f2697c14d02963782694c243222e3672634c0e51a51310e01880331a712fb6711944f1c1d2fae2df85c118ce31a43058c5e97cf35ec6c087531ad50e062e08be717da460c3058bea822b11c4a4040b5816a366470286ff0cb616fc32985c10dee04541c08c43086e37f43b49253077a1b5a621c1151b050e067028c43022a196c70286ff0cc61c2c2df85c30ada0fcc2178515092e384470e8e2509120e02621c1150b5e360c21b85bf0b860fcc69786ff0dee37f462187689a5f198c32993e0822b135426e82c1007a196c33186530b8217142e1847d1b1214b487484971a5e01240439323022a00aa6c4c0ef02c217142e18d2f0092021c01581ff022b1c2c38681dd03b60452621c5bf0b8610dc1f9826b18852fb62e08bed17cd360e329865b0da247f47188def15af333c1b94529885e44ea278ce190916383a17ec08305f912d66e289e88943196c331849c867f38842808d5c85831c2c2df85c30dee0b041f9430b829e149a05ace05096a0c2c6b284a11b1e) (ReplayFast.packedGroup 6 0x16ec8c048d380da00e401e80710de6234a473c6730efd234e38087450a9613b2468c1c91d71233e38784ee919b00e401e88cb8de61c0427748539ece4b9c7a94803873205b4401483f8e464a2a41bc69705852046052816d1ccd1fbe7258f1503023c223e1c29912211ec64c3852b132918ee38b939e8c1b161c48d44ff8d86417411f96bd2269083e2c389e0813f027c10784ff00fe183431d47518b0e266a31dc0c7003218ec11f841309311c9e2dd88810fe647e231dd4f10cd644d2278c4f11235183604f820f018e13fc03f947b28fa183484a420f813e13fc03f80390c76083c09b96490a51083e27f807f244a083a31dc4ff00fe489410784ff00fe48944e9809f27b215e450a460da74605ea2f3c58b12b50f6e01d803d0d1e0f6a2cad33d047e1d8c1a745298af6162c4dc44f1925e15fc48e420f841e161c2c289d2841f083c4fe43dbab46177c391863c841f162c4d9409f89fe01fc01c8037005a00ec01e922528f651f427885290b1e15f42c688d3142a274c89694510a5a130c30484ed0ada1cac4d7817512ee18ec517816b14863e247328f0f1ee23e4c1ed83dd0146027c0a481190426083c86d45298b2a489427f807f28fa51ec27889090af6162c47788e10bce14a446e4609807200f429684e88bcf44b447c89050e9a00e401e94510a5a130c48084ed0a2a1cac1fa88db11ea5b441c893bb23a5169e339911e8b2b489427f807f09e2169c484857b0b2a23ba2d3d22509fe01fc278858f0afa165450a44f189e2163c2c489fc8b2b13fc03f8039169914ae39394ca8a5305d48aa44ffa44a012402784ff0a56275c294909c8a57489427f804d0092012c2c6852b121114a602680490cd6197c17844ff809a012402584ff254614a4295c2e9069e0ef40f445298a5223ac2c888e28a5316542cb89b68a03163c2c588e289ff013c02680490d86534c17844f19212161c47344d181da571a267c25f086617d431c44b9885e59a2049c0cd00460084048809321965604208448f82de0cb496e4041805e0104a0f442d80ea01e4a0690ae882b096c1a743ff89a2137c388433f854e49f2164c3371e610b06247848d2085017e00283d90dee017a100c00507b2496a08fc4fd01fa0724a11411582b207fa05ad4470009017e38584ee80af0f341fd403f8fde0492002c03f1c0a001426a8e2c807f02d42cf803e808f45343e89444807f045408f811500be194c702800509aa1374160866308fa02d402b81450062011c229803f0592065ca2a842b1ba2379c6ae82550972010c20a411f80ae381400284d5016a065c7144115800a381408a876323ed045602f86531c0a001426a84dd0582198c23e80b500ae051401884350b7e170408f8635192218e42988cf104ca43a46c18115007e065ca5a8de31b6237047068291066e1074100411f808e469208ac0b51c0a001426a84dd0591017e02380b501ca038c6e740579c0a001426e8d4a808f381400284d509ba02d49fb803f2d1e011c6a3819d1a79011e702800509aa02d40cb81951be100fe702800509aa137419f80b4800b02d470285bf0b86047c002843707e613842298471008e09a42788d8d007d011e7028005086e16fc2e08047234a494a023ce05000a10dc37f86f72249001608a800500ae3bd402340578b4e001408a8e05023e10b405a85bf0b86017c128805708e20fcc21783ff068e3bd469c8dad1b4a354c6d485ab01f206eca0a43ff8b7e17146dc82b11b39015e002811507fe169c002805f04a20454121825509fe015c1a384ce89ff3bd46cf44cf8b82171412082cb016a46b477a8d391a1236946a98d2103765a44843944487ff3bd46ce405f8b4e001408a811f1a923bd402b80b51c0a36746948db3059609341a38dff1ba6357c0dd91ad288a34b43e8817f0f7e3604b4889731a2d011e71182511b5d0016702811f09c200146a280b51c0a047c0bf8d7b008e25cc6884047800a02d40c98d44807f35140c98d10800b02d400285ab1c0a16fc2e1803f008e0fcc03b817f2896064c9948d0e808f381408f80b50b5611c40c98d0e807f02d40028e05023e1384a194005822a381408f842d0a5200fc05a814d06b6001422984e100be011c1ff84e5099e13e46a044cf807e05341ad83ff09ca064c27c8d0c808f047c702842d022a14a42e185bf000a114c270805f099e0fcc03d8077007e011c05a814d06b6196c3318973290202bc24d801f010213fc018817f0a7613946ba8d1f0f7a13cc280946d1a9e06bc09c44ff829a16fc6a08d331a3a122c6c487bd0f8645fc29d883f0a4e14ac01989bd096e13fc3a89376899f00fc05a814d0c12350c01884e480bf02d46349481287d0016702811f016a133c08f8e05085a011c294800500be179c2708d408bcf13842448d4280bf047c702842d022a011c294803f016a0534018805f107e1ec468c847109ca45ec304874f09721b143038bea87ff00cc017860c807f360c1a39410800b02d40a68e05007a16fc1ff85e70c1212cc427883f22fe14ac01f800509c23504018817f00be35d40209411191e3492002c82b268200141fe8605140215b44cf460989f238222f3ce05016a133e0698c69287e021ca4943ff829a149c42a8837099e03940718c691c12373c1ff91ad0bcd133e293885b0a36133c70445299c0a047c05a85bf0b82)) (q (ReplayFast.packedGroup 6 0x184a2a7c45b005a1a7c22b85570afe12b4339809f007200f4a28893b12ba1c74b0f88b5115a21cc84d86cf1a2e0bd44c093a7123513c62568673013e00ec01e88c3117e21cc3d286cb0d9e2fac3bf860105e60e2ca73955912820bd4490445b88aa1e3c01c803d08b6153ca28858713b5116e22a809f127e115c2ab802d0f1e1cbc38a961f116a22b43fc905f0c2658041d688ef13064e8c9d3895f2c5213c222bc455005a1b14036806b00de01c422d860913661cac31f8a290aca115c1b945658aca12b48294609807200f42a9c45528a22f9a22dc455133a00dc01e847888af182c501445588aa116c4d2845708b6269422a856d0ea1116e22a87250e56116c2b684d7135626644d0445b88aa182422bc037007a11e43a8445588aa115c3898a1088af11542c389a514221c744ae4455916a21cc01686730d3e00ec01e845529ce1cacad18601134a1a44366845b05ea183222ac45708aa2694294c58712b9116e04f858712751156456905f116a21cc68d802d0ce61a7c04f87251262258c4b8860b26e6184c36686cb08aa0b3c65244578b0e116c37c809f0b1e115c49d88d90a5a226a22bc02d115a163c2c3858b08b61cac37d86f90de6115c84d88b510fa1fe468b96290a5214b42a9889b11b9154e29688e12c8e14541fa93a3120223d4b6888f88a532604949891a88b722b484d88b50ff200b404f89a50b0e24ec68b8981274e58a448d4457807200f4a28876f238a12ec2ab88ad10be22d43fc802d013e11042c385551276059c0b696291302424c48d402d805a25b438e809f128e14a422b8a09244222b482f909b1a2e263c22d857f13d5116e04f8947007200f4a28825d1416154c47e4457805a25b438e809f128e1ab4294867f0b0e27ac4d2872b14460e7422091b72a02263c9d38926841f0e6c33f85bb042a083c8348457254a22d43fc880d10fd115e22b84631b76193a107c39b0cfe21bc43b883511021fec45982a308b64a92016c973137a027c01c803d005a24c4487894120f622d468d92c10c02162c2c389371276514496289492bb62512016c9bd1a2a00b4107892112220e748e988ad20be183404f8039007a5144288892b11aa154e3979600841f26f468a802d007200f42a98d2120f622b482f820f0e5e1cdc513945113c1083eb0088f52746083a2a9c39f0a5209bc3568552805b14a433f802d13ce244c464898693cf28148db48c98b761ab433f826f169a431c45a89551a361fe443f839b042a41a4406c459054500b6294867f013e00b44648931121e25044998d0d073641ec10a8273063622d44598d1b0ff22014435906925820a74b64833d06820f7412b81472d3220324dec68b0a5219fc4de89e71a2a27bc1b891db260d27be01b803b13de0e2c44849ef9a2a279c35689bd0d1614a433f877721da1cbc39b8d1d00c227ba68ec039006e00ec01e888928a2264a68ac71b0e3a34824f3c9bd13ce14a2686c09f007200f439787371292514449d49e7813e24c438e868b0cfe00dc01d8889061e476c49982c3063609b42b5915a937b1a2c294867f013e00dc01d89bd075a24c41c89369061e22b4161885f213609b445849bd813e00dc01d89bd111224ca4dec97313ce1a2c01b803b0d5a347418791db058609b42a9c441172114a604f8037007614a42a989bd126a256448b8d15075a343268ac973134219e404f8935006e00eca718d0d911225ea4dec037007a59dc8538037007a59dc4de8d15075a34746864d15813e345268ec037007622224f3c09f006e00ec4a083ad13cd26f64de8679006e00f4b3b806d00d601bc03889731a4626fc2c08a0293cf22244c349bd806e00f4b3b85e7006e00ec38e89bd1a3a22fc3d2877b0716556c97d49bd806e00f4b3b80390e5e1cdc39a89bd28a20064038840f13ce1ac48a845538a52269c4b68927007641f451186790b76154a692c28126351b7613b86dc9a2b162c49b4d0d8b1625fa4dec037007a26acb3b89bc8a53343468f809f0a52251c68a8a0b218e22b4397898f20be580447e899ba746266a294c9730a52348c4d589a1133214b43a845298a522672691c56d2385347e38a871d12e1343668f871b0e3a3434690c97312c5347e01c803d1a3e51443a0836913d65a942bf8a089a3f1ddc04f801700de018434489350e4a431c9d4897b04821ffa68ec09f006e00f48a38793126a1aacb3b89369a2f0eb495f4553813e251c3568037007a4e9c34b898f04ee0eb495f83910aa620642ab887f087a11fa68ad07b12d9344622c887e9a1f0da43b64d0d9446269c3918c909a1704dc1a74d09925a14ac4904c91807600f434785e2991f1a7c366483f807600f441f4c69a54a428c8344c438ade47125f6c22d23192fae38d922097cf161c2bd89da969b41ec3bd839512a9269601c803d098614b4276499b8b0e27aa4ccc717007200f427485570ade26b42c386790ef2266c2c588b50986266443e84ed2c8e1bcc4d296d30a29290e021923c947718fc514c037007a3aac824845f20a923869d188e091570a1c8aa8325225a08fc3a594f11155287e25693b89403181c50e49bd8b162732294c037007a59dc29449b98e2a0ce419b91d8936701b401c803d00e213a49ba84ee813f01b4035806f00e2027a4b9c03b007a1cac4adc6850bc5241650a803d007251442bb89fc91d7) (ReplayFast.packedGroup 6 0x1d3c31f872f0aca1ab404f806b00760c5c14b85111242258c30683991f81183616482dd0aca1ab4397806f00c201c4295874f0c7e0e8c016806b013e0c5c14b851112c624847ff8529807200dc14c83391c91144601b803b0e2e19c43058fc7273a3a1c7fe83330f850a5e0358061013e01bc18b82dd0a56159401d8a2312da249c10a85111f860ec447e402d85ba0b241d1806f00c201c4295874f0c7e159401b803b007a0bcc304802d144625b449382150a2223f41d89025052e39e2288c061133500b616e82f30c120b241d1806f00c201c4295874f0c7e1594016809f05ea3424488852907622354288860c8a53182c38b872f007600f4a82902506663f52164c06f00c201c416e852b0e9e18fc3978565005a00e401d852905920bcc17a86091a12244c48887170c160eb4393931506660cd479145298e5e01842b2898f0b9a25b2164c2dd0a561cbc2b2802d0a520e9c16487b112c617361c78726859301bc030807105ba14ac3a7863f0e5e159435680390e2e19c4305936b0d9a4e741d6888f12aa20d416485cc8a5301842b2802d013e01ac03783170a523424b6589128a5301bc030807105ba14ac3a7863f0aca00b429487b112c60eb4af545298076182c9b58fc7075a08544aa42dd805a25d429482dd00c2027c035803b00de1b7418b8fc88dbb00b43b78a510a52018452285650d5a00dc01d803d111223643098a2b11861a4443985df0c021b3433a93a7135a265423d86dd2ab51dbe16e803900761dbc4068f248edf15940358061013e01bc3b78317111200b4522883f145619c429486ad0e824e9c4ca82770e4e41bc990915d0e6a20644458a3f2abe1b3c35d8487139d222601688c8901b0cd42f3c3690bcd1dbe29482dd00763f22294c02d00c229142b28039007a0bcc17a892d2ab20e2c1d0880c85bb00b40308a450aca00e401e82dd05e6222222cc1871eed0b760168975005a159422c892d05ba09dc44d42dd805a018452282dd08b224b441f8a2b0ce200e401e85290ede222c64785c91e7a0ce419b902d076e406a3b7c5650d5a00b41b493a7132a0eb48ae83330bcd14a60168061148a0b7422c892d107e28ac33885650d5a00e401d803d1e525564a5e833907421b344ca888b075a457222cc2dd005a018452285650d5a027c0358037007a01bc148826f0cee085418b8a2b20123a246ea87230a52324444689ad08b2220a16ec02d00c229142b286ad007200ec01e8a510e5e236c794876f05ba24b44ba8719066e08549ce8a2b0c02539a16ec02d14a2556436e82dc91b700b40308a450aca027c035806f062e236c46c8a2a91b701ac030809f00de0c5c397802d148a159401d803d0d22178c2ef89750e2618049d38995075a1c9c199931491b300b49b588c9875a226e9d3899491130bd4496955907160e844ba880d932a1b743938a510e6e51444fb476f805a018452286750cee26b4496955908b61b744ca4529807600f4ad185e10cde544216ec3a113290186016806105ba25d429482dd005a018401b803b007a39fc05289ad2cee52ba294c2150edd0b7616e80610aca00b401b8529101a0a5474883a31136085444487b09137159401b895511130eb474b480d80c20b743fec52900763f443f9c3a3006e00ec73f80391e4a0054009818702f63dca294c03700760a4a16ec06105ba0e6429445e7807200ec7e683391e5914a616e80610bce25542b280370076545c1d888db274614a22f3c2dd0726018216ec02d05ba179c3b7c97314551c9e18d931e8bcf00b416e897500c200ec10a85e71f920eec7ce45e780763f4216ed3cb0aca1ab4030826f0a5600b41d185e712c61ec41d693890636206498f87fd0e5e1cd416e8a2717da28722f3c5650d5a018413783a3006e00ec01e867d0bce1dbc3a882150e4e39fc22c8fda8ea3159413786ad12aa1d44aa745e780c21594356826f0d0e00dc01e96770bce19f401b803d0e4e10f423d476f8aca09bc356895912f647e43a8c3ad22ba1fca030c02d00c24f2c01b803b112224b2327c6870e4241b2030c02d0c9e24b4345875100c229423a8c02d006e00ec36e888913291b76397838b0aca00b498f831b12e9193e1d386870716159435689110746244c1d68277063641bc98f88190e5e1cd43fe892b237a24922b2c09f0aca251c016894b2796027c498802d129614ac4a0864f121e085401b803b1cfe480405289348c9f027c01683a71295159604f8931005a252c29589410d3e19c42b28215121e1a5432783a7013e1a5429589410b764e8498d893504da0a04a8f89328c9f027c1c5838f26360a044994565805a027c4a587290d8a01ac037856525960c5a2b2c09f005a252c2b2890f0c130e9caac4565813e00dc01d856527424eb449a4565813e0054009803b074624cc0bd816d1ee50b2619982c88aa71c84965454f807600f4abc44f1ab0611ea22dc03700760a041d093e488af41eca79962888ab0eb436e42cf87420afa016c2cf115a417c22a802d013e00e401e857b127e161c2c789db11de51449d183732c06260a167c03d00720b3c01684570aae4a04b0f87150aa600ec4d5907d144d0b3e22d854f059e22d468f9220859f00b401b845b095a153c750803d208a116401d8fdd1c361a7c22b855709e219cc04f887310fe1b2c36786010b92539c5138941059e))) (q (q (ReplayFast.packedGroup 6 0x184522852b0e3a1abc03584570026027c0668037007600f46d58fd91da639f4231921f116a562416c8fd2859f01ac22b8013013e033401d84a5059e36ac7698fd30cea0b5c16c913d2bd2222a167c0391e7e14ac19b901d0a560ce4818803707723a840c98fb480db129433a852b007200ec01e871d00da1dec3bc82cf08c63f6419c8f38859f00e401b803b1c9e0ce473e406d894a19d4357843f00d6115c0168013013e033400b806f116a22b442488730d9e1b2c300806d0922349c1fa95e90d720b341208ed880db129433a82d705a237ecaf4402d88ae14ac16e8061005a027c036806b00de01c44a78a591492274c351871d0ce61afc50a84a709e226bc21f9221116a21ccb3786cf0a9e0bd41678a55125e265c41f8277194a45c2278c061005a2964339809f129e1a8c01b803b007a11e42ab961f116a21cc36782f305ea24bc34b84f08ea319ac23d46bf805a115c35f89d28dbb0bd4a81454f805a027c4a7803b007a18043058a2f0a9e177c4d78691227a0bd449746bf805a01b4035806f00e216142c689fd27b224222f3c71d2c3d115e016809f277a253c22b899704ee018452c852b07220c6c16e8a490ce615962f3936888af00b416e93bd1492115c167c02d013e253c17982f5059e24ba22bc061005a4ef452c809f129e14ac036806b006e00f4037807108ae26bc224845b08f211ec49785570d1e0e6c13792a529ea45c222bc02d05ba4ef4524852b08ae4e9c01682dd1492018452c8673013e253c351852b00d600dc01e806f062e24bc1cd826f20f637247fd8e811a2222d222bc061005a296404f894f0742115c49742cf806e00ec167452b8a5600b43cc89768a5700b43a389768a2312f42aa42dd8a2215941d082dd07160184016806d00d601bc03893970a562964497826f12e645c410a86bf135e5b84a7990708acb00b42b2939712e628ba2b2d3970a560b742888061005a265c2b283a88d7f00b401b803d1a4659dc50a857913a5159613b831b00c200b452c86790e3e0e2c01b803b0d160c3c16185650f02179e456909b02da0de22b2c061005a29642ab856b18b226ba295c02d013e4e5c4a7451185ba4e5c016806d00d601bc038851112e645c2288c03700762244016892f00c229641cd91b485bb00b49cb897680c301ac16e80610c9e027c037872120da1a5418b85e71262244428886dc80c3179c03088a312aa25c429589630d7e0b7439492010f124b2c4ac85652ca91afe16e803d205a00ec7e885e700c214ac037807112c617249cb863f206d179e16e80610a56027c0358013002e00ec01e806f00e2179c3a88fd1205a1d1c9cb863f0f2e40ac3ce903704821afc2e48fef019a250416d8eea8ea31d4401b803b0672067c73f47518bce0b74030852b007200dc01d803d00de01c479e8f251ca63ccc14c8747272e18fc3ce8f450ca219842e4931b12411b7616e8037007618367ff8e8905323f22304c2c914010b7616e85e780c21c84295806f00e247343cb86390c4d0b761d3838b05b914a63058c6a85bb01844518037002a004c900817b05ba2554488881112b10b7600a80611146004c0bd82dd11a6480429480610eee027c49987b112f6244c22095010d5e459c4bf452980c214ac01b831b0bce18244d089210d0602940b68d010a51182603085e7063600ec0b68609122e08547b946098b7619ec29445e7813e09dc139890e8a5305b41bc90a9103101860168061240226ba030c02d12ee14a452a852b145e00dc01d8565149201844978215014a39fa2b2c52b00de01c4362860b147514a601682dd12090cce1378215073241c216ecc4305b90b061608ef309123bc216ed39b0a560b74016806f00da01ac03891712402268431f8a23144e027c4a0803706660c5c490879705ea029450e86071d0d0cce016806f00da01ac038852b22e21a5496583a70de64b7c98d42dd8a56027c037807105ba25249cd863f0666480449a4333813e4e6c4a3860b006e1584870856f0d2a3a9c052890e85bb4e6c16e802d0b762d0433886a324024384a3389ab0d2a0e2c220939312550b76016939b05ba292439494670c164b2c1c5897718d624ba16ed0e10ade2334b4a42c98c16181451a42978d0e1b5a030c30f0c1100b616e82970aa600b44b883a70d2a4c6c1408993071e159416e82970aa600b41d3869526360a044c983ad0a56289c0308a0b0ce21984136955905e625c4356872720de1cb439a88192abe28e214bc02d05ba01842b286ad052e0b242888529124e24ac33883330bce0e8c48983ad04ee1c9c99087370e6a10f448d89252d4624742c0927b1231179e3908037007a41b4748902d0d26245c22f90308667183401685291256159403082c90a220ccc2f3460d807200dc01d8f251cfe18340cf8fd08c1b1fcc16e45298aca0184164851105ba0a5c10a87fc8a2325b417a89108593018416e806b013e01bc18b8039006e00ec16489111f923ca474482991ffe0e8c3a881a112b215cca3f42c980d6018404f806f062e00b401c803b059224ac7e48f29066e0da47fc42c98aca018416e829700d6027c0378317007640a214bc06b013e01bc18b852b007200dc01d8a231242258c17a8fc91e523a2429483371ffe3fe41dc81931f4100b616e82c9074600b434a8d24805b00b416e82c9074601bc03080710a56) (ReplayFast.packedGroup 6 0x1f5c47b8923053e28f433e9219143523de14f954114791b8e37186e1005e00c40b681ab280e1f523ebc7d7053e28f44b4871f14361a348708a070aee15ec2bc89e5148248344e147d7853e28f40178033006a00c447b81ab0fae346c42285d125b6286c4d193a10ae60fc483e8e9b1e763e1c85e8073241d23de0b3816d04620a7c51e802f006600c41d1838321260e1418c8969124609b41a091cb0545202638e831b10110a7e99f8a41053e162c4e147f7a74e08c214fc02f006a23dc14f89a30cfe251214fc44911ee250c4918681053e155c9198a1b128220d44598946853f250c491868111ee0a7c519802f006600d4b2092110c020bcc14d87f70ff220d445a85cf0f02286c38a9385146d250e14f960f1465250601980350e36174247bc39d12d10a7e14f894913450a7e362829f11ee08c214fc94b053e22d44a0839f25f10a7e4a087f91a3611243398035000a00cc2e88a1b0d1e226c4a1829f12974e9c491429f805e00cc14f49498ce600bc01a855f088211a442288b51422250638e896891ef0e5c5198673005e00cc4a0894311ee248c13982a30ff222d44a3d1d30efe286c2ad855f140e48d44d148f7946619cc017803511ee268c4a2c55f08821dfc881846891ef00d400293470ee629042c7965311ed250633993bd08aa290249fc1c702820494a4590ba8027004c5cd493b80264dea49bc013190d24d600990849267004c97746db80261b6a498c0132d2d24be0099674925b004c957492b80265882493c0132649249600992069243004ca9c491d8026451248dc01322d92466009927e922f004c981491380264812488c0132451243e00992549213004c516490580264752443c013110d2406009916891fb004c89048f98026443247ac013225123be00990be91c3004c85b402b802600aa03fc01300fd0db6009836c91bb1dd40bb48db858a0a0c140817291b33a4414a8fd091ab1c6c8cd48c5a44a2312469d1f103a206fc7ab4125828204923d7c4290f5d23360d78a98842f00cc10b40198852006222bc16108ad200e38f8802919319c4ab248b98cfa26ea44dc775250d0cf638e833c91230edc8d0488b82a651221e9c65f07a522262e28cca90931c74888483f889216a220dc7152d59015e20d805680d7114403544d185c61342264c4c92c3520ee34f96a890230354b48480d865256723fec1db27bd1fce182823305d11f0e18783a12a0d085e18d82168f6300d441444c58df213123d3c6752aed1dbe009843904d22c3221ec1d3027a03e4282843d286100662d080188ecb1d947d481d71da11d960e181c11ddd1d661cb92148d7f004c1f884c722524434054847e8d733d840e28efc8c3f130c29882d08c13194432b849a8bc339cc7d8845f1f59177e0a6814b0eb1153e916849929ca4d22295c013264a448a278c01321b244da248c62121b9116e24185792b75115e897854a887f3a3475587531d4910f63df883b0172002c1fd43db824a559c1d9433b89861cfc6db42dd80ee01d431e42db869e4ae41a942d9818e1b0c93142d18e4a13aa167c0e709c90b262b5856719c10b0639f87250ec9049e33b826f05ea0a7204fcf3303263a4204cc023004e05ea038c697050602a4161406f80664b92036c143024d01ae14480c50131018625684a5181500f6809953f1d5100ee40d91610f4e22e42aa86430efd00e614382ea806f1a5415f82c5040a089a016c01300fe45b413487668033052427e81d30a4e464c44240178026012c8ce40158d62187c3684013805a14ac030809f007200ec00a879700da005c01b801312962514339801912921cc47a289b91fc5005e01d803d0bc253e42ef401380da005c037809f005a1e5c120806b002501b6016879705ba005c01e806f00e218e431e82cf05a101ae82082db1fe900de0168797002a0b7430480191472180c5134013802601ac04f8457019a3bb400b806f013e00b43cb8241002601ac22b80cd0a5600e401d8edb1daa3acc1698339066e3b8477483b71dc9005616e801500da288c016879705924aac5054019a55600b200ac2dd00da288c00b8013002a115c00c89c9013e251c357803680db01b416e89a7005a01bc038879707b500de01e803700da0b744d384790aae0184522809f128e14acb428215124e116c34b898f08f60e4413b843d172101b622b806d05ba271c038802d00de1e5c4e282c105b2273431e860714510b6616e802d0f2e0b3c00b803d05a31cecb4a958e859f00ec01e806f00e220fc348863d0bbd0b0622b806d138a0b744e3807100de18e44df8603145101b604f82dd00da251c252807108ae00b400c879708224c7404f801300d6115c0668ef880db01b4341826f087e00b429582dd00c20b042528a4520f622d4ab8879714690b0603582dd013e01bc160831708ae004c066803705b20bd41688295059e38f216cc68304de01ac16e809f00de0b0418b86af087e14ac030803900763c9c7e28dcd06760ce4441954d111a22d4367877b148901b616082dd00c2249c036892c859f00dc74282d71d250b06167848d00d601c422b802d0026027c0668037003200f43cb84110582117c2448e3a859f01ac22b8013013e033477c82cf05ba0184522867f0a561c7424882d91c3657a44568a1089230b740308a450cfe14aca71898f073a0e8481342d185ba)) (q (ReplayFast.packedGroup 6 0x26069559201133e10dc1e884b91316461c24b865113025a324d2d50f125d05960f98164934703b403f49a19e3a3c440c08e52930705ac0b68a968ba3260c2e88adb0b1232a22ffc6510bfd267e4c092688ff70c6c3fd486981d603b41e34865809601341a746c7a7ba07ac0f280eb00fd119e4328869108a1fe48b084672a9e1b1caa8499d809a097c03f499b89b24e3a4ccc0ed0789265e2c38b30932b076c1e249938af6263e2c38bca8ba3163caec45c9971e12945bc45958e4216543134299853217244b845958ba21c848368651214a187413485950c721cf4ac2898e8b2b17442a9861d0b2a264603b807d062d05e639f817880c3018460084a717f9261e0b58a5c930b3ddc7c786c91f3125d61c98974930715f42bd897d8aee2b3a4bdc1cf12ef07547a6464f8b4a168c8284595a14a187439092bd0e820da4313925f0c9e012c2ca496d806a00cc0178e7a917325b44bb861d0aa61c843a083690c4e180410388b90cfa19dc63048b98ff6161c4bd47fb84e60e3410a90b125821fec45c496d92ee18742a98721130a25b41c583a3180a1d041b486270c0231ac4c1496d92da25f43a0898e930b26144b68b64930b261c4c2498f86d2193a4c3c3a30af630024c2c9770aa61c8483690a50ca219644c2896d180608541cc8fd0930b4fbc115830505d5260e60182078b7e49a434687210ee21da48f284cd09aa1d74ac782070bc5260626a92bc92ef154c590855312ee15e458f49778af645e459345818fb225da2bfcefb0b0616042bf8ab28a031404a62497fa8f651f40bd497ba3d631224bbc0a50d0659fa4bac2730d06547a30ec6870c3a1c843b892bd0e820da431391c9087221d416d804b23c625d448082970cb625da4bccb5b07622a0a4bbd0d90a6204e22cac34f0b2a097c31c49758e820da492f87210c4e4af430e91c9127646bc8cb82db062a04b4016493b83e607d449d4971a67e25c45a4497383fa07ec4b9893b0a8e1b6a4b9c1fd03f624ec9ed49718b1e15ec2c3897114c50dde13b83ad06ed25c659f93d9166521de66686010a52154c6168b4504e60c6c1c6867d042a4b0445c886f0ff721dc84d87fb06f2061c151496f8c064b0227bc73310f621ac95d85e909ee1d52451c399163914a64518529044a0e8ca33936f12d72f842bb8bd48f17065473a467b865a05bc1c14529a4320e8c4b585288c9f193c1e04529a74e228c11283a30a52519c9b78ccd0aee32c2294c78b0ae60e8c835867b114625bc39487890a5125be33d821520ee0a2c11483a30cf6022c9d6467b8f16228c5a485bb0aae0e8c83b92e320d609b40b38b0112de15cc593867b0882439c35193cb16a525be11284bd26de2cf2294cc6518de31c45ba83990a5125b61d1896b8e424b1c83649698ac23e5a4b1c36d23d50bc635e8287047e45544559157011e0bc2304c6090dad257e89a866b11fa08e4a78495d863623aa491c923232d0a1611f828492a714c42968372816f1a9434f8b98807f053c1299658801b1cd4006825d0e5e1cdc4a983690e6a1cb42bd96a515a5003639787370e6a254c39683690af65a946504009848e00343de80b7000e002401f4959837604aa4abc48d01750a1635d93090812031c1788289050a249c015813125ad255639e8623227d193e39091e50ed21dbc1e1461d8c9e1a1c30e43758dde0dd230ec73d0c3a469c1db91e492a72ba412e8cb4929f053ca2c494ba3be510cad6475982da158c3ac4949888228442af90de928f02fc0fa81e8928b0964abe4943874e4e824a0cc0d212e030c4934933a542249a494d087290d248e6068900923f240436b49158e961aecac2911b047a2454489845124f524563a586bb2b0a24ca420c0a50d0632fc6548c21095a05b418d82730ab20de484d884091ef07d40f9807e90871a0c052816d2d020de241ac2f51ef1201e090802504450f5e47a83d6900700bc019803500623c8472384711e3d1fde2af92d48faf19fc3eb473b843e1afc27345cf8e4a14fc39d8768868307e42db429f8c8a173c14f8a250fee27b41a08a4f246e26a433f87d7108a22d4508871d12dd1fde2c289cb0b0e4ef452947d7805e00d4220855f08d1173e32285ce8dc7243c2dc46458a7e4aca2e8c3690781173e14f8341149e19e44a088351166474c14f8341149e19e44a088351166173c49493a7072e26422e7c341149e41ec4b74341805e00cc01a8341242e28942e789a90ae24404b12896f07160e8c4949069132219f443b82731b75173e1a09217144a19ec394946722824b2c1c585d112510d061a085cf0aa616f42b7939b21c2519c8a092690cde0e2c4c2891f144209cc34e951e8b9f48c490b899e8683154c91883410cf619f448a4341805e00d42e792db108620d49cd83408ba300cc01a8561213e20d43eb85d10dc6254a2e7c55324622454a3380310746255c401897886831f5c4b58033006a180c2e7429f8c8a0a7c51e8341274215844d1434192d2191414f8a3d06821c7c50d868d21c21fda1a0c38b053e28f40198031100e0d0418d83a30461201e4038d1b11ee286c3228557053e49a451e48f78c8a0a7c51e87d70ce228cc9cd87f78aba281a3ebc033006a1c7c2e846458c8a1f5c491839912d11f5e32287f7071e25a2322c02f00621f5c322864311ee08c40b681ab0faa217c84d90aa91ef) (q (ReplayFast.packedGroup 6 0x5fc6814beda59e2b4a5f5c19b030a397a5f3c6912a4d2ee613489a2973706647314b999ce606347b54b7b9cb2064c7814b7384c2268a5b7c021044d0b1e3298665058d0a9e15382b50cd92d9632b929896b71944af14b4d96ca2d345ad8e45034a3c6a5b2cb65033206540ce8e5096cb3cbc0cb819b1c952d6e0d1954b1ce52d36735954b1e290ae6305860718bd0aa615482b896934cdc23c4b41886a0fca59fc15d24852cce34b847c9643064c0cb8e3e89e30c9c2784b1f8d3e419a586c353124e0f9c4674b018e564d6a570c2bb294d2b7632b958294bb29741c88a6a935f26bc1b94a9989ae133499643d787ae00aa531d49729292966b31897094ab19cc9dc8a5094a75a9caa38ce294a31c7497c4a4f8042584a51fc439229528265048a3e949328145534a458d8a57142538bb8948323f424b4a33946e28ca51aca351d0528260718a08947f282407380df1ce100ce0188033005e391a468ca3f15c2181c56e41b18362234251fc60b2d6d233e37d88ce89632afc5498391150912ae25884ab154d28f69f793ff21a928ee31e863504ca569251cc499089e104a4fbc0e313ed274e4fb80e713a528de12a824d04a628bc7e54a359d3a1b2474c4a2d9e3213647d841b3945a06ca519ca2b145f090ca0089be945b108c21590069457093c12b8fc6945312e41e790c8944f013412d807e944b234c7778fa903723d72511c1470292407a4f5c6c513d627be4f78372944314bc03f4a1d9bb2375c3884a1b88460f8a4d1c049134506ce8068427200506c60d881b3037e06ec75b442194364154210904a943710ac20e904e942b03540708ede9413282406e80e51d09282673480e11f3d281e47e909c940b12b42538aa294073be40dc8f5e9403141441c49fd809203a403f49f7a4363b1c76f49ef8c0e331a4f5c9af0c1630fa4f3c4390a9527963398715229127868e9871b2621276e35e95848d33174c34c45c98d8a2dbc2e48b7293a7036476649c7809e10bc03f49b981c6039c7d9412981f204a24c9cf6303723bfa016c02d138d25ae4c9896a8cd310c428681570a95011e38486fd06a500b670f89b90cd21dcc37e86670cba1bd42cc85a10ba2461c71381af092e12748a9816109b2135402780eb03ba4d146a68e071a7e01fc0168d630846090c6ec8043027a039c02346699c3e1dc42cc8669137215d422984f30b42389c28684d51c26381c2448838939714c4619466993961c1c37e8cdf1c3e166428f8519086226e447789370cd2221c20a46698b32387c4dc87070dfa1464477866907160f044e587070dfa14644e7c51f139b0d9449b49c98086039c91e46698e0e1bf428c8e1f0b3226e447786691c0526e62ce8e2e91df199c32a87710aea135461a46699c3e167438386fd0a32147c47789cb09e619a432e8655126e090c4e68e2f1ac637e4a2e84d900860eec69882ed1a9a1b5c6ec80db091a0b5c5bd8031027a03e44dc48ef8cce197424b8401093a272c4e4870911dd27367178d631b0a37e402180fd077637641dc84d509b2039c6f48e071a7e0504211923c93971c1c37e815302c214624e4c6670cba272424e48ef81d643bc47791229393166492749c79c3e16946cd49c58ca6198c23d49c3891651bc9b18056937f26fc4e18255048e3faa4e1c9bf1fca092c7fb49bf8492095c1298fe6937b3fb41238ff89377095cac64361827a0d84a2249b9896248f2492d077064a24924d9c6071069204e3f78199102526be50584ad094e31024d6d05d29fe49cc014952090a706240c68e448fdf42b43f741b39e963d9c0dc8ec2836306c40e581b5038e3ae20d8c853036606c475d400985aa00224d5c18102fe394a468c9ab039a23424d5cebf03a63d1a21ec41d091210f2231c46313563aa422e8e9e9357117c230904688c74114750846320a5262e771848b2015236624684891ded183612782531f910a4e306829311b122e622c8e8890ef23f495a44a387b2128a420c3e7005513162a384c48ff73ee40d28e748ebf3ee40c58f1c8e43181c9df463984fa0ff62df86910cd90f86261852f09d90f3608292ea866b0f34415883107c20ff208ec14101f20cd408e461d8556081610282228be3023c04a82ec82ab042c0aa45b9a6ce4f1a2cac0792c3913162a4891123b9081e2ca82070ade14fc3af84c50eda0ee42dc45539f56118c73844cf82da2a6a1a5c16d1541081e103898b06334cfc2e84207931618742a987210ee24af43a083690c4e21942a28543098a081c26787fb0aa61654900874106d21c8431382070c024af42a1854510ca0e8c30e87710f0a1334420831925560d2c1a785f11222465c0ee82e88be3262c2ca838b0c3a154c2f888b9132517c66378b75164e2efc6358c6486970ca4386825f069618e42f8960d0d8d21061b48741236633c438847fb8b2a1d0439086270ff6154c1b4820713160e8c1c5861d255621dc4b5899f0aee2102267c7870ca2194c32b879b28ee13bc38791b3099e097c03f886923c11fee1b487411316154c10387fb13531e3c4cf89968ff71e3c39086270c021d044c586831352264c3fd858725f926a64c585950746144a4d3c58716fd267e2bd8577167926062bb8cbe90ef21dc5f0475f8e4215bc29f9390898b480430e8721133e4e34262802706d226042b7853f2d4a13ac39e875f0241) (ReplayFast.packedGroup 6 0x4a609e81289457094c5154d9f82b25072264c6b52459113e22784c89ae7050cb3e4d7184fa57723d5c0310f5535b638b93129a471a749db492b8e9224aa681cc8b094a31725f3cd9b036e070c6b94a019a0640ea3d8c7112662348a156cd9502ed017e2be95ba8013002402f83b927f242e40f2405f80120ee436280090a5e130c02f81630f624cec135926905ce27f462d95b480bf00241dc82ad03ce367c02f84c300121b1499a87b126761cac93482e705f21c423d8cb49190e065c65242f998b638ba156c0090a5e03d40f4801704d634c20f1c1e92a5e042c01540098d8a368c29785310012137426f81e301de36bc6d0808703ba518ca4090b3055a4a2c2298d711b021d242858d6d0f6228020f1c00909be13746d185310a5e0be43628d710e92142c28781e3010e03a46d49463290242cc15e8be708a628046ad87b196421ec26b8c00909be137423b8d01927e316c7178e2d167d24fe3b892ff167d078e28781e2801314bc2998da305f20f1c0778d011e8640846438147133a002404381dd216624fa004cff32026414c07381af1dfa002409b8f609a0314c46d183c701de36bc29784c305f21b1462d82e71a02021c0ee9463055a35246d58d6c9a030be41e38da31a0203bc6d78d7103d6143446c4dafa40236b61d380b29b57590c31a4da9a40252026d2cc5b1a5d368e17c83c703ea04dc299852f069e26746ac4da1826e0be40f543d18e5249a43c384ef07a2194425c84969a03126428681ea85f30be40ed83c699fb1bccadb4a2f933a0baa17cc2f9266a43ba4d4d03f05ae02ea494cf3f1fba407467e8f5e8f83026420842f98a6642f416f81f505be07640d784f305f20b7c0ec852f0a6634044d442f992523bf424690528177036405d87c105f124a67548f431dfa3d84494888490a728bc4294d9f8a1e07a26cec6fb21dd36563ba92b09b27395c0d08f009b231dd41be80130e212b7671b81a11d5911fe34b8add08fd363e09b81e89a1b412468690089b1b1c943b34d89889254f424b4d83a01e1224805493f9e8640848098f61207e3e5c7f080fb066e24fa6c0c4492959189e8678627133a4c626bfc34f133a189a6bdcb4505ea2e526bbc9a9190d35d636195f1213926a665281a11995267e4d4899f16890b9e39592ec851f0b9c1474d6d8c7e18d403a825f26be0332631d2fd0b0e15dc66642b98572318a6b5c4b90c3643a26b4c5c30b82198c32d969e8bc331742c38c468aa7154c2f04cd7a902335ca3149eb8ca21964175455393d6154a6b3c9272b3508861108b0088ef28d459f86550cce11da6b0d09324fa0e226afc6710cee25c26aed0cf06a522a60108209115134b6849927d0709147628e8fb91d5206047cb4c63a33e318a500d0531ec24134823848914011ec669687b09ab710e4a9386349ab3321c665818f1309350e21c918a9a5723646a14c3f987e3e8246cc8d926f10d5637d83549a5334a46958f1c9a53065c6944d55843e178a6a9c4d72ad5353e615838f17bd353606d80e71dc535266528c87031626124fbc65b266e135c4fb4d478ada16d216fc2df2b69351677181d72001350e55f8abd259e2ae26a0c0df01c2403a50ac0df1429027e04f8fa49a6334c45a44d3d9cb6064c7824d3b833206547294d39828a04fc7824d2f9f2e3d0c0c38ea89407081c2ba49eb88c2117473749939a5e264c46889eb1405264e4c9889720a934ce7558fbb03263d12698cccb03263292697cfbb13d63ed2696c60d204534ae0ce8f329a53068c7d240d781ae03747204d259a4a0f0a693c1931d110cae195802a9a4b5a3c1e34d2381120df40b94a0394063ed2690c4cd2105347e7da8d1d9d42064c79f4d0d8d9241123afcd0d0ebe3d0c0c28f10989305fc0ca8f8298832d244c28c4102fe312268ac4dd08f134363af817f032e3e5a3afc75f1ed926864d08d0d23712cce34b8b3309aa11ea688c18703123a42686c9a102fe064c7334d099e8a3eec0bf8f988f63408c80a9055209e41247b1814101ce1ec2683cf631eb21b247af4d038d9241024fbc6512cb9274e4fb89d29467197c32880ef146534064ce834e99fb0cdc1b04beb81b22faa61ad0531e7e062c7c74a33946630d25fec56117f91ae635c8f9699e32d244c28185190d2e6662d82af97362e647d14261855e539c1308806998f331c7b68f57038e3ea2671c4df167d332e7448eab0d923a82663ccc71f0a06ec7a64cc7836a49ba65ac06900ca152a652cf291e8a1b2479f4c91855249d2643d05320261b2482d4c5f856654fa438d22510e13166a5e901490270b7c4094c499e521b247a2481390263ee2621cc5b1e863ee40bf8f96988326145a4817f1e7d30fe794817f1eed2d2685a8fa0938b2d2426b84cd09aa27143884b4980be2d22601c44924652fae0a080088ea319643a843d3a0fa0f4c9194b9b97362fac74781811f0130060c881a51cb92e6e0c1819d17352ff62b18aae964327bc2b48a52949305dc3f743d3a7de0f4a516ca2d1492393c0c08f0a949305fc0c98e60945b3da47388187145928de5908eb0946b194c3318476946713549a443d791f221041eb4a05a7de49d41a84897940a29242528ab490bb00d40178a3490a728cc51b8fbf04a23fda409c8971e1a060472847ef90261fbc42995a71e0d01f603e934e8fcb217468387e519fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c2fe892109b212aa490cd091642294c4f788b90b4a46ea47dd58b0b3a167c7da41b38a5e00241dd81b303d24f04512845a836700249e083bb036600240ab804b120a143c1dd81e72d1e0ea43ba837d19c62712477cf631f7636c47cc48b98ce6532447348afa17a0b7a278c6fb06a112ae28784df167e14c490e8dc0805b07347654009805a0f243628009005a135437b86530b8214c46ad40e3866e3f22016c00909aa130c29884d701c600b436283b9115e513494b82dd25861d24255857509ae5134477871100c6371c26a8a330ea21a3c27848af805a10e4071816103ea26741dc8d0a90bb12b4681481d9fe20b4c16b8edc8f6307540eb8ebc86c33fe47ac83611e51178e79b8e97030e3e12125c8b91e5107160e2824b038e072c75e424b9d8a07447a641c59dde3d740e28f8481c71ec4298802d00121b1442e84d709aa178c07187491039038e00486c5005a14c43d8885d09ae13542f184c309b213cc12581af01c5178e994951d00ea0af415b85e32585038e26b8d9509aa0224229933502f655ac50e80f7021634fc6b18e1f1b36381c0719413008604fc21187cd0fa2207c8a683e50486171c961485d8f6200b43628d5910ba00b421c80090a62135426b86c5115e28ec2ba48af90ba00242618531005a1b143a481370aea135426b8439095618fc99d8237069d217600484d50986135c3d8802d0a621b142b9881d0e92365424088532b521a5c1d448538caa199c23d47b18d8a00b421c80090f62449c29885570a42135c26a885329022174285850f0e9212640d88a3b1a552176362802d087200243d8885309aa130c26b85310aea36bc255967290a70024362802d0f6215cc1e3933b20fa218415b83a8905306c444b8a2c903b18d43478d5a8f63002426c89a08f471d2425545ff92425182255c7710f0a0e9ca86871088ef058c1e344719a4e3ca2125c0890495109e22491fa84972374998817483671d9422d402d836604dc0d98009005a341c125842725e60e9c2ba4427a90207a2125c00909b2329409e81af09e622143e587d1008600c426a84d7199634c40c3898503b6285440e84771a1906ce00484d90986135c0d9850f0496371c62088dd0f61092e00484d9194a06cc28784c309ae109c66541b38012136426a84c309ae00b429881b32902371c620951d11ba4ffc3d8850b0e9212644c941b3801200b468384d909aa135c2798ccb10ba010c652813d1a62513406980eb077236ec44287d10f961efc42987a3036612ac77c881105ae40ea016c02d026e00242388531005a19a426c84f31b8e092c5a44471801200b426c8ca5199611c469881d900b111c6016850f0012332c26c8ca50a12135c213c2ad00b101be825904f0d92402a02cc187130900b6683804308a6002427985ff08e200b40d784d709b23294018813d110a34343e687d10f96207c03783b901de214c2138477056e016449483e501ce3162037c00908e2343426c8ca50062130c2798b4904963104037850b0112038c2e9847704aa38ca213d463296a07aa016c00908e214c42ab852109e6371c5a481bd005a0dcc2b98ad918862fb2016cb49037a04fc021802d0b4a4d948079055208a274c12a8427006a45343e8888509b232922ffcd07008600242798ccb005e17fc0d784d709aa13646988ca5027a22146a08d0d0fa21f2c23b881d8772214a23bc4770f4517fe0048d0709aa136424088af1a6251340758dbb23ae116a2e9c4d71b2a354a210d66d15e90cd61288257137e43547df41939d3e064c79e424b884232940a2803108a634c42388d0d0496403c6c19015201603942d283352ad9092e22980e30496415482785a5091249e2125c45304aa1b24414904a80df403c80a80e508561e8c037824b1f923fa415b93ee88ef528c2139054885b120424e42f9a3321262105c90b2d6a23ea04acce118562f7c40e8cd280131b1400485c10b7e0f24298863480131b14004853119e2082c21c842d0986371c17c88dd289a4a5c16e92c30e921cac6718d9509de4cc499785d302e6025416183a885f31b14004853119e2082c21c842d289a0b743a485ff08ee0be22ffc6c519e214c4004820b252e4b0c21c842d0986371c1738da485f30be4671442da4d24a5c31f420b99e200243628d59001214c4678853309863724362842d0a1e19a42ff820b08ee1d7a216c4f3001214c46788dc908721b143af842d08ee520462d8db288ef137c26e84770dfa1d246d4868f0c6910b69349625085a18fa6e4c00919e21b1428e8d59898635641e387492685356615683c70e564cea678c0091ab233c46e3c0ef289933c66438b49032e33c46528dc5a1720f1a6e0ce2f164238ca6dfcd85039e380a6ded3f905bd35662998d59217a35da6ddc1d303aa3bba6dcce671cb6071c74b4c43a58a1e5c22d420b80961b14621810b02ee54740448f3526520dfc15b802b04160b72621d3f9188517fe3b892690e521e1c9b3932b0bfe18d26dbc10b25d536ce0d88fb91ec2414c7cb8efd112e120c98b41298f9604a26d8d3171dfd36ae49383529b53137459f87491ab5116e22d95bb0af62b023d7c71521f918ee398863a8b5716ac3d748ef8b5a23ba4f0c67913c116a635a85a892af036c4ab4959827e256241ac6771069368e339966e882b0d9420a428f81220a3a6d0c13d26b9) (ReplayFast.packedGroup 6 0x18bc103899d0ec218046718c631456126451c90e9093a4c6431388cf0d3625ac2ab871f19a6025440e90fc945707d40b081dd1afd246699f91868ecf32142c28ca2885b461c44b8a2b03ea338c2168373268a01f421a893103b6031c8498e01133e25ac111839929ce318c3058c6b19a510b68c388971456338c3ba8d6903ea058466483bb07421d9c4cf891903b60df4a5a8499199610c405293390bc228e4874842c999328ac66490609457461c44b81f5232a01f449881db018e144c6718a2b0776353a515d345086a10c41e0899127fe41fcac98a2a9aa7144c6718d4f82da26122fbc499086235a404c94ab2d3a17dc2e9c49d0cae174a664cd5117d92de62c88c0b08aa2de2037d3450862236463a8c851a0e141403747678df21c043b34a2b93de316481b433594560cd47e5824d1fed27be1b989ef1991350e0b68c2c940328048004059994a01646654c578ac2315a1c4c389075134fe92e899d1b1934f67b281c91ea134c64328daa81ab03549854d2b8492094c7f449198e4a4ecc1928918854b10cc152899c866b095419a491992320e224e3c4b90442271a131c2630445193e2df872b266118ae327862a9a0718e413e92088c9f193c681462b8c9e3eda314c62b0c5201fa693d52521a9347632b865f0da90d563a083550ed110de21b899c9a1b037c06c8e389a130b4c123924c9a0716847da41cb9eda3b440e58fa894bb29741c6839b153d33c62b18ad899c733dc66d4cd3934e2e52634c369297d2d0e07c94228b2715fc6548adb0b26322a585cb43073a0e7c5854c599a9e0e5c1ce8bae83670e5c0d94c438ac63382619c6911aa930460cd8fa497bf1ccc65442c9859231725a1cb4307322f7a5f6c74129612ee638e8b7b86361ea25b5d3a10f1a02ca153c2a728c52c869939078962f4fbc10294f08ff71c04273419d8ff606640ce8ea8960b34a47dc81951e852c0e37994ba95af595458b8399176529ee1c78c1094a701dcb394a47962e0e6c5d94a458e820b6a056c23f069d0186056806094771964a90436786ce0d9403f4a37873e2c0a519ca33153e0ec45b64a33875e5b3a517c7170ead28b6b1d8b6c8b37166cabf427f84fe00aa50ed32d1865166e2cd859f1f6d144e2898c2c87bb0f748624a158cae197c36b49d395ae58224e2c6650e1a004c1c4408da8c602c4046849c90a7214c24095a8937f15d426a9676935f2dec7aa43d781520f5a494ca371d9d16a618785a91251268e2b08c5c932731740528b4490271a1c3c340ad90260ebc05642978d6a0a5a4acc255049a091c7de49338d6224ca49fc337052a2c12499c8d52d7124a613e89650d6e28ba490c68104e61ea2477cf1305a63c5a46ac4390db122be09b87e584660d3a00ec365078d006e00e801b02ea1f9244bc049009e126242ec23d005520a6432890090272a6c1d68a7a8f4724cc1a945c98afa15e455d45a98d6e02f495b450f8d12570a1e8c5a90cae46a21d5c8d50cf25aec45a42fd85ae0bf204ac09517250be61ec8c6883df4bcc75440ad87622daa030cc3715e60eac5d140098012018436283b70776291c2df85c10d8a3664b048e1d0b4a27ba030c009015a480462f83a3077614cc29780610d8a0f4426c84d50f4607bc91c830513460be21e8d2010e52130c297878707a2194432b893f0a16125a0f7c0ad0012480462f806107460eec29886c509b213543d19239258a0be4076850f24c207ba287c0ad074e1b14004806107760e8c9008c5f09b21e8c26a923905f21344024844f018614aa17cd2c50a620be40bb885c894f34f47ab42ad84ee547a030c061015a1ca4261852f00120eec1d1920124d2317c156874d127d0ab627783f30132204a030d3c1001202b42b98c5f09b20eec299852f0746018428782ad060a24444d1952f112d0ab626c83bb0aae59c40bb916310510186056857309b2002436283a318be0eec2ab87290a66130c298852f0716337c48882ad145a26bc2538061148a57f42e442ad855a04dcb3847a389aa1ca426185310a5e350c3d194ea912f1d9444b8d1e90d31124599485da376489c2d289ab13de3e622e9c6672b51129e42e8d03094e3112130c5a51a3906ce3398454815b00241db83bb036614bc29980ad04c2317c2e9804910d2244493089208ba7120c279857518b63ee481f8ea91dfa06fca4387bd1b7a1f3c4ac8f6084c302b400481b30a6214cc29783bb076e098402488691772241448892c5243a518c93081ef09b214720f7cd0913de23440f791ba84c306cc130844900120eec24c849d0a161974b498ce32d1e1d7a130c0ad001206cc29884c30a5e0eec26a84d70892120c36284f3093212743b292ad0a1a142c3288d432a4e0ab446888ee815b00240d985310a6614bc1dd86c505f2030c5dc80ad258a174c2ba88fb18b6416c16f89ef09be137413045d38366002429983bb05f2030c05684c308925a4c24b850d0a16079445784d510a6174a41dc4dd08c506ce00483bb076e06cc62f883b10d2012429785331222033404789218aea147241dc0090366317c1dd883b0eca225c7da8ea11242066c829492189b2347241dc0090776363a255c52f0a6651ea0d9c52f001206cc02484ab22c614cc48844ab80120edc1dd81b3278221a402482f3071614c42998911144e2ee441d9437019a59c490e9693011e)) (q (ReplayFast.packedGroup 6 0x924167c14f083e0b3a1f5c60710b213e43aa426984d2338a177c285230d09a62898b4700de0dcc1cb871525f222d433984550d3e09a44ef8b7f17964cf414295cd0c0231d41d48b3114aa37d4243965a84d319cc2c8874b08aa0bbc13483eb0d7656141428cd287d719cc34f874b0e2a4be4459886b116a21cc2408b7929fe5b149c395cd22b20fac51d42ef96be25841428bc284d31d2c38a92f9116621ac3398455090209a435d9585050a2e2c9d884f512b909a633985910e2a4be445a8d1b16f2320cae6860b25822caa0d9c71b10da1e942e58fcf0f0104b638e929a80df0da462c812d00de338c43280130366329c6878ce10b223224b2980c70752425c3f982690c5a0fca134ca4d11c212620d9c673036632a46168be119aa1c742de873908ed06ce134860110ca06cc316862f05de1c745e585911786594c06383a9212e0fce488807f03ea0f12177c67305dd06ce300867303660bbe97c88b510e6323c17982afabea461a134c0131a1d04b60378013085a02540968c2d172a2f8413b871d042f350c134412d885a304468788650e82180410b862d0c5e0b6c096807f055e30545d7823114a2164445a8c0b10fa5934a8742af984e19cc22a8b7f171a2d7c57d85bd0e3a4a6c45a85032d61085e613867303664be487688b5116621f44398c8f042e308c5b491090461085e613845516fe2e2c5c68b5f10b2140c4ae41b38e3a1c6c5eb406f86d2219403781b3015a4cf482e812d0c46189447081f5123906ce10b8ca3194e32a460a81b316fd085e0098369055e1cf4392876b0c0231646718cd3042e1a8c6af83f305de144a1f9cd7b19c233346218a4a85df11548c2421799c6334c289816d04ee1a8c14882ef142e33846668c430ce61c6c5c8968521fa1ea42228447042d0bbe39b8096855f1cf4391938a842f093410b42698ce61154af687a880df1cf400983690e4a1dac31186170c4a21948c380990d76250403f883f0aea0fcc9a640398d8200e2009d33f002609a49e5826905de004c03782af0fde461c26e84d92cee2e62157c06f05de112c32b4269802601bc13482ef055e19a48c386b50d0e177c0ab81e48cd319a48c389bf0a3919a61598656855f004c134806f055d195ea3181e689031cbc5ef42ef802612049e582ee8903004c134807d00de0bbc3b8872910261a1c43384cd055e461c35a83b706122244b06810b27060d3a177c26905de112ca5a801300de4f8c16f82af061213542ba89bf0d1259c424081570bbf279c3684477897a4a6a225c269002601bc18782af91aa11dc2a540978e4e25aa009c097211e004a04bc26900260bbc037809707164e8422586570bbe0abc5cd8c008caf004c13480970716112c9d0872905de01bc26c87ef259a02ca225c2690026025c1c593a105de01bc994844b27c62d32225c26905de004c04b838b27424ca403784d91aa5025e13480130e520bbc03780972402112c38f84d913420bbc6d745df9b5a2daa225c51d0f0e1a5405940978fda004c13482ef00fa01bc90093290e524b2c90085e1133e029474893e3044625ac16f8e7f09aa1e1410a952118c5004e04b80130896424c585444b802601bc1348cb505de025c0b8816f0716177c9f583c3078a067401588f5123615d422591e68c1f26ac8df4013802601bc1348097212607940f3866927f2518c3af8575230e5a4c9164013812e05c41348cb5002601bc1b982ef19c6461c8c2871525f222cc43585df0c1e0b7c26e8d811075183e290857509ae133426c809f1b2a1cb43aa93b10c02487463145dfa74e52d204bcc5904d20bbc03e806f0cae461c04b851d0ebe13740ae81e7126e3624a4040978cae144c67187ed0132059c8c38483230a09a41b9806f0a42177c6699135018e025c0f145df8e2a4be4459886b0ce609dc22a87a91426285c62186ef0dd225247dc90530eaa177c072860f0c223caa32bc26906e614842ab857509ae13348c384490cae338c8c287150ce64b3c2898d69226a334c13b84551a8633546c287a90e96457a32bc57500de09a48c3844909b213542ab82ef00fa44d43d788690cae0c5c3d147af99c61fb4224837305de32d403e80891a4a05ec0b1836701ee042c4f389370832454c90e8a632b261a6c401953713de02543d78fbb1372413c7b189591a7214145214d55868e0ba26a9d63f0f17067c3c54d1fa0a6136468f4d4f85e643cc6bd4d29a882362a664cf331f4a05fc7c14c278e6e1cd46504c118d3e4b625c7c23526bd2c162b18ca694733a44608903484d34aac134483b8aea178441d82de9457451c83983768f4711c47d047639a522c1481a471f9f063e9462481851e66136481a42698a8a4654037876307861c7c13484392a5e081c4828911230e26943b787ff07511dbe2fa945b2d391d862a2854312211c7e1b4806f078d197ea9787a2885b328c66d9091184e2e3c5ed87390e4d01be99f865f085a0ee438f83bd00de418238fc65f085a0ef4037865f02c2279c21683bd0db2354a037c16113ce1b641778cb500fa076c6a8893100dd197e1b4842c8caf338c66982f5133d10b60b081f5085a4e5c8c3862713ce10e4319892e8c4f1ad444b862722a61b6a313c6570cbe1b42216c1f502c24cfc21689e7087226743ff933f085a10e448c8161112e1dbc1e0838b2bea279c0fa892f0c4a) (ReplayFast.packedGroup 6 0x12140a787ad10fe1fc413b8279045d10b68b5805507aa004c216848709ee17741cb858b09f719cc39a86a518fa26d44d887150c0e158c97c89e5259e106c45a88b3048e21f4439886b0bd20b3eb3382cf2af510b624385dd072e19cc22a842d0b9513de2c58c7880ab161c2a9858707aa004c27d84f5072e19142c28673163e324c4ea89d119361ce438a860713ca1dec45a88b310fa21cc43584f70bd617a436580552af5177e3228012885b07e4850919706020ea21eac013085a0f5465f8cc51842320433986a1072e158c0b684430c8a330c97088b5115a21cc42f85550dd65aec43f95cf17110f568b583d50bbb162c63d43d587aa121e2c58c0887ab0f542c58673072e11542e5933d0c0208fc34f8c7d0e5e1c544f2877b05e622cc0fc95cd13d621ac24396c513590f56339839708aa0f542e5c58b16ed10b6216801287ab14fc392873d29fe4174b52802707aa49cc9e745ab97f229445054591915a217c45984bd0ac6558a216c42d22d6154e2c28c9c8a271a5c35f450390d61c64338860b2bf623aa27dc585192d10b62c3842d09eb1614609442d8b0e19140fc84fb0e5610b427a44fb890e13d61cb84bd0ac605b42c2803b1792574c5be442da9fe5734011802701320fa41d480b1085a1fba243d4ff267a5734a8d80ad0046026452983a927f242bc3f743ab8b760eaa23bc39d072e2eaa009d33f002510b69fc924b01590dd618d8862866359dc87484c885f31cac84442c986ea55ba145c607073e09a617a89e481171a3c216406f88360b4caa4403d875a28aa009c08b00de14a40458ce104d22d143408013195201bc5f08c4324d622d468d858519160b24b6b803d19b61dd411294cd05161a245f08b452c821804960842d19990b266218ce1168a1a0493588ad10be16146458449044a28643ba816702de05c4288864d007a336c34494cd23be0a2ca31884108f500f66708b450d02310c93588b50ff20e7c6a791f9254e025c6664013811601bc294808b19c20be45a28993059200f462e8ca9002606bc2ba8be1097a0e7c33f86c50e3a5b842c288b5116622b445b9187108a217c3ec86b511764b6caa2808d07b2059c6898e8f1d4616ac27d8553035a22641dc811706623a2a17cc08b195201bc62e84bd19c20a045f082f92dc100f6045806f0a5201bc04589a30aea4e9c4c98cdb230e353c01e42f9915a217c17c9544874b0e9483c42f982ce4412045c08b00de219c045806f0eea09a423b89970b0e277c58289c50b1631d4a66828b1796329c34491df28c610b4b3b82f9193d120604d9676885b0fc42164477811609a44cf857518b6461c2f086b5089702940468ea8885b1caca90435981b6535498642efaa6e0d62045c58700de0bbcaa08bcb16620e641d1921927d64e840458c9f0452494473b43f9873231aa1f9c60b25810bbe1348b0b00de004c2c38ca3194e2f2c598867320f61c742c588b5116631d43fc887d10e621ac1778b7f1156309c1f992b306e50bbea7b9629024e327c04b8c46855f40cc27e8f5a84d34e9c037c06f0a25025e106907c80df01bc00982af06e6120417782af06e609a40378729131a57fc24080970d0e21d44d343eb86361c644314269855e0dcc240806f002609a4177cca91a8612f45f0838f06361c64431964518ba4e842b983a7168a09cc1bc8817100a23ac66683f120fa53b42744269855e0dcc03782ef04d2589490095ff132e09cc1f58bdb177a2f6434f95f70b7a547a1f5c48106361c641f595f702da0de440c844b102d09a60378729002609a43a5905d267a276c142843322ca103a177c2af00de1ca42b9847705de57fc1b9806f0ee2265c2169187018e1b0c3f98b17090e0fe44c744878d1a1e144f796d887f317744f786352c123f8caca82151d56029462a42ef8e9609a44ed82ee84d30fe41344477a11a01ba216c42d134e05b42434377897a5912134c2af06e61204671826912d50abe103806e84d343e445f8815185106ce3a083690ed21db443286fb0c6224ec491406f8a2601bc0d98ca704d233842c88503191109a66708c5917260eb439b9147117e20540b68376836709a45f0847704d206cc66a831b06e632a41cb82af18864b82157c715116612f495d41b3802601bc1348c6906e61c5424085e514320e5c2e58b9529820a141579599267a49cc37d870f199a180427a8679036622822e5c26917c20c6c65483971a86310cae884bd0075140e18495f4855f1c54acc823f2a2a0c0c45087a50a0509a6134806f06120aba281d1d30ef61a044b844f5a67a1804b62875709da0d6c9fc80ac84d309a46138397131e1c9c4d3447780264aca134c06f002631a41b9848104d20fe61d689a684d30dcc38a83970c820c6c4c742178c0e2792037c06f06e612041348ca91426285c6168ce119b61c5433983970ef622d4459887d10e621ac10b8cd50c0e1a742f595492af613dc2f486cb00ab1d54123814f06360fe402a4217842e09a48c38a190509085e1348ce100de0dcc38a8c2d072e336c5ca8277042d09a613483eb8b0e328a134c26900de0dcc2408477182a30ac1188c590e2a4be445a88b310fa21ac1f5447788ee2d1a243c3ad2c160dda23bc26900de0dcc24087150ce60e5c3bd88b51166112e43e887310d6161c1f9c9d913ba3284303957b0bd6552442c96670eaa))) (q (q (ReplayFast.packedGroup 6 0x1fe44228681073a3114052907125b6083410a83d9191a16d42db84d712b5046e0fc856302362f546408b89197e0e7438e84430ce61e0445a88ad0ff2217c9d386110542450c3758d970302155208dc563097a16140fc8bc916fa325c339926b116a22cc68d87f910e6191464d87330a06323408d856d243a06ac3008835165d046e622811b2c522cba216c03b0026161c2c581f9178226dc5bb86ad085a31ec1e88b2908fa007461e447d8ac64a9445a826f0d021104a80967918ee16f49878c78885b2f041ce8b770ce6212445a87f910e64e9c59485cb0bba53dc093883518ee0f6e106920a87a30e84af3430d8d1211f20d5c3a121260f0c85c8762803b10b40fc856d247e1504a9d89012cf6007450a92331265046e1d09093078a0f0c0b890b9061a02bc1e8411986d213141a040d786e206bc89591550162059c73a8e9703560ecc08d81190fd60f6c3ed8e5b03e2077c06b4627a5ee4b8496a8b248c4b0e2c83c46178e4a14fc2b6907d07e21cea308c58b0b0a2cf22fdc601106917de5fd839916b117865e38399165917762b188e7116621ac5e08c8118fa1c7439785dc8423239c45a87f905ea0a8409388b90142084479545dd8ada58bc300860b243a31da2e9cbd307322cea27dcc7f073e2ca227bc58b09f613da2e5c5630efe22d43fc85cb1712314cb138b3c8b97162c2e58c3d2c4e2ca22d8c715097a16142c38949188916ae5fc871d19f5169e05285611d51164642f909b1161119e33b827302da0ddc2b08441014a119a2a9c44112ea0e4c02a44c98ff2589a254c2df27c61472150c67705ea09bc150403b802600ec2b7937e86f705b4220856100aa0dea13cc5870bb9015636f8622807701549de803b04f230ec2c38c1e84f301549de8278890f3e9474881811f050fae802811e87a358fc3c5809e87573aa481a819f1e8509e60098055007609e219eccfb19ea181c67c430b871e0e4c588427984f207e4b2895e52a5e1fb408588fd226909e613c82a783f2351a13cc64504f22ea42c38b8684f309e415382cf82da33146398bfb0e6612f41bb90e307d50a9e39785cd050b161c5e9427b99f233d463985bd0cea59e213cccc10b0e33ea01dc055277a00ea10cc4c90892477ca66921121d20a9c3a8403b80aa00ec00980bf83f216dc44b853d0a82240431383d1003a24ba01dc03b00aa004c32280bf186e30e40098c21097a1ccc0fc87150ce6158c3bc88ad10be22d468d88b3176e140c6189235180e55140b381e703ca52049fc89a0817f02fc2c38c1a817f1a7c05f82310aa6161c5b38c1d0e2a181c2b185a70b5643f205fc1f90b0e30745d687150e5e0e7452888b310d608643a582850d7617040fc952f0c02182ca3985fb182e08dca2d84030e56250403f80bf0ba6079a10cc755025b14842db403b80aa00ec2ef82ce8077004c02a874b050a177c0fc812d043218041cb803b198632fc5c48bd50e2a19cc13b816d16f500ee1cb827917462fd42b184bd02da0c6c01d95d084f30e5c24383970d4612a438a873313ca4be417988b32a260f1a10cc1f90e961aecac294730bf608dc2048403128201fc2da85b7017e135c2c8412d802607e43a582850b0e0eac3a58285072e19cc22a8b85127224f457d8b5d0e2a1cbc45a88b3115a0c6c0b68873100a21ac84d83790c9609cc13d8279025a2bf425f84c10f421e7c42b87e30432599c3aa875708520c2a10cc74b0d765614300860b0c2217ec10c840908060cf44a089052c0916462fb81e6859f004c0fc83970aa60b3c2c88cc3197e32e45c487150d3a181c13b856313ca1d642d5c2d3083516461cb859119de282c39c87150ac612f40b692e1129222cc637886b246a15b467385b1230649da2c8c3970b222e7c5d3869d0e72181c38a856325f24b3c45a84f92d610f5663692350ada0f54672459184ee0e5c25487150e664be445988ad10d6217c84d859111620c6c5df8bef0b5315b4303962e89530e5c2d58bf9115a0c6c0b6909b2ba10b3e05b8587059e2e0c2548a0a859f0e5c3398455170a24e449e8b8115f61c543038563116a22cc4f2841b259e21f4439886b048e0b3c42c455383f254bcb2895e50216257a27ac7150e66158c18d8591253d121e5d38b630e2a1ccc18d859114a10f56305962e87572e0c5058bcf06db1cbc2e641f78e821aecac2853f2d4a25540fb836c850b276c142405580aa4e5c02a80130756537435b83d4890b16a41d443aba2e6004c02a84850756121c27a8c20890f161c24343ab872e154c2b1816d0bc22e246408cc30d5e110c38a83ab1962188c92c861718a5188e37586e50dda218c2aa46178e2a158c9878cb90b7a444c3408b3d061e285489945e18b0a12f40b68563072e326c39987150bc21e04321851107d62f222f0c1f9097a05b4456885f2a8a351c62245538b16161c63e8b7709531c5413b83ad0eb112160098055085b07e40d98369232e15242a3882887ab54641d44055a67e004c1ea8055085a32fc6628c2113f627fc6408cb9163e0e5c1fb8cc30ac605b4392853f0ce6110c2de88e7116a22b468d884510e6596c42f8b3d0aaa12ec370848518a615b427383d907e24db46584485894a1e9c36583d90c02180c9ff8cb087ef16f433987150c0e1cc497c89e5116a22cc43e887310d617ac2f486cb2af61d5412383f70952) (ReplayFast.packedGroup 6 0x1d84959425b816e0844103816f047b15746628bd5167a32fc629867307a2029425688b5108a156211dc5f7073e0e74589422f8e4618b41f74211840e07deb2f81e3a74e441cb29816f184233145ea8b89197e09dc339831b0ac905be2bb80b681c7038c7fc413b80f221941a78d5d04b201c4586411b813221940bd81311b550466140862481af54fc4d040c781625a1c05940bf8042022a05bc013003a450401d401d80524ef400e40a18d6a518c8ef808c80df158c86f86268053007401d8013016e004c00e803b00de031c05f81190026007401d80bf00de4e9c0638029014202fc014912b064a07e4a9789c50eea1d2c606811b0276035c08cc5871979035e9d3811917a62fdc5b08b1117d21cdc38b80d682334e9c6af869f03f254bc192874b181a046c300816f0e5e04644538d1b10e61b342c38a5907e62cea0b7cba516aa0fe4674413b83f254bc30d8619134a01fc2db85b508121dbc4a38a991acd02861428fa723da120c2c389f913ea33045c385d3167632dc38c867704de0bd42de8607191e4e74447888d06ba0d7c43d886b0fea220c42c87550542111420f83fb014220ba08cc71902dd031e05b80bf19f24e9c5ac85f7018e2fec0fc8ba902320cf46358ced02760d6c1e385951322462c2db85b509aa48eca738b7329bd04ee67c8ba90bee2fec5ac833d18d633b467d8719067a09bc67c86a3198a33ec39985b70b6a148426a875b114e1fe413d82a10d1e026cad54119a74e2d6419281f92a5e27143a58c0d023618046358ced0b6e16d43958d2081af0c940fc952f0e9605bc60688a7023621cc2fd40c7817e00a69d381f92a5e04641a0919703ee1ffc2a3825b09a2090424c80290825027605288ba80df004c01d801d017e06bc04e93a70c8a031c5058b510e2a1cbc11d88b310d605bc05b858700de2f3a063c0130076007432293a7017e02740d780c70422060497c88b510e6035c05b806f17a22c245ae8bcd0c0e20d206bd3a70302084497c88b310d622d443981f92a5e13fc0f1813a818f004c00e80bf0b0e027205bc1f92a5e031a04ec5df0076004c00e81f92a5e0c949d3809d09fe1d2c606811b0c0202dc5c48cbf1986060459e86a304d102de01d93a70026007405b8a0b16a21c54399823d0475027601d801303f254bc04e80c7891e257a05bc01d0076004c06380d680df158c05b8371073a1c7494f8587116a22cc456887310d6417c9d3800d0f2601bc1d98b8312722e0449e8b850fd619cc20d92cf0c0e55ecaa4824714aa0d7ca74406f8ac64a7c45a8d1b00de282c6598b370b7a1a0413795db2cf232b491a8c4c80df158c94f88b510e619cc117806f253e22d43fc8b3529ee58a46559235189508be2b1929f116a1fe459c94f72c5232bc91a8c4e813b004c01d81f9274e02745b18bf917de2fd458986a9051502762b1929f116a21cc04e8cbf1712330c65c8b3d0ce626ca04ec563253e22d4439887d11661c741ce84bd013a2e9c5d1894d173e254495d86730bd6552434e8607259e0c74123822f14aa14943da409d897a158c94f88b310d622d43fc8d1b0e3a120c1da9561063e0c7404e829f059a2d4caed923519cd0b3639c85a8853f1aa42de8b23053e31bc5a9826f2cf10a7e35485bd10e621f42f59549059a0bd4b3c8b26813b1aa42b1929f116a21cc3fc88ad073a282c14f8a5716ae19cc13782f52c4e0a8441a94c30d9e0274070842b088a0b821dac71d073a33bc6798b4f0e66589c1ea423b8ac64b82108c7150e3a2f420f1c0c703f254bc192874b02de3034397811b171217ec59e413b8302120c6618b8517a227b44f88b390d3e158c38e884905ea43f445c88b50c0210ac3fc9629042204ec08d40c783f254bc24780c705b2548c11d817103c6102450340d7802619cc00e803b274e035c38a87330ac61de411ec8b310d605be0fc952f0d760c943a58c0d023618043ab835b06a20d4c11e85f50262290208dc74b2256564ca39811b080608dc0b781310d8d046e3a5959328e6102442e40d78d76120c06b811a85c300446e1411b8b0e2e9a06bc56306e206bc2c386a30e9619cc5fc85ab16ae0e74424887904de0bd445c88b5076a43f43fc8825085658a4b6395f8803b4cfc00e916f22d6007601d801d0026035c08d41ab8e2a587a08dc56302360b842c28bd5167a4a9445a8d1b0356330c2168cbf061221d436c86850c024b04658442d8ac62f5459e92a5115a217c459886b116a211468d871d03f243fc1f98c53196210b425d86e70ada5992216c4430aaa059c0f381e528c64fe430743d1a54a5b8459342e1823607e414385631792320459784bd254a22b442f81ab05c21adcb1c83092c9e31141759545068e059c0f242e19936158c5e48b2f254a22cc435871d192e1ccc19291552a2a059c64985a90b61035e2c580d683030e741cf8b0881af004c00e81810076161c27d81ab18fa1cbc2b18bc103022ca495288b70fb222cc435871d002607e401d82cb064a545427b8c7b2c7230f405280d683570c9408c804d2365060601d8013023707e4954401d8076004c21682250ac61dd40fc811b07a200745ea8c8117122cf42218681254a09bc45a88ad2b0e567cb61885f0dd632e465885550d621a14ad7816705c2079a00ec01d0b0a2f2200ec58503f2275c5be8b2f04de00742b192a5116a)) (q (ReplayFast.packedGroup 6 0x7e40668119078207dc20480090276076c1e081f9035e05c41d0948f032e15742b18cd8827704641e083c7023607dc06681f503e604ec1d4411b867e046a12ccf5d1e6e410481d813d01f20b4a08dc3c107520f1c04981d903ea07e408c85750e9a046c1a7833d00e209642554093823209741e380cd02320f040fb81f503e60ea4049813b826e1d34877833d069e1d34a3088cf126e09a409d4093a7ba0f1c0fa81f30232024c152c74d067a22bc5104093823204dc04940c38d924162049c119078e07e41e083a927ba07dc0fa81eb0aea1a5c3a690ef008e0d3c406832728c2024c06183d085173d0c7cb8189206907de08c83f9078d065e17e901304a640820b2cf291f42065c80940cd823204dc08c816503ee0c4c18a80cd03e60eec3c4836f126e33f2066c0cd054a04620fbc16502320f1c0f981f5019a0f041d181db2d120a2c1c286d904be342a0b2c0cd02320f849f183fb009e10c40fb8165120107de06683c707c20fec08c850b0a0e0f048ee804f086223dc0fb96070486076c36281af0aea316c17ed0131dfa3aa417e903e83ef013c21888f703b61a248ef8491082247fc0fb80230b860fbc3ba837d07423644a4789f687f7419408c43e186820462145c517009e0dbc26184ed0a3210bc3a4890106c20a2a1c2c1650a5e25fa150c5710b690a2e26183fb081107de90887c0819b04640fb831306120c3c18a82a10092518c19883bb03e6077447b8385019a4f2c14540cd824214bc00f851708020332198d12702310a860fb831506120c4c08c833103e60a8409b8a272c660b6a145c25b05150cc60f0811883ef04640fb833102320f1c0fb83c103ea07cc3c182a107f21b644ce843707c1107e8058ee32012270c7bb43319b3a204a150cd0b023107de1e381f3023207dc1e0848f09de107ca408331098a1a2c104887521de0a8437d930f2a49107e1e083310d12484402481f503e621d4a1b847f041243bc37d841e89df0f1c24781dd069d11fe34482c308fe10dc5a544c5a952048224ac6592345123e84a811886c31ad4a6f86d683ef046412e83c703f204640fa85750d12484409b874d0682011c1a781eb28c223540fb809281c70d840718f28890b3d847f9902120262fac77e447da402031a234c0f108d10b8626182e0854b0974152447788ee06640c18e5488ef395c0c68f4688d30a7caa1413b8276271a104c2092b41110e08c825d0e9a04dc0f280990cbd10b62fa91ce883f349c12c963311ed104e26184ee88130dbc947419b8336065c71a41658a6605921ead3f902f10e161c18703070a0a3489c93dd03d60f5406643638ea60d8a201c45f0a350fee1fd836f09d90fee26a8bdc85b71d3416d43f9a9524fa20f0c13703c10fbe3ba95b0800300c401780011c9a38d49828e48859b11dc53d82cc87b710a408f43d5a7d619ec1e8c02b12265aca1dac517009e245a150d0ef0e1e1d3409b82a10a3d0e9623c953d19ae475a1b7c6f30df214621afc0431ae50b4e21589c8854b026409b874d0cbd04cea9781370e9a04ca140c28111de0b4c4428f5285033d3c4428f1284d30a942fa82dc82674a84099425b84d2096c140435d8e9217fa1a0c74d06790a3e049828f09290cfe12e811882671fb448b813302f50cf609b930121dd0cc612e83a88647080c454430ba70614aa170d3f909b2146216cc42909c90b3e757817f1d810b3623b8bc6855b514486b833a8547157462b42a18972233a14fc0f1067e11b214dcf2d1ef6061c746428b847a3e0a13dc159248508f66888f32843b085433e82a28433061c7ca4119a67e02dc08c91888423181cb0f90fb1b4507de18483c7078207cc242416f85ea22e208cd3bd023208440b7823d03ee09ec05b41f783ee086490080b710ce15ec1cc8c5318420c6c13988428433086459e41f7816e16644b58219016e2cf46618529197e07dc610831b04e605b41bc88191036346c42288730b020fcc10e8c52847b02dc108811902de15ec0c080b70b3233145ea8569253e22d445b823d05162f5494f88b51a362cf405083312cee18541ec906918c50a2e42280b7198a2cf434085990aea314c05292db0b020f64610832308c508f605b8cc50ad22f5494f88b510e6346c6618b3d197e08f41f9821d99622cf490e808b20fa180410e8835162e2e22140c397146d07de3a188a28233086408c81f703c71ca44c64119843204644a181e2823302dc2bd8211016e046414083a72ca60a2c2bb8cc317aa32fc6298c2117121c641c7831b02da110433a82770d46188ca16428b8aae1e32140c119042202dc2cc91072ca615742ba8e2b050215dc65f8c5318422e2433986a305590a0661d82cf19f5046614083a5016e16642ae85750742046481a4285a6fa28b20c0c1810ba509a612d830b1769096e1cc838f073a2c6a108c211043315ec05b4211844a0844103825b0d6a0dbc134868927a60862134c23b016e15740b78cc517aa2cf462983d10d02110405288b51a3621143fc846907b2176c1348cb084f716644b54269842a4b04a85829a84b70844103823b016e157412d82690aee33145ea8b3d197e4a9445a88ad0ff221cc84d827b171241ac610831b250509a6103823b016e15741d4816f198a2f5459e8cbf254a22d43fc887304f609a45c4427ba9ee049c41a83db196109a687982d9009a) (q (ReplayFast.packedGroup 6 0x27cc4ef89e313d21814a1d8d86803715bc00d40b59aae12d200dc65b01321c2c37f8cdf0b321e742db84d90ada50f4014801a8133089408d80b50ca61bdc0c9825d04c241b42ba8653000a0f64331809908f5097612e80b504cd064e11283bb044a0edc12e8193016a0e64a05940306e509760c98225016a0e6437f865b0cc61c2c369879d0866145424b91868327136408dc11b0ca61bdc836822507760aca08dc19302360acc1128bf107760a620c9c25d0449046e15982250b7e171415883bb0326196c32986d10235064e11282c30732196c33287051932064a112c0b507321bfc32d865307021b543ce83c9044a282c718857b199d0ace05a82b304ba099e32d86530da2099a12ec39904b90b0e05a8574856702d432d86530dae099e1cc89d31c3a16946cc411b9c620e6400283d90b7e17046f582c317c502d605a84d9023602d42d694a0823702d426c80b50ca6196c1cc85bf0b8a0e241588c990da2046c05a82b3071216b413386ff0b820e148e094d9060222f21c4c2b30cb6194c36b83990b8216fc31a83c90dee41b43328df720f22fca159c6650e1a0f2c62f968f056615c41c443cb816a0e041e4865b0ca61b5c37f879d044a14b46b4827887030e6432d85bf0ca61704131c6d70c6902d62b7826327f202d219cd07902ed098e1e585b70dfe1c341c08ddb04c60ef41a942638cb60e642df86530b821b5c19c863504c50f2e1f093f90cca0f2c38683e128aa0e1c2db83d104b637da1e8c65b073216fc2e283d12a320ef4158811a87c316dc38586ff0a320f2c05a83ef03f205641f043ef8ada4bca1f0c399000a0f6432d85bf0b82170ca8c863507a22414180843b2886128420b43d18cca194ca1c8338879716dc1c0c3b907760ce61cc865b0b7e194c2e086d70c6a33fa163c45d1c390a6616380050b7e37dc7188d19053236d2161cdf71a960ce46da426384c6199432982c3000a0f642df838084c7171413141b9837207c21ccc0010732196c9158225079614c46b4857e879714fc1cc43ab8b162aca1ccc6ff0dee2ec21c2cd29288235940c48d36870337ac6d3897080cf01a40338a0c84333a9410c8f40852b3a5c7eb82952001084638a821086bb4ccc36c434394a631020e5cd2b137906fe1cc8a8c836b072c0df81b51d890cfe19080b0867b138c921431781e60c5a198c46f0d310c46342952085df0bbc1a9430b8bc20e741cf8b0685ff0e741cf8a5a85fb0d3c9f68240833b067451c419b8336159c2b48aae83372a9c2b58ad881c724a40cd8adc8127332407180931e390b3e1678ec8851f441c147828485f71b6424f86d685a724fc7f042a5873a0e5c54142a38042088a147c3ad14660e744bc428b8f8a047203cc07500f2503a140c16d15390986079811484bb326405a41838306121a12cc6b9090908161cc838f163107de03d880683e705dc4d041e591ea02020f0c6972aaa1384ad54193816a11b20bdc0ef2c2d046608c8a0a8267081487b822a82330004564811915e1043609c8025021a4e9208cca8909ea2a6a02dc55d19e1005e0bc82c1067610cc00b400180b607d4000409980b603bc000c00102be046409b874d06ca130ca3089370a31016e04c81330952016c09980010326046205ed2c90d2a5344a3840998266136408c800100b602f40b1819303c20e8c3c18365026e4a840f2952f0ee2130c297897f013205ecaba830a83c30464000813300b603340c9c0bd078a0e9ca318d8e80b707cc08c8001026602f4296805a817b058c13381370e9a09740f281e9254203b449b84cb0a3d016e08c81370266016c25481e90092000409981630232518c074808703ca265499a92930fda244c3a689ce80b707a40998001023213640f2899503c209741b283a912120d943a68291132a002404784d50aae0124261852f09ae0d9c05e8a0b032604441a1832706ba016c9a18d3283271c442ba865510a5016e3a69461278213cc0d7852b0796102c02d8605212102f605e874d28c2135c26182910aae13cc0d783110db21a2c32e89330bde4d6444485c72a4a0f2c02dca090f46064c68f8a1b106620b440f88010f961f7417f82fb0502016c13081f083c3046409981e90002012407481f68267046412c8133011e078212cc25913424fe40f2425982320cc404481e1826e1d3412e81e0826704cc08c41e18fda0ed2061c0c320a104ce12e813303c107de297836683e70da400041eb84aa0b4a01bd0a5006d06662b886932aa9064e0c98fae8307060cb1b8f6c8307060c0cc8e66834b1d346d541a3a0423cb40d08e8c832f0eac0cb81a50346394a09dc13b051606440d18f10832f3a440b8c1a11e6504ee7c18f33031640d208dd60919d60e02071cc4903123db2066c09f1a7639d40cf8f1c8003000408c844303e607d409b874d069e0cf42978a268127060c788408187e21cac2764001823204dc066809324020f1c0fc811907820f8400482a3040e282c0fa852f0a4236bc39483a707461dc40fb81f3035e046c0ed897f0fda026412182fd00021e1426a93e70452038c1218067278213cc0d7874d21de0d3c11b892728c21c344ce90910102533c1fa8259260a1a6c31d8eb51dce3b5c19b8be4823748041518daf074e0e8c3b893dd03d634bc3c282a50e9a43bc1a794610e1a0a3a049c11923d6046c1e3809303b2) (ReplayFast.packedGroup 6 0x17e02f845a86db1e742044355816215bc2d7434d83fa07ec03f401d803a1624558423182da08c2026c9730a7e0da4025804d06a90d0e2a0853d12010a7e234829f04490cfe518925d12010cee236899a80af107422f834d00ad0a76340822929e60a72158c04b23e502560008095082e05da04ac4c309064fe430f874f12a613cc392800108f6260c19f84530ae602049e88c59012a35f469a8d051af205241e440958e4a130c23d874f12a64ed419d9451079e0f6402584af056201ac300809513c233342c78ad0867f4fe4501861e86231af411f85fd261202b41358433110e057c47080eb05d10c3619f830d050e007483b8c50861b2ffc99f8c53061a166401d8aa5075e0c44627801d18a22eec9469161118e184c9cd8c4c867f2dc45dd801d18a20c341038c4f067e45045ff433fa67e0db4629401d803a4cfc62943118c8a0c3200ec01d0b1e2a9200ec777061a166400e430d988e15ec2bc8c53277a30f2153ce97031a3e12131c81d200108a6340877a818f15741e88af2816315bc39487870d2a1944840838b2402485c9cd853f0a5a14842cc9141007605dc3cd80b1018e05dc11482630b4e2c742c38b1484c72a442c78c06818f317c06380b325e60d0a114c16d12d208a42c78587154908a65df8c5318e2319418d84bd0e6635b2058c17701622d4c2c38b368163133c1318bb3180a30bc2b080a5042a3dbc7318229004202c2131ca0b054e2bcc5648aab15be2a2413184bd06ee1c5c1ba42a78b1e3e5c2b08c6e833315b4b2b82a70ada0c440cc9357061a351c24787fd220a0cfa247d2350ada11242a7849d29be430c32e866109ee54f21f6c6f50e0e13aa188c2a70622194432e86610ada54f41f683e70ada153c2d783ad8a5a1212188c2a706210cfe5b688cd14dd0c3615392350ada112419f80f124022e5c5d0830d22f255745d296a128860fd423c83d926e621bc42882410f2e2e72186c3ad14fd03c62b6844901e20c321d6c58f175103c62b684490d121ad494491a9279203c4a59854103f648fa1b3c58917110cfe1b8856d02ee05b42b18f968623510c8eb427f850609fa163c5350a722402160c5b70a5a01ba0c0c715278901be99f806e823352d46b0406f858216dc290852b0eee16642ab856d09ae135426c84cd062204649d3848f03021d2c19f816700de0bfc16392cf0b0e2b1a19fd3a7067d04662ab877702ee024c1c58118862314f42a089010db60c442a0853d12021ddc20486b52a320ea41e242c18b6e15042b684d709b2133429e836725a605dc9d383ad05810d9e0168cc70272007c1b380ed078e2f9c25a436786ce15640644311a74e123ca9583c706221d2ca3a44a7894e331a1e8c58f07a115762c782fe8ab324441e345539f5206f47ae4547890e43d2295c53f0b6d149647e96c10055142e01583b5020620320b7c6a302dd141e1038a68899f05ac267428182d60a02253d26114490b0625381d521e9005e16091eb04d6005a099c16b02da2a7a002c00502650cf6002833c853f001414f4469800a11a213dc00504f5140e002924289ff0014a4244fb800a324227bc005145113d60028ae08553001415444ef800a2cfa271c0050b71132e002949a898b001444d44b5800a4cb21ffc00507fd12be00289348957001449644a9800a4302252c005299d0b9600282e489430014a66449f800a51c2248c00528d1123e0029082890f00149b24485800a4322087c005021d11fe002875c88f7001497a446f800a422a236c00521a5119e002866c88bb001438844438b1e0f8220bc00519751026a62858f0b160fee2c38ab287f3091c57643ef84ee488a1f0c58b157d0e6609a83b485ff161c564426782da154a08cc267115a426c42f88b510e60e6408c82c70ce61a7c2c38aa511ca2a54123845511622b1cae78a7484cf4b5413341bf85fe06fc53542ff80020bfa0c0c23b0b0e0602037cab115f22b3c22084bd00dd06d60da8af2867f0cfc4d043d3a74e05da1c4c58f07110f462c48cbe859f1fbca4082ce875b54741d643cb8d4a18149df43c981c2146a1d6d481016202cc0d8801f00e604e21cccacf15f22bdc55884bd0e2a0b0c4a443898b1233121a5d2cf09f20902164c16d0591091e38a961f116621ac45a88730ce64b3c20d8d232a9255ec0228247095e0d2a120c73104810e1655486070e9a4efa1c0ca79075a08c21a5c14f05b10b1e2c38aca856b0ad457c42c382d60d2a15cc00502b6490a15ac5871599090634e96108413082412042b38c165a12158c00514390a6669e81b7037a3d22133d2e11559098e3978737159509863978756836b2ac42528ac0805b06d4130802d1ecd09860db81c11d85097600293b2844b0ad4a9f41b9827e06e200bc01723d5069643281a484030e445dc41e18726119a0c9c6970c2d046e5188d3e80cf0e4c03340b58ada309204cc0ab03c101a660183d280cf211c2c0401b90ca359a002c067003600141ec8a3480cf01a4002865b0ca6019c04c86d1058e02d204cc399013102d61cc9609073217042df82b918c2460c63340998cb616fc32985c11932098a034c01b1c59019e100801b87321bfc385809900d2006c03385ad19be4d1200dc0990036046a033c09927aa0e64033804f009a012c2e080b482370e64033804f009a012c37f870b0b7e170466f8cb51aae))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8404281db1eb1002e0078fa1010a3d6400c90110286000400580b31e5205646cf81151d1203ac8078ee3085202e47ff83b91ff25a240908f77004e03dc06a812506c6120c4c587d1202a4e640e580408173002c000800f1f4202cc7948d9f1d1206340bf40b381663ffc05c819f1d1102e60598fff0002003c7d0800b010a3d640bd8ff901f2049414587cc8167003c7d080851eb203e4018800100164a5c00c901107723fe41b1812510ca40543e987cd0fa2203c3e291911f9202cc039811d1d12403c000800f1f420ee40428ff91eb203e480081250fa6203c8c88fc90fa21efc413801920220d8c80a80310286010c21480e1229a072c10180b91dc6061c7bb87fd05960ecc1b881768173020ca36881120160b2c21640b38f7e00040078fa1001644bc94b80851eb200648088143008607fca2f900f01a603ac74484291dc64534041946d1022072c80582cb040610b200cc00f1f4202147ac80010016058400c901301663fe40ff900f01d603bc7718e8909b23ca407c81250fa21efc24694868167002c000800f1f42006480984d91e5205ec1dc80b91d11006600c859d201d00668078557001e3e840b08001001607fc0778e8908c206845538d151e51003e00c8f77001e404400081450546002c6ec816509b23ca42388195090e3ffc8078ee3091a169455a836115aa0024a328f5920024fcc3e7944480330594059800f83da000400784f309fa3d640a88c3f02aa0f1a007c5a30a420004151800b1586003c0a58516801f0fd400582a30b4600045618521028a37540b2814b1eb200640bc837309a6138428c90090e5a1d143a4842515b62b4c293942310ae003c07f8101103e0f8cb6887170de100660008dd91e5211c42438018829700040a58ee3201e40042d1814d0852149c8bf93f28257508409540199dc60064807417fad123dda059d01109b205fc7944085a01e00d479481e907723fe40a380851eee00c40a9804b0016084c0ff81af03ba01447718d4d091a4c343de880b13764054059807f229e238421c841f201613e48084213806a0214077824a83d302147bb8fff006a06247944085806a3ca40a9800b03b2507474480851ff20ee405cc19f1ffd02160a981d900165074744888b01d63b8c041847b01c202143de8d45017104b62148468810b00d4794814706b6054c0ec800b283a3a2444580eb1dc6020c028847b252e03849368031101626ec8c890151f9202147ff8d4501721eec3db8a0505220e8405393550bae4022042c38b27e900ee15f8b5b16ca340a01ac10327d1002e04285b500764044296800b1eb202148098d51006902ce13291911f91021601d90110a5a00ec80885ad09b23ca47d0800b1eb2055c0bf8f7700024b4a01dc00b1eb214842db803b09e64fe40058f591aa23ddc80784290b32376479480851d1203bc24880511dc6353424681cd261a0d643de845303d202ca042c00b1eb2354422c403b80163d6429085b7201e10a42cc8dd9007612447718d4d091a04b47bb8085039a02e43de917f07d6149c0a78ff883d33ca41e4803102923fe40c48fff056e183429d412d821602240ec81748077002c7ac85210b6e00ec0ee93f90496048e08592e880773a2480785991dc6123401d81231a8a521a091cf29029210a407ec2510f7900ee00593f91eb1002e807803b001616d426c85b68077002c7d084711e52002c7d080fd202205fc00585b5007615b4a40403b9eee002c2da812d0a0a402c21884f31f42048c2cc8dd9032a3ffc01d81e906fe084c1d0951c842711d479a8484807700ec0bb412d80163e84072813f054616648be888481fb04b4005c599201e002c7bb80fd042616b480881c909fa10a4a114251a2fe149a109d013001600d62a68f768017403c0059009006a3b8c6a6821304a20cc479485af087a402c29692728663084c005833120110946109800b20120944794833189ba16ba128c213202600d400590091bb20684744960708d611cc24e84990b5e198421783cf0759084e01a8ee30016402480785990b5a13848088f2903a613f42148b42806b37642658e892d123ca40d09013201e00d4805841d2d123ca407c85990b5a4044282942303b70754800403583b61ff4b448f29027a37642658e891a82517436183450016402480780430b320f3c24982130972485c31c80350b5a05dc80884c509fa0b641ae83310bb240541288fc884273a242b680358342404a005c46d1e5204f480783490b32376425a800b09963a246a081a1202616b41e890108017403c2368f29027a12d41a48423006a010c2cc8d4d09663cac427884d04861f1c4188da107ca0f7c2e38213001600047e49353044e3a2401292ea896b120ca2e847b891a3b8a236d00f0692108c2cc81851dc635340e9848d12190d26229845f2c0e3a220c2c10503b64ba20b2d01303da05940c28dc51eed0d166ec802f090e3a22151c1c32001052e6ec93f9090e11c20a2cdd9029a052c09f814520223fe47ac8f2902a20d241a284df0a12117208ec11d1ffe42cc15b82a288d30cdc4a743eb8792057c077800127f207fc7ac9689077216647bb8fff0322404c2d684e1201e0fac80843c99e5211a41e48f7688d30224a5b83b90002116e0ba817702224a121e8c4fd0a350f260c483b91ffd0ebe13588e086eb04bc3a685330a31) (ReplayFast.packedGroup 6 0x12446884139800235447c18019206640c42d08139007101f62d09030803300642d6903500fa35440b8c54d1f0504e60e7902a80fb14b400cc019026e371c9fc8f33047a01f481a8e910032143481784f3111603ac81888d91dd6040ca4387bd1056523426a902c8207075c815407d9d224fe40b8401982a635447c181030272077403e8f3309b240d400c818f1d2100660818d5102a604e40ee807d1e66136481a80190b3a40c203ed33f022e08f40778919032a01f43a0836b12d6363413291c6847b34447c1413181d65132081cd511f0604c4081823c826304c46e340bfa02e093c05f8fd08687039481840e9809e564205fd0170492095c7f79661206d022e0008a4880e70fc403980a12ced01ce90e80730e560fc4045870709da10e432e868f27ce112431e8545009656ac074849c811701cc347872b07e24f9c90e907d2b56518c30e83e90116128401090af05ba5144a4c849880e70fc483e868f0e564f9cad5880700e602fc85741458986051219fc5ad28990cc6381850286574fe41ff8518824f049c44a8834862343ec46442fb898603549fc8144859f2a3c10a8a6c858f1114223879e8583123c20442b9869e0ac69368350855b15ec2c7803885470a1c5c7429d80021742145c55f048d0a0e30385bd04de20d433b888f111a4aec2a8888281c7075c071427f922a17420fac28308a2119a0f4c59919ee260208dc5370b6d005600a86b103d1043e5f687410eea043c0a9811b03ea4acc298872509fd046e3ff83690e82046a087c3690e82363413f8bed064a1dd4959853108fe043c09c853f099a23ec009427f86d21d0451841c18a7e1cf44aa81c12d49044639f872523d60ae430f40498092044205cc0490171099e024833e84a301241a1424b80920d32114c04906210236024808c843b01241604217809209fa109c0490a15083e02485248403012416341e98092247a037c04900dd079602481e483c7012447b41938092064a0edc0490c51072e02483d68383012437141b78092144a0d8c0492939066e02484ae832b012449841878092517a0bfc049122505e6024891082970124487407f80922412032c0491201018e02488fc809f012447c402b809200aa025c07f0093012402784990096018c00088e280c7013c02488d8809706bc0328063009e012402581ff09324cfc0a5850082df004c01c41658d66119a0aad03b091640e20a5c52d0561012e0d791b10092012c0d84145a6964a3c27485150e5612e2088c111065605ca0a1cfa9036e3e12080c39f02dd03fe07f933f17f103fe000858f1515035628b836f0986592c93840d381d603cc35a807500ee0bec206860881671b0c8784097893e01aa04ac0eb022902363b886870955016e14c8f6527f20704167403980722a5c0a18ad9072e034c339805b14ee115456d808d0f2e2b4a046c0d300b629dc351814315b200e454b83970ce623c4476845515b64aac3a3837322ce0fdc55a405b82862b6401c8a9701a619cc02d80d514c1016e046814315b22a1c38e8039152e0e5c06986731306016c3c088b5115a21f442f909b19a219342888555158612ec3a68009244a573428a851915b656ec56983f5012a58ac1b9408d82862b6401c8a97072e023446e89831add023618083c5007605ec1e04039a74e050c56c80d314c20e7c0468adb25561e5c1b98ad300b61a7410b841b05e60bd4116803914ed02360a18ad914c20e7c069808d06e6025c53b8a87109202cc45a84c9154d02ce06982f504de0e7c38e884929ee0a7445a8ad1041a21cc391868f252a20d204bc0d302862b645308a87109222d468d80972b720a1c3ba80d30d861124233868f15a225bc07f4097828602341b98a61154e066c069814315b22a1c42488b5108a43fc55a878f0b0e0404561408d81a6050c56c8a61073e19cc38a877b00b622d468d8845012e29dc54383f315a202cc55380a521fe2ad4361808d0aea3aa2059d52b0115025e530839f01a619cc38a877b116a1fe4b1380b3024e025c553414391e61ca499f8adb0286161c4928ac28287081c1b9933f15b61cbc394877111e62a5c0a1962502ee161c561874d09860b844448a87101a173453b88772b75050e54b80d3040e0dcc99f8a6104e6050c2b98a8719a2206468d83f315a2300cadd4143952e2984069933f15b61a7c553811d8ac2099a080c09502f103fe1788ad281a72b54069939715b5034e56a80d301fe1a2c18791a7020204741ea82ac823b1a2c47991ef12ce258a080c78f0ba103fe0698ad503c64e9c54b8ad9072e03fc1b98ad90e2a016c3be40ff950e22b484d88b510fa0c3c56c93a7152e1a2c68b8a7704fa1adcae682eb15a608b4449860122e9034e56a8a6101a62a5c07f837302022b6408e8ad1016629dc1cf8715045222d468d82f115a6576c54340b395a229841cf8715045222d435680b3150d04763c780d3152e21842e8410181a6219c54b40ff81a62a5c20b95d8816709bc340839f041e02cc55340d394c2034c56c83710d020356139898304022a1a069d20114c22a9c34183930f1e1584133837b0d561a9453b8ab515a644b42e840b98e9a456411f905d0d7a4e1c144840b1256249c09a92d6816716ec1378d1b0ff2561c83486dd043a2ad41ec848115a9021637987fa80830ee41a940198026367a007c00b001e)) (q (ReplayFast.packedGroup 6 0x2274039405d83f607f400a81db0db1002eb128453001607b402e800b03da033c28e405daa3a11f43af400b8ac2017406780a500023e5c847800a819f00049c08083874605da02ec45303de3ee2026d2b302620174041939706d21d04067868b009a469c000812b0a62334c2a4810d148904c60878369040e58d41d480e480bb033c2cc80830d16469c02e40cf821e081c05fc3a9017d01768cb868b01060da4095800100b902de06786b508dd01361b4808305961a2c8d3812b0262013402e81b311aa078a02eca4502a61d0408681ff00ba03bc10480b68263020c8cb412b86d21d043198d8c81c309fc02f405781c2015a094c001037d049637d8330812f129404b411f8e9608a208ac00105490156324805482130c1415140f389860dd2072c3c1002a0f0a022c0451a11037638484fa815b150c2a2804a814f081c05f408386d21d041334015a67e00040798015022a513494b912f01ca0eec00c83bd16060d3c0818c190212429483692130f124b3404180dd044a2b5c2688093015a10fc053819f1d6a3d1478281d111a1042600a80f300020ef407283bb022a4a5c081801904b60c040bb80ba82074fac83582fc81fb2a841c88af881cb054c00a80f3000207fa06ec3bb214a081ca7540d5953a081c54f408387764b2c3c48316808f071446c84b0802b011c1dd9467267e005404181f902ee006405dc28f0175011e04181fb077a4fe409084151606011c1a78109270502fe12d801881773e140c48f36816f1bcc2784015810607ec0fc83bb077a443c1928383002a0c5cae482b1082900561dd90790cb20c941c193eb010607ec0fc83bd0626005405b95d506a102de936874b24c9029e74b819f1e6d027e81e8f5d20760f6c7c240838776519c0414093840a03fa041c3010776020c835825a81070eec00c407f930a064464340038002000c717848680fb14b406a400380063e5a036c6fd0e0e1462001c003207d002e0b68986800734bc28e8ea9031a000c017815901d600049fc8121022a3d8400f80f707760ee402181c70192002c810825301be050409287d1229a10643f2824a80bb1cfc8f4404988722672014c0eb02b2048400f832d25ba032200cc029206601f400c4035811e1ff40bb8f350092492200cc02900320abc01a8029206600647ad80031e6604f4293812910a900d60149033085240c2014c06d00ba00d4041807f1f4a0d0c2cc80191eb6000c799813d013e024c81881f10fb61f843dc87cb107a2214279802929025afc775800f091a538417b84b68053166422991010966120c99f8029081101b6041807f1f4a0d0c2cc80191eb6000c799813d0062010c0368eeb2062029c29d87df0371029e211902d00fe000c26a876280db01fc000806c806b00d403fc0191eb601fc0ea902a80ff020c81885ad02c2166400c8f5b00063ccc09e8031008637e409d819701de132cb0394b71dd6114c14880db087a12348178431126e01fc121800f1e5602ec21582d5206e097c7f74083800240c400c8f5b01063e940de85a50071020e098903100323bacad980db091a00e42d2859d1f4a40d40b0941d067e3a4494b80f30106521c3dd84d50f6e40b4053842308be4d4c149406d800637e4243809e806b04e47d24003a06200d426c9035000605c201ad0330b4240cc21480191eb6000c08f8f8280075a240014007800200e2001cfa5006a000c9f1871e800716dc00c82af20663d6c7d281bd027e00e4009851706de000c270902d084a04aa001cfa5206600647ad81bd027e010c0ce9271085e40c407284290a4e215442d87b90f9601b40018007229a50a412180bf1dd6056c4fe4019803203740ca80b7020603f40a84103816e065406e80191bf2024c2db81d92b7e05ba05bc19501ba006438f80b728c9037611e903300323e940a684f30b4604dc81684250a4e45fc3ef810301ba40c4072851b08a65204adf81f081bb00647d2823d2066168c0a684f3026e40b40818e9101ba100c818413780323e9411e90330b4613cc081813708a640c40a680e50a3504de00c8fa5047a40cc0a685a309e6040c81880e50a3604dca4080191d22118481a84e1019904de0a480191f4a08f481985a3026d08f600c8fa5206216940a48df90e3e076409bd5bf026e00e20ecc1df27f2121c066414980324f5a081c1490206006481885b70912143481741498206120c00c81490b6e54d401390312906122481741498292077c775848d206105269fc80190125040e08181490026065600c81951f490526081848300323e940a481958b4a40c20a4c0190072164c43895be820700647d28137020640cc2d180390273070c81541038a1a40bc244903081fb16dc00940358b3e168c81a84d92065006601a8001206204e477580192066168407e8103007103f681881391dd6123400c80fd0b5d04e67998df90922065411e40fd803240cc7998149006240c42d0813909e637e40288eeb01b6076474880fd077a0a7c80b865105b2146c12b824908a640dc7f782e5292103f681581d720663ccc0a484290b42003c16b80fd12ad07668188eeb003240cc79984290b4204e4081814909e603f4a43419583b21ff483590ea827304e42cc8019206600040a88f33278e007c6a88f83206210a40ca8eeb039a12341ac8453292234420cac00102a23ccc6a88f831bf2) (ReplayFast.packedGroup 6 0x4340334093812600042cc933f00420a5c02f409380ce4cfc2948093095a000416181771f1d024e99f857d00022bca033d33f00ce4804632921724023174900809280cf14a4033933f2402301a033d33f2402019c9cd8c5d012700042be8ab080cf019c9008c6f177e0004558816901264234593409386360fcc139838d2bdd019e900908f040e0d541b9872925961ddc05380ff0002024c1408aef244a019c2be80d480cf081c18d863706f2206c033857d0a0d029e103835506e600042be8aac812f3f347ef87531fc5023699f829c80ab1974b16403d802a003a008c8fb0b6a00e2006c089001a00042b7800b24022ab2006c00101fe0224006803d017d00368478af5007a158c2c5929f0b0e29a455e88b5116622b4565885f20be004453e86ad2c8e2ba400685bd04de158c94f88b510e61fe434088ad11662af41ce871d0b3223fc481967911022ab42a880f11132282c18e831f020220d4163842b2d8e212c25940118d021c741b888ff12060b2c8aa88ab02ce2ba400685bd0d4a44741d988231042004444c8555063a0c7c22384450f41004626084bf0aa221fc13a8271002100f69d38af50ac60e7494f88ad10be426c046871d0b0e2b2c2c58abd05022a7401e831b00aa334453e87b304da1b0c18084bb0e9a0bb4175852d01e6145406082330802012a046c791274e0b2454e408980020ab201ac15f0069020e3618097041d01fe19395de808f063c0c58e5280771d349808352806b00041dc8037006a52dc044845a806b00d40008015092a00dc1dc8338806b00dc00083d3006e00040bb803b006a0ee4847907929a6006446c830a80770d9401a8001006e23741dc8015007601dc02382bf16b62d949d3849d149e554c2078411044e1d24348864f11b5011e01d80372d120ee400a80470106029c00c807f04b5020e02383b915ae0062023c3b9008e41e432c8019275e2d42023c3b921ca00ec0fe80372d1200541b48019008e01fe8528a530105011e0948b0b0b0608ea01dc365006e000400a81ff11c25a241dc808d0106519c5a893a717e500d601b8001077200d201bc001006e03bc03f83af0076121c09c932280774cfc0008015008e0ba401b80ef00760ee469680bb0119011e023803701de01fc1d7836500760ee4696801506462314046800104b653441ab92b709360a3c09882cc808f00dc077807f075e0d9401d8187077234b40008015017a4fbc86a82030baa0d1c15d86192a4a35d40238018817b00dc077803b077234b400a933f00320ba400080bb851e098c142407f807600dc05d8015077203bc000817b1a5a01fa01dc3650772429401d407f80322fcc05e824500fd02f65f98ca50312261205dc0150db2000401b801501de0ee4696826b03b60ebc50a93972d9a00ec00c9107059a165c08a963d153d00ee000803702f603bc1dc910100762dbc057403b877200543b8803722024bcc05e80ae806f0ee400c83b920c202ec01d8365000200540668b5b006e1e6c14782a6819b02ec1dc90610002096ca3393af267e537c02f403b802a00ec02993af04b502ee1dc90610002005407581ff011a02ec01d946704b502ee00080eb03fe024404683b90192007c09090610002519c05d4091a44a1d1c8b392f0811b0ee400c403b84fa0b1432a803a803b04dc00e40839996067c652406583ce00b401c40218002019418483150292020ca6b80c922c6000c010801f0122252c0468c5a810705249cb800101060c4c18a80cd02ba24dc24c805e819b0334032801505bd0336187801529b2518c0f38315061e49f4a9f90af089a1a240668065002a02842da805e819b1dcc0b2408380ca00549cb8309062a166c2d980010072129c9fc85d100be252c0a24065819a020c9cb80d70b3205344df8065230d05360ad80d7829a052400340658a6614bc03240cd819a0c3ca3194d9002a079a066c30f002a02840419397029a017c2db821d04020ad2041d397061e00040418171000203341d18155002a07ca041c0cd0002055400a830f0542020c06b40cd82aa005418780cd211e4404a9f808a819b055400a830f0322536406641918002055400a9397061e1fbc0b8c0a100bd056e00a862a82ab005426c85b7029a001c00a84d90c5505360d7814d0612535c0a48177211e2bfc2ba91df00bd053600a802d029206bc00a8309062a03248b18021003e0244046857517ce12820a4c01504a216da0a0c5790aee31ea09fc389056904e6333865d092d02c6076906b24c1010609c80b109d200048979297036211e462d8041032e34bc1d0817682730504274853d02c2000400a80b1119e04e40778187048605246b083a90522232c3cc84e90a5a003c0a68799027e1024a408bfd090626a477e414d919a0e220a4c177074252da09cc14109d214b400080b1027205dc1d080408283000427488cb0a5a04ec09f9607032d04e623c81411a5d010609c804109d214b405888cb027e4bcc0a0c463061a16245fe404189d214b446588cf008204fe1d2953d06d9010697981971a5e3544020413989d202c409c8015001e4a5c89784570362104c23c8463032e1cac1dc822b0346316c7a182d31d5104e630f853f25561742058c4e90e5202c40008413040e115a09bc587061904c60aa8eee8257007c012874d0731037e07380df1d4104362b7800a819f))) (q (q (ReplayFast.packedGroup 6 0x25400181850b323a9473383db1d4100be04a8003030a166400a8065008600bc0c680711ef63e3c6a0800f1f2a053c12984fd05b101c60ac803680cb4fe42438065030a396c0c68f4c80cb121c9fc812708ed015607581dd06420322029c1df024501265508a8f14da1c740e04007a67e0a7400a8049000e014c0a1803880a70edc1a080150092001c03280ed076e14bc2998a270286342c01c4049800200840ad80090081001e00a8007000200e40918764800f005404980068037006c0b08001000607fc024853101a64f0402f40498006006c000816103fe03ac9e080090092143424c88d9002e32142c18c968093000c01a80150036000494b816103fe03ac9e08531007a0024077834f0092014c02a80ef0e9a043408f8239004e51840af82dd0106435c51e8d7080930d3c27982db0e9251842fa93ed1aba018481d8f5d1d2e3cdc820813d01f200bc0f54041855a01dc5794023981e161460d401b80020c64001c015006a16b40fe81f9009214fc296853d0006092c020811900f205dc6a48023022a099483e83e70c6a02fc038801a823307e40c340798a5a07e403c40c783ae3b12024c52d274e07f41928119006a000c00a933f03f207f42d68161008e35441a780490db235dc0634195a67e06520f8c0110b5e061e00a8a150db22354125933f0c4214b40c341ef8c8a2bda0e0c395124106fe0728035078906d618380c10165052e99f92b30a6204fa051d33f0146162c57940a3a67e052c0df933f029619cc35084830a5a1664279858b036a2ac4828819f116a2114439846511765a0c36586cf07b2028c30082f304aa27041af93f91a0d06fe38987250e5600342c58ab115ca157c188921e8297120c005411b837e14b4261873f0a2a10040a5811a837f1cfcb5241b38ada070203ec0170b0a01f20cfc849151d01f61d58ace802f4cfc56080170af600e200bc017267e2b0200bc3fb036658c40cf8abb0ce6166446f84f30a5a16dc0fe8017157a2a1403e8849073a155c2b688b51546346c3fc8873048e2ae40f880b915261154539407d80fa14b40d98abb033e2a1417d93f9109248dc27488b522162ada0d9c1b30a5a06fc55941b38366495c55141b3833e013455e8715037e2acc261939515821cbc50888b5116622b468d87f910fa21ac82f874d03e22a4caeb8a7306121adc0d98ab903de14520f8d3a710c22a1452f8ab72bb62ae4178833314e507be1fa872f0986067c38a85e50d4a0f2c2f490d7156e180417c41bf89e64e5c20441b3a6c25454a99823f06520a2449541b18c32092a0c7c5771591061e2d68003008243a4b6684088127024c2a94151842e0ff20a3c0ab0095050650f922082771cac1f88c33036e139a080c89f27f2020207dd3a7267e040407d8b5682030004006810105ea003c00a81430263535c3b24101a67e2e9c07dc0010b1e003206cc55f155502be94090c5116a20e4b584027804e007c09a8d3080ef15f466d4003800601dc0ac80af03fa152a057c53f09b2000c07784dd08f2137c3a08d00810f05043b3401d803a04fa03cd33f018d000e000833f2d12054400a803500f23e5c001902120a63d8477e8d4d231d01e6a26833f02a201e40e281bf09ba54f43cd82c080f30cfc26e8087290206fc03c810112ed021e2138479010e52b203ccf85031e3a5a011c13b0ebe011c62f92f301de52040078291056e0af405780510046010403c8f971e863bf47f080fb01b209340d8813102c22d0426d8435030e171ca29821b20421fa40a387c882633d0c82b87ab0852414a03cc047037201e409841b1866e00d48104131808e1d7c07780af003e008c09d92f3057a0adca408c5f008204c421a8b4109b606c45809453223235ac46c8499000206cca9a82588263011ca4085af037204c482b8c350002079e2d0803880f301e4296814480f316bc2da853d00f206c2023c0471a5d078e581834f086e13b20b1c43902c6012a05dd2812c3e32b2005c00b017504fe005813e817f002c05f4129801604a2099c00b02650786005910683b7002c51941d980162fca0e8c00b2d55071e0058420837f002c5fe41bd801629720dcc00b18b506ce00587e68347002c5a841a1801647d20cfc00b157d06760058a7e832f002c57a419580162be20c8c00b153d062e0058aea8313002c578417b80162ea20b8c00b197905a60058c9482cb002c67c415f80160ea20aac00b151905360058a6a8293002c57140fd801603f454741438286070c0e78f6c8273002c9eb857481b73bbc06d903a826f002c2ba41319f2e073477e4127811e04760828174822b0584024410d864a0d4a080c18f1b71011e0238f110342399a078d3f905a1002e1aa800a81af53ec0ba810b0769035666e8b52819b41d43b693ab010902f69ce8127065e0a0a05dc0bb0b1a110c64e40bb87c22be2006d33f001a2bda053c56d2cad024e0ea81c31ead02260ea89ae80cf0c6c38c889880b700c409e924c80170224033810d01264cfc0338529185a1ca40058cdb0d0e00844c68b45023a1a6c36b400b81264cfc2948c2d00ce002c5a2811d03c21a743508ca919aa2454645400b8a5200040498177267e0b0c01c8c2d0016019c22983a700b60e3c5f0400b83da029c033800b0aae024c99f84530a5230b439492cb1a862d144c98273072606a42c887d4814f) (ReplayFast.packedGroup 6 0xda045c09f029a022c0c888c31a3603dc96080b881f306840ca40f3811606444618d1b01ee052c0cb93a7029a05541f980b990c2052204fc0ff011722fc40a819506e203cc045819d03b60fbc0aa408b8116230443588c310e621f408280f70e9a06540a581970e5e027c0c580ab0b7a055438c806709764efa04fc10501ee573405c86770299022e0798371117e20540ca809f0116076c91181548117027c0798371117e205404580f902a9022e461887d0116065204fc8c310fa065413b8273033a0534045d5cd0116062c11688930c02027a082c0f7032a1ab435586a5033a005c896818a81ff4e9c0c840f9863606f41bc40f7a67e04fa079c371026502660108073013100a6362802881471b14051400583e2001205dc6c5017503beb2f8004816f02dc002404d809a001202ec05d000903b6af080048043008400240e9ad9a001206ec2f900090366b1a800481ab0d8400240a181420012069c6c504d1033e68e8004819717b400240b1942a0012056c50f000902ae36281c681531f0c00240a78d8a134204fc96500090266b3d800481170c0c0024087aa320012041c6c5268501fe8d4800480f71e5400240798c42001203bc6b7000901ce35a800480e31a2c002406b8d0a0012034c6c50c7d01863628634809f1b5c00240418daa001201bc6d9000900be38a871d01fd00a60028029005e163c2c5857b055a005c46b819d09e60664b238a71023629e42af8247001900be01484f3267e00140bd894d150200bc5d380370b3216345be81992c8e2dd41458b9e806f15f45ca402f882e00a699f802906ce2a02014c5870b1e29d2013c74d004d008e1358162802703cc2618e2f00460512002c04f00264cfc2c48cbf006e14b400281ed0b6d00160208453009e4cfc0348005002605ac01488b70fb200bc0d493a701a9010699f804f0026162465f8037014e31ba01bd33f002606bc020402fa67e004c0d7817702d600bc2b18069009e001461b88ad116e217c84d87d90b121634164857d197e325c0308cdb098614b43a680f30a2a070c20381a9013601ac10985b7006e01fa034c1d9274e068a027c58f0027000499f8013009e029c564858715e5013e0388a9b15e601a400b8013005e036408793a71416299c54487150b0e0e6c97b8ac9116a22cc26196470e9a218443e886b009e2b9a038caf3002601c405382fe80e30dc4579802f01b22aac03480170026191450587150b0e487c56488b51166130c29696470e9a21f443585150b6e2b9c1fa84010d4a55cc1e5824b017e18041108ade80d300042c5933f15e5001601791d30fee0012014c563005d004e00080390026010490685c8802702c401481e900250016637800519cd013e1e58ade80471d34867832a800b013c011800500d201dc83e821f036e0b9a034c023009e41f490e83f100e215b446584e90a7e01a451f407180f20016224907d243a099403880730d760012038c04f010648d4224802320fa4874132868f0e56087c043807b0c7a1aec25481d9019601c400084cf013213d40fa82a903ca4d1404540998e0e1c2404f4087a0fa087c91a921d07e21a3c4f381e5015256aa041c02320fa487413283f10d1e08bc067821f0106151404081e5098e02a40744083809602acad54023a0fa487413283f10d1e1cac2298023010e020c3a780cf013202b4025813b02b2134cad582b701a609740ec8001099e3d947bf88a51ef9034e00083cc819700040bb40b58dfa1da2041c023243a41f413280870c7a1aec224800509520764000807102ee02d2038c6fd05520062002c02f000a1dd40418070816b4fe4011921d20fa0994043863d0d76013c91a84490e560264254804b03b205740ac80010276133c269809f01ba0a64058c18f02dd027e6c2845c810f008c1f8921d20fa1a3c03d86192b5601cc15b82ab024242f408380ca8047045c027921d07e241f404380b500f610e4219813b0aae02c485e810701a61d44106802307420e1a011c09f005e202401140d3856e0aac065c38703b2006205ad07d010e087c90e826507e21cac03c856d036e139c0ae81470169021e027808720fa487413280cb009e07dc2b6907d243a09941f8863d01a602140ae880681a715b403440cb809e41f490e826504f2021c0c98223004a492c2e7952c819322cc94e40b1a0fa087c1f881cb01d1027e5e785851789020e5238391072a2c3a03cc04f010d01de2b68086809f21840ec804f00e3057c00c404f809e199c83e807100320adc59940718e9a130c1f8872b24e20b84276404f8e9a0fc43958071009e0ceca28404fa0fa4874132872b0e9a130c22e92750652222402783f100ee13b492293f900f6227c31e840b0bde054203bc74d20fa4874132872b0986117493a832911120fc42978533009602ac074407189860fc439582e709de49c2017c02f00020622017c02f0b1a163c0b4920d02c900be017933f02c900be2c3817080534ef4043401f805e00a400f815e80cb25dc7c2401f805202542cc8159024a03ac19f80350aae4fe49f4833d09c2007c07b80cb019258d413e86c305d608b49e6809f12f6003403280711f163e547a68425284901c62678133083608c2032c2350bf217cc21d824a805f0064243838b005e060c017838b00ca42e41df4065811e04141c580b102e500be0328487005e)) (q (ReplayFast.packedGroup 6 0x3b140e78eee802307340eb8f84801f004400a800f0caa1974027400f8022003c00c80eb0002057c03880d9016d00460008035002203ac19f8013002e121c0028015003e178c0e781d51e9a054c32281fe802f1bd405a4013800200140098dbf090d004e0758001000a004c0ff809502a625ec2f14013807a005405f829100220004075833f006a00142cc81fb0122004c9fc801f09c215b403689890039004e06f85e30536489c10c8059039e053c2148f111cce00c40228f7501a610dc7c68f8b091213e402b4011802203ac0008049289a02541f68487008d0046007801100360062008c5af002e00440008005002a4a5c00993f91b3e056409086b9004a06e423c83f126ae089c41b80be802713ac9a5872b225e4a5c00a801301aa01ec02f40178002001437c87070e0209ec94784e30389004e0348d48802300d4072801b000200140e28035298e03c2007d33f03c200042c78004801b0d3c1718a24800b4cfc009804b0022242c0138ab10ad6005c010804d001e003438a80051422087445b803700ba07b400187d90c022b94b42824d005629b497980a5073e08540d680df1d4a06a41ee87aa8057004400b80130096009c026800d000a087402e8ae5156215ac01080370c025a1410685bb0e2a110433f80a9010e0364550869b22262a0200bc011002607bc0258011004e2ac42b5819f115a217c00b8acf06ee2a8445a887d06962bb49d3804b0022009c55880170ad600ac03e86bb089629b2015c011004e2ac400b8acf0096067c456885f00260ddc550802b15ca01bc00a93a7001e29b497982f5014a2a0466581090361005e0258011004e2ac42b589070026166427980a3002e046cb2383f9001900ae008802715622b3c025856b033e22b442f801306ee2a8432293a7001a0b3c1594027804e012c00880130056067c45a8d1b00fa48d4572856d0a9e0e941ec90e926e606cc57b402b804e004c2b68011009648dc5728063033e22d468d802b07b24dcc0888af6805714b40428df309d1004601c8013002215b4b2b85870026004491a804100962b1438d802b0ac602ea015c013002248d456288b51a36012c38d8013002215b40208673007e00ac006403f916a346c9b983d9074900ae29f852b006a0332008c01300d6161c0098011009600ac0378015001e000c02080670b3223a401f860101861b243a98035203900ae39780410022155c02581ab115a417c87c88b310d622d443e80130a5a04e42619647002a003c02587150d3e1d340158721070200a49d3808a80cf004c008855700821a7c0258067001a1c542c381ab061a22d445984c32c8e21f44358384807f1c5450888b5108a1f5c459886b10e6161c2af872f0ce6323cb338181007e0982035c6450019019e32280128023004c0088049800616ba020c013000a00840098039006e180403f806b0cde02c403980ef0132012c026800d0e5e1c5400785990aae08742c387790302028424b81fb03fa22d445980df07ea12e44708e95108a21f4435896d048601e442c826104162aa4532814f05b2027201cc58b002d009e009856d0009004e156933f002603845764013a67e0ab454780390096156c040804d15ee019c25e8acf00264e9c4308a6d29722b92009d33f055a012c0138ab10cfe004a013c03900960ab499f855b151e020402680fd253a019c25e8acf09762bdc38e802700821804302921d15c9009e01c804b055a4cfc2ad8a8f0102013407e929d115a426c459886b116a21f45508067097a2b3c3a684bb15ee008438e80ad0c02334432393be80270204024803900960ab499f855b151e013407e929d116e1f64459886b116a211468d8aa100ce12f456784bb15ee1cc4010871d1562004c572860524ce542451783d9041a0d6c0138041089e085c076809b2cfd0106459886b116a21f43a680170d4e4efa009d33f055a2ac403880390096156c009860100820374251801680270ab499f804d15ee00e4025855b0302148409b80128093012c156933f1542019c377816d0091019e156933f0102013457b87310072012c2ad85bd151e027c55080fd00ce032204fd33f055a02040268af7151e00e402593a714da41ec45a8d1b2bb62b94430897c810300e42bb82ad267e00e4025855b013e2bdc1b48acf010218043018ae50e46272a040d33f055a2b3c01c804b151e156c04f933f055a00e4025871d0d3a19cc0a08ab10ab6179c45a88730d962bdc3a08d1b03ce105c29882c302ee02041708f908103130c298933f055a514404083d926da2b9204fc03900964cfc1568a8f0bce22d443e869d0ce61c743988211259e181c12085210a4605041fa8acf156202bc261874d02022b92045c2f514c90106300802100e60102031c5631c5d012e99f800b0116067402593a701ee04a40ca81050296065c39789150316055438c814d064a1d34a9582ef026a018c04f849d00e619dc05581d10179027e09a809f00a6441204fc661051a083a045c04b01ee1d3407c8df322aa06d4a958f3501160314029817f01ae147c0d285391399022e9d381b522aa52d436190f123ae005409c82de809703dc0ca81050296065c397808b0f2603e40ed852d267e002c261802b8d8604ac3a685150a321004203812f02f2012c01582892785012e0bc952921320304025408b82aa03cc010808b0c02) (q (ReplayFast.packedGroup 5 0xc000803900020014001876500a6000400e8003806a001c000801f000a1ff401280e50002007c1be800700064a5c99f8153021643441a880e125a1000e003933f001a00040028011001207ec001801f2a561ff49d3801306fa0ee485e8017021643440878351128a473c01e80fb0016025c0eb802927e20ec4589401780120004003801f0ffa009a009c015037d00262db8001003e004400680070026020c0044013800a1d94002801929ae2d240dd8d068023000400680070042004c1e385b7006e007c002802326a200445128db701e9004e000801f000a001c0fd87fd00264b4c0124013802600d40fd80210002007c1be952b001a001c00b810b21a20d448e78036802f00d4001803a802700840df400d8002004c0068007002e283c0fe8998802f00d43b28004802700341dc8001000a007c3b280050772014c049400d8002007c002800700121ff401280e50002007c0038009000607ec1be8d5124da0d4411b824b09861012005c2f5005100260028131078d001e00380010016003410e8008801b002c003810f20d60e2c8aa800d0e9a0004143800301ae023c0658673005622dc3ec8051007a00540fe922f0466092c20c8df3274e52dc9f78033006a07b4279859902ce0bc42d780df0aae069c511886100c20cd427280c2801b001c0009155000a004c00a81fb000607f401a96891aa2043438081e30019004e003800b000201bc004d155274e0004002802f0012004c9fc8030801300140298016800f00048aa8f3520d64e9c99f8775000e002403b80cb0be2014c0ba81130ba21d340d2819b0a3200d426b802c801345548358001000e4cfc046874d0012035c04780b300bd00b60028a2528c6005e00b81270111005e0028a25011e04740e181d51b25003600b803680174cfc8aa8001001a005401680530166002a016c03500020c9499f83530e9a04fa006d15520d60004002800d005a00fc0298d54807f000401cc093000900c600088d3000900be000800528c636dc512402da2aa41ac0008005078e00361db800d00a61d92015c02f0ef5009e00280258f623bbc0e98f5c803f007c0128005039e07247ae401f803a009400281cf039a003c00f8eee804b00140328025000a031c7c24025803a003c00fd15500a900760a180048033055c93092d3248e042ca6b850d003205f40ab92d30a1a245403a90790a6214b4004886101d2502406740198cc219ac24b80d0802f341c0ea8a01006d004e0718e6c802301fc923400f800205dc00780110002001400984870059004e007800117ce0012008c00f1342000400793f9198e0012007c00f000200140088001000a) (ReplayFast.packedGroup 3 0xf000200140d7801f000e06bc19293a7000600240058015296e5a2401a929706a60d3c081874d27de006c14a8f5d1e6e3f5c80c903d066e13f4584400b800e024a004c007001200d485c81af00061dd42a38a248013001c9d3834f0012002c51280a7078d002e01083c680135a249d394b7002a001c1a793ef000600243fe82cb046600f41258f5d1fae0a5479b903b01ce1064021824d00b5002601980e501b6002a003c1af064a4e9c0018009296e5a240a9803505724fbc019800700a600f4686800b803600f47eb903d00a23cdc80c903b049a04b2004c1af1b6e4fe400190f4800f06bc0858b208007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32659 : (runProg 6 (evenMask 217) (s32659,get4 s32659 0) p32659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h45 h47 h64 h78 h90 h91 h95 h96 h104 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s32659 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4649,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z5525,Z1796,Z1796⟩,⟨Z2666,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z175,Z3801,Z175,Z175⟩,⟨(R u117 Z1058 117),Z4936,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u104 104),Z5724,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2762 53),Z6819,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z402 1),Z4110,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1210 96),Z5072,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z5965,Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z7038,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4386,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1495 u95 95),Z5280,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u47 Z2409 47),Z6286,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3183 u61 61),Z7358,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3608,(R (R Z7729 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z903,Z4677,Z903,Z903⟩,⟨(R u4 Z1828 4),Z5558,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,Z6674,Z2699,Z2699⟩⟩,⟨⟨(R u14 Z242 14),Z3859,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1100,Z4978,Z1100,Z1100⟩,⟨(R Z2029 u111 111),Z5797,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2809 53),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4166,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u57 Z1253 57),Z5131,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z7091,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z670 14),Z4490,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u96 Z1528 96),Z5308,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2459 47),Z6358,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3319,(R (R Z7433 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z4705,Z966,Z966⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5660,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2721 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z317,Z3883,Z317,Z317⟩,⟨Z1124,Z5011,Z1124,Z1124⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5814,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u117 Z2847 117),Z6922,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4230,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,Z5175,Z1313,Z1313⟩,⟨(R u106 Z2281 106),Z6142,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7166 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u47 Z714 47),Z4532,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5364 u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3388,Z7502,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3735,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1008 68),Z4914,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z5694,Z1939,Z1939⟩,⟨(R u117 Z2745 117),(R Z6773 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4078,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1158,Z5044,Z1158,Z1158⟩,⟨(R u106 Z2180 106),Z5852,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2917 57),Z6980,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4288 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5206 u90 90),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u45 (R u14 Z2357 14) 45),(R (R Z6230 u64 64) u128 128),(R u45 (R u14 Z2357 14) 45),(R u45 (R u14 Z2357 14) 45)⟩,⟨Z3092,(R (R Z7289 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R Z752 u95 95),Z4598,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1735,(R Z5402 u90 90),Z1735,Z1735⟩,⟨Z2610,Z6514,Z2610,Z2610⟩,⟨Z3472,(R (R Z7563 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R (R Z7666 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4658,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z5533,Z1803,Z1803⟩,⟨Z2675,(R Z6630 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R Z4948 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1982 47),Z5736,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2782 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4118,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),(R Z5079 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨(R u121 Z2941 121),Z7058,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4400,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1499 u95 95),Z5284,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 (R u45 Z2414 45) 47),Z6302,(R u47 (R u45 Z2414 45) 47),(R u47 (R u45 Z2414 45) 47)⟩,⟨(R Z3206 u128 128),Z7375,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7739 u95 95),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z4683,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1836 4),Z5569,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z6694,Z2704,Z2704⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1107,Z4997,Z1107,Z1107⟩,⟨Z2040,Z5801,Z2040,Z2040⟩,⟨(R u53 Z2819 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4177,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5139,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2267,(R Z6078 u104 104),Z2267,Z2267⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4501,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5312,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2469,Z6374,Z2469,Z2469⟩,⟨Z3341,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),Z4718,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),Z5674,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z6736,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z328,Z3907,Z328,Z328⟩,⟨Z1128,Z5025,Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z5839,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6936,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z4242,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1377 91),Z5182,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2287,Z6162,Z2287,Z2287⟩,⟨(R u121 Z3039 121),Z7178,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u47 Z718 47),Z4540,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5372 u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2576,Z6453,Z2576,Z2576⟩,⟨Z3417,(R (R Z7511 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),Z4918,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1949,Z5699,Z1949,Z1949⟩,⟨(R u117 Z2750 117),Z6781,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4087,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1176 u95 95),Z5048,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2184 106),Z5860,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2922 57),Z6999,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4293 u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5228,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u14 Z2364 14),Z6246,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3101 u128 128),(R Z7301 u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),Z4604,(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨Z2634,(R (R Z6532 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3493,(R (R Z7577 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,(R (R Z7681 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z875,Z4664,Z875,Z875⟩,⟨Z1814,Z5540,Z1814,Z1814⟩,⟨Z2684,(R (R Z6650 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1076,Z4967,Z1076,Z1076⟩,⟨Z2000,Z5745,Z2000,Z2000⟩,⟨(R u117 Z2786 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4126 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5086 u90 90),Z1224,Z1224⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨(R u121 Z2945 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z662 14),Z4409,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1507,Z5295,Z1507,Z1507⟩,⟨(R u47 Z2418 47),Z6330,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R u47 Z3230 47),Z7388,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z945 91),Z4692,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1853 68),Z5576,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2709,(R (R Z6710 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R Z279 u78 78),Z3875,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1114,Z5001,Z1114,Z1114⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u117 Z2833 117),Z6897,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4190 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1291,Z5158,Z1291,Z1291⟩,⟨(R u106 Z2271 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3001 57),Z7135,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z706,Z4517,Z706,Z706⟩,⟨Z1573,(R Z5334 u90 90),Z1573,Z1573⟩,⟨(R (R Z2502 u104 104) u111 111),Z6386,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3355,(R Z7475 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3692,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),Z4722,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5678,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z6744,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z333,Z3958,Z333,Z333⟩,⟨Z1132,Z5036,Z1132,Z1132⟩,⟨(R u106 Z2166 106),Z5844,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4251,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5188,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u47 (R u45 Z2306 45) 47),Z6174,(R u47 (R u45 Z2306 45) 47),(R u47 (R u45 Z2306 45) 47)⟩,⟨Z3066,Z7192,Z3066,Z3066⟩⟩,⟨⟨Z722,Z4549,Z722,Z722⟩,⟨(R u65 Z1692 65),(R Z5387 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6478,Z2585,Z2585⟩,⟨Z3427,(R (R Z7530 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1030 53),Z4925,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1968,Z5706,Z1968,Z1968⟩,⟨(R u53 Z2754 53),(R Z6787 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4095,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1181 u95 95),Z5052,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2188 106),Z5866,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7009,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z639,(R Z4302 u90 90),Z639,Z639⟩,⟨Z1447,Z5249,Z1447,Z1447⟩,⟨Z2388,(R Z6258 u95 95),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7318,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4611,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u106 Z1755 106),(R Z5412 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2646,Z6554,Z2646,Z2646⟩,⟨Z3505,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u65 Z23 65)⟩,⟨Z887,Z4672,Z887,Z887⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨Z2695,(R Z6666 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z225,Z3837,Z225,Z225⟩,⟨Z1093,Z4974,Z1093,Z1093⟩,⟨(R (R Z2025 u104 104) u111 111),Z5750,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2805,(R Z6857 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u14 Z446 14),Z4146,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1235,Z5112,Z1235,Z1235⟩,⟨(R Z2238 u111 111),(R (R Z6026 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2950 57),(R Z7076 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4470,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u14 Z1517 14),Z5303,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2454,(R (R Z6346 u64 64) u128 128),Z2454,Z2454⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z7397 u64 64) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z954 91),Z4698,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),Z5585,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,(R Z6722 u95 95),Z2715,Z2715⟩⟩,⟨⟨Z303,Z3879,Z303,Z303⟩,⟨Z1120,Z5007,Z1120,Z1120⟩,⟨Z2056,Z5810,Z2056,Z2056⟩,⟨(R u117 Z2843 117),Z6902,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z541,Z4217,Z541,Z541⟩,⟨Z1305,Z5162,Z1305,Z1305⟩,⟨Z2275,Z6114,Z2275,Z2275⟩,⟨(R u57 Z3013 57),(R Z7146 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z710,Z4526,Z710,Z710⟩,⟨(R u96 Z1644 96),(R Z5352 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6402,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3382,(R (R Z7485 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R (R Z7848 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,Z5690,Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z6760,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4054,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1143,Z5040,Z1143,Z1143⟩,⟨(R u106 Z2175 106),Z5848,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z6965 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4266 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5192,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u45 Z2350 45),(R Z6210 u104 104),(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨(R Z3075 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z732,Z4593,Z732,Z732⟩,⟨Z1712,(R Z5398 u90 90),Z1712,Z1712⟩,⟨Z2605,(R (R Z6492 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3456,(R Z7540 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),Z4932,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1972 u104 104),Z5720,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2758 53),(R Z6797 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4102,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),Z5056,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2194 47),Z5871,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2933 121),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4373,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1472 u61 61),Z5261,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u47 (R u45 Z2403 45) 47),(R Z6272 u104 104),(R u47 (R u45 Z2403 45) 47),(R u47 (R u45 Z2403 45) 47)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7349,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z794 96),Z4615,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1773,(R Z5416 u90 90),Z1773,Z1773⟩,⟨Z2659,(R (R Z6568 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3531,(R (R Z7642 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z7661 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4650,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5526,Z1797,Z1797⟩,⟨Z2667,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z176 1),Z3803,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R Z4938 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R u53 Z2763 53),Z6821,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4111,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R Z5074 u90 90),Z1212,Z1212⟩,⟨(R u47 Z2200 47),Z5966,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2938 121),Z7049,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z655 14),Z4394,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1496 u95 95),Z5281,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u47 Z2411 47),(R (R Z6290 u64 64) u128 128),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3203,(R (R Z7361 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R (R Z7732 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z911 u90 90),Z4678,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1831 4),Z5566,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,Z6682,Z2700,Z2700⟩⟩,⟨⟨(R u14 Z243 14),Z3860,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1101,Z4991,Z1101,Z1101⟩,⟨Z2032,Z5798,Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z6874,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,Z4169,Z493,Z493⟩,⟨(R u57 Z1254 57),Z5134,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z6054,Z2248,Z2248⟩,⟨(R u121 Z2974 121),Z7093,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4493,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u96 Z1530 96),Z5309,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2461 47),Z6362,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3321,Z7449,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R Z7797 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,Z4706,Z970,Z970⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5661,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2724 53),Z6732,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z322,Z3884,Z322,Z322⟩,⟨Z1125,Z5022,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5815,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2848 117),(R Z6923 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4233,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1369 91),Z5176,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2282 106),(R Z6146 u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3036 121),(R (R Z7169 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u47 Z715 47),Z4533,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5366 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R Z7503 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),Z4915,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,Z5695,Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z6775,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4080,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1161,Z5045,Z1161,Z1161⟩,⟨(R u106 Z2181 106),Z5855,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2918 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4290 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5207 u90 90),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u45 (R u14 Z2358 14) 45),(R (R Z6232 u64 64) u128 128),(R u45 (R u14 Z2358 14) 45),(R u45 (R u14 Z2358 14) 45)⟩,⟨Z3098,(R (R Z7292 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z753 u111 111),Z4600,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1736 u42 42),(R Z5403 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2611,Z6518,Z2611,Z2611⟩,⟨Z3488,(R (R Z7566 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,(R (R Z7672 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z859,Z4661,Z859,Z859⟩,⟨Z1805,Z5535,Z1805,Z1805⟩,⟨Z2677,Z6634,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R Z4949 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z5737,Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z6835,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4119,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1219 96),(R Z5081 u90 90),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u121 Z2942 121),(R Z7062 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4402,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨(R u47 (R u45 Z2415 45) 47),Z6310,(R u47 (R u45 Z2415 45) 47),(R u47 (R u45 Z2415 45) 47)⟩,⟨(R Z3207 u128 128),(R (R Z7376 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u65 Z34 65)⟩,⟨(R Z916 u90 90),Z4686,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1837 4),Z5570,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,(R (R Z6697 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1108,Z4998,Z1108,Z1108⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨(R u53 Z2820 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z518 u27 27),Z4178,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1279 121),Z5141,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u42 42),Z6082,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7124,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4502,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1567,(R Z5329 u90 90),Z1567,Z1567⟩,⟨Z2472,(R Z6377 u104 104),Z2472,Z2472⟩,⟨Z3351,(R Z7462 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),Z4719,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5675,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z6738,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z329,Z3930,Z329,Z329⟩,⟨Z1129,Z5026,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5840,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),(R Z6937 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4246,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1381 91),Z5184,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2293,(R (R Z6166 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7179 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z719,Z4541,Z719,Z719⟩,⟨Z1659,(R Z5383 u90 90),Z1659,Z1659⟩,⟨Z2581,Z6466,Z2581,Z2581⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),Z4919,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨(R u117 Z2751 117),Z6783,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4088,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1177 u95 95),Z5049,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2185 106),Z5861,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2926 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u45 (R u14 Z603 14) 45),(R Z4297 u90 90),(R u45 (R u14 Z603 14) 45),(R u45 (R u14 Z603 14) 45)⟩,⟨(R u91 Z1429 91),Z5231,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u14 Z2368 14),Z6250,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3102,Z7303,Z3102,Z3102⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),Z4606,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u106 Z1746 106),(R Z5408 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,Z6542,Z2635,Z2635⟩,⟨Z3498,Z7586,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7684 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z879,Z4669,Z879,Z879⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨Z2690,(R (R Z6652 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1087,Z4968,Z1087,Z1087⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨(R u117 Z2787 117),(R (R Z6850 u95 95) u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4134,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1226 96),(R Z5087 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2235,Z6013,Z2235,Z2235⟩,⟨Z2946,Z7069,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z663 14),Z4410,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u14 Z1508 14),Z5296,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u47 Z2419 47),Z6334,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7390,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,(R (R Z7762 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z948 91),Z4693,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2710,(R (R Z6712 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z280 u78 78),Z3876,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1116,Z5003,Z1116,Z1116⟩,⟨Z2052,Z5807,Z2052,Z2052⟩,⟨(R u117 Z2834 117),Z6899,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z532,Z4198,Z532,Z532⟩,⟨Z1299,Z5159,Z1299,Z1299⟩,⟨(R u106 Z2272 106),Z6106,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3002 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z707,Z4518,Z707,Z707⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5336 u90 90),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6394,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3357,(R Z7477 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3696,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u4 Z146 4)⟩,⟨(R u4 Z987 4),Z4725,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3971,Z334,Z334⟩,⟨Z1134,Z5037,Z1134,Z1134⟩,⟨(R u106 Z2169 106),Z5845,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2907 u128 128),(R Z6953 u104 104),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4257 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5189,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u47 (R u45 Z2310 45) 47),Z6178,(R u47 (R u45 Z2310 45) 47),(R u47 (R u45 Z2310 45) 47)⟩,⟨Z3072,(R Z7193 u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u47 Z723 47),Z4550,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u65 Z1698 65),(R Z5388 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z6486,Z2598,Z2598⟩,⟨Z3428,(R (R Z7533 u95 95) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),Z4926,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1969,Z5707,Z1969,Z1969⟩,⟨(R u53 Z2755 53),Z6789,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4096,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1182,Z5053,Z1182,Z1182⟩,⟨Z2189,Z5867,Z2189,Z2189⟩,⟨(R u121 Z2930 121),(R Z7010 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4303 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1469 u61 61),Z5251,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u106 Z2391 106),(R Z6260 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 Z790 96),Z4612,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1761,(R Z5413 u90 90),Z1761,Z1761⟩,⟨Z2648,Z6562,Z2648,Z2648⟩,⟨Z3527,(R (R Z7629 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7711 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z890,Z4673,Z890,Z890⟩,⟨(R u4 Z1822 4),Z5555,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2696,(R (R (R Z6669 u64 64) u104 104) u128 128),Z2696,Z2696⟩⟩,⟨⟨Z228,Z3839,Z228,Z228⟩,⟨Z1097,Z4975,Z1097,Z1097⟩,⟨(R Z2026 u104 104),Z5751,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2806,Z6859,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z452 14),Z4154,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u57 Z1242 57),Z5113,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R (R Z6028 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z7078,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4478,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1518,Z5304,Z1518,Z1518⟩,⟨(R u47 Z2455 47),(R (R Z6348 u64 64) u128 128),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),Z7399,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,(R (R (R (R Z7786 u64 64) u95 95) u104 104) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,Z4699,Z956,Z956⟩,⟨(R Z1865 u104 104),Z5586,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2716,Z6724,Z2716,Z2716⟩⟩,⟨⟨Z306,Z3880,Z306,Z306⟩,⟨Z1121,Z5008,Z1121,Z1121⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨(R u117 Z2844 117),(R Z6908 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z546,Z4218,Z546,Z546⟩,⟨Z1308,Z5163,Z1308,Z1308⟩,⟨Z2278,Z6126,Z2278,Z2278⟩,⟨(R u121 Z3026 121),Z7148,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z711,Z4528,Z711,Z711⟩,⟨(R u96 Z1646 96),(R Z5354 u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6410,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R (R Z7488 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,(R (R Z7851 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R Z4905 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1933,Z5691,Z1933,Z1933⟩,⟨(R u117 Z2742 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4058 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1146,Z5041,Z1146,Z1146⟩,⟨(R u106 Z2176 106),Z5849,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2911 u104 104) u128 128),Z6969,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4270 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R Z5194 u90 90),Z1394,Z1394⟩,⟨(R u45 Z2351 45),Z6214,(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨Z3076,(R (R Z7256 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z733,Z4594,Z733,Z733⟩,⟨Z1718,(R Z5399 u90 90),Z1718,Z1718⟩,⟨Z2607,Z6494,Z2607,Z2607⟩,⟨Z3469,(R (R Z7545 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),Z4933,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1973 u104 104),Z5721,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2759 53),Z6798,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4103,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),(R Z5057 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u47 Z2195 47),Z5872,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2934 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4374,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1473 u61 61),Z5264,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u47 (R u45 Z2404 45) 47),Z6274,(R u47 (R u45 Z2404 45) 47),(R u47 (R u45 Z2404 45) 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7352 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4617,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1787,(R Z5417 u90 90),Z1787,Z1787⟩,⟨Z2660,(R (R Z6577 u95 95) u104 104),Z2660,Z2660⟩,⟨Z3534,Z7644,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,Z7662,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4652,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z5528,Z1799,Z1799⟩,⟨Z2668,(R (R Z6626 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),(R Z4941 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1978,Z5734,Z1978,Z1978⟩,⟨(R u117 Z2780 117),(R Z6823 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1213 96),(R Z5076 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u47 Z2207 47),Z5968,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2939 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4397,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1497 u95 95),Z5282,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u47 (R u45 Z2412 45) 47),(R (R Z6292 u64 64) u128 128),(R u47 (R u45 Z2412 45) 47),(R u47 (R u45 Z2412 45) 47)⟩,⟨Z3204,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,(R Z7733 u95 95),(R u65 Z31 65)⟩,⟨Z913,Z4681,Z913,Z913⟩,⟨(R u4 Z1833 4),Z5567,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,(R (R Z6686 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u14 Z248 14),Z3861,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1102,Z4993,Z1102,Z1102⟩,⟨Z2033,Z5799,Z2033,Z2033⟩,⟨(R u53 Z2817 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4170,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5135,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2252,Z6074,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7094 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4494,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1535,Z5310,Z1535,Z1535⟩,⟨(R u47 Z2463 47),(R Z6366 u95 95),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3331,(R (R Z7452 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z4714,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5662,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2725 53),Z6733,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,Z3885,Z323,Z323⟩,⟨Z1126,Z5023,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5816,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2859,(R (R Z6931 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z557 4),Z4234,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1370 91),Z5177,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2284 106),Z6150,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3037 121),(R (R Z7172 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z716,Z4534,Z716,Z716⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5369 u90 90),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R Z7506 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),Z4916,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,Z5697,Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z6777,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4085,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1162,Z5046,Z1162,Z1162⟩,⟨(R u106 Z2182 106),Z5856,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2920 57),Z6990,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z595,(R Z4291 u90 90),Z595,Z595⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5223,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2362,Z6234,Z2362,Z2362⟩,⟨(R Z3099 u128 128),Z7297,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),Z4601,(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R Z1738 u42 42),(R Z5404 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,Z6526,Z2613,Z2613⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R Z7676 u104 104),(R u1 Z15 1)⟩,⟨Z864,Z4662,Z864,Z864⟩,⟨Z1808,Z5537,Z1808,Z1808⟩,⟨Z2681,Z6638,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R Z4950 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1986 47),Z5742,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2784 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4120,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1222 96),(R Z5082 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7064,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4404,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1505,Z5293,Z1505,Z1505⟩,⟨(R u47 (R u45 Z2416 45) 47),Z6322,(R u47 (R u45 Z2416 45) 47),(R u47 (R u45 Z2416 45) 47)⟩,⟨(R Z3208 u128 128),(R (R Z7382 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R Z7747 u64 64) u128 128),Z35⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨(R u4 Z1838 4),Z5571,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,(R (R Z6698 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1110,Z4999,Z1110,Z1110⟩,⟨Z2044,Z5803,Z2044,Z2044⟩,⟨(R u53 Z2821 53),Z6886,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z525 91),Z4182,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1280 121),Z5146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2269 106),Z6094,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2999,(R (R Z7127 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z678 14),Z4506,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1568,(R Z5331 u90 90),Z1568,Z1568⟩,⟨Z2493,(R Z6378 u104 104),Z2493,Z2493⟩,⟨Z3352,Z7464,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,(R (R Z7829 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),Z4720,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5676,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),(R Z6739 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z330,Z3950,Z330,Z330⟩,⟨Z1130,Z5027,Z1130,Z1130⟩,⟨(R u106 Z2163 106),Z5842,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2881 u64 64),(R Z6940 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4249,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1387 91),Z5185,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u45 Z2299 45) 47),(R (R Z6168 u64 64) u128 128),(R u47 (R u45 Z2299 45) 47),(R u47 (R u45 Z2299 45) 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4542,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u1 Z1663 1),(R Z5385 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z6469 u104 104),Z2582,Z2582⟩,⟨Z3424,(R (R Z7521 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨Z1959,Z5701,Z1959,Z1959⟩,⟨(R u117 Z2752 117),(R Z6784 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4093,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1179 u95 95),Z5050,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2186 106),Z5862,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2927 57),(R Z7007 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u45 (R u14 Z609 14) 45),(R Z4298 u90 90),(R u45 (R u14 Z609 14) 45),(R u45 (R u14 Z609 14) 45)⟩,⟨(R u96 Z1438 96),Z5233,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2385 106),Z6254,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3103 u128 128),(R (R Z7306 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z758,Z4609,Z758,Z758⟩,⟨(R u106 Z1749 106),(R Z5409 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,(R Z6546 u104 104),Z2639,Z2639⟩,⟨Z3501,(R (R Z7587 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7687 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z882,Z4670,Z882,Z882⟩,⟨Z1816,Z5552,Z1816,Z1816⟩,⟨Z2693,(R Z6654 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z218 65),Z3832,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1088,Z4970,Z1088,Z1088⟩,⟨Z2022,Z5748,Z2022,Z2022⟩,⟨(R u117 Z2788 117),(R Z6852 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z436,Z4141,Z436,Z436⟩,⟨(R u96 Z1228 96),Z5106,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2236 u111 111),Z6014,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2947 57),Z7072,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4414,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1509,Z5297,Z1509,Z1509⟩,⟨(R u47 Z2420 47),Z6342,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7391 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,(R (R Z7765 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,Z4694,Z950,Z950⟩,⟨(R u68 Z1859 68),Z5582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2713,Z6713,Z2713,Z2713⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1118,Z5005,Z1118,Z1118⟩,⟨Z2053,Z5808,Z2053,Z2053⟩,⟨(R u117 Z2835 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4206,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1300,Z5160,Z1300,Z1300⟩,⟨Z2273,Z6108,Z2273,Z2273⟩,⟨(R u57 Z3010 57),(R Z7141 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z708,Z4519,Z708,Z708⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5338 u90 90),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R Z6398 u64 64) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3359,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3725,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u4 Z147 4)⟩,⟨(R u4 Z989 4),Z4726,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1925,Z5687,Z1925,Z1925⟩,⟨(R u117 Z2739 117),Z6748,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4050,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,Z5038,Z1135,Z1135⟩,⟨(R u106 Z2173 106),Z5846,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2908 u104 104),Z6957,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4258 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1391 91),Z5190,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u45 Z2320 45) u61 61),Z6190,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨(R Z3073 u64 64),Z7198,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u47 Z724 47),Z4551,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u65 Z1700 65),(R Z5389 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R (R Z6489 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3451,(R Z7537 u95 95),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1033 53),Z4928,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1970,Z5718,Z1970,Z1970⟩,⟨(R u53 Z2756 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z384 u104 104),Z4098,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1186,Z5054,Z1186,Z1186⟩,⟨(R u47 Z2190 47),Z5868,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2931 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4306 u90 90),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1470 u61 61),Z5257,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6266,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7331 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z792 96),Z4613,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1765,(R Z5414 u90 90),Z1765,Z1765⟩,⟨Z2649,(R (R Z6565 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3528,(R (R Z7632 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z25 65)⟩,⟨Z894,Z4674,Z894,Z894⟩,⟨(R u4 Z1825 4),Z5556,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2697,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u14 Z236 14),Z3854,(R u14 Z236 14),(R u14 Z236 14)⟩,⟨Z1098,Z4976,Z1098,Z1098⟩,⟨(R (R Z2027 u104 104) u111 111),Z5752,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2807 53),Z6861,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4162,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1244 57),Z5114,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2240 u111 111),Z6030,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2953 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4486,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u14 Z1519 14),Z5305,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u47 Z2456 47),Z6350,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨(R (R Z3263 u95 95) u111 111),(R (R Z7410 u64 64) u128 128),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z958 91),Z4701,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨Z2717,(R Z6725 u104 104),Z2717,Z2717⟩⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,⟨Z1122,Z5009,Z1122,Z1122⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5812,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u117 Z2845 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4219,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1310,Z5164,Z1310,Z1310⟩,⟨(R u106 Z2279 106),Z6130,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3027 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u47 Z712 47),Z4529,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u96 Z1649 96),(R Z5356 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,Z7499,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3732,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),Z4907,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,Z5692,Z1935,Z1935⟩,⟨(R u117 Z2743 117),Z6764,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4066,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1151,Z5042,Z1151,Z1151⟩,⟨(R u106 Z2177 106),Z5850,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2914 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4278 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1409,(R Z5199 u90 90),Z1409,Z1409⟩,⟨(R u45 (R u14 Z2352 14) 45),Z6218,(R u45 (R u14 Z2352 14) 45),(R u45 (R u14 Z2352 14) 45)⟩,⟨Z3086,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z736,Z4595,Z736,Z736⟩,⟨Z1724,(R Z5400 u90 90),Z1724,Z1724⟩,⟨Z2608,Z6506,Z2608,Z2608⟩,⟨Z3470,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3789,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),Z4934,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1974 u104 104),Z5722,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2760 53),(R Z6800 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),Z5064,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2196 47),Z5958,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2935 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4376,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1479,Z5267,Z1479,Z1479⟩,⟨(R u47 (R u45 Z2405 45) 47),Z6276,(R u47 (R u45 Z2405 45) 47),(R u47 (R u45 Z2405 45) 47)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7356 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4618,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨Z2661,(R Z6586 u95 95),Z2661,Z2661⟩,⟨Z3540,Z7650,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3568,Z7665,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4653,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z5531,Z1802,Z1802⟩,⟨Z2671,(R (R Z6628 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z202 65),Z3809,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R Z4945 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1979 47),Z5735,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2781 117),Z6827,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4117,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1216 96),(R Z5077 u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2217,Z5970,Z2217,Z2217⟩,⟨(R u121 Z2940 121),Z7053,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4398,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1498,Z5283,Z1498,Z1498⟩,⟨(R u47 (R u45 Z2413 45) 47),Z6298,(R u47 (R u45 Z2413 45) 47),(R u47 (R u45 Z2413 45) 47)⟩,⟨(R Z3205 u128 128),Z7373,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R (R Z7735 u95 95) u104 104),(R u65 Z32 65)⟩,⟨(R Z914 u90 90),Z4682,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1834 4),Z5568,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2703,(R (R Z6688 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z251,Z3862,Z251,Z251⟩,⟨Z1105,Z4995,Z1105,Z1105⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨(R u53 Z2818 53),Z6879,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z515,Z4174,Z515,Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5137,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2264 u42 42),(R Z6077 u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2977 121),(R Z7112 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4498,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u96 Z1541 96),Z5311,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2467,Z6370,Z2467,Z2467⟩,⟨Z3337,(R Z7457 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,(R (R Z7814 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),Z4717,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5673,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2729 53),Z6734,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z327,Z3886,Z327,Z327⟩,⟨Z1127,Z5024,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5838,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2869,Z6934,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z560 4),Z4238,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),Z5181,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2285,Z6154,Z2285,Z2285⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7173,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z717,Z4538,Z717,Z717⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5371 u90 90),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,⟨Z3415,Z7510,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),Z4917,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1948,Z5698,Z1948,Z1948⟩,⟨(R u117 Z2749 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4086,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1167,Z5047,Z1167,Z1167⟩,⟨(R u106 Z2183 106),Z5859,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2921 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z599,(R Z4292 u90 90),Z599,Z599⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5226,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u14 Z2363 14),Z6238,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3100 u128 128),(R Z7298 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),Z4602,(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u106 Z1743 106),(R Z5405 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,(R (R Z6530 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3491,Z7576,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z16 1)⟩,⟨Z873,Z4663,Z873,Z873⟩,⟨Z1813,Z5538,Z1813,Z1813⟩,⟨Z2683,Z6646,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1070,(R Z4951 u90 90),Z1070,Z1070⟩,⟨(R u47 Z1995 47),Z5744,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2785 117),Z6844,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4122,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1223 96),(R Z5084 u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,(R Z6006 u104 104),Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z7066,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4406,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u14 Z1506 14),Z5294,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u47 (R u45 Z2417 45) 47),(R Z6326 u104 104),(R u47 (R u45 Z2417 45) 47),(R u47 (R u45 Z2417 45) 47)⟩,⟨Z3211,(R (R (R Z7387 u64 64) u104 104) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),Z4690,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z5573,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,(R (R Z6700 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1113,Z5000,Z1113,Z1113⟩,⟨Z2046,Z5804,Z2046,Z2046⟩,⟨(R u53 Z2822 53),Z6891,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4186,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1290,Z5147,Z1290,Z1290⟩,⟨(R u106 Z2270 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3000 57),Z7133,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨Z1569,(R Z5333 u90 90),Z1569,Z1569⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6382,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3353,(R (R Z7467 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,(R (R Z7832 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),Z4721,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z5677,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6742 u104 104),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z332,Z3954,Z332,Z332⟩,⟨Z1131,Z5028,Z1131,Z1131⟩,⟨(R u106 Z2164 106),Z5843,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2883 u64 64),Z6942,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4250,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5186,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u45 Z2304 45),Z6170,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3052,Z7189,Z3052,Z3052⟩⟩,⟨⟨(R u47 Z721 47),Z4546,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u65 Z1689 65),(R Z5386 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,(R Z6470 u104 104),Z2583,Z2583⟩,⟨Z3425,(R Z7522 u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),Z4923,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1967,Z5704,Z1967,Z1967⟩,⟨Z2753,Z6785,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z4094,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1180 u95 95),Z5051,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2187 106),Z5865,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2928 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z637,(R Z4301 u90 90),Z637,Z637⟩,⟨(R u96 Z1439 96),Z5247,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2386 106),Z6256,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3104 u128 128),Z7316,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z762 14),Z4610,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1750,(R Z5411 u90 90),Z1750,Z1750⟩,⟨Z2645,Z6550,Z2645,Z2645⟩,⟨Z3503,(R (R Z7596 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R (R Z7696 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z885,Z4671,Z885,Z885⟩,⟨Z1817,Z5553,Z1817,Z1817⟩,⟨Z2694,(R Z6658 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1090,Z4972,Z1090,Z1090⟩,⟨(R (R Z2024 u104 104) u111 111),Z5749,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2789 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,Z4142,Z440,Z440⟩,⟨Z1231,Z5111,Z1231,Z1231⟩,⟨(R Z2237 u111 111),Z6022,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2948 57),(R Z7073 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4418,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u14 Z1510 14),Z5301,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u47 Z2421 47),(R (R Z6345 u64 64) u128 128),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7394 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z952 91),Z4697,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z5583,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2714,Z6716,Z2714,Z2714⟩⟩,⟨⟨Z302,Z3878,Z302,Z302⟩,⟨Z1119,Z5006,Z1119,Z1119⟩,⟨Z2055,Z5809,Z2055,Z2055⟩,⟨(R u117 Z2836 117),Z6901,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 Z538 91),Z4210,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1302,Z5161,Z1302,Z1302⟩,⟨Z2274,Z6110,Z2274,Z2274⟩,⟨(R u57 Z3011 57),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 Z709 47),Z4520,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u96 Z1643 96),(R Z5339 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z6400 u64 64) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3373,(R (R Z7482 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,(R (R Z7845 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),Z4727,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1929,Z5689,Z1929,Z1929⟩,⟨(R u117 Z2740 117),Z6749,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4053,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,Z5039,Z1137,Z1137⟩,⟨(R u106 Z2174 106),Z5847,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4265 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5191,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2348,Z6206,Z2348,Z2348⟩,⟨(R Z3074 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u47 Z725 47),Z4552,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1706,(R Z5397 u90 90),Z1706,Z1706⟩,⟨Z2602,(R (R Z6490 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3455,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3783,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z4930,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u104 104),Z5719,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2757 53),Z6796,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,Z4101,Z387,Z387⟩,⟨Z1189,Z5055,Z1189,Z1189⟩,⟨Z2191,Z5870,Z2191,Z2191⟩,⟨(R u121 Z2932 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4310 u90 90),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1471 u61 61),Z5259,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u47 (R u45 Z2402 45) 47),(R Z6270 u104 104),(R u47 (R u45 Z2402 45) 47),(R u47 (R u45 Z2402 45) 47)⟩,⟨Z3158,(R (R Z7342 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z793,Z4614,Z793,Z793⟩,⟨Z1771,(R Z5415 u90 90),Z1771,Z1771⟩,⟨Z2658,(R (R Z6566 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3530,Z7641,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3606,(R (R Z7726 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z897,Z4676,Z897,Z897⟩,⟨(R u4 Z1827 4),Z5557,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u14 Z237 14),Z3858,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1099,Z4977,Z1099,Z1099⟩,⟨(R (R Z2028 u104 104) u111 111),Z5796,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2808 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z470 106),Z4165,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1245 57),Z5127,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2241 u111 111),Z6038,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2955 57),Z7087,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4489,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1520 14),Z5306,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u47 Z2458 47),Z6354,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3317,(R Z7428 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R (R (R Z7793 u64 64) u95 95) u128 128),Z88⟩,⟨(R u91 Z961 91),Z4702,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1874 53),Z5657,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2718,Z6727,Z2718,Z2718⟩⟩,⟨⟨Z316,Z3882,Z316,Z316⟩,⟨Z1123,Z5010,Z1123,Z1123⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5813,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u117 Z2846 117),Z6917,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4226,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1311,Z5172,Z1311,Z1311⟩,⟨(R u106 Z2280 106),Z6140,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3028 121),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z713,Z4530,Z713,Z713⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5362 u90 90),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6426 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,Z7501,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),Z4910,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6769,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4077,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1152,Z5043,Z1152,Z1152⟩,⟨(R u106 Z2178 106),Z5851,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2916 57),(R Z6976 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4286 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1410,(R Z5201 u90 90),Z1410,Z1410⟩,⟨(R u45 Z2356 45),Z6226,(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3088,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z742,Z4596,Z742,Z742⟩,⟨(R Z1734 u42 42),(R Z5401 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2609,(R Z6510 u104 104),Z2609,Z2609⟩,⟨Z3471,(R (R Z7560 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3800,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),Z4935,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z5723,Z1975,Z1975⟩,⟨(R u53 Z2761 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z401 1),Z4109,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1208 u32 32),Z5070,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2197,Z5962,Z2197,Z2197⟩,⟨(R u121 Z2936 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4378,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1481,Z5278,Z1481,Z1481⟩,⟨(R u47 Z2407 47),Z6278,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7357,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z806 u78 78),Z4619,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1790,Z5523,Z1790,Z1790⟩,⟨Z2665,(R Z6594 u95 95),Z2665,Z2665⟩,⟨Z3545,(R (R Z7651 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32659 ok32659)
