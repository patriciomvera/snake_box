import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s23321 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1008908580038639674) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 9372062984415078187066) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 6789140486433576091660) (lf 1777753) (lf 1777753)) (lf 66527500640313)) (node (node (lf 10403029131) (lf 1117024657909678192) (lf 10403029131) (lf 10403029131)) (node (lf 4094107699) (lf 9298167939321234718810) (lf 4094107699) (lf 4094107699)) (node (lf 827491) (lf 828752495148040212) (lf 827491) (lf 827491)) (lf 3326217)) (node (node (lf 1677910037) (lf 9372026947921477763116) (lf 1677910037) (lf 1677910037)) (node (lf 11953940561512800755716) (lf 1022399588314824718) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8855486620552901755048) (lf 720660606801412122) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490125)) (node (node (lf 3020234789) (lf 139646433067062) (lf 3020234789) (lf 3020234789)) (node (lf 130855844004038) (lf 1022425978070679588) (lf 130855844004038) (lf 130855844004038)) (node (lf 13577312605488510795824) (lf 1044926379994873894) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408255))) (node (node (node (lf 1335435) (lf 138546787221509) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 1144034160575987788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 1044913185855012878) (lf 1794139) (lf 1794139)) (lf 16712016089)) (node (node (lf 774698310208405636) (lf 9371729710346070769708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825655849) (lf 8486529217773582450784) (lf 3825655849) (lf 3825655849)) (node (lf 128108474179749) (lf 12751175700) (lf 128108474179749) (lf 128108474179749)) (lf 3211553)) (node (node (lf 972878685320454294) (lf 9297996778346138517550) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4899528773) (lf 124805575901204) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 6789194540624220913696) (lf 1941707) (lf 1941707)) (lf 3391845)) (node (node (lf 88858040197222780681601030) (lf 1026943867054456886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948553) (lf 1022425978875985968) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 1044936275599523896) (lf 811091) (lf 811091)) (lf 1026915282100977708))) (node (node (node (lf 319495) (lf 1026940568519524357) (lf 319495) (lf 319495)) (node (lf 8781505959783715651750) (lf 1144050653250650188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16980353243) (lf 720654009731645454) (lf 16980353243) (lf 16980353243)) (lf 14020088513050675216444)) (node (node (lf 5436219409) (lf 963864884029259820) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 9371981942711529554020) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394310) (lf 7231844335302459260950) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211569)) (node (node (lf 14765260954) (lf 8855419035764380090414) (lf 14765260954) (lf 14765260954)) (node (lf 15638012101) (lf 137998776107030) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 990896382364319776) (lf 8389501029) (lf 8389501029)) (lf 3391851)) (node (node (lf 3825606697) (lf 1144052852273938486) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 114355853721660) (lf 14698569923) (lf 14698569923)) (lf 1728691) (lf 1008901982968873006))) (node (node (node (lf 1646727) (lf 1144037459715145824) (lf 1646727) (lf 1646727)) (node (lf 11879702697) (lf 8855464093750886432854) (lf 11879702697) (lf 11879702697)) (node (lf 1843297) (lf 8117459183229922230286) (lf 1843297) (lf 1843297)) (lf 2072817)) (node (node (lf 10403111059) (lf 8855419034664868462636) (lf 10403111059) (lf 10403111059)) (node (lf 1564849) (lf 16845135932) (lf 1564849) (lf 1564849)) (node (lf 66527500738601) (lf 7674638250666331865110) (lf 66527500738601) (lf 66527500738601)) (lf 3350935)) (node (node (lf 6509830161) (lf 9150666020136072118318) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 1022418281220735008) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 8560118002699601379364) (lf 7449927727) (lf 7449927727)) (lf 3408249)) (node (node (lf 3959791659) (lf 8855419042361449857082) (lf 3959791659) (lf 3959791659)) (node (lf 5973401671) (lf 1044959922079203408) (lf 5973401671) (lf 5973401671)) (lf 8121147495) (lf 123154228576310)))) (node (node (node (node (lf 286731) (lf 1135009369605242938) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 1026938369496236108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103972048137830297584074776) (lf 792710504258076684) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16712130793)) (node (node (lf 11476787339) (lf 1144046255808168048) (lf 11476787339) (lf 11476787339)) (node (lf 3825508373) (lf 9298185953719744233562) (lf 3825508373) (lf 3825508373)) (node (lf 1876195) (lf 990882084149297172) (lf 1876195) (lf 1876195)) (lf 3293453)) (node (node (lf 2214797333) (lf 963865983540707374) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 1130491476929937422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 855785094605373466) (lf 909421) (lf 909421)) (lf 3211609)) (node (node (lf 95119098552483) (lf 1035945568885194806) (lf 95119098552483) (lf 95119098552483)) (node (lf 130855843971214) (lf 1022413883576811558) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507057856721) (lf 8560118009296671146032) (lf 132507057856721) (lf 132507057856721)) (lf 95666437472263))) (node (node (node (lf 1597603) (lf 981902375437156438) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 1135030259721961548) (lf 26941189316623) (lf 26941189316623)) (node (lf 1126020867820241098) (lf 6789077437138304417806) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9187586568371679461560)) (node (node (lf 11745239183) (lf 981879282806997036) (lf 11745239183) (lf 11745239183)) (node (lf 8120639513) (lf 8855473106447699329120) (lf 8120639513) (lf 8120639513)) (node (lf 8707908163813707907236) (lf 114361960628244) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260709)) (node (node (lf 12550627475) (lf 1008901980485681198) (lf 12550627475) (lf 12550627475)) (node (lf 5436416069) (lf 6644269076) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 7969786161343779700768) (lf 1958091) (lf 1958091)) (lf 3539301)) (node (node (lf 8486285992611741450374) (lf 1135030259721961526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 124806918275128) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 120959030493244) (lf 2023669) (lf 2023669)) (lf 1116987274514333740))) (node (node (node (lf 1368199) (lf 1080983766262743130) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 8486484176279750525014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843421) (lf 855774098683625486) (lf 1843421) (lf 1843421)) (lf 2089087)) (node (node (lf 14026940559) (lf 1135001672419475500) (lf 14026940559) (lf 14026940559)) (node (lf 1126002723126591642) (lf 9372063007504822370404) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1908841) (lf 6789140491931134230550) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 2214813719) (lf 8412724199592309817390) (lf 2214813719) (lf 2214813719)) (node (lf 1663051) (lf 1130491477735243802) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 8560181050895361425440) (lf 8389500973) (lf 8389500973)) (lf 3285391)) (node (node (lf 11879653543) (lf 1080966172667117626) (lf 11879653543) (lf 11879653543)) (node (lf 14832836805) (lf 127558583386172) (lf 14832836805) (lf 14832836805)) (lf 8121131109) (lf 1116988374025961518))) (node (node (node (lf 1646725) (lf 1117018060839911524) (lf 1646725) (lf 1646725)) (node (lf 16174686381) (lf 9298194958719975735382) (lf 16174686381) (lf 16174686381)) (node (lf 53332555800657) (lf 828744798566531092) (lf 53332555800657) (lf 53332555800657)) (lf 1974497)) (node (node (lf 14161240211) (lf 8412724198492798189612) (lf 14161240211) (lf 14161240211)) (node (lf 1450145) (lf 1022405085738827788) (lf 1450145) (lf 1450145)) (node (lf 108807751456828358694338600) (lf 855785094336938006) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205)) (node (node (lf 15100813457) (lf 9372080992216517935150) (lf 15100813457) (lf 15100813457)) (node (lf 51132458639373) (lf 1022424878290599968) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 990882084149493796) (lf 16175194287) (lf 16175194287)) (lf 3539321)) (node (node (lf 12550774955) (lf 8412724206189379584058) (lf 12550774955) (lf 12550774955)) (node (lf 5839052823) (lf 738667307118788620) (lf 5839052823) (lf 5839052823)) (lf 8523800663) (lf 126452763508790)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656670355532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 1135024762163740748) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885015) (lf 936825693676208140) (lf 16711885015) (lf 16711885015)) (lf 136905775456441)) (node (node (lf 1155085) (lf 1144050653250650119) (lf 1155085) (lf 1155085)) (node (lf 11363716797751540088852) (lf 9298194960918998990938) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1876069) (lf 990883183660941332) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 5972959257) (lf 1135002771930923054) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821732469624815622) (lf 1022418280012775438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 6493992592248802672672) (lf 909355) (lf 909355)) (lf 3342681)) (node (node (lf 774711505958748292) (lf 1144031961552699446) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 62128917192781) (lf 124807321796646) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 936845484885508144) (lf 132506789224625) (lf 132506789224625)) (lf 837764097616855084))) (node (node (node (lf 172037) (lf 1080981567239487574) (lf 172037) (lf 172037)) (node (lf 11142328842320922066958) (lf 1117018059967332428) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1126020317460381850) (lf 7674521152677973508110) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1007675)) (node (node (lf 2214731791) (lf 1135001672419295276) (lf 2214731791) (lf 2214731791)) (node (lf 136351858360472) (lf 9150666047623862812768) (lf 136351858360472) (lf 136351858360472)) (node (lf 57731273252903) (lf 693636810013884438) (lf 57731273252903) (lf 57731273252903)) (lf 3326247)) (node (node (lf 14698373275) (lf 8265105211006091182126) (lf 14698373275) (lf 14698373275)) (node (lf 7047094345) (lf 124809065988116) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 7674674284960909033504) (lf 2056395) (lf 2056395)) (lf 3457383)) (node (node (lf 1384489) (lf 1117018059967332406) (lf 1384489) (lf 1384489)) (node (lf 6107586579) (lf 1022435875017654328) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 1044956066809086012) (lf 2007219) (lf 2007219)) (lf 1144008871808172039))) (node (node (node (lf 598033) (lf 1144034161180262490) (lf 598033) (lf 598033)) (node (lf 62125695688721) (lf 9371927891819419615318) (lf 62125695688721) (lf 62125695688721)) (node (lf 794715) (lf 855780695753490446) (lf 794715) (lf 794715)) (lf 17114718399)) (node (node (lf 11879587985) (lf 8486466138791496826924) (lf 11879587985) (lf 11879587985)) (node (lf 8389107757) (lf 9372026979807314968678) (lf 8389107757) (lf 8389107757)) (node (lf 66528037642343) (lf 747680005542428694) (lf 66528037642343) (lf 66528037642343)) (lf 3522871)) (node (node (lf 270359) (lf 8486529190285791756334) (lf 270359) (lf 270359)) (node (lf 1794251) (lf 124804905009178) (lf 1794251) (lf 1794251)) (node (lf 16980484325) (lf 792723698397610020) (lf 16980484325) (lf 16980484325)) (lf 3457393)) (node (node (lf 12416524453) (lf 8043744288718243676218) (lf 12416524453) (lf 12416524453)) (node (lf 120960776290500) (lf 127558584090728) (lf 120960776290500) (lf 120960776290500)) (lf 958565) (lf 1144009971319816199))) (node (node (node (lf 1384601) (lf 1144039658134208519) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 9372026971011221946454) (lf 1466419) (lf 1466419)) (node (lf 15101305049) (lf 792721498568917012) (lf 15101305049) (lf 15101305049)) (lf 3416479)) (node (node (lf 3691192343) (lf 8486529189186280128556) (lf 3691192343) (lf 3691192343)) (node (lf 13356277955) (lf 1022418279878557708) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803303) (lf 936831191234347030) (lf 136905372803303) (lf 136905372803303)) (lf 3162439)) (node (node (lf 2886000675) (lf 1026922976333217846) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939107644646129676) (lf 1044959918857977888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2089199) (lf 6789194543922755797030) (lf 2089199) (lf 2089199)) (lf 3391869)) (node (node (lf 12550758539) (lf 9298167921729048674362) (lf 12550758539) (lf 12550758539)) (node (lf 118211661586583) (lf 675616913946230796) (lf 118211661586583) (lf 118211661586583)) (lf 17114800375) (lf 138547391594550)))) (node (node (node (node (lf 1138823) (lf 125353251864652) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 1035947767908483148) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950553) (lf 693632409685622798) (lf 16711950553) (lf 16711950553)) (lf 16712114361)) (node (node (lf 81000834017446539126980612) (lf 7895990184446622285868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512781245968695334) (lf 9372026973210245202010) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 107598678076771388835266596) (lf 104465953128468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326229)) (node (node (lf 14563877015) (lf 8043618181331607306286) (lf 14563877015) (lf 14563877015)) (node (lf 15503777987) (lf 1022435872199081998) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133264657432618) (lf 8560027928508030550048) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539291)) (node (node (lf 1026915284316102788) (lf 1080983764853276726) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12396644407632368042000) (lf 1022418282294476848) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958547) (lf 936853187909517360) (lf 958547) (lf 958547)) (lf 981879285692973100))) (node (node (node (lf 1351813) (lf 1135024762768031830) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 1144040757645852748) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725718605901) (lf 855768601125404686) (lf 68725718605901) (lf 68725718605901)) (lf 2056379)) (node (node (lf 3288473613) (lf 8264979109117012951084) (lf 3288473613) (lf 3288473613)) (node (lf 11585104750433446215706) (lf 9372063005305799114848) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 131407277777063) (lf 6493974572352735019030) (lf 131407277777063) (lf 131407277777063)) (lf 3522861)) (node (node (lf 14832328845) (lf 9371909855430677545006) (lf 14832328845) (lf 14832328845)) (node (lf 14564270279) (lf 1022413882503069718) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 936836688792485920) (lf 7584194661) (lf 7584194661)) (lf 3260777)) (node (node (lf 7046766631) (lf 1117024657037197366) (lf 7046766631) (lf 7046766631)) (node (lf 1728659) (lf 107758783856700) (lf 1728659) (lf 1728659)) (lf 2023603) (lf 963865986695086126))) (node (node (node (lf 79791760605869320014184452) (lf 1117015861950873696) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 9150593984532266614870) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8523571287) (lf 990869989521588238) (lf 8523571287) (lf 8523571287)) (lf 2089201)) (node (node (lf 1543675923) (lf 9371909854331165917228) (lf 1543675923) (lf 1543675923)) (node (lf 140200551866543) (lf 9298276037806919712880) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 792716001816215574) (lf 66528037642341) (lf 66528037642341)) (lf 3440955)) (node (node (lf 221199) (lf 9371972905825460846638) (lf 221199) (lf 221199)) (node (lf 44535388921925) (lf 1044959918455324698) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 855785095276462116) (lf 7584211047) (lf 7584211047)) (lf 3424627)) (node (node (lf 15637881001) (lf 9298122885732774887482) (lf 15637881001) (lf 15637881001)) (node (lf 134155184308420) (lf 1022431477910601798) (lf 134155184308420) (lf 134155184308420)) (lf 2072821) (lf 117656670355510))) (node (node (node (lf 1006739467) (lf 1144040757645852677) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 8412724223781565628506) (lf 3959873587) (lf 3959873587)) (node (lf 123709622460577) (lf 936836688792256532) (lf 123709622460577) (lf 123709622460577)) (lf 3211529)) (node (node (lf 963853893275631750) (lf 9371972904725949218860) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1613893) (lf 1022425976460066828) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 936853186164686870) (lf 136905372803273) (lf 136905372803273)) (lf 3293511)) (node (node (lf 11476983971) (lf 119852807847990) (lf 11476983971) (lf 11476983971)) (node (lf 16040730823) (lf 1022418281489170468) (lf 16040730823) (lf 16040730823)) (node (lf 62129856913457) (lf 855785095410679846) (lf 62129856913457) (lf 62129856913457)) (lf 3506557)) (node (node (lf 33538393350181) (lf 9150666026733141884986) (lf 33538393350181) (lf 33538393350181)) (node (lf 1108004270019068054) (lf 6493974566855176880140) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17114783959) (lf 102263507484730))))) (node (node (node (node (node (lf 155655) (lf 1026922978548154426) (lf 155655) (lf 155655)) (node (lf 90673421238059478307651620) (lf 9372080998813587701818) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526963769431) (lf 738667308729532428) (lf 66526963769431) (lf 66526963769431)) (lf 13872496543863466164312)) (node (node (lf 11476770955) (lf 1117024658043895920) (lf 11476770955) (lf 11476770955)) (node (lf 4094058517) (lf 9371954915616207143002) (lf 4094058517) (lf 4094058517)) (node (lf 843875) (lf 104464610787348) (lf 843875) (lf 843875)) (lf 3195149)) (node (node (lf 2214797335) (lf 9298276000423524368428) (lf 2214797335) (lf 2214797335)) (node (lf 125907571876035) (lf 1022401787338113038) (lf 125907571876035) (lf 125907571876035)) (node (lf 9150634525732254580904) (lf 855771900465643546) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260753)) (node (node (lf 6778331173) (lf 981902372551442486) (lf 6778331173) (lf 6778331173)) (node (lf 114362766901390) (lf 1022431475628900388) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507192074449) (lf 1044939578295517222) (lf 132507192074449) (lf 132507192074449)) (lf 3441023))) (node (node (node (lf 1597579) (lf 138547391594572) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 1026943867054456908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241869907) (lf 5903633721598635327502) (lf 6241869907) (lf 6241869907)) (lf 16712016057)) (node (node (lf 1171471) (lf 837764092583657516) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 9150612004428334268512) (lf 8120639543) (lf 8120639543)) (node (lf 130307497435301) (lf 114354578489364) (lf 130307497435301) (lf 130307497435301)) (lf 3244321)) (node (node (lf 1269787) (lf 9371783754641110941742) (lf 1269787) (lf 1269787)) (node (lf 5436416071) (lf 124805710135316) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 792721499374354464) (lf 1941675) (lf 1941675)) (lf 3424613)) (node (node (lf 88859811084653856798556166) (lf 1035951066443415606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206673) (lf 1022431476434206768) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 1044939579503476792) (lf 811059) (lf 811059)) (lf 1035922481221517356))) (node (node (node (lf 581639) (lf 1026940570734198874) (lf 581639) (lf 581639)) (node (lf 8781442908838841073806) (lf 1144052852273938508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810651) (lf 855771899660337166) (lf 1810651) (lf 1810651)) (lf 14020088513050138345532)) (node (node (lf 9731956877) (lf 981879282807177260) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372998078634) (lf 9298240002412830916708) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266394278) (lf 7674566193072293806102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873)) (node (node (lf 120957017735308) (lf 9150566940944269787182) (lf 120957017735308) (lf 120957017735308)) (node (lf 14564335817) (lf 1022431474689376278) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 7305793446681575456800) (lf 7315693645) (lf 7315693645)) (lf 3441003)) (node (node (lf 7046832169) (lf 963872580610654266) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 124808529051708) (lf 14698569875) (lf 14698569875)) (lf 9224480056518695862450) (lf 1026916381478387758))) (node (node (node (lf 1187973) (lf 1035953267547095140) (lf 1187973) (lf 1187973)) (node (lf 16174686383) (lf 9298185951520720978006) (lf 16174686383) (lf 16174686383)) (node (lf 6510288977) (lf 693636807732150292) (lf 6510288977) (lf 6510288977)) (lf 2072801)) (node (node (lf 12013723795) (lf 9150566939844758159404) (lf 12013723795) (lf 12013723795)) (node (lf 1564833) (lf 1022395190134030348) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 8117360108436166410262) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 1297089471455625232) (lf 9372026949020989390894) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 51132727140421) (lf 87967574491168) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 104464610983972) (lf 8523735087) (lf 8523735087)) (lf 3424633)) (node (node (lf 3959808043) (lf 9150566947541339553850) (lf 3959808043) (lf 3959808043)) (node (lf 5973401623) (lf 1044959922616074328) (lf 5973401623) (lf 5973401623)) (lf 8121147479) (lf 125351036895237)))) (node (node (node (node (lf 548875) (lf 1144016568389681157) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 1035945568885194828) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900407449987383320) (lf 7674638245168773726220) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 16712130777)) (node (node (lf 13624270987) (lf 1135043454465704056) (lf 13624270987) (lf 13624270987)) (node (lf 4093943829) (lf 9371972930014716657754) (lf 4093943829) (lf 4093943829)) (node (lf 1892579) (lf 1044925280483049492) (lf 1892579) (lf 1892579)) (lf 3326221)) (node (node (lf 3825410069) (lf 981880382318624814) (lf 3825410069) (lf 3825410069)) (node (lf 1630279) (lf 1022407284896333838) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 104463939895322) (lf 893003) (lf 893003)) (lf 3227993)) (node (node (lf 125905424130211) (lf 1080981565829988406) (lf 125905424130211) (lf 125905424130211)) (node (lf 130855441318030) (lf 1022418281623388198) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175177905) (lf 104465416290352) (lf 16175177905) (lf 16175177905)) (lf 119855693643783))) (node (node (node (lf 7158066364012550996100) (lf 981902375571374166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842871013457958) (lf 1144037459110920268) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1126020867820241050) (lf 675618013457858574) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1024123)) (node (node (lf 783705509597364358) (lf 1008900880973873196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11511308765289750265880) (lf 9150621011627589025888) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9003056068993060733092) (lf 5903651740395191353366) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861)) (node (node (lf 14698111123) (lf 1135002771931103278) (lf 14698111123) (lf 14698111123)) (node (lf 5973286981) (lf 15234203668) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 8560081971703559094304) (lf 1958059) (lf 1958059)) (lf 3359079)) (node (node (lf 1035920284480454790) (lf 1144037459110920246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107619411) (lf 1022424879901212728) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 1044942872669356092) (lf 2056437) (lf 2056437)) (lf 1135001673023848492))) (node (node (node (lf 1630343) (lf 1117012563281772634) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 8855419057754612645974) (lf 1450033) (lf 1450033)) (node (lf 2072797) (lf 8560027918612425900046) (lf 2072797) (lf 2072797)) (lf 1720444884832141422)) (node (node (lf 10805715085) (lf 1144008871808434220) (lf 10805715085) (lf 10805715085)) (node (lf 4094124077) (lf 9372081021903331885156) (lf 4094124077) (lf 4094124077)) (node (lf 62129454243941) (lf 738672806287671318) (lf 62129454243941) (lf 62129454243941)) (lf 3408183)) (node (node (lf 2214813711) (lf 8486511175887282241582) (lf 2214813711) (lf 2214813711)) (node (lf 5167996995) (lf 1022413882771505178) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 8560226086891635212320) (lf 7315497005) (lf 7315497005)) (lf 3375473)) (node (node (lf 12416524455) (lf 1116994970222952506) (lf 12416524455) (lf 12416524455)) (node (lf 16443482329) (lf 124807724646468) (lf 16443482329) (lf 16443482329)) (lf 991349) (lf 1135002772535476270))) (node (node (node (lf 1253521) (lf 1135032459349426276) (lf 1253521) (lf 1253521)) (node (lf 16174686377) (lf 9371981935014948159574) (lf 16174686377) (lf 16174686377)) (node (lf 53332555800609) (lf 82467398795284) (lf 53332555800609) (lf 53332555800609)) (lf 1144052860462170336)) (node (node (lf 945853788618670227) (lf 9150593961442522431532) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 104465954111648) (lf 1022407284762116108) (lf 104465954111648) (lf 104465954111648)) (node (lf 132506789404901) (lf 104463671459862) (lf 132506789404901) (lf 132506789404901)) (lf 3227973)) (node (node (lf 1843361) (lf 102259682132022) (lf 1843361) (lf 1843361)) (node (lf 100344827939109294114947140) (lf 1022425977802244128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 1044925280483246116) (lf 17114718439) (lf 17114718439)) (lf 3187075)) (node (node (lf 11745452195) (lf 8486511182484352008250) (lf 11745452195) (lf 11745452195)) (node (lf 135804250415303) (lf 5903633720499123699724) (lf 135804250415303) (lf 135804250415303)) (lf 8523800631) (lf 131950321729590)))) (node (node (node (node (lf 1138821) (lf 117656804573260) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 1144031961552699468) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564384921) (lf 1044912086343712780) (lf 14564384921) (lf 14564384921)) (lf 136905775325369)) (node (node (lf 42334217707533) (lf 1144052852743716988) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950563344404) (lf 9371981937213971415130) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 57731139018789) (lf 828759092217905172) (lf 57731139018789) (lf 57731139018789)) (lf 3195157)) (node (node (lf 5973155865) (lf 1144009971319881774) (lf 5973155865) (lf 5973155865)) (node (lf 12027736550504451858438) (lf 78071969841166) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811083) (lf 6789140497428692369440) (lf 811083) (lf 811083)) (lf 3359067)) (node (node (lf 8412490009117514285188) (lf 1008926169741606966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62127843418129) (lf 1022425978204897318) (lf 62127843418129) (lf 62127843418129)) (node (lf 16174948529) (lf 972874282441343024) (lf 16174948529) (lf 16174948529)) (lf 94566926090284))) (node (node (node (lf 303109) (lf 1117010363385823237) (lf 303109) (lf 303109)) (node (lf 97318524510351) (lf 1144039658134208588) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810525) (lf 8117243010447808053262) (lf 1810525) (lf 1810525)) (lf 2072827)) (node (node (lf 3288473615) (lf 1144008871808253996) (lf 3288473615) (lf 3288473615)) (node (lf 1531963) (lf 9298240000213807661152) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798918) (lf 855768601662275606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405)) (node (node (lf 981886983751221386) (lf 8486466139891008454702) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047159881) (lf 127558583386132) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 8117396142730743578656) (lf 1663147) (lf 1663147)) (lf 3539303)) (node (node (lf 2751782949) (lf 1135032458745249846) (lf 2751782949) (lf 2751782949)) (node (lf 1761491) (lf 1044959920468590648) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 936856487383924804) (lf 2056439) (lf 2056439)) (lf 95666437537838))) (node (node (node (lf 335897) (lf 1026943869269082208) (lf 335897) (lf 335897)) (node (lf 62125695672361) (lf 8412724221582542372950) (lf 62125695672361) (lf 62125695672361)) (node (lf 8523620439) (lf 7674638246268285353998) (lf 8523620439) (lf 8523620439)) (lf 1148555360443678910)) (node (node (lf 14027071633) (lf 8855401020266358947884) (lf 14027071633) (lf 14027071633)) (node (lf 12819325103) (lf 9298276032309361573990) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243913) (lf 855775198732140566) (lf 62129454243913) (lf 62129454243913)) (lf 3277113)) (node (node (lf 270351) (lf 8855464071760653877294) (lf 270351) (lf 270351)) (node (lf 1663115) (lf 124807321698330) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 855780697229885476) (lf 15906676909) (lf 15906676909)) (lf 3482023)) (node (node (lf 15637749925) (lf 8265105217603160948794) (lf 15637749925) (lf 15637749925)) (node (lf 134155184308434) (lf 1022425980218163268) (lf 134155184308434) (lf 134155184308434)) (lf 16712114405) (lf 1144009971924451374))) (node (node (node (lf 1646745) (lf 1144039658738401380) (lf 1646745) (lf 1646745)) (node (lf 450611) (lf 9298276023513268551766) (lf 450611) (lf 450611)) (node (lf 15101305041) (lf 828750296124751892) (lf 15101305041) (lf 15101305041)) (lf 3514795)) (node (node (lf 5838921751) (lf 8855464070661142249516) (lf 5838921751) (lf 5838921751)) (node (lf 13624713411) (lf 76972458213388) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803301) (lf 972859988790181910) (lf 136905372803301) (lf 136905372803301)) (lf 3211591)) (node (node (lf 11208532131) (lf 1116994970222805046) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114897932) (lf 1022408385884373028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 792724797909237798) (lf 17114718383) (lf 17114718383)) (lf 3416479)) (node (node (lf 6862972516324592599178) (lf 9371954898024021098554) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804116066455) (lf 855766401967898636) (lf 135804116066455) (lf 135804116066455)) (lf 16712130791) (lf 138546787041287)))) (node (node (node (node (lf 1204359) (lf 126452763508812) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 1080983764853276748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272217) (lf 720654007852498958) (lf 15101272217) (lf 15101272217)) (lf 136905641238745)) (node (node (lf 9887797121270329483268) (lf 8043564137036567134252) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437512781245968695318) (lf 9298276025712291807322) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 130307766132933) (lf 936849882931986452) (lf 130307766132933) (lf 130307766132933)) (lf 3162391)) (node (node (lf 12416458905) (lf 8264979110216524578862) (lf 12416458905) (lf 12416458905)) (node (lf 15503909063) (lf 1044959917650018318) (lf 15503909063) (lf 15503909063)) (node (lf 1958125) (lf 6494001599448057430048) (lf 1958125) (lf 1958125)) (lf 3318163)) (node (node (lf 1368103) (lf 1117012562409111606) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078755344) (lf 96763667513392) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 958515) (lf 104465953161272) (lf 958515) (lf 958515)) (lf 981879282806915079))) (node (node (node (lf 1613957) (lf 1144031962022789206) (lf 1613957) (lf 1613957)) (node (lf 96218744414351) (lf 1135039055815114828) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057741) (lf 7231817309306648477710) (lf 68725987057741) (lf 68725987057741)) (lf 2072701)) (node (node (lf 5435957261) (lf 8412553061706957799468) (lf 5435957261) (lf 5435957261)) (node (lf 94905178115550791936065562) (lf 9372081019704308629600) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135805324288199) (lf 6789122477532624715798) (lf 135805324288199) (lf 135805324288199)) (lf 3359023)) (node (node (lf 14832377997) (lf 8265123225404600696878) (lf 14832377997) (lf 14832377997)) (node (lf 15638012103) (lf 1022418280549646358) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 972865486348320800) (lf 8389533805) (lf 8389533805)) (lf 3309929)) (node (node (lf 3288670245) (lf 1144046255204073526) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 124807723647036) (lf 14698602707) (lf 14698602707)) (lf 2056419) (lf 981880382318559237))) (node (node (node (lf 1187975) (lf 1135030259721961477) (lf 1187975) (lf 1187975)) (node (lf 11216124826914660876304) (lf 9298167937122211463254) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 745559) (lf 1044913185855340558) (lf 745559) (lf 745559)) (lf 2089185)) (node (node (lf 1812111379) (lf 8265123224305089069100) (lf 1812111379) (lf 1812111379)) (node (lf 139650796044462) (lf 9372063014101892137072) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 855780696290361366) (lf 62129454227529) (lf 62129454227529)) (lf 3473723)) (node (node (lf 188431) (lf 8855473078959908634670) (lf 188431) (lf 188431)) (node (lf 44535388921869) (lf 1022407286104293408) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 7231952429390097743908) (lf 8523751535) (lf 8523751535)) (lf 3539315)) (node (node (lf 8560118009301034123428) (lf 9371909862027747311674) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1761367) (lf 1022435875957178438) (lf 1761367) (lf 1761367)) (lf 2007269) (lf 119852807667717))) (node (node (node (lf 1812045835) (lf 1144040758115811430) (lf 1812045835) (lf 1812045835)) (node (lf 12550824099) (lf 8486511200076538052698) (lf 12550824099) (lf 12550824099)) (node (lf 15101272225) (lf 990879885126008852) (lf 15101272225) (lf 15101272225)) (lf 3227913)) (node (node (lf 117657945956486) (lf 8855473077860397006892) (lf 117657945956486) (lf 117657945956486)) (node (lf 55530505183301) (lf 1022431474018287628) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803241) (lf 990896381693231126) (lf 136905372803241) (lf 136905372803241)) (lf 3342663)) (node (node (lf 12013854883) (lf 123151745384502) (lf 12013854883) (lf 12013854883)) (node (lf 14027382927) (lf 90166597746724) (lf 14027382927) (lf 14027382927)) (node (lf 62129454063665) (lf 8560118003799113007142) (lf 62129454063665) (lf 62129454063665)) (lf 3539325)) (node (node (lf 26941055082509) (lf 9298239979323086733370) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076770979996205891734) (lf 7231844329804901122060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781975) (lf 981886979388424197))))) (node (node (node (node (node (lf 548871) (lf 1080966174076698682) (lf 548871) (lf 548871)) (node (lf 90673421184014633310388236) (lf 981902372551442508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12691792317210438467608) (lf 7674584201973245181964) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 13872496543863466164280)) (node (node (lf 13624254603) (lf 1135039056419192944) (lf 13624254603) (lf 13624254603)) (node (lf 4094107685) (lf 8855464095949909688410) (lf 4094107685) (lf 4094107685)) (node (lf 811075) (lf 882795691481792532) (lf 811075) (lf 811075)) (lf 3244301)) (node (node (lf 3825410071) (lf 9372062976718496792620) (lf 3825410071) (lf 3825410071)) (node (lf 15369543875) (lf 1130488178395004942) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579047833768) (lf 792718200839471130) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342673)) (node (node (lf 6778363941) (lf 1008923970718318646) (lf 6778363941) (lf 6778363941)) (node (lf 1071971074081079438) (lf 1022435873675477028) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194289) (lf 828759092486406192) (lf 16175194289) (lf 16175194289)) (lf 3473791))) (node (node (node (lf 1335443) (lf 139646903238732) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1080987063388209228) (lf 1433647) (lf 1433647)) (node (lf 6107586635) (lf 6124994650483552600078) (lf 6107586635) (lf 6107586635)) (lf 16711884985)) (node (node (lf 3154255887) (lf 94563100704812) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 9298185957018279116896) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003074085041039229124) (lf 120952453562388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277089)) (node (node (lf 6107389979) (lf 963865983540887598) (lf 6107389979) (lf 6107389979)) (node (lf 5973286983) (lf 124806381305876) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 855780696961450016) (lf 1958115) (lf 1958115)) (lf 3457381)) (node (node (lf 88859811120682653817520134) (lf 1080987063388209206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174948497) (lf 1044959919931719728) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 8117540271112959230008) (lf 679987) (lf 679987)) (lf 1080958477495304236))) (node (node (node (lf 1171591) (lf 1026940568519524359) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651726) (lf 8265123247394833252438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16980353243) (lf 7674566188674247294990) (lf 16980353243) (lf 16980353243)) (lf 114852565098911132447113276)) (node (node (lf 10805715087) (lf 1008900880974053420) (lf 10805715087) (lf 10805715087)) (node (lf 1126004372998078618) (lf 9372026978707803340900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076843046387410583718) (lf 8117288050842128351254) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565)) (node (node (lf 14765211788) (lf 9298140893534214635566) (lf 14765211788) (lf 14765211788)) (node (lf 15638077641) (lf 1044959918186889238) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 7674728328156437577760) (lf 7315693613) (lf 7315693613)) (lf 3457387)) (node (node (lf 7046897705) (lf 981886979388571706) (lf 7046897705) (lf 7046897705)) (node (lf 14832836819) (lf 118753900298300) (lf 14832836819) (lf 14832836819)) (lf 2007157) (lf 1035923580733145134))) (node (node (node (lf 1253509) (lf 1035953267681312868) (lf 1253509) (lf 1253509)) (node (lf 11879686313) (lf 9371972927815693402198) (lf 11879686313) (lf 11879686313)) (node (lf 6510288929) (lf 720658405899026452) (lf 6510288929) (lf 6510288929)) (lf 2040049)) (node (node (lf 14161207443) (lf 9298140892434703007788) (lf 14161207443) (lf 14161207443)) (node (lf 1515697) (lf 1022399588180606988) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 8560081966206000955414) (lf 66528037642281) (lf 66528037642281)) (lf 3424579)) (node (node (lf 15100813465) (lf 9298276001523035996206) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 124805307662368) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 882795691481989156) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 11745468587) (lf 9298140900131284402234) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 8559928838321111941132) (lf 48934106488855) (lf 48934106488855)) (lf 8121147447) (lf 125353251864630)))) (node (node (node (node (lf 286739) (lf 1144016568860000314) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1080981565829988428) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272279) (lf 7231952416195958210572) (lf 15101272279) (lf 15101272279)) (lf 16712130745)) (node (node (lf 11476885643) (lf 1144050653250650117) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950966112292) (lf 8855473103149164445786) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1859779) (lf 91263491948564) (lf 1859779) (lf 1859779)) (lf 3162383)) (node (node (lf 5972893717) (lf 1008901980485500974) (lf 5972893717) (lf 5972893717)) (node (lf 12027664485213765386246) (lf 1022408384407977998) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 892971) (lf 882809990904578074) (lf 892971) (lf 892971)) (lf 3277145)) (node (node (lf 125905692565667) (lf 1117010363385823286) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 91266109374502) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 882802288551755824) (lf 16175145169) (lf 16175145169)) (lf 783720902088310828))) (node (node (node (lf 1089541) (lf 1008923973201428566) (lf 1089541) (lf 1089541)) (node (lf 11142328842871013457934) (lf 1035953265466703948) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1126020867820175514) (lf 855766402102116366) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1040507)) (node (node (lf 1187857) (lf 1026915279751790636) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 9298194964217533874272) (lf 16711622825) (lf 16711622825)) (node (lf 9003074083391570215076) (lf 6051225692985136201750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407)) (node (node (lf 12550627467) (lf 1144009971320061998) (lf 12550627467) (lf 12550627467)) (node (lf 7047028805) (lf 124807723646996) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 828750296393383968) (lf 1859787) (lf 1859787)) (lf 3408231)) (node (node (lf 1035923583082487942) (lf 1035953265466703926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839151171) (lf 1022425979412856888) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 972891874627551292) (lf 2007267) (lf 2007267)) (lf 1144008871808172037))) (node (node (node (lf 204817) (lf 1135026961791287386) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 9150566962934502342742) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510305367) (lf 855775198195269646) (lf 6510305367) (lf 6510305367)) (lf 17114783983)) (node (node (lf 11879456909) (lf 8043744281021662281772) (lf 11879456909) (lf 11879456909)) (node (lf 8389107771) (lf 9150666050922397696102) (lf 8389107771) (lf 8389107771)) (node (lf 66527500755045) (lf 855774099220496406) (lf 66527500755045) (lf 66527500755045)) (lf 3424567)) (node (node (lf 270363) (lf 9150593962542034059310) (lf 270363) (lf 270363)) (node (lf 6107537483) (lf 1022418280818081818) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 747687702123823140) (lf 16175177957) (lf 16175177957)) (lf 3408241)) (node (node (lf 15637749927) (lf 1135009369000869946) (lf 15637749927) (lf 15637749927)) (node (lf 16443449541) (lf 124808529952848) (lf 16443449541) (lf 16443449541)) (lf 8389566565) (lf 1144009971319816197))) (node (node (node (lf 1384593) (lf 1144039658134208517) (lf 1384593) (lf 1384593)) (node (lf 16174686353) (lf 9150666042126304673878) (lf 16174686353) (lf 16174686353)) (node (lf 53332287299617) (lf 104463671148564) (lf 53332287299617) (lf 53332287299617)) (lf 3162371)) (node (node (lf 1243006692703223812) (lf 9298167914032467279916) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4765294659) (lf 1022408384273760268) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 882787994900594710) (lf 136904835916005) (lf 136904835916005)) (lf 3260741)) (node (node (lf 1335331) (lf 981886979388424246) (lf 1335331) (lf 1335331)) (node (lf 100344237589254090412032012) (lf 1022431475360464928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958119) (lf 936853187104210980) (lf 1958119) (lf 1958119)) (lf 3219847)) (node (node (lf 12550791339) (lf 8855446063959214129210) (lf 12550791339) (lf 12550791339)) (node (lf 119311441649815) (lf 6493929530858903093260) (lf 119311441649815) (lf 119311441649815)) (lf 7986798647) (lf 136348368306230)))) (node (node (node (node (lf 1204357) (lf 119855693643852) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 1008926169741606988) (lf 130304007577741) (lf 130304007577741)) (node (lf 136903762043081) (lf 8560262104693537964044) (lf 136903762043081) (lf 136903762043081)) (lf 16712114409)) (node (node (lf 9887652990688889487364) (lf 1144052852877934716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772796967) (lf 9150666044325327929434) (lf 31339772796967) (lf 31339772796967)) (node (lf 107598678076773038304280644) (lf 96761050169364) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077)) (node (node (lf 10805780631) (lf 837765193303277614) (lf 10805780631) (lf 10805780631)) (node (lf 14430052551) (lf 1022425976594284558) (lf 14430052551) (lf 14430052551)) (node (lf 811051) (lf 855774099891585056) (lf 811051) (lf 811051)) (lf 3440987)) (node (node (lf 1026913085091496068) (lf 1026940568519524406) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192721) (lf 1022431475763118118) (lf 62128917192721) (lf 62128917192721)) (node (lf 8892402629997261095088) (lf 990888681219260464) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 963864887183458348))) (node (node (node (lf 565253) (lf 1117010364258517078) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 1117019159478976588) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332555817037) (lf 5903651735997144842254) (lf 53332555817037) (lf 53332555817037)) (lf 2089211)) (node (node (lf 5435957263) (lf 7896044227642150830124) (lf 5435957263) (lf 5435957263)) (node (lf 11585104750433446281258) (lf 9372026976508780085344) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 108203214782563847118798886) (lf 7231817313704694988822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440941)) (node (node (lf 10805797005) (lf 9150548926545760272430) (lf 10805797005) (lf 10805797005)) (node (lf 13490512069) (lf 1022401787874983958) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 8560118000500578123808) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178857)) (node (node (lf 3288670247) (lf 1144039658134208566) (lf 3288670247) (lf 3288670247)) (node (lf 1794259) (lf 12751495228) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 1044949475510779984) (lf 2023651) (lf 2023651)) (lf 837765197128482862))) (node (node (node (lf 598041) (lf 1080987064797626464) (lf 598041) (lf 598041)) (node (lf 62125695672337) (lf 8486511197877514797142) (lf 62125695672337) (lf 62125695672337)) (node (lf 794711) (lf 855785093800067086) (lf 794711) (lf 794711)) (lf 2089213)) (node (node (lf 14027202705) (lf 9150548925446248644652) (lf 14027202705) (lf 14027202705)) (node (lf 17114325179) (lf 9372063008604333998182) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243881) (lf 7305658333195195957270) (lf 62129454243881) (lf 62129454243881)) (lf 3359035)) (node (node (lf 1812127759) (lf 9150611976940543574062) (lf 1812127759) (lf 1812127759)) (node (lf 14698504387) (lf 1022431474957811738) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 8560081973902582349860) (lf 16980484269) (lf 16980484269)) (lf 3359091)) (node (node (lf 12416589993) (lf 8855401027962940342330) (lf 12416589993) (lf 12416589993)) (node (lf 134154915823812) (lf 1022431477776384068) (lf 134154915823812) (lf 134154915823812)) (lf 2040053) (lf 102263507337270))) (node (node (node (lf 1646761) (lf 1080990363332509798) (lf 1646761) (lf 1646761)) (node (lf 483379) (lf 9372062999808240975958) (lf 483379) (lf 483379)) (node (lf 15101304993) (lf 104464342319124) (lf 15101304993) (lf 15101304993)) (lf 3383707)) (node (node (lf 84023517546404981246148614) (lf 9150611975841031946284) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13624729795) (lf 124803965485068) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 1044917583901851670) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)) (node (node (lf 11476967587) (lf 1144016568389681206) (lf 11476967587) (lf 11476967587)) (node (lf 14027415751) (lf 792723701014855716) (lf 14027415751) (lf 14027415751)) (node (lf 1958063) (lf 8560081975002093977638) (lf 1958063) (lf 1958063)) (lf 3441021)) (node (node (lf 1417261) (lf 9371972912422530613306) (lf 1417261) (lf 1417261)) (node (lf 1108004270019068102) (lf 855768600991186956) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16712130775) (lf 139646903238710)))) (node (node (node (node (lf 1335431) (lf 131950321729612) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 1117012562409111628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711885001) (lf 104463134261262) (lf 16711885001) (lf 16711885001)) (lf 136905641238713)) (node (node (lf 11610988683) (lf 8412499018511429255212) (lf 11610988683) (lf 11610988683)) (node (lf 11437512780695877238806) (lf 9372063002007264231514) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134705812644037) (lf 990893079265738772) (lf 134705812644037) (lf 134705812644037)) (lf 3277079)) (node (node (lf 14563942553) (lf 8855274920576303972398) (lf 14563942553) (lf 14563942553)) (node (lf 8486466154191170060422) (lf 124804904730644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 6789149504627947126816) (lf 1941731) (lf 1941731)) (lf 3514795)) (node (node (lf 30239724216359) (lf 1135026961187029046) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716473473078722576) (lf 124806381404208) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974947) (lf 936849882932019256) (lf 974947) (lf 974947)) (lf 1008900883457245228))) (node (node (node (lf 122887) (lf 1008926172224684122) (lf 122887) (lf 122887)) (node (lf 105015105872015) (lf 1144046255204073548) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101305051) (lf 6493974567954688507918) (lf 15101305051) (lf 15101305051)) (lf 14020088513050675347548)) (node (node (lf 3288604689) (lf 9150422824656682041388) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 9150621013826612281444) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805324288167) (lf 720658407778156566) (lf 135805324288167) (lf 135805324288167)) (lf 3440943)) (node (node (lf 10738679948) (lf 8412697177994545545262) (lf 10738679948) (lf 10738679948)) (node (lf 14027399365) (lf 82470016352278) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 1044923081459990560) (lf 7584194637) (lf 7584194637)) (lf 3342697)) (node (node (lf 3825541157) (lf 1135043453861691446) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 108858295500860) (lf 14430134467) (lf 14430134467)) (lf 1859795) (lf 981880385204600878))) (node (node (node (lf 1253511) (lf 1135030260326170720) (lf 1253511) (lf 1253511)) (node (lf 11879702701) (lf 9371954913417183887446) (lf 11879702701) (lf 11879702701)) (node (lf 1040475) (lf 990896381156360206) (lf 1040475) (lf 1040475)) (lf 2072825)) (node (node (lf 5570207763) (lf 8412697176895033917484) (lf 5570207763) (lf 5570207763)) (node (lf 12819308705) (lf 9372081028500401651824) (lf 12819308705) (lf 12819308705)) (node (lf 62129454227497) (lf 7231916392896497319958) (lf 62129454227497) (lf 62129454227497)) (lf 3506491)) (node (node (lf 1318945) (lf 9150620984139798331438) (lf 1318945) (lf 1318945)) (node (lf 51132458688581) (lf 1022408385615937568) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 7674674287159932289060) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 1400875) (lf 8265123232001670463546) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 1044959921408114758) (lf 48934106587207) (lf 48934106587207)) (lf 2023543) (lf 119855693643830))) (node (node (node (lf 1812062219) (lf 1144040757645852679) (lf 1812062219) (lf 1812062219)) (node (lf 12550824083) (lf 8855446081551400173658) (lf 12550824083) (lf 12550824083)) (node (lf 15101206689) (lf 1044923081459761172) (lf 15101206689) (lf 15101206689)) (lf 3260681)) (node (node (lf 117657878806662) (lf 9150620983040286703660) (lf 117657878806662) (lf 117657878806662)) (node (lf 11953832472922519257092) (lf 1022435872064864268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150666052579048063176) (lf 1044939577221775382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440973)) (node (node (lf 12013887651) (lf 136347495530550) (lf 12013887651) (lf 12013887651)) (node (lf 13624729743) (lf 124805576097828) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992464) (lf 104464745201702) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359103)) (node (node (lf 33538393350157) (lf 9372026955618059157562) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108004270018969750) (lf 7674566187574735667212) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2039929) (lf 981886979388424199))))) (node (node (node (node (node (lf 155659) (lf 1116994971095728186) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 1008923970718318668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12691900403601495359512) (lf 6789194529629104635916) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466033208)) (node (node (lf 10403045515) (lf 1144046255673950320) (lf 10403045515) (lf 10403045515)) (node (lf 4094107669) (lf 9150612001129799385178) (lf 4094107669) (lf 4094107669)) (node (lf 811043) (lf 936838887815544852) (lf 811043) (lf 811043)) (lf 3260685)) (node (node (lf 5972893719) (lf 9372080991117006307372) (lf 5972893719) (lf 5972893719)) (node (lf 15369576645) (lf 1022405085873045518) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052578913616040) (lf 855780696558796826) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178841)) (node (node (lf 88255274378863047984037892) (lf 1026938369496236086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130855844003982) (lf 1044959919126413348) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175177961) (lf 7231952435987167510576) (lf 16175177961) (lf 16175177961)) (lf 3506559))) (node (node (node (lf 1597587) (lf 139647037456460) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 1117015860944044108) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584816600607743361050) (lf 6493929531958414721038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136904835801273)) (node (node (lf 9961448974183116652550) (lf 963864884029079596) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8120639529) (lf 9371972933313251541088) (lf 8120639529) (lf 8120639529)) (node (lf 9003074085041039229092) (lf 127550328635412) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941)) (node (node (lf 10404369013426299748362) (lf 981880382318805038) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 7047028807) (lf 124806918242324) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 7674638256163890004000) (lf 2056431) (lf 2056431)) (lf 3506533)) (node (node (lf 783718705347707014) (lf 1117015860944044086) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1080987069898621072) (lf 101161714024504) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111830139851395718072385586) (lf 118760007204924) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1080958476085460999))) (node (node (node (lf 1237127) (lf 1035947769988956250) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715618958) (lf 8412697199984778100822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16980386013) (lf 8117288046444081840142) (lf 16980386013) (lf 16980386013)) (lf 1139548161054703836)) (node (node (lf 11879456911) (lf 1026915279751970860) (lf 11879456911) (lf 11879456911)) (node (lf 1126004372998013082) (lf 9298276031209849946212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870067985174806694) (lf 8560009908611962896406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869)) (node (node (lf 14765260940) (lf 9371927869829187059758) (lf 14765260940) (lf 14765260940)) (node (lf 15638143177) (lf 1022405086678351898) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 8560172043696106668064) (lf 8389501005) (lf 8389501005)) (lf 3539307)) (node (node (lf 11342766245) (lf 1008908577555447866) (lf 11342766245) (lf 11342766245)) (node (lf 14564352197) (lf 127550328954940) (lf 14564352197) (lf 14564352197)) (lf 8389599349) (lf 1080959577006932014))) (node (node (node (lf 1384581) (lf 1080989263820882020) (lf 1384581) (lf 1384581)) (node (lf 11879686289) (lf 8855473100950141190230) (lf 11879686289) (lf 11879686289)) (node (lf 6510223393) (lf 738672804676943892) (lf 6510223393) (lf 6510223393)) (lf 2040033)) (node (node (lf 12013756563) (lf 9371927868729675431980) (lf 12013756563) (lf 12013756563)) (node (lf 1515681) (lf 1022401787203895308) (lf 1515681) (lf 1515681)) (node (lf 108807456308923179341512744) (lf 828744798835245078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 1319057) (lf 9372062977818008420398) (lf 1319057) (lf 1319057)) (node (lf 51132727140365) (lf 124807321747488) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974511) (lf 936838887815741476) (lf 1974511) (lf 1974511)) (lf 3473785)) (node (node (lf 11611234467) (lf 9371927876426256826426) (lf 11611234467) (lf 11611234467)) (node (lf 47834326425623) (lf 720652908340871180) (lf 47834326425623) (lf 47834326425623)) (lf 8523800679) (lf 125351036895239)))) (node (node (node (node (lf 548883) (lf 1144016568389681159) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1117010363385823308) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564384969) (lf 104463000371212) (lf 14564384969) (lf 14564384969)) (lf 136905775456473)) (node (node (lf 13624369291) (lf 1144050653720461432) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966112276) (lf 9150621008329054142554) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1859747) (lf 104464745021460) (lf 1859747) (lf 1859747)) (lf 3244303)) (node (node (lf 3825475609) (lf 1116988373153005614) (lf 3825475609) (lf 3825475609)) (node (lf 12027736542807803314182) (lf 1022413881966198798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909411) (lf 936853186433122330) (lf 909411) (lf 909411)) (lf 3293529)) (node (node (lf 125905692598437) (lf 1135024762163740726) (lf 125905692598437) (lf 125905692598437)) (node (lf 62127843418185) (lf 124805710315558) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145137) (lf 891809487940714544) (lf 16175145137) (lf 16175145137)) (lf 94566925910060))) (node (node (node (lf 106501) (lf 1026938371710943318) (lf 106501) (lf 106501)) (node (lf 11142328842871013425166) (lf 1080989262411497548) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 9224362949183415074970) (lf 7305586271203111387150) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1007707)) (node (node (lf 1140973581) (lf 1116987273641377836) (lf 1140973581) (lf 1140973581)) (node (lf 16711622809) (lf 9371981940512506298464) (lf 16711622809) (lf 16711622809)) (node (lf 1892455) (lf 6493947550754970746902) (lf 1892455) (lf 1892455)) (lf 3309863)) (node (node (lf 14698111115) (lf 8043744282121173909550) (lf 14698111115) (lf 14698111115)) (node (lf 5973352521) (lf 124808529051668) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 855785095008026656) (lf 1859755) (lf 1859755)) (lf 3424615)) (node (node (lf 1035923583015338118) (lf 1080989262411497526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107586627) (lf 1022431476971077688) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 1044949469739221052) (lf 2007251) (lf 2007251)) (lf 1144008872278605868))) (node (node (node (lf 335889) (lf 1144034161046044762) (lf 335889) (lf 335889)) (node (lf 62125695688745) (lf 9298140915524447191126) (lf 62125695688745) (lf 62125695688745)) (node (lf 8523620443) (lf 792711603769704462) (lf 8523620443) (lf 8523620443)) (lf 17114783935)) (node (node (lf 14026940557) (lf 8412679162496524402732) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860077) (lf 9298240003512342544486) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273498697) (lf 8560027923010472411158) (lf 57731273498697) (lf 57731273498697)) (lf 3473719)) (node (node (lf 2214780943) (lf 9371954891426951331886) (lf 2214780943) (lf 2214780943)) (node (lf 1663171) (lf 84669039607834) (lf 1663171) (lf 1663171)) (node (lf 16175177901) (lf 6789194542823244169252) (lf 16175177901) (lf 16175177901)) (lf 3441009)) (node (node (lf 11879653541) (lf 1144016568389828666) (lf 11879653541) (lf 11879653541)) (node (lf 1098999269854691524) (lf 124809066823768) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1024117) (lf 1144009971790233646))) (node (node (node (lf 1646737) (lf 1144039658604183652) (lf 1646737) (lf 1646737)) (node (lf 8855234388183685070992) (lf 9298239994716249522262) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709890961617) (lf 720660604922314772) (lf 123709890961617) (lf 123709890961617)) (lf 3260675)) (node (node (lf 1237015) (lf 9371954890327439704108) (lf 1237015) (lf 1237015)) (node (lf 97322144410151951708749891) (lf 1022413881831981068) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608659625) (lf 891795194289553430) (lf 128108608659625) (lf 128108608659625)) (lf 3342661)) (node (node (lf 2617548835) (lf 1008908577555300406) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947084) (lf 1022435873407041568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 1044939578161299492) (lf 16040911023) (lf 16040911023)) (lf 3375485)) (node (node (lf 12550758563) (lf 9150593969139103825978) (lf 12550758563) (lf 12550758563)) (node (lf 135804250415255) (lf 6789077436038792790028) (lf 135804250415255) (lf 135804250415255)) (lf 7986667575) (lf 138546787041285)))) (node (node (node (node (lf 1335429) (lf 123154228576332) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1026940568519524428) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762043033) (lf 675618010907705358) (lf 136903762043033) (lf 136903762043033)) (lf 16712114393)) (node (node (lf 9887797105876965343236) (lf 783720896786710572) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 9298239996915272777818) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598678076773038304280612) (lf 990888681219162132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293461)) (node (node (lf 12416393367) (lf 7896044228741662457902) (lf 12416393367) (lf 12416393367)) (node (lf 14430036163) (lf 1022431474152505358) (lf 14430036163) (lf 14430036163)) (node (lf 614443) (lf 7231862355198526914592) (lf 614443) (lf 614443)) (lf 3490139)) (node (node (lf 1026915284114751620) (lf 1035947767908483126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396716473473078755400) (lf 1044959919260631078) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 974965) (lf 1044931877553012784) (lf 974965) (lf 974965)) (lf 981879282806915077))) (node (node (node (lf 1155205) (lf 1117010363385823239) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 1135033558256894028) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725987057755) (lf 6493947546356924235790) (lf 68725987057755) (lf 68725987057755)) (lf 2056411)) (node (node (lf 2214731789) (lf 8043618180232095678508) (lf 2214731789) (lf 2214731789)) (node (lf 11585104750433446281242) (lf 9298276029010826690656) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 108203214782563297027211302) (lf 7674539171474529533974) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325)) (node (node (lf 14832378011) (lf 9298122879135705120814) (lf 14832378011) (lf 14832378011)) (node (lf 14027399367) (lf 1022405086409916438) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 104464342548512) (lf 1941613) (lf 1941613)) (lf 3211625)) (node (node (lf 3825541159) (lf 1144040757645852726) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 15235268668) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 8560181070686570725444) (lf 2023635) (lf 2023635)) (lf 95666437718062))) (node (node (node (lf 598057) (lf 1117015861816655968) (lf 598057) (lf 598057)) (node (lf 11215841098488869093392) (lf 8855446079352376918102) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1040481) (lf 104463134588942) (lf 1040481) (lf 1040481)) (lf 2089209)) (node (node (lf 1204243) (lf 9298122878036193493036) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 9372081023002843512934) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 6789194535126662774806) (lf 66527500755017) (lf 66527500755017)) (lf 3391803)) (node (node (lf 221207) (lf 9298185929530488422446) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 1022435873004388378) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399366828) (lf 828752495416639524) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3391859)) (node (node (lf 15637815465) (lf 9150548933142830039098) (lf 15637815465) (lf 15637815465)) (node (lf 134155184259268) (lf 1044959921273897028) (lf 134155184259268) (lf 134155184259268)) (lf 16980549861) (lf 8926101558))) (node (node (node (lf 7379454317793767374980) (lf 1135033558861054054) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 417811) (lf 9372081014206750490710) (lf 417811) (lf 417811)) (node (lf 15101272273) (lf 882793492458504212) (lf 15101272273) (lf 15101272273)) (lf 3178761)) (node (node (lf 83573018345606) (lf 9298185928430976794668) (lf 83573018345606) (lf 83573018345606)) (node (lf 8338874188302428700867) (lf 124807321583628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835899561) (lf 882809990636142614) (lf 136904835899561) (lf 136904835899561)) (lf 3260743)) (node (node (lf 12013838499) (lf 117653516156982) (lf 12013838499) (lf 12013838499)) (node (lf 14027415695) (lf 1022413883442593828) (lf 14027415695) (lf 14027415695)) (node (lf 1974385) (lf 828753594928267302) (lf 1974385) (lf 1974385)) (lf 3473789)) (node (node (lf 24741897609229) (lf 9371981919621785370682) (lf 24741897609229) (lf 24741897609229)) (node (lf 972895731106496662) (lf 6051252709085342334988) (lf 972895731106496662) (lf 972895731106496662)) (lf 17114783975) (lf 139647037456438)))) (node (node (node (node (lf 1204363) (lf 136348368306252) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 1135026961187029068) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9150593986187843141784) (lf 990869989521260558) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905641107641)) (node (node (lf 11611021453) (lf 9150368781461153497132) (lf 11611021453) (lf 11611021453)) (node (lf 1515577) (lf 9372081016405773746266) (lf 1515577) (lf 1515577)) (node (lf 134705812644005) (lf 1044936275599491092) (lf 134705812644005) (lf 134705812644005)) (lf 3162395)) (node (node (lf 14564139161) (lf 9150422825756193669166) (lf 14564139161) (lf 14564139161)) (node (lf 1646665) (lf 124805307432980) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 8560036935707285307424) (lf 2056429) (lf 2056429)) (lf 3375461)) (node (node (lf 56628540203047) (lf 1144034160575987766) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206729) (lf 138000520937520) (lf 15101206729) (lf 15101206729)) (node (lf 974899) (lf 990893079265771576) (lf 974899) (lf 974899)) (lf 1026915281966759980))) (node (node (node (lf 188423) (lf 1008926172358901850) (lf 188423) (lf 188423)) (node (lf 7010555477762724118670) (lf 1135043453861691468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101305051) (lf 6789122473134578204686) (lf 15101305051) (lf 15101305051)) (lf 14020088513050675347516)) (node (node (lf 5436088337) (lf 9371783753541599313964) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 9298194966416557129828) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608413863) (lf 855771900197208086) (lf 128108608413863) (lf 128108608413863)) (lf 3457327)) (node (node (lf 120957017735308) (lf 8486484154289517969454) (lf 120957017735308) (lf 120957017735308)) (node (lf 14564270277) (lf 124804636573718) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 936853186835775520) (lf 7584194605) (lf 7584194605)) (lf 3359083)) (node (node (lf 7046766629) (lf 1144050653250650166) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 124807857881148) (lf 14430134419) (lf 14430134419)) (lf 1859763) (lf 981880382318559239))) (node (node (node (lf 1384583) (lf 1144037459580928096) (lf 1384583) (lf 1384583)) (node (lf 132503030849709) (lf 8486529212276024311894) (lf 132503030849709) (lf 132503030849709)) (node (lf 1040471) (lf 8560172033800502018062) (lf 1040471) (lf 1040471)) (lf 16980517089)) (node (node (lf 5570224147) (lf 8486484153190006341676) (lf 5570224147) (lf 5570224147)) (node (lf 1564857) (lf 9372081032898448162936) (lf 1564857) (lf 1564857)) (node (lf 66527500738633) (lf 7305703369191469744150) (lf 66527500738633) (lf 66527500738633)) (lf 3522875)) (node (node (lf 6509830169) (lf 9371981913024715604014) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 1022413883174158368) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 8117396144929766834212) (lf 8523735143) (lf 8523735143)) (lf 3375481)) (node (node (lf 3154485291) (lf 8486484160886587736122) (lf 3154485291) (lf 3154485291)) (node (lf 48934106587159) (lf 1022435876628267088) (lf 48934106587159) (lf 48934106587159)) (lf 8523817079) (lf 119852807667719))) (node (node (node (lf 9597722763) (lf 1144040758250029158) (lf 9597722763) (lf 9597722763)) (node (lf 102266595197074) (lf 9150593986731289870426) (lf 102266595197074) (lf 102266595197074)) (node (lf 1013430876934635680) (lf 792723697592205332) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293449)) (node (node (lf 1253401) (lf 9371981911925203976236) (lf 1253401) (lf 1253401)) (node (lf 11953940559313576148996) (lf 1044959917515800588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579048063144) (lf 6493974574551758274586) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457357)) (node (node (lf 1351717) (lf 138546787221558) (lf 1351717) (lf 1351717)) (node (lf 16040648847) (lf 124807321780260) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992432) (lf 990883183661121574) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3383707)) (node (node (lf 33538124849165) (lf 9298276008120105762874) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108003719927611542) (lf 8560009903114404757516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 66528440295481) (lf 1008908577555300357))))))
set_option maxRecDepth 524288 in
private def p23321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b163b286c48ddf1d9439146e18dc21bba38dc6e10e791c4637087108e0b1b8438246fb8dc21bea374c71b0e751b0e38d86c28d5f1c6c35746ab8e361aaa372c76d0dd1022e3b5808a8d5b1dac35645a78eb6169a340c7550b4d14663a385188cff1d0c28c42ef8dca0bba02cc68100b119e633f80588cef19e402c466f8cee0162008c66f00210ad631882b4857b18c415e42b78c620ada15dc631057518f6315863c8c8b18ac32246438c56190a6e0c62b1b81109e3178426892f120424b4499890212626dec0471cc51b4e02486d28c6718cc6de4e238912388a70dc1e91c3538ce0238e329bf318dc6fc41a78092069a0d4c049035106ae02481aa835f01240d7431d80960c72329c6350ca506b602481ac832700e40c9442d8c6e10b2215c637085510c631b8430885318dc21444ff8c6e13fa17bc48d05ed131e24584c681f3011c07c40fd808e03f207dc04701f502ae02280aa814300dc05040f7808e03da253c489094d12ae24484aa898b122c26244c38916130a260c48b0981064601c8190833300e40cc4195807206520cbc039032d0c2601d8308858b18e416242c78c720b1a164c639059137563158dd48953122425444ad891212b2323c6330c8d38863158e8e803b00e400e44a58a9a129212fc54f04bd10be31b842e9a930124710466d80763522045c66d002102260558089011614d274ec3bd077e00aa74dcd731b0a0a5c66c4e99828e050404080a09d2f157c25a4e958a8a06141014e9388ae3a4622e8a809d1f18bc3168a9e9d1b012c1fb401d80be00740ca46758c5619d2745c4830ac217b47454e8983c63a22745c19f09693a262b1859f8c56167a6ffc03b1bfd3a1e0cf8d7c9d0b17342a0863f8c5618fa6a6c2d1030a067c6a644f1891613c2741c26903d20872366c0f30eca1b3414d4e779aae332c14b8d4c8d6f1d4c35b4dff88320f426e8c03916562df41448ba88c8318ac32046d583c63742278c4f10be639da2cfc63f1bfe167a33ac6750da93a0631881e3056939fe134822284bf00dc01c825f03ca087273ec6bf0db539ee0c28b7c9cf306cc5cb4e679cce016273bc565098513ce1da844307ad129624485d309e61292392c7530e4939d62af84b28cf71d7433d80589ce71c8c3b287749ce3045c03b469b8ed61a6a3abc7730eae169a33ec67d00b139be38486938eda1a4a736c439145539ae16688be9cd30cac2054e678d0619e2385c70b0eba399635181629cc7046407b4e618eca1b3272fc5d10eb31d943ac85a69cbb1d74385468d8ed61a3272dc7310db51a0e3b686829cb3047406880769caf011402583849cab034c03b467d8cfa03b43a486949bfb01646fe870c8d1f1a3c353c75d0d4d21ce437887300ed394e06480769ca3047c03b4e4f84da09ac03b4e4d8ad209121ecc633089636f21e8c3d10b5e0f62725c6370ae20d4432985b7085113fe1da84fe9c93035403b46df8dc61b7a702c25d04811df636787318ea61cc2325c6311c09167e3be86d50c5a192c2cf82b49c8f37943b74e45826238da721c1311b8d10be29685bd085d39061a885349c7f15d429a4e3d82d610cc0a04e3b868201da70fc4431b7318e46dc82c91b7609ec13e8e1e8d3f1dac34f4e399bfa01626dcc6390a6607bc0f88db89c3b074c28247458e8a14623b8c6390b8209ec13e8e1d086119c633887708ceb19d43b7863e9c6f18e40f682d3058d0b0e31c81ed05b215cc16185b90ca538d620083d28e271dfc3894e3381c203f2669c29f04960baa1dbc3b7077200aa1fec0f3033e334a1fbc3fd0b6e0fda718c5631c5f18b42f5864a9c5b159c29a435386a60d3c0154e2b8c5a18f47058e298c5a179c2af864a896f120c25b4e27891615b418d85fb098d3896206847e9c4707340e384a69c43122c24781a88e7f19d439f85188e2f14643b7877f0e7d19ce33987168837106c03b4e1f86ae38761aa802a9c37155410d4e198e5e1e0a70bc48d091e00aa37fc7530dfd38562bf8e138ee21dcc3a64e119b7e1d2a35dc53f1c1215fc35d877f0e95383e2ad8e0d8c5a192a6fac4890aa637d2705cdff0ef91cbe3b2872e9c13077c126822a8e831d0428c4e07871a1602702c2790569380e0f18279057938063898dff8efe1dba35fc7530d7d1b4e0d3856f03550aae15580590da637f63a4867c9bf700e40e38173032937e61dd842a9bef16e42e083f49a97352c69081c51a55352e0e081c31a693526244848d0611351e0e481c7043535166a28d470652352a6a1cd431a920c846a34d43864e0cb46a14d4586620cb46a24df58c7207a429a4df3838606fc6884df18092072c03b4def8b1a0e9a6f6c04b067601da6f5c1c7009205cc0d546f18ed61bc2156c2ad055e01da6f4c34500ed379e1da843d1bb318dc6ec4de58efe1b526f1c62d04f217ac15e8dd30c95371e31c8dc69b9b12042e885451b99378624484a49bbf048c0a04ddd824a0af26edc637077637661a884289baf18dc1dd8351086137562e7854905a218fa6e9c7810daf1dcc36b4dd184ea0ad26e7c6330896191a6e6c1850931372e22b8ad09b9318e41614dc783d20b1a6e2c2a30c0d370e316856303be192c28c87810e831dcc3a04dc18b8e151c31f4dbf8efe1df26dec5d90c8d36ee21785c1059136e621783c1078600aa27fc441085113f627e807509fd) (q (ReplayFast.packedGroup 6 0x18642e14fd98b260baa7ebc0c51d411dc62e087709fab045407c4e019c02109a7e9c63d1d3e180a340c2730bde1a027e8c4b30c060c2c20083f49f9f0c6c78c8fbf07fe131c6de81cd1f9b00940d34fcb86160e341c04fc9822e03ea7e3c71d0edd3f163bb873b0af93f0e03580f68ee310c41ab87709f830eec1fa4fbf863617ec1fa4e658cf639927dec553043d3eee26c86029f7311043194fb78f061c8c30142578172095c04a86830d813ed67ce86029f67383428882b49f631814393c7230e9d1c0679a8e0c892b12541b587010e4d3ebe13986809f5b0d041844f1b8dfe1adc1b58f1b04053eae0f082b49f53092c2bf4fa782e6069a6e5c55b0bbe13646e58e0c9f333e643c24fa589420f527d1c7210e9936b66d687829f43136424b8f9d0c093e7e26c84949f3b1c843b04f9b899612527ccc73b0afd3e5e2db86289f2b173c166863e9b9738442be4aa99b962aa2399c7330da20a727c9c3a701920e2a7c8c0e301ca183e30d860f0b853e3e07280e30b851b8e05a80970d0a1b8c1864f8d84f607bc1644f8b86420bb40768f6f05f93e260108029061202842ed8f87831a3e162a984a69f07045c0e582b08d6312c40d183130df61ac27c0c02f017619ba1bbc34106ee3d7c29a43eb89760fac18e4f55816e00bc01f80d90cf91c2e0ec8589823e3d522c1c345074e16242c1853487131c2c202418383060bfa1c1c38307113dfe2b586528d170bf4370868a9efb14147bdc071083d3de61e285c29eef03541d34f7580d6107a7b9cf6f01d93dc62d485b707a53dbe37086989edb047420f4e158a7638527b5c3270cf53da629085330435189e0ec83470c4e141a7b3c10d01b20f9407a4f65883e17542f985c29ec70f1c1e685c29ec311dc1d34f5f89360c227a1c0c31e853d7625083089eb7039c2e14f5981b203b27abc17703293c9624f8194801b1284283400980aa0144004800d1e493d5631382b09e4b025479280ec9ea7036c0764f5181ca03f2355c69301d9127624e83088d2f1aac34b4f4f852e05bc0d24f4d8142154c29a820f094d3d2e03c80a68b4716742d18f499c1a374e6e982b49e8f073c0ca4e159c2a18f2796c3531e593d1625785029c7700ec71d4f4380fe02827a0c3bb07f136b639186049a7736b42338d3a9e7f39cc24a4f3d816602c4693439b817e02d461e4397872e01441cd4f3b865e2f8279cc5e71c5238643a24f3783c608b23adc3350eb53cd639187829e6708440c94f3196660a2c5c34f2f822a03ea796c56d0a693cae0aa8c429e531b141474f27812a3c9634386949e47151c3214f2181c203e278fc27305353c76079829a9e3705fc17c84ac9e3315b42fd831b09813c5e1a385069e2b06142e884969e2709cc3ac46d5859a1b52788c5e10eb13c3e0f187489e1b07941224f0b830a0a32784c5410a9223ca783c57305b2194a782c3530a693c0e224866a9d6315b475844c58ba6131277fc5cf1dfd3c0603f802a9d7f15cc75f4eff8a9218f277ec5ed0bca2b3277dc2f906e13be62f585e515b53bde13985cf1de53bd62e38dbb14351df63be82989de7120c2f687589de307c41634eef8992130a776c1e1059e192a775c1e504ba087a774c0fd1c66038c16245a18b421cf2773c16700ed3b962e38dba9dc714cc10f4ee184f20ada76fc11901f53b762ed8edb866a0c2276cc3d307a23b5e2ed83089dab1034764c3b307a51d76764865b0eba26ea769c1ef1b913b36091816b02813b267668ec91da30ed46ec4ecf8ae2194a766c4431d913b2e03583a69d93269422889989d8f17e43294ec58ae20e1a761c2e10ca53b0608a80f69d7f0b5c3294ebd87ae047419f841e9d7707a46e44eb98f0219c431e4eb78a82173431e4eb58bf60c6c1d9840d07e913162f984c49d630c6c1c04e2385a639fa262c4ed0982131428d856f1c463ac40d34e0b9c1618fa759c177032136e60988db89d6305cc2534eaf84ea0b34756c63f1c8e0ada755c56b0bee0ce41a384c09d530ecc1e74ea7839a069a752c2fd0dc20162751c71d0ebd3a8604380aa9d3f19c43b04e9781c23a3e08b80f69d0707a4164475d88ba1d7212cc6790d86096273fc1ed1b9139d61a883b5088610a2731c0f50d3619ba704c5db1bc137761da84289b7710ec3bfc5470c791dce0eb850084cf099c13280768edb038407b476b8cf21b0c12d47658a8e10ec715476387ee0fd41df80f68a53075c28243838a520e0a3aecde713311d6e178831c8eab13343014753811619ba044c04501111aee12686ba8ea318e46dd47498c6237723a3c4831d2d1b5631886d48e8b120c73a47438a9e39fa39cc54f1d051cae2ae8e08857318c415c449589021252259c4830965061e019818685fb00d417e42ff806a0bfa04cc02f013102560178094812f00bc04b409b805e026a07ac03f01e9029e01e80a6834701040d141a5808206920d0c04103410c0601a830081db00c4076430f80860c3a188c04306210c36021830c8627010c18944b5890612d2390c7730e411a063bf86808e3b1dfc39546c98efe1b22008c74900211bb63a486ec8d531d2435446878e921a1a381c7490e711bde3a487028deb1d2437b46eb8eba1baa371c75d0de91b4637186d08d8f1b8c36346b98dc61ae2380c71d0e011cf63a987448e771d4c3a842ef8eca0bba391c7650ec5) (ReplayFast.packedGroup 6 0xc9479242198432148c1114099992a026466c9079211e1a7469181150746014c06b801b002a127c33e8d8d015a01dc6f683451b1e36447c5cf8b0176425e1b18c09212b04ec6ca5079973a2e7c086810b1b2636147c8907921270fbc842508f804a423a848c0430cf9423e02180411b1e421c6b9469d8132336407084bd829a34121d1c09919b2038c0728027173a2e7c18f869d1b1e127c6c6832b0652364c6c8811907da414c18e83a31ec9026625e8d8f093e363404c832b1b260ca46c8833b211b419c7a2c11d01a6414a04cc4bd1b1e127c6c6833b192a040401f803100a6006c0128f45211a01ac056867b0d0a054469180cb01a603146048d91189e02640fa8190a11b00546f6908b823a419e0a88d229e8b12f46c7849f192a040401f80ef00a6035c00a8f45211637b4090867d20ce04ec1e85067981202ec0579066a117040401f805301ae4186056867c9e8b040401f805301ae3d1433e505980d6032c0698c0906ca36427a2c015015a37b408d8d23017e02c483344bd804e1a7425e8d931e8a3634800c3411eb93e9605d8d909e8b0f9401282ed032a1244786c2ff1e1a1b9a792c3e50d223c36378830c897b1a7425e8c95004a0d1c24f8d8d1e4a3c340ca4f2581de006c00a8025015a01dc08f811d1d36348c0d380b120c13c3624882ed020200fc018805300b21b8417f469d8642127c6c644bd992a040424f8d8d07d20bb406b869c893f0094150c4a10329014e01281b100ae127c66c80531b0a06f40e28d511b2e12f419d83470682363c6c98d8d192a0a840ca84911e191a7607a869d0dea0c32786c2ed1ece400417f44bf823a032a25ec01b002a009400f83b7192a014c6c281c51b2e06f46a881b71ae606c40ca8f2509420f540d5905900a636140de8d51038a365c2508d8d0922006c00a8025003e0edc0db8d7300ae2e745cf84af097e12f42768d8f0b860bb407382ff1a0a1b9c37086f10d320c4482383db1eda348a25cc02503ca069a0c1c4b9035215a4282405380a6365c0df8d51004a06c40c881950aa606e46b981a703ca087c36985db1fb60c1c0c1811b1a46127c6f7c15119b1060e82980c305be3c32029c01b002a009400f83b7036232540298d8f210e35cc0d98d510b1206547928fa480a7006c00a8025003e0edc24f8cd9036216246c983e500a636341ea861d1e4a176c1588d5100e63d140c14053836216246c9805700a6013c06b8def0bfa422620386ab0e1137be1a085891b260ac4035811b1a460e2423684611bde36420c1c2ed00ae0f9418886f30dca060a843c4bf0355060e02b8182a10b047c1a39083a0b2107a840c5db03293f6e0c88fe50329127e07180e50362127c6c2811705620b9c5ce8b9f05be3f6a83fc3db01f5127e0d88025173a2e7c0db81bd038a35cc6a88d97035612f424f8f8ea0fb187c7c75061a0c2313a83dc2e71a4541e60128f251f1d41de0d58d72a0eb313c0a7814b19b20384682507381760d9404b506d8c0241b2838cf8f01ed41be2fc8ecea0db0b9c6c2506b86460c32834c36706ca36541e48d8ca0cf3644832c37b189d418e1b18f8aa0c308f46c5505f85c6362a82ec15b189d4166206847b20b2348a82dc37b1b1d41660a6815119b240fc6825057876a10aa82ac34308f2107a7b5c0431ed5414e00a801b00ed41460bb827e8033004c00c8076a09f0c8c1cc504d85e60c22353c5f50be60c72004c05703f600240c386a70d521a1434a8095000e03b2825c1d90a052a965118a7908722a92824c56d0985411e0848f528107020c0428534800700c40b186a10d461a4c33d800301d93f860e38fe0a08b01c407d467d806219f2821c031021a0cbc33e504185da12c4187409980f20d9404c503f82323c82065c037019601da7b0c3431ec140f617e86e50de540ee2ba901aa073171c31f437f86fa0dfc29a4239846608e429a503781b63e2a81ac69101d900361a0800c893f127c6fd503381b639be08680ed1cde1012818c0e11b7940be01080aaa05b0ecc20885d507a937a606a8de8a05700d41958e38968b0f945a24721892e1c843964bcf8af63ffa5e6cbcf08da2f32814c0871c2d409e5ab846d16a9408e2979022a04b40545bc8ba905162c9a58bc0b1162d408e1108f47043d39e62bd8b6c9b9f04345b74bd78aaa16b46e74a35899628d25eacbd517ae0ca45f04b7396e639e45c350218b1e13f280fc11102122cc26a3cd4703554076061901b80fe02aa80cc039006e088280bc07b01293d1e244848f1e8d405680a8b2b050a2c8280ac28705122df2591cb8f050e2c8a809c4731fe52dce0df81b916e52f56198832d17a9404605b80bf15f5403e292852d070140365f0846d17c5402e020803d16194026393857ea00f119c2328bdea00b2cc42368b2e9b9714e46e550038912123c7f74b6989262da2800c6ed0d393ffe05e876a9ffb145c2134ffb8912123c0e981949ff31ba433c4ff7867a0c227fac33d1fe7033c1d34ff19bf609027f7c1d103293fb65b08b5b05122c7a7f5c489091601cc03885009f533ea410d412f8bae191a095c12f025600aa7f4c55b0bbe38326fecdfd08093f9e6fd8fe11fcb154c6f043f386a20e1a1f8c3f107e6170a7f1c1cb03553f860b981909da709ec7694fdf898e3a9c2604fdd895a074c6f04f9f8b923e7a7edc2eb0c1a))) (q (ReplayFast.packedGroup 6 0x36140e382891aa107de0fa8196824f32540088127062612c40c1cd9701cf074c0ec80e6824f014c64a80d70d561bca029c09919b232540708d05002201c4036807500a6007c5ce8b9f00aa04340858d931b0a072c0fb812703a207646b98d8f1f1e35446cb816f0c3e420c1ed80ff02b2313a07fc0ab044a1ac2074cff909d1032e0748f5a803701e400d409982a2417c691401b815e025a008c05301ae006c00a8c950022365c06580ff1b260ccc1778099030604541a58d9101a601dc19b90911b1d0d2e1778183022a02640088d9701fe364c19980cb192a014c06b801b002a19f40768043007a000400286951b1e313c34386ed018a01dc19a8d8d20e6425c17e4183813200446cb80ff1b260ccc0658c9500a6348c0c18d9108da000a187c0431cc90c0638283988307325404c80111b2e03fc6c983330196014c06b867d008600f48328d8e813302646c780ad05de00446cb80ff1b260ccc0658c9501ae006c00a818300ee045c6c2860107c242220c1c0111b2e03fc6c983330196325406b81831b2202fc05d8d23181204ec6ca846901da1a64388906d0815060e03980991b1e00446cb80ff1b260ccc0658c9501ae009419e8d8d05da40d4378830103060c42180d07f05dd02660658c9501ae03b405682ef0022365c07f8d930666032c00d80150d321c4404c8d8d066a01dc08b81151b0a348c30084650815026617780e11a0a02640a68d2281331a6438886950dda1bdc17780ad0022365c07f8d930666032c08a9053066e364405d8463181239a404c830109b20e5a177c0111b2e03fc6c983330196325402980d719b200fc33e83e301da1a64388833321121014300816120f6361211dcd850c024222100c6fb00b1060e25784b120ed03fe0088d970402364419880ff1a46060c6c78339019632541778cd90232414c11d907485df02fc02980d7007e19f211dc0c31a46054466c822381c204f2100c1831b1e0dec07f90751a45060e07f8d23030636441a1820119b2046482980c920e9080607f90668307032c0088d97192a014c07f8d23017e0c9c02181828237185c3058f8e81ff032c0088d97192a006c00a811d0402364407f8cd9007e046c6c78ee701ae0cfc6c68f8b0662014c0c1c0d70cf9046e07f8cd9023a006c00a833900ee031482e40ff823a006c00a8027173a2e7c07280e301fe363c19c83ed00ee0c740b48f6481ff00446cb82011b220cc408e80cb192a014c06b801b002a010c07f8d8d067e418403b40ff8086038468283310062014c07f8c0900f602ec733907281ff03846828099206d032e64a80ff00aa0424080810d0216348c66c8d931b0a038468280cb181201ec0c18d8d03ee363c176811b1b2208061a18f4483ef2e745cf833907da049c83e90828307038c5ce8b9f067e3d8c093c61307de420a08dc3650d1641ca065cc95021a364c0848d2300aa03fc0088d97003600940658339067e0d0c6c78d8d1b220bb404c903d05da41041878d73095e06aa04cc3632129004664a801b00220264084810d1a460e8c6c94099802202646a88c950036005408d8d93068e0e8c691869d00ee030c83a411b992a423c008812701ae03b434a86a90802014c0c18d91208602fc691813b1b2a046c19d83411b1e418c6c6411b8022007c09d80a10132046c1e841838132004464a908f024e007c0508f6901ae03b434a86a90802014c1a2811b1b1a40ac00f80a1173a2e7c1e8813b0892348c2c180b103ca02ac627411b804e0c24248849b0235049e02980d7015a033c8218d908237354402981f50436061c25c816f1ae503d664a80e7897e3542008cc95211e302400880f51b2604340c180d701da1a540298027024e046c8298d93021a014405b80bb015e348c6c880e7189d060e02980d7063e0d147d2867c824f035c08680ed0d2a423c0298027015a046e815849d1b1903d6847805301ae006c00a83470c360f346c680f519b204048458077015a19f4194908d1b2103d61a3908f00a6035c00d8015023201dc05680f50cfa0c846c783ed210503d60708d0500f600541a3801b023201dc02a81090216348c6c28f4520b203148428d91189e0f6c1f68d8f05da1b8a008cc95173a2e7c0088101021a042c66c8d931b0a3e448498f8e8023302464a80d7003600540768011015a014405b80bb015e348c6c88c4f068a3d1403b8d9301cf045408d905b19b20d1434c87110d221a6c00f8025004e2e745cf83e51ece088c2038e9b05da17f4055818304760ddc6c640119812035c64a80ed0d2a1a1c348869f0d36423c04c8d510062014c00f801b002a00940138b9b173a2e7c33e831f093e0fac200904306560c946c88d8d1b1e0c241db83d3093610cc1f88f8f0b8633640738d05210e01ec6b9809502de08040fb801106960dac78d86fd0db60bbc1d683af01ea192c09343f1973a2e7c2dc84bb063a0fc41bd905d19b10fae64a80991aa2302424f908f01ae014c33e831f1b260fac6c69069079236447a2814687d70c7c0138b9d173e0c841948d8f1b220fac7a28f8f1bdf37bc691449fa11e035c029867d063e03b434a8687003600540138b9d173e025c005807b00f2341462780e101d2039c66c85c3093e364c1f58d8f0646364406480770d3b047c25fc2891b09127e06b805301da410c111905b1b210e8e1a384be8447) (q (ReplayFast.packedGroup 6 0x66c261435b86b61602728c15318a1393601381329c5f032c0994e0b8bca3c4a662c0cd0141311e67f815719713106620815b197930fe623815b19890f860a883e0985330a465d815b187d30a60a881531851306e632815b1835338e0a88ce299af067c6784ad989a215fa567c15119ad1dc63b882c895872b6456184cd159d380e26c8ad29bdb05fc1484de98a723e826f1c55d0afd36b62f984c29b23051c0668e9886030c0402c4d8f899205fc25340e9866203a26b9c4cb15ad1c7638e874a9a0b15d41204cf589a22b02679cdf71b7a0ffa678c5e10ab2134425a8ea30c0933be2568fdd03211b3e0f18279085b067c14c822b0d7e1b3a215c7250e76125c0fc857e878713242bf43c18a82173424b435786aa04ac215842d07860d5c015435587820d542144ced8a721364392873b0c360d8c2be4cd98c7e391c3254cd18a9e32560f4821a985713645f8cdad1fd12e7e2ad85391fd213647cc4b41899a3a2a1f8c76f0a220fc23bec5d109b21aa23a3cfb10afd1c8626c87448d6314e426587210d611d1635487059e6a3fa237ec2d103be09346ea8e950ddb1ae43bd46eb9c163832371c53b0b9e177c7f484d90f0a1e0c3c087250e4619c424b8605050a18fa361c5ed033e1df435846bb9f2a391c36a46b189963a2a355c27505963eaa354c2a30bca1812001c10900051a7e2458f2c811f14c404744918a761242204c53b08110eb61d983ac8d3b040c7aa469b868e3df22d1c50f0b451a462ae86ba8d1f09e47d5468d8ab638ba1cbc047072d1a2e19690408d13042407642a183a60a82343c11d20a900360e9800c8c4f0734843461f8bf23c1a30dc5391f3d184e28e90228c1f073c7994589816a3cf21cdc0c10735160e29d8f08897f179c3a344bb8bce1d1225cc6311c05128e061903a893f071c7d3449d8bee3dfa047c0cb011e04ca248ceb91c5d10267058e2e87e3379415a43eb888a04ba1f1c5090a1a3d2217ec1d51ca107ce0e7819082fb0cbc060866e82eb176c25540a78ba6129a04dc521070d015e06d810d01d9001601a86eb0cf6001417e4055818e3a82004c0a719da0cac679832919e211dc63580a719da0c84677832d19ea0ca467880090072074c1f1817d1bd900260538ced065633cc6658009023e05d2004c3f1014e33b41958cf3064233bc1968cf5065233c418f841f0012336418d8408801307cc5f880a719da0cac679832d19ea0154028805703f6002424882fb0512026c67386890c4e1b0c2bb825a83e707cc65880a719da0c84677832907d633c21f1c0a719da0ca4678832b19e6047465e832107c633ba1f8c0a719da0cb467a832b0c4233ca0f9c0a719da0c84677832907e233c2053c0a719de0c8c678832519e611dc0f9440b8a3614ac10d41f3814e33bc1938cf518d6127c66581f3014e33bc635849f19960c9c67a832319e21274248858d014e33bc1918cf100aa014418f8ff51eee102c5f8449d814e33bc1928cf3064e33d41918cf1063e127224fc0a719de0c9c67a832319e20c94679831f0942074c24ec58d0c42141a1d7c0cf0141029e0538cb1075e0fc61bd815918550dd60eb8de8814f029c635408d811e023429a416d86ea14d2053c16d19ea0ccc67983f1075e029c18f849d197a11e41788309074e039e2ed80e6893b0f8c1d743f1875e05f606980c907c232f20b6c3f1093a127c5a0831f05e20ebc1bc8b3f1ebe14d401d804b011a00ac0bc8cd103de05f40b68bf1014e332c18484910bb6128c2e183b5026512be06983a68947014402b831f09761a9c204837b19b230ac0fd8229030e1a3c7a5449f86ea0eba24ec3f117e20ebc0538ccb05e20154028831f16822cfc18484910bb6032c25d86a70812102e0048cd88813164429443f1875e0fae09a8cbd07c70dec1f0c15318550ebe0538cf1065e33cc1988cf518d6332c1d7858902e90ebe63581f383b205d61448ce6814f0bc418f80a707c233c2053c31f05e20ebc1f18bf1009600ec5a08b3f03e60de41bd83750a6a30ac03c8c6b02ea029a0f9c31f05e207cc1d7c4a3061107ce5a08b3f06f20dec1ba8535185602340ac8cb082eb015402881f503ce3c9c1d740a7809601540288b41167e0de41bd83750a6a30ac0ba8079075e1a4434680a7044a05640f98ceb058232c21f1c2f1063e2d0459f83e319e2033c1848f5d0bb6128c1bc837501063d321f1c2f1063e0f861988f5d19e90ebe7a980ed1962035c046802a875b3dc41e983d11dba0fea1d1c547069a10e41b54397822a39521bbc12d0252385a1a5ce130b01091e0378f74847f091c295823e86271574116412f8aa204ba177c2e31d9d08ee29c8f9a83b7098c72641838a763e52093c1e31bc502660808f5880a738e438684088023004402983db0132411466c4053992a0044029818281cf1534253405383b60c4c6c98c95024e363c07380530022035c0e8823a83b732540088d5105de132400881db013233640708d05029a41ea189c1271b1e026466c801100e201d40138b9d173e0fb484186a70baa3e3a073c09919b2038c008807100ea009c5ce8b9f01ce365c199832d1b2636341f690830d4e3d8a073cc9501ce0042093c09919b2038c072801100e201d45ce8b9f024e0c9419083271b2636346cb860f079a420c1f78f8e85df072c25f4127992a00440938d730396) (ReplayFast.packedGroup 6 0x48c09b82d11a6e328408481630d421a4c0768eff07623802607c2d50caa2adc34888eb05a2303a861c30507ad3d365518ed30d2223ac0cb82d1030a358a70fc1311c3d381622e8a7e8ee315cc70246918d2229fc098869114fe07a442c88570ee11a46348845d15711a4616a8ebb0b723b3a33ac081005514260cd8f4d0d210fc62d285990a22142433a82b487c70f8c83383f10c7d430616a906e9c8f391c7424fd18bc23f4285fcf1914a142f678c8a70a0733a7c81c50bb8b5e16a47e747058bbe1c1225dc30b099a12ea85cc9e501be2672382c7051f7542de6df8e309b2b082405c82029aff3c644ef456f859e15ba62ccd9518b208a46bf4431826210c285ac25107261602859c1df0627093418950b183c20b3c66c50af899641e2856c5eb0add42ae19d90a983a6141a7e7c56d1f9d429e2ca90a58a420e027e3c5e10a7613447e944b58a7612d47e3863ca14703140554f398616134479c4ac789a2132c56350a18ae20e024f5c3390639277e4f589df088627ac76889de93ef09a47d849eb93ee11444f5425984b207040e186049c5f0234717509f81c23e8a84ec087026527de32d89f708ba379c4ef509b823a01dc19c83430705426618a8382a12f03ec07b85f51f1d417e19f803b008a031c17e4eb78eea18fa739ceff05a2061482f87749c7f07b471f43c1878239cc75b4fef81b219f27d5c34d0e793c562a28faa8ea3151478a417782ee3fba323c44502620b242d886470ea103fe0dc80fea0fb097483e509580da141a319c44b0aaa18ca849c1090cf93bce2668ac49d1709e47458fa68cff3bcc33f4eed8a923bb2848c2cb120d05e60bc81ae9e6f052c79b45518aa23d62275c4eb0951191e2908646a11706347b450798ab215f25a0ceb71f8e2d02838c2d720dd418e31a85f90b860ffc6fb811920e13e9e13c8e809e0b17ec8314efb866637f2748c2f1061139362ed8fe49c830e4429e85809bdb156c2be4a6382460f7a4abc53d1191037e22b80de8d53008c7264515886e10ec46144c39bb6107a215c0911df5106e2b38f0487bf110c82b42bd8c6e390206fc42b0c9217f474885770cd6117406f41278bb60f5c1e983070835037e74880df0a763fa47d3878081bf11240b58ddf1d2241e409385530bb63fa43c086d70f061c8c73086c50bca09e431882bd0a2a0a8c2e586a91c160a6c30384c909c60f7c06f84a71cde37b2093c44902d6377c21582791fd21e0436b82bd0a2a049c3c187231cc2179431882a30b961df43548e0b1e120a6c14c860712ae132455f83df0336130c5315079889205ac2158ddf1fd21e0436b8279057a07846f388e49d233a4416690789d2310ac7488ab31bce117454b4e91885619a484584211d21423e2e180cb04fd423618483d6a11710ac3348e7515011d260b58449028113fe13c81e10e9110ae22e842a87b315441ec442b88ae13fc845855b1fd21e143c086d708960f64331812f0a6e1554846842b11b542363318a78a11713fc331866114f942262e586a8a10f18c40f0853f0e7913fe1ec852109fd10ae2e4842b0d1d37162018dc49f7717247dd508581e6293a841c2f907ad41f60f2821aa0f7117c52750798bca171c2b75077881a3efa83ac3911b95418e18d83fe8adf09e41f1863f20c6419a261c5fb0ade130a109c06d00d60ac2105c20b042614d2093c563024d081635b82049f7b07a47de506d82623d12834c43f1bb53c7e1518f1ea0cf0f8c37550638ede14446f2864a9ffb13440cf86909cab078c83147158bf63952289c2790c5e049438a85131ff9419607180fca0c7418c15a4eed859e3bb4831ce470c8910262ad8408a0c315ac2fb8e5488571364215505f8d8a0a3282ec4451b71416e29d863ca0b301ac1375055862e0bda794cf290ee940268048fe89d17067c36c8e610531396e26884b91cb63a2a822c2d10dd512462ad8490a0830eec81e8dd69ffb3ff415e4fb589b23ed430d503d8bf60c6c7df903ba0620ffa81bc19f09691c5613c81250e2940d626884b29e93158c0f18f48a0570aec811cde50e3d40263c086d70d553fe616888ee9f8314ac10f4fb388be24c27d8c54f043d3ebe2198dda9f57133478a4fa78ce23e52550c4d915413e9629c873c9f4705040a3808102653e860e4826e8b07160c31e40c981923a827cfc5f90b853e6e0f08cd89f3304c46eb4f97863617ec2b68fde9f230c2c1c54f8b8b72194a7bfc4eb1e313df622f8a449eeb067c25b45a38c5a168a7b3c5631c193d966df8fe88b4f156c29d86ea8b47168c2d387590dbe1e0c7d945a38a2a168a7afc45d11b53d7616c8e7e9eb717947d74f59807600e42564f558bf20fd27a6c4c91e313c462418f109e97092c10f46c78d8e1dea029c33300a53d1621f90569e7b17d47a04f358b5e3e5a78ec5ef1e393cce19883989e5b0c642f984c0845f010401e822e9e4f16c42dc8628898f012402584c695b3156456c4f25833e1caa25ac55909a2178425a4f1b8bf23f026fcc43f026237e2789c035005e0dca784c4d10bc21812783c4270a2e0ae2720c5751c813bbe03980710a0d3b9e7d1857c8a271b6421385130eb13b7629c84d920121df275cc6bf0e7608ac2bf819b1ddd1c662b585f709851c5631887150e321d6436f851505793a6e04e81429cd3148429982209ccf00e401b82189cab)))) (q (q (ReplayFast.packedGroup 6 0x277c43d887f0a4a14bc244851d091e123412e821b043e37ac5c78243052e01fc59f802b01c22d440ca812500e22a4c6eb80fa90db122c2df8e2309af0b344ef442f835e122c4af85bf17ae388c330865d13be39ac26b41af8916123c11281af085e067c3118b23171510be217848b10fe21ec56d89de899f2cfc14b8b8e885f10bc267886d17ae135a267c2b30916123c11281af033e133a436c279091612245608ad7059a391c74044d78912122c5608dd911fd10be1128489091610bc32e86651cf2135c0cf89591581135e159848b091e06bc267c2db172110be245848f044a06bc31184891cd610bc330896317162e440e282e105c62e245ae8b8f017a043c43c84d7111a2b244488adf099e2ada26bc4cd09ae21b44388ab7159521e62178489091621e443e8ac115aa2b5c26f8ab7859e1daa4b1c4890916067c5608ad712b3150435d46239c520b7c5c882df176e25644b1819f09161494172852f1c520b7c12085bf1b9239f43118e6d1cd62b4432e82cd156d39b616f848b0a4a0b942978e29048216fc6e4895912c6067c73e8661059a2b5a4b1c6230912122c4da89b7099a132c4df866513752566311852505ca14bc71482df04821224245896312be256433284cd1cd939f64ef819f1245188e16f862317a139e655b8adc92c71224245895f12c6132c4ac4e6d95aa26fc0cf8966972b2e545ec4e6b885e122424588811de62b4272bce5706660cc45ef4e579e762f8a729c489091a3fda5cacbe109622e52714c48b091e3f8a55bc48909162ada566cacd16e129fe53f8ac495b714bc2df8ada9c330b344ba46238c46386270fc5250a5a395a70cc48b03b2122428180730561381635c82089bb31d4481186aa9ba7075c2d14d7396be07e45b24d4185a239aa3e9cab115750dde3e787d306ed33d612f87ae99e72ba45af81fb16b533be10f8192966b40e43024b03966a2c0c0a78b4698bb07246a44c0f837a07045bb4b8797662e1c1428bc897a7122c24683ed06392e062a3843b0c852da61688e7a95b70ddc1644acd96d22d6a55cc435153d2ade6b98aca95632ac421b8e6c95632a0c21d8a208257123c246812a955704447324aa384ea0b34146442f89162a8a095c12b085d2a8e55184d909962b52551c489091633d45644a9596e239e45af4a7f830a2402536c33f07a5289e5c08bdd09262f4a4fcc0e1205127be14382891ad126e61398298934f0d0c729409b8a36026a45ac5470b8e13447e2877e89f7269c45b8ddb116a117c27d49a788ba13ee32d88be89f313e427d80769113171c7e347558bc21d52396c56b0bee131a1ddc44d08a6279a1bcc3bb1f320de225bc04700960ffa1bcc379077612dc396845f08ae295a396d06d077512de44488871c3d10c62dc8cf287770de44fe83bb08ae27b21ddc43f06f227f46ed845f13a90de61bc84310cb627b422a89d50776375c81e89df134e0c2c32a82d70cae27ec3ae891d11023bf42e38561033e12dc39686711b7627224d3c9b91bad10c616a837986f23b3c1a885b708610de61bc906f13a90de622a865b13d908e611c808882db0de40b648eb818a084c175488388a2115c54e488191d627e44d38a951106220470f48eb934e2a5447589618886376a475c96115b623ac2298a6c92c325840918a7e937317e41dd903b1e35258653f8a2712c215c44f789b9134e2a541a881e309721b6c35f873115562b3477e8aa295570eec81e4aa38ac2067c11884b701463e424f7c9ef11d529fe4d383df1529289e2b988eb05ae3b1c4f7c45514d9269e22888eb91d604bc6f3845d152923ae097865b15b51cce39984b68457158411548598a9241123c3c4390efd1de60558ea11de112fe7148e19097d1a4619b831c825f04bc53f869108863762348c12f076a29fa1b9c549216104be1b98ab70ef22ae434889ef0c6219845138ab1069a156c319844b11d604bc0f08aa30e2e1e1462e477986e6195455b471789023e92347c4810a821c5c7424373944e1a444f782cd0872151c1a6868f0ce61a444f78125084e16642d28eac86db0dcc285836c8b47122c244850287e30fc42a38a2687e31a444f782cd07e1157e85b876e87e31de45588ab90d2227bc3c3855f07e22aac4d382790bd6168c2e68aa31efe21623c3cab90f0e1dbc6df8c0f1c191e1e3488f9513dd167e2cf87870b36374a3c3ce0d0b2e167a3bccab9134e156c34889ef0bd638343c0867103051a3e3c38ab70d1e2ac43bc8691030627ba3c3c65515721a3c558878718bb383c607c5eb134d296629d863e929b10e4322485988be2962347c7870cb22ae4347894d1c62269a347c65915721e1c34788eb0a9e07947148aab09160af4702468f8cc22adc36e869113de0b3c34789a684573e9c0cf8e7d04551dc60f287708d23216442b869111d6303c71b8f8d129a269c6a08ab905aa195455b8f4d19de0b4462e4fdf83b20ac2743c1d3032533be7c682c5058e16c42dc827d0a4614ac0f88cef1fbe0bc40154d41981e117c22e8a591bae29fa607cc0f026229fa67dcc571a6e053c6754c5d955606bc7434c0f944e117455c8655156e0b543488439025204b48628c0f026a04e40508f431a8201ac62e814f01ee33ea862c45d15720b5432a8ab708721a4447590c505a236a2862c69111d6024c22e8ab905aa195455b8439069a) (q (ReplayFast.packedGroup 6 0x16d42de8691066e0f3c33683f908de164c7f9466d800e0cdc17c85bd0b5a2f4c1ea43cf800e0be42de85ad0cda2f4c1e7466d82a22c022c8c5910b5a04e400382f90b7a0f5a2c8c40700fe02b40a680a316a516361a28590880f02f45368151167219d40a68b4a801f06c40e181bf001d0c3e244848b0b1908de05e8162800f21c45b4800683ef0c8c71c40a3846e02aa003c8711646001a007c52f091214742478cef16ed001e0078007200638a45b9400f801e0c3c5ed81f7014621c47298bdf017e2f8c80f8b3100623dac57e400f800e21c472980a30cda11b400780bd05ca2e8a007c0a30cda11b4003887116d6394c72b830f15e204443ff80310cee016434986fb0e221e9c5a28407204e17f4007813915f5003e5ec86890d3a003c5a183111f062e523ffc0a30cda21c472990048cdb2dac4388e531cae0c3c3368489091a0c240308007014600ec224844b15b6000c5958aab10b60b343ff4aab95e22aaa336c8711ca6028c05f80bd0cda40445d1901d04ba3d0a57ec6a302c6028a578ce2910d91e9e1ed80a3022221c47298bd900860f945a181171e422d545a28b2e861f2cfc438421d81ae03e2003c8711ca6395c0518489091a1e9c187800715e22f8c5f08aff201a02fc599830900620cd45ee80431bfa19dc10e86930cea411c5ac4af190e20c3c00380a30f4e394c72b8489091a2bf45d88baf15e22c9c23680bf00620c2419a8bad008637f433b83e50d262cec823867516992bf65b58871061e001c2da85ad0c52028c3d38e531cae112458b8b4717be2cc457e80bf027219f406d8b56968f1804097846d200a0a1c5e14b1790e2122424685ad16d60c2419a8e530b6a18a4051804317b62f642368b16968b036c33e430f8a5e122428e848b091e06c418781c5037e06e45bc8b8b1a8e064a187c1b10916123c5d981b703562e5a003c1f7014602dc4388e531cae001c0018b32800f21c4729800703ee028c05b802f0f4e395c59f830f1759001e0fb85b50b5a18a45b58007162e2cc2003c1f7014616d42d686290f4e21c45b58e531cae2cfc0038b178c0211240974007800e2f6a0fbc0a310e2394c8034007838a028c05b802f0912123c0218f6b0cee1a1434986890512001c5c281f701292a560ec8e3a94db02f405b8aee90db010c0208b928f4f04440878bb08cf706c46a48b728cdb02fc58b421d97c62d145ee413f80fe021c0a2410d899a2982051c0a310e21224247866d00ea0b9c0ca9024814721c40518b07091212347d68e5316e22db41988b1f16a22ba405d813f043a042c0868b6120be2dba10eca6d16b622345ae804116e206fc01986770d2608747a98b46843b031c4368b66827f2db45a88ae901762c7c5b8833114da2d6c0df8033008a00ec292852f0a3a2a542ca8cf3043a1e9c09f89f90ee62cda09fc7a715d22c7c5a390170d0a04fc33d83c91b9d2d4658f8489091a2d440868b8716dd2d465b68a6d16a203045af82e51fd92d465b88a6d16b606fc5b6833116a20114246848f007601fc01580d70cfa2c7a5a8c489091a010c5a84a6d94da2dc48018b611ca616d42d683c916de18a43008f470a4a147454a859511012e1e19f830896d716f42d683d296d30f245364b519db62daa051c871091212347fb8871014614942968385167f12242468eda965b04543b6477382023fba2c8c489091616443b94b23891212347d64a6d8b7a122424685ad14da0c2258ec1151e4119d602380e10ce92b062968525070d2ade19c8bd2936f287c09289cc90e321c45964963919214544624959808a3c02448c5931eed16362c684fc8d23122c24686908ceb123c24680370ce922360e482351a9121c64388bab050e2eea43ec7610c0521c616f8bca892b150c24a486d846e3a823fbc0d70d11188e09d83d6899f04dc1eb442f86760e021e0c31f1ba62f521bbc4cd09962202121c2430292052c58041af8afe384c52c412b891606bc4db87f50fee12244da886d138210bc3338665135626ec265837710e205fc1e08433086e04ac4cf4377835e10bc3328667135621b44e087f50fee18847f5837705c20ba41ba8bcd16cd10be24481af10da270424589bf085e40841bbcffb091226d4297851d06ed10be24581af136e12244da84cd10da27043fa87f717922b6c70c437784362da445942578916123c0e481aa84872cdc0aa8b0680f701ec12b41af885e06bc3118ba904860ddc6e88ada86ef188c2458377171e37ac81243778c462ea41518489091e0a5c59f837701ee01c40ca901486ef188c5d485b50912122c247848d0b5a038480a8b511ff606545e4807509622efc18e8bd31bae18a454e81251401090e0238049099d06be3118489035e007481241af885e06bc292852f0b7e122428e848b091e1234436887d2032184c1bb8e2304ba086c6f58ffb032a090c03a807100fe00ac31185bd0b7e12242468309111a224416689f501d603ec8168a01099a0a8c5d948919406188c2de85bf01d603ec6eb8a9f024a2c741438b4c911b16f42d6887f82720f5a1bbc52f0b7e25a41668377124521f629785bf10f2388c1bbc377059121e66a09091140521c63118b8690db188c244848b091e2f5c33081970cba13f47358b86885f122c2178ad7035e257c4368871091623fc2448ac1091e065c73d48718916188c5d485bf1c46) (ReplayFast.packedGroup 6 0x19b21f4c065006e00e403382b10d223002049c0930892138426f85c505b212ec6ea87750e46177c049803b07a2154420083e90c0e379c34e46d389be16c471145d7848a1b4c11f43e989be171416c84bb07d21e1c3bb872508b2176c2708093105e175c3a844df8986137c049843d109a16a441c845905b119b640480df0fe1137e336809309c212ec1f485c709be37543368093087a0b6425d85df0eea1c8c34e860489bf0b642e385df00761e1c3ba872309be180a336c0930b5210f425d8039007613240ba85d70cd21ffa2ebc2d908b220bc26c8669106116a601d83b3081a0f522a1c86b09b22212270c4e10cd2024a270c09305b200e401d806700d213840ba85db095a14142a9843d0f32116475a8794887b00ec1da843d07ad138604984e10bae379c3cc44e180ce01a4283854309c2175c3cf45438bae1e92270c09300760b641f484bb0986133426fc40108920f42266c4d90ab6150c2e485df006e3eec7da84590ece1d8439d86710afa1e1c1b28839081a3052261c663012512ee04984490126154441a82d91bce116442543e9903e024c16c80390076019c03483e9103205d42ed88630a0a12ec21e881508b23ad440844bb807615441eb8811076a19b21f4c09305b2097c20682d91bce19d212fc5c900760f44219843d088e205441184590a8218f4408877707661cc41ea8eb50b52206c25d83f48127024c40b885310860b643eb80df0ff21f94411825f086e391440a425f8a8209cc15185c91ce618f43c9877504be1c8c3be881c81271f9443883e90992210c42984cd098621fc3ee84df04be024a26fc2d90c92114c40044c380ca00ec03483d10986107c78c88468127214c43f884307d221c416c85df1dca1dd436284cd099217240498f190f461fa40c282d104ef0a8c139828c8127019c03282b11dca1dd439184e109be172400a80f904ee024c221869c84ef1e3c6e287948127061477287750e4610ec2e48037005a00e47398c011902181c664827304ee024c0808403007e398a3eec87110ae21321f4c7dd05b2192412f83e90cd51f7643888531086215c3cc87dd111b1d447ce908890ff21c442b883c90e3117416c485385b204bc42b844f1095210e16c86491086214c23788630cd521961c88fc48fcb17643f2484388ae0b62400c4c909b213344188f1915511ffe42484d91085197e2e3828b05122cd216cc2d9104a0b64400888f0ffe11bc03380690cbe141c4438865111e019401c80670fea0ac41518d6110b7327c1458da08fff0b6432f88871002223c44985c710ca1ffc42787870eea1c8c42d486580ca018c01c803b00ce01a426484d902ea21ca42dc2d91002216c44747ff85b2197c40087fe90b742243fa47ff9bce19aa32fc2d90cbe17644498865104a216c21c884e8cbf0b6441282d910e2224c32f88010fcb019401d80690ffe0ecc3f247ff80761ffa438c2d910b6213c21c886585b22004447886310de172467a87f504e60a8c7394863807200ec2ed854d0959216e6f3885a88830ed401d85d90881216e40088578886130e032803b00d2130c1e8483b8902397a400c68905b200ec816883b08aa217a3f0c065007601a42d487e0888311041eb47ff88960f5a3f2c41f08960f42279c03b09e51f862db85f9083e0f5216cc2d900760f4403280690cae196c3f242d9806e0054009803b088611243f0813d02660b6473f85b10b820f5403280690cae1f96838841e8fc3112c22484430fc22134228885c8fc310cc22184490cae175c09b8e370fca171c3ff88010f3a3bb43f047ff888611542288ebf0bf220a23f2c85708a2212a3d3c15718451c462e083d68df716a42db83d68dcf340c7958cbe8d67200c23788088d5f1f9423787f08d3b1f74151884a8d231fc4151888a8d1705ac0a34689889237fa33ac8110cdb116440a462389021cfc3598e948baf097473345918892154601d840d07a1133e29d8e2a8963117422d883a88df175c2a8440784ea0b3483343e983ca155480c43e5818e3e821cfc3351d210c361448ca6815f02bc00382f90b7a16b443f80af016216f42df8489091e03ac186839f163e2c1c0598b5f0c1e2d6c1458b64879f001c17c85bd0b5a0f5a1cfc5bd015e001c17c85ad0c450c3601b848f091a2562057c00705f216f42d683d5073e02bc05d80b116da02e41748ba2815f001c1e7839f017202bc587837b17420bb459c805107d20c34379869301322c921e7c0ad0b263d821cfcae501622ba400382f90b7a16b40ab84cf15cd095e7a39024816302dc12b80b102a22b92058c0b704ae101c808858d15fe02c4571888d15da0dec57c84b1073e01144fc83ce873f001c244848b00720e7c43143cf84ae02dc0a68ae6873f124c5754257817e095c24784070912183c5c18bc305162cba0d2c16f00a2013c35786e9034a0a8c2744257800e02c42c883cf162a0bb4203858d1636123c244860f1616124c01b8051015a095c02382fd0686046403b82ff03921b9c58686f10d150bf600382f90b7a16b41ea425781622c5400384070b1a2c6c24985b50b7a1224580825706860e7c58c83fb07ca0584529425781622c0400382ed080e163458d849300a2095c58c83e51e19095e0588b01000e124c203804f015a12242458257161a1a2c25886f910ca1abc17e8f4f16210f3e20380b10b22))) (q (q (ReplayFast.packedGroup 6 0xfc41418067055601a423785fd0a0e177c12f8563005a024c031826f084a1abc01c85c90a7213646aa8747050a365a212c2ab0fd50fc615587eb0496399c12f824d0f1d0d8603382ab00d20a0c23785fd0a0e177c12f802d00720fa41b0824b049a399c3d187910b9213641f88bf1050a0a1c64543e98bbe0a0c155825f100a0fc416586330f490d861418633005a0d845cf87a286c300b45cf90090d650a0e0168441085a0aac442825f0ac61924316809300c600e403383611116177c2e5843d0f5609bc0ef853f16ea31fc3358d5107d20a0c3a7874d087e1d643a08425109910f6016836111161104155888504be158c01c803b087a3fa443587850aa61cec25484c90afe14f4411444798fe35441438d4f05be354a220c02d0556221412f824b078510b601682ab110a097c0498063007200ec033842d04de0d8444585df0b9610f443585530952406426481e910120fc41428bf0887b172c01687210fe110b601682ab110a097c21683c3849a0f0a216c02d04be0d8444585df07d220543a543e987d200b4155888504be158c2bf83690a850fa601682ab110a14fc1e1ce670f550da62ed836886c300b4333836110b90da601c803b1eb212ac29b83c286c300b401d902d08a620e2155c6650cc200b41558361030a218c4354361805a19841b080650072019c15886911aad0d863308361055607e40fe8665005a0fa21b0c661005a0d840b5845710b90d8601682ab06c20b2c4048037027a04c422e884c86c3097c15581df0aee00b433083610ee621ac275836910ed0fc613a8f4886d300b444585df0ac61fc4348827308590d86016866104be0aac0ef85630c5a15140c28e950c461ad43778dcd006e00e4601835f10450c362e480390976353c2498604855700b4330803700721d0c3d5425f8126097c3e3802d0cc21f2a12fc093005a1f2c23787c304be0614155425f8f2615dc01680930f96018c01b8039007601a412f87b7061a2fa4642836506d2321c6448473074d0c3604984410f7a11bc3e185d100760a1c6f487c9205a111c3dc844d0f81097e049802d04be1f2a155c6330f19097e0498037007200ec6018d650f6e0da42258d6884b30a14186402d812600ec01682ab04b21dbc6df87b7102e114c408902d1002207a12cc25f0866096417dc5cf20b50aae01682590aee18ec324866b055609642ad82fb08a6024c01d902d0f7238c43ec42fb872214ec049803900761e143c0873b0ce215f42c082d90992092c0ba8e670f8609343cf42ab805a192401d82ab07e21754816882d08b213cc41e42ab805a024c3e0825f086609642ef85c720b620543b7425f805a09642bb863b0c9219ac01d802d0baa40b41eb83b5098500b6016825f087a16a433a425f805a17542ed82ab0796207c12f88188557379c01685510ce900b612c802d0556171482d843309c10aae0168259006e10f4155845905f6416c1aec4330d150bee2e3868910950aae21e85a91052173c3c3402d84b21dbc6df802d0b2e383a016c4610d120aac2ed82fb1bce1dd439187770e76096429d855b0aee024c01687bd10961e2c25887ff0bbe0f6c2bf857d0c0618141278251071e044c6fe42fb8d120aac2ed844904b21164033857700d2141c31d803b07a215442008835099a20ba155c5a9087a12c212cc2590b9e129415588551b761dbc6df82fb08a620c217dc0930f8e00ec816880111010aae12c82ab0b2220c2155c25908b2379c424429385a2151c24081850556373417d8eff0eee1adc149873c85f70d741b48e050a310aae16885470e3e1ca4377873f0d721dd410483611dfd096643185cf0e72024c01d825905561e343e18dd50eee1c943a884c905f61ef422c87b9205a3c643e48f150f890bee01b844302620512155c7390b9e1294155879f0ade1e04338878705b20bea2b7ce310f1d0bee3cc8de70f390aae01d82ab1baa1dbc6df8f670bbe17a4434902d105d0aae16881df0ac612943168e850d1e1ddc39282ab06be3732155ce850eee1adc25281df0a8e06141044259894a151c12c82fb0f220aac40142fb859a3a22155c4810ac6151c31681df1baa1ddc39286b70e7a0b440c28dcd05270d7c1044259894a151c049802d0f121e343e187b50f260b446ea818503c215bc13a87770eea1c9435b86c50e4637343a882031b2a2a8c14982fb038a042c12c82aa8f27024c01d85df0bd21f2481687b88e7300dc01c8742894b129440e879310c620642a080930f6e00dc01c86bb0e721fe22cfc1e9203113c6167859e894b152404987d70bd612943e385630b9e4112252c0670126005c0d38039007620ec27884a50f6e20646a6881a9077024c01c803b0b9e207c6ea827305460b443ba876f0d8a1c8c6df828d211238c40c284c902ea1f0a40acdbf1ecd20062ef8f6689d71534275443f806e05ac21f814689d700e401d84ea8fd3024c00b88311f2e21d23f2c27310751f761af873c8f471eac237879e8adf17ac2b747958ab615fa223c4471bfd1dce01d886b094a2212369c6711ba91a7601f87728cdb0b442e7840889c300dc34544df84e61d5a16cc5cd1b75024e049868905b112c632484b108be20a216cc093007640b416c845f08ae20b2261c4c3105a113c41444c388a6116441e44bb806e00e401d8d5b181a07ec6c3409385b212ec26180930da6) (ReplayFast.packedGroup 6 0x42405e866e848b07b41698244856f169415b463b869a1e1c21c8e008c5f020c0504623849a378a2e8c62f1f55171621c8f2286e3151c1b845a984fa0d4a1b8c02f006a0d3421c83708027004c4d344f9802613e22cfc0132135049e00981268837004c20d4597802641722c8c0131b210d5e0098356872f004c1cb456f802636e21bac01306e9157e009869e8aa3004c74e454380263a62133c01304cd14de0098e588a33004c727435380260d4a1dbc013076d142e0098e1689e7004c6f8402b802600aa03bc01300ed13ae0fe81f91809110684484410ebd138631a8f9e89bf091c7b044cd8902174426f41a98ae615ac0d444c380260d0c72444bb818e23aa0fbc04303ed0a4e3158292802b09d400a44318b8210c225bc6391c7d12d62e78aa287cb171c25a408f8b92023a051c0c7014508d611a83e4877b0ef482a44b185ae1dc2254c26919a103fe19380fe894b172c3a2446f8bf63f3a223c5c91f6911062e58f5a887f172c705443d8b9237a204bc5df17e1023e2ef8c2a805b14b4047400b80260d1c0eb8e58800b0d940028685012e0004005802c83ef02fc0fb42b58ce21b5c13a8f950a1a0ad2216c55f0efd0fc61d9841105550fa61d983fa87870444087860686d303847e18ea0855b004c156436185da0c8417f435d805e02ec33c434b865200d405f810f0ced0c36037806d0a090aae2ea83d2851b0d0c448428386520cc46db425f8bc6100c7dd40938e4639842f282a321120a64264906080d314fc0ef824d0405019e13982a30555019600985b90b8212dc82a802a80c71b7436f86730ef6109c2858642807707b4120403985be3aea01bc013008e39c2016c03506ca0ca475240178a3614ac11040158b9e0b3472a4013861a097c01680131126221c00a880d030600b4009830d110e024c3e780170f5e093400a880d03c6097c44982cd0aba1ddc35b873b1d2a0da44374017802e092c7334017805a024c00987cf002a20340f1825f11260b3413a830d110e14ec315855d00ca018c0338069002e217c41280370eee1dbc6f282bb024600e42a988730e2e0d347a2884e807300b412f88930a760b3400b885f007200de12f802d1126173c01b835d0c8900e6016801710be1ddc39d825f005a224c29d80930f9e15740328063007200ec03380690afe1324254887309b2199c447401784be00b4449853b01261f3c2ae82831f290056016830d0026221c12f88930a76173c04987cf0aba005c00a885f104a36ec1c8834a85071ddc39d85810722209200bc02d01261f3c125824d1cce1eba00ac02d00262094016830d0026221c04987cf0aba0194031806700d2199c4478015005a0c34443825f112614ec31580930f9e157403180370076019c13787af05a2077c6ea8b9b1b1a30243ee8776802b07a480c87f50aa63b7443940138126004c00a86570f91005600983f106c2092c12686571cce1ea2009c3f106c2004c125825f01260f0a009c28306c2092c0498065002a004c16a8e6720de1e3407c87b905a237543ba86c50b9617f40498065006e019c15887b304e60a8c079828d03f62fba009c3f10026024c03180ab05060d84125824d05aa399c2fe809300ca005c03381a705621e3c15183e885070fc41b0824b04be024c14183c387861f2a141c3f10a76172c1b0824b012610b421e87b5059a33647338282887b14ec12580370072093435d82190f2110b604987b30d761f52212c53b0d750fc618686571102097c44280930f8e0d8403280630026005c03380ab034e1fac1588273054617941f482d5100a0b3436a8e8b0db21b343f443e998aa08a46bc4361861a024c1b083e907e21f1c16a87eb100a09cc16686d504561b643f48e6101e617bc14d82a30cae22021f8c65706c214ec1f4809307e2109432d87c108a2215c3de44258a76173c35d855d0126005c03382d5034e1f5415185e519ae1d1c4ef84c90e310fc604987c90d760b5440343e98cb63b3c2f887e086c3097c1b086570d210d8612f830d110a097c009809300c602ac3e5855d0ae2019400a836105aa1fc407b880907d221dc2fb82ef05be30a21f4c5ed0d9d0d8632b86530cb61f82186c665006e00e43a1825f0126019400a801700ce0c343d4888b05a2069c15887ed10c621a40c280f71ced0c3632c803700721d0c01687af04be00b444982d101261f3c0328063002e00e40338069034e1fd415882a31aae35dc0c2819f10e613ac43d425f8caa097a115c1e304550aae2e88f0a8507024c0f181e10f19097e237802d10de197444785c90cc2221c26c853901261f3c2ae806700d2141c12f87af1cce092c172857f0e9e1bbc24b825984b2216a12fc09300c600e403381f5049a06141378d54805b0a0c3198283005a0d8412f82ab061a0a0c016824d0cba2202186c02d05060c341b0c65d0f510c361558283005a0c34031809300ce09bc01c8185088d0c36237865d10d100b6141846f0556097c049806500c600dc01c80670bfa0d84158802d04de0c34433879f049a0a8c6c28d4f03fe301a186c2ab0b920c34390806700ca17f4158803700721e940c282a31aae07f4600430d80c60aac049806704de097c71887830e4601942fe82b10bbe2e7c3d282a3061900b61b080df050600b42aa8e672032092c0f483e9173e1aca1b0c28306c20fc42aa859e87e3)) (q (ReplayFast.packedGroup 6 0x2b61e4854305f2001c1e683c70792195c0368247015a17e4270839f03523acc25341a98c6a146c290865308520b540a080cb1f4502b612385f907fd013e06087c08093195c2bb80ad0cb60cfc7fa81a90092003468881bd0e163482024c04f036206e46a585290092047c04f8076835306c417c8007067e0f2431a80cd05ca0e543f48f89028216443ce805d01020974106821503523f3429a82f3005514a60278d2b03723f846f940ad8cb602b432b85771fea1edc63887dd001a14a23dbc57705f2001c1e6833f0792195c31a80cd072a2062056c657015a15dc006839518e214a6688828b1a450e5619f852905c21272056c65b067e195c1ca80ad1a42047c3db4395815a0e5463840ad867e02b417c8007079a0f2431a88198a86205e108820d042a129c82685710a6920560e181bb038220246b048079012201a408c08d0055203624785c2901306c47f387a0900f06f40e28d54900331c42bd8c7c8f570e343d5857b0fb91f86690857b1a690e561438d2284ff09fc09941019a8a1a7466140bb8086010466a404d8652043c05f804d01f202ec6338b45195903e6020803d184902ee1448800809b02fc34e87c2800b00144038d35037e344a002c38d1a8a00140268395017500161c68d450f561f8408080f90d3a001466040bb97ee345c05d8004872b02ec1ca839317fe2fec2498a22900f06f40e28d18900b01240e480768ff31fe4664828b19cd200e4018c9f037e3202401c1bd038a322a400c28518d51ffe0de81c5199e053c62547f9850e0a2466547e983621fa43ce47f58f5e40723f8cd0702aa336a3f6c151184d07ae0f581e5032106e66388d1b1a5606e43ee472d868e1884396866a8fd741bc20f47cb8f9604ba3cfc021004a04ca080c10b0212040465d434b829e0d2c674479d8f3e1e7200cc0190265137619482fe89ab139426e84d51579031e02280c68fd3012403b47e198f235146398c6517ce31f463b81050fc11ed60b387b48fc3071400240b78fc202dc05f8c0a8fc32fe405d8d268f871e4c3e147dd9a4e34ac65c83310d391f660ad8cc28faf119c3eac15118611f3e087810318d11d363c9874c8b1316241cd8c528f9713445504169987a056c65c416582ca05a403b47c9868e107a0d7c53b0b8e06ba3e3ce850b9a3cfa3e2c49b0aad1f0e60c8c6f029e318a3e0c0b318891cb6282872d00ed1ef62ab862e8f7341bc76f471f807a30ba0fdc1fb0e3d1ede20f82df20dd1b9e60e814f18d905260a486e68f6b0d0c23c83a6823731540ad8ce881f32fac5fd832d0d39025608d80f880031a0c00080948f673fcc7fa834307a91ebe17582d70cd51eae63e869d198d1ea62e98de08f4f0ce41f68119083d1e962988527070d1e8e1088cc48f431e843d181c3036a35ea3d1c7a11ae206e46c447a1836e07140e08d748f3f06e40e28d1c8f3b347c0db8d348f330a1c1458d58869700f45f98cf719fa33e403c81c520e61a0c1a546cf9ede0d82218c27d086116a6151819f0d9d0a96152829b020e181a25bc2d31c4612dc76985a88dcf32cc681814f18710526373814b029230b23c9c14d0f231e440ac87a68f2330d40ad8caa8f1f042c33e478d865200123c5c33d074d144e2f783ab0872144a3c4c4d11fa11dfe0f284890aa614d2278c1e109e1004e02280128ee70cf47bb47719f1e3f523acc75d054622023a7c07120b11d3661b8cff029e32ba13fc02104fd1d160bd81aa8e8736d46b684931b651cfe13a873e8e833434687836517e908ae126822a818f031c03b47398dba1ce43448a5c84ff007c13f473f84e625ba38bc049039a01da275c4eb0e2d1ce622e8f7c8e4307fc38fc493030d09be037807504dd1c5e6b381fb18211b7622b845508a2294236ac39113f91b3e2f582988d9b41044ef40d981b6036465946b58ace0fca34bc5cf059a42b22cbc44520ad160e6b18d9b051232820c3c58311f21e84456818711ee198c32e88e911ea037c45d8597089e23720c3c58311f222b43d08697030e2374221856f1176037c47a8665118e23cc21d85cf09211a5e2c188f9115a1e844748667089223d406f88bb0ade23740c3c58308ba23e20b7c16f0366061c34b80988b07160c32d88e88b07195432c865711ee23d42e386cf11761ad42c1876f1bca1b3416b889d115a114425c8a6311b91b3636a86590caa23dc32b88f50d9a1ad632a86b511ed1b3e32a88f70d6a0b5436786d5a0de233a367c2d50caa23dc32b88f50cb21b3647984031112127447846b58876231a259c1c31bf90f762f1872f0e463c4425983dd0c051ace2b08f748d3f0f6434f46af85461794303469f8cba18cc34f86550c8e239c331845111dd1a7e34f86630caa191c5458451154d1a7e34f86550cc604bc32388828d3f1a7c35786610caa1acc44689ba8d67198432a866309920ddc5688ab5089a42f2357c4d90ea21c943b386550cc61df422889aa8d3f1984323865515322a7426c87510e4a1d9c3be899e8c8f3ee429186468d2301cc765468b8a7a0e4483c46858d0a115434546858d161a1422484430d111a3e19582fe8d170ecc3428449088629442288a5c8d13116c541468588860ecc224845d08be115c522467988221034097435b8a7a1cec1ad873c8cef0b247c685bf04fa106a15ac2cd056919d667687848ce7154c05345a58062) (ReplayFast.packedGroup 6 0x6209fc5db1f09031632b82f5000a047423d82470caa0b8c1748f6d1d560cfc18f80750d0e03140ec82670ae204fc09d813702be38dc0cc81751fc207ac1204199833209646cc84eb0e86061a0afc33f00ea091c3bc80ab004206440ba8259001104fe17482e31cea195431a804f027e02ac73f815e84b309bc12c8d6e84df02dc2bd8d8b059a0b4413f88bc82bf1bec1e78f43028a427401280cb032206ac2ed87a10012057c137827f0586030417940c5800a047423d81d9061a031417486571eda01d419f82ef027608642708161096240ba177c6fb05dd0c3632b82f5800a11ec1238f6d00c201d42cf42f39aaa365c1428d8885870964645869d199d09fe05b84d109ad09be0978391147e0b344e5415f802215ec0af4267800a0996171906f1e5d08e648182cd117908d601583b705ed08ce21b843b1439076631087c882c342047ed4005800a195c32d87a702c219442bb81d907960f1476f9063081e14b47c990a083b340c40a041618f720012004c1610012328c1448d668353099c175416180120a1c1428c8682bf09646b541018a7614fc4ab40b7958e380c55f402d8b9e2962004cd5d19360a2c6ce40058cae0014004811f04dd0026016849d05ea00140048657016e0e6a07cc26505d502de0a382eb079615dc05b81cf1fb6051c01080251da6110c09940b7868e3872016c65b0c9e194417a80050012195c31a857707fe110c1e583c505aa0b5c09e827f005a02dc07c8347215103e631a804d00da3a841c340b786863d847c9806d215601367ed8f571019005e0268016810b010c38f40058cae001405b865b010902ee26c88fc816f0b7c002c65b000902660d881ad0f41023640a8806809b02f405b4017816e030405c8bfc800b06a400486570aee0c3424e84fd07360ffc225844307920bac1468005002e0bac2bb849d09fa013412e805505e501360ec82eb083e15dc24e84fd0c6a155c1a58db5017e013402a823504663afc2da837f01760404046880308521a4c350846702c5023605f84671cc9013605f81d91852317c5f287ff0f19005e175804d002e39a412e8055070d013624e804d09aa1f2c0ec82eb0c6a15dc2ab81610ae23b3c83785b5048e026404682c304c204cc01280d7035603e411c837d017619f42338ca881f31f2c0b084d501f2057a002c0051a7d107e0188033005e2fa21ffc009028d0e6e004813c861b195432786510352002431a857705c20b5410c830c8647001c10c8aef173a2e943908b76861b051c09e84430796155c8128e2e8353196c2bb8657061a0c8c1e481a8864712742ed8175095a1a6c28d8ec6835315dc32b830d093a176c0d4832302ea0f5c1d9869a864715dc24e85db091218d47b1906f0c9a137c3ad869b214a129a0d4c49d0bb612242dc85c120de06a434d84a6861b0024327863505aa09fe2ed8489028e3de42ed8489028e04f422180cb04fd0bd600483c9028d0a0e0a88ce084df0744158415f8f960134373815f0cf9083e03a82b082030c8c141404d89b6138c2698abc809340740a440098092013409c86fb00120b7c76740098092013409c86fb00123b3a027c5b10e2100262bb8009019e3d82004c5770cb6195432b82e10fea002402781530fa9013e3ec8c448013013409c804905aa08341eb85db0aee196c32a865705c21fd432886fb1d7e0e6c1c383830a420ce402781d9037a30a42bd81c10012141c855806d1ed2150a027c5db0aee0404027850721763dea004c15318421f5c004420d87720ed47d1404d8cb6195c02682df010b047c15880750fd5013632d86550092195c31a857702820f2c1e287b3009a021417587af0fea194432782d5070e14b47b485c3093e414406b8791041a083c0ec80f918521e4c3a687c307fe0704194867c842b03ac2854085809a15dc0a083cb0cb60f143d982e104ba127480e8571070e0e0c83782f513d501362bb81410796196c1e287b30092195c31a8f43010a0bac328864f070e1484296862f0b8601b41238eb31e0a013c18687450f4230a43c9820f009a0ffa042cf43198a0214762409984de1d3c20f404f8aee013c10a81010a0a026427e4215868e0d0c0278100841f053410a4189842e083c0c483530a6902662ed8fdc8013058c350869301320022270cfe11c9a37ea214c0990ff1040608081b881f300fc07c43ff9876053c65a417b82f600aa080cd451a961eac08043c78ae20e1c1c1834f06390e5605f83311cc90bce0a98c2118960a2c62d421582a232da05dc03f0175083605e85888373200463c404f809e1622024c65b009100261438009000502b60a68cae80930f3419f83c70792195c02480ad0fd60f241e3833f079a01242bb8657015a0be40038635023e0bac1ca8816815b050417c800705c2194410681b921164132024c0490cae3d0c056824720de01b417c8007079a0f1c32b824709c23acc16f81510ff2054c60b41d982121f3a0dec1530fd902b61e485428093196c024824b05f2001c1e683c70792195c2bb8655015a00340de809f1ed20504205820d05d6047c0ec872c841b18d416a864f035210a471741bd8c6a0be400385770caa02b43e28657078e15c4317824704260c34024824b0f5e11ba056c04904960be400383cd067e0f1c1e48657015a027c0a08f8903720bac08f87ea837318d416a864f211d))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc5bf8721176d000600782e90001003e000852f0a3a095c09d80018896003c2248001006a16d4292813d009a3d1c11087d51d86088400e800705f219ac39682630b26317433d83c1201604ac058404d85ca000201ac01d0a4a14b42c6842f1ba5003e0008489091e183c17290248003001c01a852f09121474187804d043e02e40cb8259064607ec0fc81871e620cb400780bb092615dc5758b2104b6042436080011ffd01361878449000e0be42da85bd0b7612242d68243011a07f40cb804d1bf607d45eb807502720274285821505fa035c55b832110da09fc2bb81c716ca2c7c1438b6084ff0c8417e801d000e0be43358ff3000a1f240e3827e8487400c0fec139061e1494297851d043607f42ca80cf01423d0c00f82fd1b7a090a0fec52f0a3a086c292852d03fa404c19b8f43071507f6297851d043607f2187c01d061e122c24784890a5e147410f8e87091a4092245c01d0912122c30981d30a060d1c17e46138a5e147410d801d061e07f2246c01d0912122c825833b201d02ee00e84890916061c1bb80bb11f506ee297851d043e001c01a82f909120c8c0dd81fb03f2061c3b58043144d0966297851d0436001c17c84890f9d095e10f819705ce40920cbc489091e065a0fecf43158102c600380350162399200ec3cf03fa007424784890276184c0cb9024803b007412b81fd8c4a0bf2095c457025500761e782fd003a0d0c244848f03fa065c12c86652025071e003803501621f54849876b1649007617e8621000e0be45ea87c90c4a00d4244848b091e12342d6808d205a27ac0fe8197032a00740e381f504b221b404e802b01ae09fc84987d5164a2ccc5e78b2e83fb0bf4312902483f307e40fe8aea8fab04240878b268f9f2d6c5668d73030d1f2e023804504850886110800709121f2a0fdc00709122bd45be81fb179102e60588b5f01722ba23e4c0b116da03045af41bb8f92303c0dd8b788f972d6c5b28ae90e422dc23e4cc0f17311f1e030805b074d168e2e38eec820b018402f85a28207040c5b08105166d040e081810f16751f161da8ebd0ce51f0e1db83d28f2b076410c81eb1bea0652107c073041d1a1e3438a428e03177c38086068b57366c67582971af90f562ed83d48a8b238c1268942845b158c11641b7838a06da1b2c545021e0d922a2cd33021631ea235c46b1df50e6e4b487951241020e17e83d50b56020a123c5451a7506e6123839b050e06e23e0cd290c0234aa3dcc417082a01da3dbc79919060a1464c453597ae14d23d9c4d109b225422aac32f1bf9151623284631a7114d60f4855503b207ac29a4209830a151410446af88061aba115c9ff120622044b289bd04562b4a3d7c5cb0d5d10a629c84288b23011402585908f57120c2b085d08f4f29cc151898e8f3b17a42f5879c8f47171c2e78ade840f14fc12681df040d1e867518f08816f02dc56146038b8e180a3cec5df13191e5648880df12c9066613a81988f27283c06f8976812709cc04942b7856e3c1a14acf09052a0f7238ec71d0af91e4636d856b09b51e3626c87508f1715cc01d4301816a0c020b4c1691b5d1dfe1a982348ef334040ab8cbc8eb7084468141d185e240020c8c1d103211d5e2c9878a8e9b12242ed80ca8697176c1a547458efe07947f8474387a20cf476c472d84c6015230ec1511965184630e86110b8508460ab8cbe80431e8c108802103e51c7e31c82d304ba388c175821903d607643bf81768e233b4439c470b9e86051a0dec5530379162e4e38a2b01be25ea28ac58b05d50bd628a82f512c518562ba877e8c13185430485c28d430ed4155469d80de425234dca1301e626020edc1ed05a6076a343c9cd147e037c4bf467d9f5a3fdc2ca4673876a0f4a329c54f1c59194655389e901be2682326cab513da037c4d24623a10637322cfc79f0d52038440845918ace0e2a2c4ca9b21722a7a190c007065a0c845ee4557808a012c1c1453193c225047d389988a53159c8534527862e00aa269c4d3187d146e0ac8c428a0f1fc462842ed85da0c8418845058de20c42275c4eb1692056458444eb829a054c58243e187c2310226fc5410f8d11de29f8622851b11dc146431989ee0c621dec34f0779136e2ae8eb8880f173c20344d58ab222d2269c15102a630ca256ce511a4912ae021803d18c1129e293853107150236404808c88f70cc427444299dce125a1aac6211e2d03160628354883f383c708879487ff230c12689268793063c09f439b8fc234c21becca5193a0a1464443658212327218cc18f0ce505ee0259049063205ea1aaca3514610d2e7f284ab014200840b041bd831a12b20b4cdab06ca304a07ac1bd02d102b60568c46810b021407a430d827e06340af4085810a324c1428c7e8487090c58141b7836e360217ac43511c90bce0928eac85df15644ef408181020282161ccfd1b060a5c6d14247848e34f210ac5bf0b7a0852158c5e30bca17844c4408581ea0a2c1438d4e807f00fc04240ad82a202b2046c08d102a353c0df8d88823f047c158427f9a862d843c78b1e84df075c06342218a3a14bc1104267876a0d5484642598a3a14bc10f42479a4615ec69c41eb8a423b8a0ecc51b1f81057e1db815e8333172c3ab887c818b13642688a2c800b001417380c5000a0b8c837415f8bb6430c0154019a0a6) (q (ReplayFast.packedGroup 6 0x276205cc0b91cea246205cc0b90b2610842bf40b98782248c05c865512410f062af80b90cc62482177c56b0c6a17ec18d80130ec61a441e040b98b26246c2c6891d0a7615bc2e383b30b3e246421b863d0eee1dd43988723089e248c05c846f05dd02e62fc846f0171167e48a8593123615bc2c6891d08760e4426a86cc8b2b02c475a89de8b27164c6f3845d1231164e32d89228b231124712458d8b1a19a448d458d88ae1964491456f923e199c48f86571246157e22b891a81f33aec6e38f5702ee04dc07c455787563c641554551831a0d22261c5cb0bbe2162009c31b002511d608c84c2812b046404a447388e611d4238847e86ff0c140154045808a0dfa00ec045003914de02287c28a3301143dc44f9808a1dfa146c045051908d6022823482bf01140af4189808a06220d4c0450351096e022825a82cb01140b244db808a2a52261c0450985002e022800a876f011427c4127808a049a110c04504410d5e022835686eb01142b74353808a0dd21a4c0450abd0ab60228550844f011429b41a1808a14620bec04506a505c602283b6805701140154077808a01da089c045055902362e3853b0c7a1dd439187770e761cc4241855909a20f9444485e115b23c24046851b0afa044c1a4817d0e7a1ab41138171034102362ac84d1011a3f2c2be44b78a7e136a23ec1511885011e3338880808b011422e804508be11f402344a78a7242ba023ce75008e011223ec4a71bce20aa023c45d08ae20fa022c557008a011c2c8847308fa134c2c68591104e164c4288439096d164e6f385918b1a21842ab87c70b220d4422888508b1b196c32c87c70aad131e0ef87aa896f198c44a44a7881a12da000c0011fbd0e9609883de873f3dc4764839f07a10e0e2f686b28153177c7db8fe880273c641a38e27039a17ec2b684c707663c1408c807700260e0c054846e80270ecc78281191e3210442fd856d098e0d1c71381cd00ee0e940098f17094e176c0fe457f9236245c22689188ac30a8c6c2452d8ac214b22a4c77b030514be6c984651a45131618d84c48a5b17b40cf87328a4f3e5474f87ae8a4b3d5c152421583ca085215bc76f0e26379415b451d82ae33aa122c5750489146e0e081c50afd0fbe7138f190d3a1c5a06cc0d90f1d05566848ce902aa31520fec1fd07de3b7a076c6cf01d90e7e1fa85db073d142e10c81d903d61d12282c27d02523a0a26dc1df049a136a281c55d09a21c7481b40f381e60c820fec1fd1b7913c67198140891b123416882cd116d12364f282cb11c9080e2a4848d0dda080a25bc0471d1912d60fe80fc896703041548554820710cc08144b182fe12d2155c4b10556198c50842ab8556284c32d84b08833066c125878a861b171c2ef85a6855712c4155866914190aae4bb85eb0c5612c4409853b0d1a1e143c187810e7619c434b82fb1baa270c21988c1061a282437187e5141e0ea420c82aa861b07a40b5855b0aa612cc25b8141013a154c0f4812902be0c340c684c91f5112de170821e8967371c7698129025a057a23fc44908fd12c625886551426115c50344b192ee12dc50884b31426195c50785e5054609cc2e784f113860b3415a86cb0532066c25888c10a923e6a278ca11140e195c50782a30b9e39145028659086e283417d87750e46024c7848a0a8967281c25989c31c8a13c225bca07096e115c50944f1889e281225bc977124a28442e78a070cb2283429d86bb13860b5432b8a0f0546335c50580930eea375417d88c1086e390c50244b392ee1e4c32e86971421124e2fa85d5076607ea247c5cf1baa0b44794448d8a9218fa245c48b06ee256c26c895c891725543d989528913171c7e94431839634120e3c1c708ba117c525442f8a8e1504517441b824a0ada1e7c4830cfd0f0618d8eb10ec60e0c290806b01110dfe1698e371c463b4c094812d0a4e10c2191c4c91e3228e2190c5e51e3d0c3e26484d11afd0bf629e854b12010bd61d98f54857b3d943a5403b8aea00ea000c0010c210a960008608852b0004329428d8002167a0c4c001031109fe00087bc84b7000425b40958002025212cc0010ee1095e000862e84170004105416d800205b2121c001212d0886000841a842b000415e40cb8002032a108c00106fd07f60008f8e8113000404441fb8002170a0fcc53b1bd9064e1e18e6482f705ec44040af815e064a0e3ca9908b629c20ddcc55189a0a5c61641978c0a12cc303401d8a9e07a400e419394ee116c54f417b9532266406f89e08163171c82d87750e461ddc39d853b11120f9426a8ad91e1201040da8393016104ae1a6853b0c56416c31d85a10eed04163d080ba8207171c82d87750e4618ac2ac84d1052a0f9205dc5e1011902e63c489de8163044c2aa40af88ba41ea046c559206901863bc814d02a232c2026c04d0c3a1d6a02fc05f0a36340a02fc14d02a630e202ec46105e9016e13985a8809b0534108404b81aa1d5a01ac5e50549007631c8676803316e40bd400f8a9213c2003c5050cdd00061e78001001e0074082805f0a5e122428e848f02760ba4171821f0326001a007c00108920074082804b0642011c057805d00b6017c030852f0b7e122428e848f05fa110c00787c7051a15dc01a81390032087c6e4819305be040c0dd40358f960002007ce1f0001001e003848917a2) (ReplayFast.packedGroup 6 0x104c20781a081b7117c15540d780aa050a06ac3c1015e294406b81c70ab61ce43338a4d0bbe171c20389d10c72260c15184c30dc6025c06a8a47099213440f485050aa6176c7c285511491035e334873881ab035422e845f11990356473845b11b1034e2ef855b0cea383a044c567011103461f38382808701d402140cf8b9609da066c5c90ea9031e31c8534817f18e41ff40bd8a7610ba05ac0131f7d028e78c8e27039a0c6c009856d071608f40d385fb0ec601ac817408b8c62066203ec20b0e8901960be806480f30b4445540598c8e0d6202bca0105962412018cb2d006101464b482d11141012e64c8c8f052e31b2021c5db060e3f6c0ba4031858a09f4760402f8f6e160a00fc51d1a15003680e813c80171a0c39b40078aee1a42001c3b3073d00060008b6305c62ed2000c00102a22cf2000cb2900062cb45a780db00022ee408484831e5e0f6c00386f305da2ef41f68bc51ee60d82003c00300022ee4372836102162f12001cb6300062f14818814d169d000e0018b2900022ee4084832b05fe1b9437087090d32101482383db0169000e00184651789000e5948001177204242408dbd1dbe0fb406b80ed177900060018bc1000e00042338b62800304547978ec101c6002c0008bc680173cbc0038b290062002c5cd8003178203040e1820108c62f12003c0031782002c5cd84830902001c08a8f2f1d82038c006870300022f1c0e183310af6139a000c02516522b84000400d800e3b0407180251e5e04545948ae1001a2f1c000c001174e0a8403c4001877e0002006c70d000e3cbc1ed8b290062002c5cd80031782030408481c3066208042028bc4800f002c5cd810916c6001c3528236800f000c5e084850dea001c76f83db07da41ac5de400780062f045e2832f0e061bdc0038b2900162e6c0608ae1003e0f6c7a890651f922e9c1ce8327051215dc5e38b7b054a003200fcbc5165240cc5a74007965200c40058b9b00062f040608109165a3a5c8188e3316c62e9c5e283db08da070419780a30e1e1c3437481f71c720a241938bbd00822dec5e38b8d02e6189a001c003178a2b841e681fc80070cf40058b9b021201445b180bd003e00bc594804b022e2e9c0e08007177a1194144800316f60ccc0e88bc6800f070405e8043064a001c71c83db0d2a1fdc07e4007890a120c1928006809701dc3b680cf027900be0188b28803f06c4038806d00a22d8c19e800b1736121c242876d01ee03ec5a7801f01ae0f6c594802f00622e9c26d84f3178e2e34199804100961694589807d0115014619e800b173604242438485022a0e5c59680d303622d3c7978ec107b6007c06b8b29006200bc5d384db09e62f1c5c683330082012c58980b300fa1d4a025c48706f603fc5de402f965200bc5e381d300f100be5948b4f064e1cdc34980568017002c19e8051174e00bc5b18397039e01645bd402f801600bc0ae804b09e102d67198b4e80971124025402f801601445d3833d016a2f140178461009502d606a811908ea0d4c40281b1039e2f1c5c680b516f501460ea83b6805f0f6c02880a3066600bc5e340a382121012017cb29064a00ba03cc28916f501461ed81090e1e1c1c72e86e90de21a8c1938bc700f201440b14079965212142418311005f2ef414482f120022dea005c00b005e01e41ed8b6317822f14236832f017e2f145b18109071101e60058b6300f22c4c07e80e102962d3a03cc07915e601fc0518bb480f3002c07e8091044500be0058b6305ca2e9c5e08119067e00bc5e3826f02a62c4a017c119017e04242438485038a0cc402c8b7b039e01dc06380cd16262bcc01e802f1f0201e4100821d011501661448b2880170b945d38059178a0cfc005822703922f1c0db81cf171a2dec76f80b58066120c240832d0402069437c405981a204541728ba7178204242438483065e0d044028077171a06c40eb81cf00822f1c5bd832700661cd438d86e900b21ab41ae80b503462bcc589822520350d061978115090a120c1a08335178e2ef419387350de241fc18843b7867a035401b4361890a120434743278906120430081c5066613a217fc48509020bfa0e4c1c9044d08061f68bbd00860424196832704010cb6242848307b60fb45de83270621042e08c848509020bfc26e8361063e0cb45e08bbd178e11e406984af07da0edc7b6410982162d8c0848b2882170b9c5d3810b16511636636815b183915fe675815b18ad05663738c7482af15fc0ac8157185915fe61c815b196515be2ac8746884f0ddc56a40dd81ba036c21343ff877209f40fd435986b20ffa2b5c24d083d0d6632e86630caa0d6424bc883025d0d6634f866307b20d6422e849686b315ac34f845d008a0d6434f456b8d3e198c330853988ba127622b8a7c892f115c53c446f83e204b416343ff8caa0f06331873886b33fa43c287250bbe120429c85c909b22e7c6e5861b092e092c0bf8e1b0cc60ffc1c883591276370c46d4103820619541e041038cb6040c237907113a511be32c843b020611bc1c8907105ae195c4eb84d5093a277a237c10320e22752081c1030cae0f6c73a846e8207196432d845b05ae115424e89ed13ba25bc4ef81031c95157e21c80b088df275c22d89e2804f3b7c07e80fb1ea20f4c1e8802700e63b5a1e0c65b1cea27944f89071089a))) (q (ReplayFast.packedGroup 6 0xc7602b8a9a8637015c4f2431180ae293a183c05715210bfe02b89a885fb015c55642ed80ae2aea16ec05713810b2602b8a5a857b015c4de42bb80ae259215cc05715bd0abe02b8a28854f015c4b442a580ae29a213bc05714ed09be02b8a0284bf015c56b424380ae29ba120c057148508fe02b8adc847b015c483423780ae27ea11ac057153d08a602b8a96844f015c51d422380ae24aa10ec057143d086602b897e8417015c4e6420980ae28da100c057104107ee02b88c883ef015c47241f180ae235a0f7c05711d907ae02b8a88839709f401540e58c4a199c32b86190c6e0abc1218f3d0141030e34b89d28143110c388407f80ae280c24788be809b017c026813d203a01fc06180a103ca097406382eb03963f24747802501ca02d40d541d98396047a0ebca6709b2297a03ec07d06f9074e3ce8e0e83a307440e981d7116507460e888ab03a622cc834845d1151075e22f88a683a7074432d88aa83a3075c0e981d91bb6074445441d9888622a40eb81d303a317e475f81d083af115c45941d383a639d445441d3889a229a0e8c0571162074433388af0b8e074c3c086710f0e22920e9c1d31166074433388af0bbe3d9c44b41d38cb6074622888aa839f015c0e78abb08aa29da0e7c05708ae117c52d41cd825a3a0a0e4c6d5139d07162a584c6838311540dbc451149906c62a38a3c834b142471341a383be1adc1ad820683431bbc31140cd819a34ba0bbc5e102ed015e33180568333238422d88d2830b156c15e857c82ef13442b740d588be117406a41718e461b148448d8f019d049e0478b9f1b961c1415384b2803300642604119877a00aa08ac1150289045e0b881268007103400140638c82190c2cc859b0a1a018c15d4109856a1b2c19040ff8aba42d2066cc55029e33a2013c003004d022e02b866a80b303dc070814080af0164066808b0c92015c22b858a819b0164045865d00ae033408481170c6603fc33090090eb9045e045805707b2198404690750eb9042606680590116015c4b785cb0c660f64451866112e21d7426c81850ab60e4421440cd8116015c06f80cd05460164045864900ae0f6433089e9011e1932066c4570117066432a869f00ae18cc1ec844b0cc606840458aa702ee23ba045c0570d3e19540cc863307b20684225808b030e09d416581e1019a046453285970806048c15d86d90e461ebc08440cd9bb61144545408b822e066402b86550c660f6422585d90cba068c04584d90b920e442bb8ddb11ce0d3421a849505f23aa42008413081e0fbc47f868b0e4e0332045c6550c66068c0cc805709b2120434f83d90342112c2ec88d90bc6100c04584470752420a0d1c19900ae1a7c32a863307b20684225817783c20b2c3c681770e52048c35c8145012208220d0c8bf13ea1e3439287670efa25d20ccc6610caa045c34f805713fa18cc33183d90896172c13a890105fa2ad45628a7f03c20b2c2288a990bb20ed42cb83d702460be415d902309310466545844d14c9045e32a811707b228ca08bc69f022e19544e741178caa045c3308a3c822f18cc08b86551196288402b812502ed045e32a8663088a045c08c417784ea1e340f082cb205504666ed82aa822f19843198057119628f4515878d1f3a097a02bc65d0caa046452086550cba046408b83eb159218cc482869f1402198444080570d6e1c9424081e1059637343a88e95041215e41af908680af2804319890503c21b6c2cb805702460ae208cc65d0cc6115c09741178cba198c32a849681ff04bc45580df1171023604680ff13690426084808d08ae26d2046c08d0cb226ba084c9a108b6379c4ca408d81fe26d432a89b30c56195c4d8810913421f8c3f3845108aa26544c38ddb208215c4219808d1359042607f865b136903fe07f845d132903fe22b8de7134103e629981f103de08d2063c23f09460902051c1e5043e147c285407d93de357c1458d9e8073325c6488229183d00a610c8fbd01fe031c014803900fa0b8c07c407d9f7a0864305861700fa05dc17582bf027901f631c868503f500e60a381e900523ec43da81eb03b2086431c82e300fa371c7eb838680533ef410c80390146031c08c8117057e0b8c0cc80291c6617d408441998146031c08b82e3023203fc7de8219033200a43428114822f086476981171d75046610c81e91f1a0b2408bc79503a63c9a051c0c703d2028c08b81191e4e0b8c6e4411984323ef40f4811702ee0b746e441178146031c31c81191e4e124c06381d9014608647de81191bf636b40f48f2705923ec40f581a10e3e03241c58337063a045c1d341a18cce031a01cc177007106660e986390a49028e7de821903a60d140f48fb10a02031c07f81eb0c723d5c6e48667054a1a14051871080530bac15f80c70cce03fc0f48fb103d63ef410c86390052074c15286850e220fdc19d8eb10a0100a6063871f04323ef46fd81eb03b236b479a8387018e07ac0ec8ea100de01b41c0879500521a9c1fc831c82e726741518a9a82bb267c1518a9c829b0de40e340c783d23ec40a680ff018e05ac335414d83d23ec407f80c71e06051a08cc1e91f7a08640bb82df1b9103fe0ec82d501fd045e03680290f29045659681468217306c0a98151182d04260a386390baa07ec1e2862881ff3e2c75d40ed8fa62ac455c8a4281c7) (q (ReplayFast.packedGroup 6 0xe9439d86ff0a7614140f486390aba093c128849708c205ac3a4801b010a0f6c014901d09a63a5c6de836500fa11fc10b849f071a05b462c80390afa3c4c255828700a63692042c06903a6116c54e40178022227c00b8545010a22f4056845d120902b632d82d5025e41bc0f84085884a0cda00bc011066e227c1d28425117900460088017049a259c487866d057501663698780802f00442bb8017003711cc04540178aee006c00b8085015a0b9402c80cda03a035a02cc1f50e9e03a4769805903e603341428d15199a053c62440ad810a005c256901d028d0216008857702d6022a00bc2e305c2004400d853f05be005c04282d102fe0af415d82b903be04547188091040a1e1200bc0110aee022c16f801b002e348465c82db01ea02b480e80c917f207fc688849f1a360a5c4df859102f1005e00885770116118416f82db0c7203d40568ce3159e407475080c90582043c00b806d050611fc0b186a50dee05445f683670732413c799832919be339466e821109360d5200dc1f5003615dc6c5874f05d2052c02a804c829734dc62b8cfb02961db4685401b85c60b846918def097a0da40a98c4e801718b40ef855d049a14fc6ea85cf0dfa1ddc37582030d6e1afc39d859d0bce0604103822d08ee16040d1801b001611ea008c1b7002208ac165842505490b2e16580108457004416585f700220acc0db81f50a7e15dc35d822a854b004415981b703be093429f81f50aee0af411587910c95004600881b712e60a943bb85710d7e3c944ef85f7096d0046008823a854b375419641b7802206dc05c823b82563b3a0f8c44d00d106de48782bb059e078432586df0ef600b2008c2d505c2196c171812f00220aec48780b90367173c1b94011849a0044074c2cb05a20cb2008c52f002236f46f7406981d229d403489d7065e1a5c4c641078476129c1b18db081d339d40db80a58cb604ba034c1f1054a29d416a806911aa390c0e0406983e20cbc1528a750cb22634440800505aa20dc4198ee900d224d472281c080d337543bb873b0d7e1adc168853b03be1574126872b0dfa01a423b83131e4a369c67585810366029408380e8854b115c0f8c12f0cb629d40bcd06d01a904ae32d81f1025617dc2fc85b905aa0e947118dc91dd205e4152845b14f60ff449d42a588b6264a0f8c455025507765a08a60825716e47ae85f9055616e416a82c5026217dc09585f10bf2196c1648985025e29544988a45033e10e41f2865914ad04ae0f885f70be217e42ee85b905aa3aec32c812b03a2235446888d303ba3d7444c41dd89a214ec81b8503033e1cc41f2876708d2180a095c5f105aa17e42dc812b058a04c40e0412b83e2196416a85f70bf216e42e382a514ce388c6e482c51266077409181310aba04ac52442a583e2171c32c82d50bf216e4152833b1212262c2ae824d09a20b1470a8131086e260a19dc1f10cb20a9416a85f90b72372416281dd024604c419d845114950cee2e385f90ab23ff4497812b886e04ac15542a58b723d720f8c5f10bf216e419782d51d7607c42e5838b054a196412142a58bee17e415283410be20cbc2ee84d10ab214fc66b8cf10e8e106419d42d989961a2c70982d886ef027c4fb418b831625aa105c4530555062e10589cb0316273c33389c7089e27141bb896105550dde4e3818b08a6273a105c18b139e082c2e385eb05460ddc4e4855b1c1a025c3c1830f1cc203cc155437786ee19a44e343778316115c4e7418b8316196c4e3418b83161154155418b8316195c4e5418b831619644e4418b8cb6082c29d85770b8e25844e289c7086e18f43bb90710e6202e417789df206e25aa072c0e50c51029e27b818b014d0dae33386690cb628044fe89cf1bce279c22d865b04de379c4f38439101611842ca89da80ff28044fe807f12e90a462288ab4851703e416341c9944a286c21b8226837f056c193844d0451056e0df815b08b62a320dfc45b14f9056e05e815b089a286a0adc8810bc610ec2448377089a2a1209fc28718aa04f474b8c2d01bb056c23e407f84de14ec2bb85cf00fe10cc34284490886416c4e789f313ce1ddc3ba81c9069a1bfc391836b0f5e1df417c840107aa27d203fc26f0b9e03744e7807f0eea06fa03fc2a304e601fc13785cf0d8a1c8c14890890efa05fc264813f13e906fe0df826e81bb09bc2e780dd08021ebc3b08671139e06fe6dd878713e6379c4f340dd939e09bc2e781bf14b21b1c06e41bf8bca0a8c13785cf051610f44fa85db0ce60f4c76489e70752276c226863b1d9a27ca06ec3d105f209bc29d85e50b9e203c52c80cf0eee1dd43b7865f037e1bfc391871309b21ebc4fa85db0ce6279c1a68439074603741c99042860300f41804103820627220b9c62b1ded015e02b817280a3015c02843b580ae12321cfc0570f4502be02b80ae873b015c343439b80ae16221cbc057073502de02b80b68457015c115438b80ae1e9a02ec05700b90e2602b896281db015c076410180ae040211cc057047109fe02b827e8707015c43c438180ae26da1bec05721090d8602b8aa486bf015c749435d80ae38821adc05715950d6602b87f286a7015c3f7434580ae26721a0c057131d0cf602b89448677015c49b433780ae240a198c057147d0cbe02b8a72865b015c4ff432780ae2aca192c0571501) (ReplayFast.packedGroup 6 0x173c333890b128600e420440bd817e0f6c0298047054e1f340638967017a11846fc89471d6a24b42af895e817b253c2288947208202f2063c053017e031c7cc8946818f014c2288667129d02fe02980c7127211544a780bf20da251a05fc45d017d031e025906d029d02fe22d8938817b0a9c4b3894f12be24b429d85c70ab2134405440a784f6072a051c61703f900662dc80188107075421840638a7a03fa025c64901a90126088846a808f018c0238421009602fc333888108c2018c06380a701461dd439186c5008e012431580bd158a1d7404187590fca09cc3d7828f08b60ec40b18e6e817b029c0318449008e176c22d8ed514e1018e05e80470842012403184390195018e0238125017e012415b8062817f01241668049014e011c05f8439017a28f2065c65b0391031e2e78048817f011c21080bd0096071c206844902d602062c88027010102f6023845b08a2196c4f690c114ad029e22e80468147011c02485c51479020e44085df1df226ea023ce75010601240518a7d008e292c44085c70eba1abc3b086711de9028e6f380830146196c0bd40a38cb60acc023814c8107195c05183790105028e3ae808300920f7c09180a3059a3b82051c049014606c436f877b1f29020e041866714f9020e22b86571531011e4b08083008e250471185b1014e2a6424e80b3881a112476440a781062584023861f1281011e0418961008e430454c404792c21d7402485cf0766286c0238a8d085a10ec83b8a7c808f25843ae80490b9e1d9453e8e310f06398402d8046810725844f08083059a0122041c961014e196c53e80830ede37948388530814f25844f089611532028e3ae86970091020e0248b81143502061fb837b09a5012673a822908ba114411f865b064d00de06380a2804704e41e840218042199410782e10b0a0ba428a80210102029c071826904da0ecc09e8cc504ae020c2d9833507e9008604080a701c60ecc134826b04da0b841748049006e14542c2858f027a331401080230106039c184404981020b8413182e9009204f2040c0a70e5a0b84134826b04da0ba40a58081016633ec06e8159027e02de0a98cbe8167159c07080371fb214541c386b50f4a05f4769828c814f1964053844308921ce2053c26904da0ba42a1409981d208e2045c3e118520a1c085400d86d2003200dc577003501d673a86dc809f08cc18e84350661012e29c8291153100fe0b5803f0096110c39c404b807e05ac0258f6d023a059c03b87390baa099c1ab8ddd0a42029a025c03f02d61074045833906860d1c1748528807f012c32c803e809705ac32b8f6c807f001431a82e302d60b9c03a8347067e0ce420e8eab110200fc09b82b10096176c768816b080206fc52b8a670486292c21b80d88097013c37d8b1d0f8a032c02580f91b91012e3ae879f0356058402587990b5500fe0028eab06720cfc1a3831f00ea18d4171816705d20b9c05985af0b6e0f141dc8259028a0d2c04c8573007d02ce17382e3067e0014755833906860d1c059813b08860f2c05e80b702ea3f94797875d1bd616ac05f8199059e275422d89e0817f03ac11b40b781660b8c19f8339079602f479780b6817b04ac05f828a816f05ac0028eab083a2204171833f088604ec2198343068e01d420082b1016e040c07580bd02b603640eb848881d708a411381250e81036644080bd02b6043424440b78eba2204171816b05ce10040d682c3016e122c0ad81dd03ad02ce17382e3000a3aac19c8347063e01d41748145016615cc797803e8167001475582e705c60cfc19c8347063e01d41eb85db009e059c1748f2f01d602660a2803f0c6a09fc04e84f903ce031c270802e807f1d7404c901d035a00fc0dd85070096055405980d880f301e417f4183874a1ce20a7c4571f65017602e814f03dd05fe210803b092d041e15c8669110200ec5008107084a259a083c9bf0076280415c86691102060c3bb873b0e4a0b342e7801b02fe24145208185031e2b244408ad509fa109c083418f9bce3ad454e845b00d1061612e81e50aa641f410f818d031e045a0bfc03b140206cc15c41178892027c04e8116807719a400d816b028204a4096817f05a6388c76985b10b8200ec15c89051baa1dd40d0815f159100ee0bf8e230b620b4c7698669003605ac0a0812d04ba00ec17581d90a6d05fe334801b02d6220415c853b06ea2a744b380030aba290421c85cf20b6116c3bb80690e76381c2c8417988861a820b6c3b3016905961d5834d079d04660de8118829f053c1c4416386660cac26f40438aa614142248e090792010c1828165005604b474d414f80ba10e446d414b87424262087c4f506061ea207ac3c3072903062ae81a2815321946dd40398a7618ac2f084d10ab2172c7f484bf099e107c0c2809701521e0c0da846901820aa414083dd0aa9000e001803908660dd41988233025e196c520845d1439000e01c843306ea000c11984350639000e01c843306ea04bc32d80f5153a000c0bc40f5807204bc32d843908ba0ae201cc0170072035e06b812f0cb641b415c845d0639035e2bb846108a20c7472182d5011502b623080858aee022a01cc5cf074a00e44be8a1d0922290403ec65b08a204ba01cc03900a70b5411d40398b9e00e4487849112cd00e600b857704960bec3bb876f1b7e)))) (q (q (ReplayFast.packedGroup 6 0x1afc39d8e610e4642cc2c084e509c609cc2e580350601011600e80d5055d0076324804506620e740178223015a086471887830e4639842f585cb003a422435782a301d2132415587151371011623080450105022616f86288107113c10e404582f2104410582ae806f17ac2b540318be60392017c2d300310086171801980420064018846f1da6031a010c01900fa00c4029802108de04a476982eb0056183474b862503060ab405f4021808a00bc0108031007640c404780371d750116017807d1da6006471182610b8209f423780a703da15d40be82490106189c04482f6805f00c402a807d00a601140c1401980fa014c00c80850041006601780a5006202c40438ed305d612ec75081ed1a0a388c07c825b1fc609f400c40b1805e00c41758e97007500be0018031165a0b9c0588fd703da34147f0802e816315fc08d82870b190296029807d0109028e333800280fb1124018816b00fa00ec818866708fe000c09683af022901f601880870cce01f425d80aa80fb01f40b5866700060b9476980a3005d00c671b846f014a428c0188156814b0b1c2958523058a09f471b8dc70c7204f480e814901ee01ac12b40a3832207cc175408f9d2e1db409582ea80fb199c00184491da607b40b5870b00fa0baa044c575029e091409d8384810700ac79681aa81030d7c0b0407d8106175a034c0a500fa014c230806920e202e40aa89df12e617e41d9800505ea0fe4185827301de14b2034c45100fa016c29d907100d101f632d81c1025d01a635d894280b701f418e405792ce1aec500404f859a2772021cf7107a20fa417883ac8077037405b8c2c8073014c01c82e1057e00a409c80030c72124c388403980063b4c01c812d018d00e601c80531d7609f42e085b91da6000c096813100561ce405f8625082a105c0d440399d76000c31c80a3006f38cc7698df708de09f418b802a8047040c001401d8432016c104400383d2000c0a5802101ce141431c803701d6051400e810d069e008c845813e806f14146de863903d2000c0ac80e7006e02240a5811d01d600740c48135023e022a01bc0e704b5000e1d280370b9e014c00180390076267c0ae804f20b603b4021875f0d92015c0798a5080af014c4cf8eb51526011466b89468087014c4cf90890efa13240218a8a809f014c4cf87751cc21c8c8448f0909922a4c07990be807700ec09180370b9e014c001803900ae01a404782fb0eea1c8c22d804e80d3118402987870872116c31d87770eea0ea437f872306e202c403480b5132242243be84c900862992034c16b14d61034224808080af014c07682fb0eee1dd437f872308b6013c31d837108a20ea40c180b1016a2aba027c98105560a8c8448f09064500ee0298749010900e6029803b0109000e01b85cf0072000c75d8e430b6209c402b804f025e05ac059806903a61e0c22c8e611336287478e8cd301ad000e029853b0c560b4c001808520da015c06b8a1d12fa17ac346841f0f0613240218a31018a155c3f240d7a0da156c29d862b0872266c2f582730d1a102420f87850f061324392873b1cc2010c2c08a8706c6132c3f28499151e0ea414290771e3a01a202bc49108ba266a01cc03905a6035a01cc0d7006e173c02b8fe90f0219c482d843306ea3b943c387830e4639843c2873b0dc60c3402982e1010a057c84487db0fbe023401c804302ea3ef44cb84ef04f6045a0afc4c909c61394021893d108a0234420806304e600d40798dfd0f5d035e01b85cf00ae3fa43c0867120b610cc1ba8ee50dc61414769846f01ae057c1b040d79d7616c401b85cf1fd21e04338905b08660dd4059804a80af00dc2e78fe90f0219c482d843306ea023a01bc0d7006e172c02b8097006e05ec22e84d9099241b402181ea80af00dc0bd906d08ba015a01bc053057209042e5853d031e097c16e82a319ae05dc67882a70496066c1698036831f014c15c817b00a6090429e85cb20da08d41ae850503d218e416e85e50546063c84487610ebe15b475a827707561a04266850f06b61d1c2a98df50496422c1a4418f80a6132426c804306b505ee02980848087176c7c38042811f172c047819902f5023e0bd81a1011e025c50b84c9031d068622e817a831f14142ed818f1c9a3e1c0e6837e831f05ec219818f03330a8c22e8978831f17042ed855b1c6a1c020bdc43300a607a40768241073e14ec4c085e5054605ec51981850aa605d4496827b0aba335c0218a39099213bc3a381171e9505ee029898114420d7424084d9084611020bacebb05c207342828553192a06340af4167a13e05020b1c9f313560dcc477416185da056e228823481ff004419b401981fe006201bc1e5006d02f62a3894c808f15dc05e40218042011a03fc57700fd05661bb80468113022402341558aee0bba00ec01d008d054e2bb8eee829f076c023414d8aee1a720a5c9f7008d051614a8046827f19f4023413b8aee1dca095c5770e9d0476254804682233dfc023410d8442011a085c5772025040e332804681ff161c02340f98ad2011a075c567008d03a62b2804681cf153c02340e38a9a011a070c577074d036632c804681ab19a402340cb8baa3b22063c5d5026e0fc401f8536817f0c5c1fd40bd817a02fc22e83a508ae24ea05fc047017e02f422e83a50f7e1eec19e8eb5127e) (q (ReplayFast.packedGroup 6 0xac0978031007200744b785db1b821dd4391817121120c3c0714039825e177c2ed85c7005e169c071801d0a8e370437587750ac605c4486403180560b440188003074a3d7a018c45d12c22772015c005004a00ac16689f313a6116405089dc8057009439f801f01c6176c097802b006225bc0b887751b820072018c5df0b8e0f8a015c025025e001452e89ab13e6116c0798a830d961b5c5318ee0804b00140c14023800a3fe200fc0050109002e004802300160c642a981030ba6007c31c81e90a0a008400c82e104363ef40c6809f013a00ac087811300ee00e474185b9004a006c25a8120804b0c642e9851902321284044401f8206009401884c50b9e00fc6ed8433003d00fe01f8697009b11744c9403f88ba2772018c0250062030c4c240318b9e040c01285e908b2169c73a804e804b00140128a5d0d12001431b800b02060d4430a894f084a0e944f94025804a002c2a981031f3200144f98faf000a14ec00a8215129d009600285cf0016154c081853b150600c400e834d004a27cc16680150c8a253c3bb8eeb0dfe10ac81640258bfa19e42fa85d30c721414249827b003205f417080891bea102c7de82a1013a0192005c005020614ec012800b11de0b4401f802f129e00042ae81df1f322a0c0188eff0eee174400e403f800a002c477810313e61aac36f854880630014076400b801600fc081400b800a040c2fe89ab03a201e4018802f00162432018c005020626ac2ad800f12dd00960028103004a26ac0e889850bd200c2012c103004a00fe01f85cf0d2e22e4248843306ea017201fc66d020500c62e782d10b4d0096002810314ba173c01284ed007e013400d8030809b00144f9801d14ba144c541403f800a0e943444025800a29742f7827311de040c557802513e600bc4a78f25033e1af4730872f02e6034414e4025800a040c55788ef000a07842ac82730b9e297429d862b003a059473a8a82804702340818005154e00242e784910d2e10cc4f4837506c1007e29d84911c56268a006c005010100260028e750101001e15185e5033e26e2002c0d9003e00fc002800705ae34dc0a88cea800f007c01f800507c20184043865700a618d4055901d00aa0324037806d1bde39d410984bb0d521e7c099864f0e9a05340ca8309003a00240b44005800a195c00f863501f603f4719807300e20094026813d02820b5c327901d0216069c25a83c70bb6054c38c40058ae2196c002801f007e014c31a85f920e2024c00680230eda01cc035800701c20fca003c28d000e026a011c01f0cae41c4029803f000a196c0aa813d0282375c219806907663d5418583150216091c00e80230a7a37043bb87310176277c00a894a81273d041f083f900c20efc84e40098af6002200fc2e304ca00fc2bf801f1fae04dc75f80051ee100fe73a864900a600fc041405f8876007201fc65b007e014c02f82cd00a6115422889d080bf0b344e9845b13b900fe01f846120e2014c00e8023072210ec32b806909aa055426b403fa0e2195c01f82cd004500fe01f80530cb625ba01fc053017201a42e5865b0546335c0aa89de803700fc049805f05be022c01f8093000a40fc2758141012a006a02fc03b207e017a049cedf1cea00fc0028739004e012c238853b0b9e024c0918147203a00bc757836a8127050c030901d005e0b341b5408f9bce278a03dcdbb0ede37943bb873b0dfe0e4421d853b1dda192c77085110a2e3904054836f038601ea02dc2b904ee0bb420182dd00b603ca018c5d30061020e0418023006e25840ad4083804600dc23081ce80b71b443b487ae806f008c1768667004609bc16e827905da00dc6f382350572112420685e50546016c14d80ef0085016e09286cb0da21b5c3b484b909fe1df402d82a6806f008c01b827680b70d6c0c2823c806f116c6f38234804f379c05740239cea196c0118027064a115418840278046116c32d84510591008e32d90710046055473a8027060e114417e40278cae016c00282f50616172c08240239cea41bc16b801d0a7a008c192833d0cae0e440b6834500b6140c183402388a2195c17f82a300b5007600e80230482036401180270556116c73a821c804f0074011824100a6062c10c8657066239d410e8381004e41c41114027804609e400e82411e1e396c36c80930411008e01180270cb603540c58de7003a14ec13a85cf059a0bcc51040278046009c0c58037010614ec2e78a631d5d020e00e8a2b08a2288201bc103003a020c2198a41006e28840c589810212376c34d4083803a290401b8a210316260422182cd054636a416f8d9e806f00742288a2a804f008c013803708b60aaa01bc18b004e0364228842520e224a2013ce750316009c06c842520e2249a013ce75142a062c15580d90cae01a44bc84030a76149a011c02f004e0074029801914560354029801d14560b844c080230146232c126866714820b7c1688560804f00742288053074a2882011c01d00a624b200ec027006e008c01380d5004e040c01b802f003a115c49488c5025e01162b184c2804f00dc1d2845708ba036c50a840d08923ad4065802707ee286479c8a1c806f062c00e8697006e115c4bd403788ba379c4bc401d803a0abc333801d043208043248331073a000c01781fb0446158c0228fe90202093401b87850f06) (ReplayFast.packedGroup 6 0xb3400a807b0039004e02f8012801f173c00b8011001239d40078225005e0074226809b003f0b3403d805c801f0f6c007850501fa008400c82e105be00a480e808a801f00440048e750a76005c226800f0135006e00780668027004c00140178006115c009c667001100463338002801f1aec0324003803e008c001802f08ba003c018808e801f008c0138003001e0074008801f0026037c01987810ce2416c06980a280270074017801720b606142ad804300261e143c18ced1cc20c840464017805e1dbc6df80138d1a004a007c011004e007c0118003001e3fa43c0867114b200bc00d401388ba379c4b6400f8022000c01780230ab6009c009800f013229643b78dbf0d1a25ca009c003005e009c45e8033056a1e02008c5cf004d000e01385cf004e000c01987810ce2416c2198011003e0b8403e816b1bce059c00f816b0006004401380330f0219c482d8433019a0b8401d40038046009c00f80330f0219c452c8003004e0b3405c4003800641b422e8dd5113500460118027003e00cc3c287810e7619c452c8011006a004c001801703f2379c02582cd061d005e013853b004600cc3c2873b0f0219c452c8011007e156c01a801308ba000c35f801f006e00f400b403f8ab6146c2728096807b010401e823103c6379c3fe40378046009c22e8003003e0b346f387fa802f009c01180330f0219c401a8013003a0e3c1c687850e76018c0018a590022177c3c18723003e05ac2308193006e15ec00b40378046177c013853b003e05ac20f8d2505be13240dc4035804e01640194013804e00cc3c0867120b610cc29d801f00261aec27d401b88ba379c1da4017812e0a7c03982ea8027009c01180330f0219c452c80110f061c8c730801f08c241b40e8801308ba09442ef879b0f2e129407983210546138c07881968027009c01180330f0219c452c80110f0a1cc40e89037003e41b403e85df0f061c8c39d86bf0ab614ec0b58461083e08bc2c082df0992139422e879711be03d469087c10026006a008c02300661e0436b87850d7e156c013801f02d6004401b8035002e00fc836845d11c500fe03988bd1a4a3cdc25c40358046009c001808508ba00d201bc1d100060b344b94035859a278a019c023003e1a347f4845d1bce266a011c023005e01fc018c01f02d611cc01385cf0a76377c7574023803e024c00f803720da01f41708003004e173c315816b004601bc038807700a200c403282a314b200043ba847305be10fc3918d851a5a367c1d590890f5e094c12a804880470b84013853b003e05ac230855d0046077c1268dd505a20b7c10181af1a461ddc3ba8d850066060435f873b0e4617fc11780f50b01008e23081d10056008c3c3801c804709cc15185e5004601e43bb87750e76398439180f3137242243d78035033a138c6fe8063003900de03f80270b9e14ec1598057004e14ec35d82cd1f2a0ad403b87750ec20dcc01f4027803e118402d8027005e00da013c05b00a6007c027802700aa021c0018045034a3ff40264087803e016c230803680b7007c02d845d1bce0c72042cde7003d016e00f809f00b602846f38fe90f021b5c06f8461010e09d41ac835308b63c3c09380850147061404640a180b6028406f81d080b7007c04f845d00b5028600f809f08ba379c804831a813f027c0178375000603fc7f487850f061cec730845d068a0cf40fb8ffd08ee0c1c2648f1901e60c4201fc77d0b9600fa04fc449003d010e219801d0086002421a843b1cea021c1a283f106f9010e6f380d5086603bc71e86a90086006c0b5847f041a1d0a021c40d0085016e6f3831a800b001402d4027800a009a02bc00500ad026e00283ba80ff001403f4075800a01d204ac00502fd024e0028106811300140ae4051800a0142043c005073502160028396810300141c14079800a1eb203bc005122501ce00282da80e300143e8406f800a1f32036c00513b501ae0028a9c80d300144c84067800a279a032c005128d01860028a9280bb00144cf4055800a0b72029c0050571013e00282a6809b001412f4045800a08f201cc005046900c600288a0805700144734023800a1ec2005c0051515002600e800b0062173401587870eea1b1422e8005001200e4001812f0062002c4d588ef0046019a004c0050056002422e89f28063001401882ec8073040c0028009007200c44f94039800a39d40408005003200bc31c802b0016173401889ab129e007c2fe85d504e6116c52e86790bea124c044827b1d4e3e5c55786b10d86067c1428289191900c622e802b9cea00244ee802b0006040c0028e750012277401580031326002c19285cd1506124421983f10e2100ae002801d1cea2a0c00489dd005e24ec2b1800b064a236c0ef82928013001473a802b00120c9434b8a8280130014005800905da15042e68e7501da0b34322876f1bca1c4c20d400980121a5c015c02b1cea0132015c0051355002e0028009001604bc0158651154e00bc0018949008a061a015c0050012002c09785c7006226ac01589f3059a00e40fa801d0a8e3adc01fc273054617943628e61019e0a3c14d816f053100e6018802b025e00142e3816280570014018802b025e171c0178003074a253c47780231506021400e80bd0eee07140888aae806304bc2ef85c700620b3413a83e28063))) (q (q (ReplayFast.packedGroup 3 0x11440044001800239d4007853b002e006a000c0110002003c005862b002e0e94032802b049a00b43bb80c1003900460058017074a0b44015400f805e002c00b80810a76007400880090876190c3b78de508a239d403386ab0055002e007896100220024005801700260054212845100cd0056228806480270044004801d0016089422885cf002e007c033400b805e003c00985cf05f61ddc37f8f99008e0044004801d0a76157405484c91e320044004839100320b842828013002e000c228802900c2024404e82d906da002c17c85d30231003e008800f002e0054012806c802b173c007801700d2004400480130a76) (ReplayFast.packedGroup 2 0x400680e7000a000c08180090a8e002c033806b1dca1dd4362801b011212c483e400d803a000400280030206002421d845100060174033806b0b4600aa002c4570011000e00081030002000c06a80048007000406a89610012114401c40018002005c041800100060e94333800c8003000c00086670017)) (q (ReplayFast.packedGroup 1 0x2403a89610002040c002800b000602540354003800a000c004801d1dca1dd4730800b001a0ecc22880b500ba001c030400d805e0054004400b803a) (ReplayFast.packedGroup 0 0x101aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23321 : (runProg 6 (evenMask 217) (s23321,get4 s23321 0) p23321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h15 h26 h31 h47 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23321 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4394,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,Z5585,Z1095,Z1095⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,Z3072⟩,⟨⟨(R u65 Z206 65),Z4710,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u26 Z1289 26),Z5821,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7084 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3359⟩,⟨⟨(R u4 Z548 4),Z5189,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1738 u42 42),Z6034,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2715,(R Z7297 u94 94),Z2715,Z2715⟩,Z3677⟩,⟨⟨(R u26 Z875 26),(R (R Z5453 u91 91) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6374,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2883 u64 64),(R Z7595 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4505 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R Z5686 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2295,(R Z6899 u74 74),Z2295,Z2295⟩,(R u128 Z3095 128)⟩,⟨⟨(R Z277 u102 102),Z5072,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u26 Z1396 26),Z5838,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2602,(R (R (R Z7128 u31 31) u74 74) u94 94),Z2602,Z2602⟩,Z3470⟩,⟨⟨(R Z595 u74 74),Z5233,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u4 Z1822 4),(R Z6114 u74 74),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z7423,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3776⟩,⟨⟨Z938,(R Z5488 u91 91),Z938,Z938⟩,⟨(R u103 Z2062 103),Z6466,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2926 57),(R Z7695 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4168⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4625,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1177,(R Z5706 u102 102),Z1177,Z1177⟩,⟨(R u106 Z2380 106),(R Z6936 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z5129 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1487,Z5856,Z1487,Z1487⟩,⟨Z2660,Z7194,Z2660,Z2660⟩,Z3546⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z5288,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u68 Z1860 68),(R Z6196 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z7457 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3803⟩,⟨⟨(R u4 Z987 4),(R Z5508 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R Z6545 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2944 121),Z4226⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4672,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),Z5803,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2454,Z7018,Z2454,Z2454⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u65 Z424 65),Z5168,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5914 u94 94),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2681,Z7232,Z2681,Z2681⟩,Z3613⟩,⟨⟨(R u15 Z767 15),Z5307,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1933,Z6306,Z1933,Z1933⟩,⟨(R u53 Z2819 53),Z7520,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3859⟩,⟨⟨(R u53 Z1032 53),Z5562,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z2194 47),Z6666,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z3001 57),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4414,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,(R Z5674 u102 102),Z1101,Z1101⟩,⟨Z2267,(R Z6819 u94 94),Z2267,Z2267⟩,(R u128 Z3083 128)⟩,⟨⟨(R u65 Z213 65),Z4720,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u26 Z1302 26),Z5826,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7091 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3378⟩,⟨⟨(R u4 Z557 4),(R Z5213 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1761 u102 102),Z6044,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2721 53),(R Z7344 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3726⟩,⟨⟨Z891,(R Z5476 u91 91),Z891,Z891⟩,⟨(R (R u103 Z2028 103) u111 111),Z6402,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2897,Z7641,Z2897,Z2897⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4590,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,(R Z5691 u102 102),Z1135,Z1135⟩,⟨(R Z2342 u111 111),Z6906,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3102⟩,⟨⟨(R u103 Z317 103),(R Z5094 u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u26 Z1410 26),Z5843,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2609,(R (R Z7139 u31 31) u74 74),Z2609,Z2609⟩,Z3493⟩,⟨⟨(R u78 Z631 78),(R Z5251 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1831 4),(R (R Z6129 u74 74) u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z7429,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3783⟩,⟨⟨Z966,(R Z5492 u91 91),Z966,Z966⟩,⟨Z2083,(R Z6494 u94 94),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R (R Z7737 u31 31) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4178⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4634,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,Z5791,Z1181,Z1181⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6950 u31 31),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,Z3211⟩,⟨⟨(R u68 Z367 68),(R Z5136 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1498 u94 94),Z5861,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2666,Z7204,Z2666,Z2666⟩,Z3572⟩,⟨⟨(R u15 Z706 15),Z5292,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1871,Z6236,Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z7472,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3823⟩,⟨⟨(R u68 Z1002 68),(R Z5528 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2173 106),(R Z6562 u94 94),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z2948 57),Z4242⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4682,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1223 96),Z5809,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2465,(R Z7042 u74 74),Z2465,Z2465⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u65 Z431 65),Z5172,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5970,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2690,(R Z7239 u31 31),Z2690,Z2690⟩,Z3633⟩,⟨⟨(R u78 Z799 78),Z5312,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1942,Z6318,Z1942,Z1942⟩,⟨(R u117 Z2836 117),(R Z7527 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3864⟩,⟨⟨(R u117 Z1058 117),Z5566,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z2207 47),(R Z6734 u74 74),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 Z3011 57),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4478 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z5678 u102 102),Z1114,Z1114⟩,⟨(R u106 Z2271 106),(R Z6842 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3087⟩,⟨⟨Z228,Z4727,Z228,Z228⟩,⟨(R u26 Z1312 26),Z5830,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2560,(R Z7103 u74 74),Z2560,Z2560⟩,Z3412⟩,⟨⟨(R u4 Z564 4),(R Z5220 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z7399,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩,⟨⟨(R Z911 u90 90),(R Z5480 u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2044,(R Z6414 u31 31),Z2044,Z2044⟩,⟨Z2904,(R Z7646 u94 94),Z2904,Z2904⟩,Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4606,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1155 u31 31),(R Z5695 u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2347 u111 111),Z6911,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z339 4),(R Z5100 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5847,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2623,(R Z7178 u94 94),Z2623,Z2623⟩,Z3506⟩,⟨⟨(R u78 Z635 78),Z5278,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1837 4),(R Z6150 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z7438,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3789⟩,⟨⟨Z970,(R Z5496 u91 91),Z970,Z970⟩,⟨(R u57 Z2102 57),Z6514,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2934 121),(R Z7764 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4187⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4648,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1192,Z5795,Z1192,Z1192⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6973 u31 31),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z377 68),Z5160,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u26 Z1518 26),Z5865,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2671,(R Z7217 u94 94),Z2671,Z2671⟩,Z3579⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5298,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6254 u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2784 117),(R Z7502 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩,⟨⟨(R u68 Z1010 68),Z5551,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6594 u31 31),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,(R u57 (R u26 Z2955 26) 57),Z4251⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4691,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,Z5813,Z1235,Z1235⟩,⟨(R u128 Z2492 128),(R Z7070 u74 74),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3331⟩,⟨⟨(R u15 Z499 15),Z5178,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u65 Z1689 65),Z5986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2697,(R Z7251 u94 94),Z2697,Z2697⟩,Z3642⟩,⟨⟨(R u1 Z823 1),(R Z5425 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1949,Z6342,Z1949,Z1949⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7567,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3874⟩,⟨⟨(R u117 Z1069 117),Z5570,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2230,(R Z6754 u94 94),Z2230,Z2230⟩,(R u121 Z3026 121),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4490 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1123 u94 94),(R Z5682 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2280 106),(R Z6885 u74 74),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u128 Z3091 128)⟩,⟨⟨Z251,Z5064,Z251,Z251⟩,⟨(R Z1363 u31 31),Z5834,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2585,(R (R Z7119 u31 31) u74 74),Z2585,Z2585⟩,Z3420⟩,⟨⟨(R u68 Z581 68),Z5227,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u103 Z1803 103),Z6082,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2736 53),Z7409,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3741⟩,⟨⟨(R Z916 u90 90),(R Z5484 u91 91),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z2052 u39 39),Z6450,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2917 57),(R Z7654 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4614,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1165,(R Z5701 u102 102),Z1165,Z1165⟩,⟨Z2356,(R Z6923 u31 31),Z2356,Z2356⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z346 4),Z5108,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1471 u31 31),Z5851,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2646,Z7190,Z2646,Z2646⟩,Z3534⟩,⟨⟨(R u78 Z687 78),Z5284,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1853 68),Z6186,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z7447 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3797⟩,⟨⟨(R u4 Z980 4),(R Z5503 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6537 u94 94),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2938 121),Z4218⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4664,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),Z5799,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2413 47),(R Z6997 u94 94),(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u1 Z389 1),Z5164,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1594,Z5869,Z1594,Z1594⟩,⟨Z2677,(R Z7228 u94 94),Z2677,Z2677⟩,Z3593⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5302,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1925,Z6286,Z1925,Z1925⟩,⟨(R u53 Z2807 53),(R Z7513 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩,⟨⟨(R u68 Z1016 68),Z5557,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6630,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u121 (R u106 Z2978 106) 121),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4705,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),Z5817,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2498,(R Z7076 u74 74),Z2498,Z2498⟩,Z3352⟩,⟨⟨(R Z543 u91 91),Z5182,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨Z2709,(R Z7259 u31 31),Z2709,Z2709⟩,Z3649⟩,⟨⟨(R u65 Z849 65),(R (R Z5446 u91 91) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2009 103),Z6358,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2866,(R Z7579 u31 31),Z2866,Z2866⟩,Z3878⟩,⟨⟨Z1087,Z5581,Z1087,Z1087⟩,⟨(R Z2238 u111 111),Z6781,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z3037 121),(R Z4374 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4398,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1098,Z5586,Z1098,Z1098⟩,⟨Z2248,(R Z6796 u94 94),Z2248,Z2248⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z207 65),Z4712,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u26 Z1294 26),Z5822,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7086 u31 31) u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3373⟩,⟨⟨(R u4 Z551 4),Z5190,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1741,Z6038,Z1741,Z1741⟩,⟨Z2716,(R Z7298 u31 31),Z2716,Z2716⟩,Z3692⟩,⟨⟨(R u26 Z879 26),(R Z5473 u91 91),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6378,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2891,(R Z7603 u31 31),Z2891,Z2891⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4506 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z5687 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u47 Z2296 47),Z6902,(R u47 Z2296 47),(R u47 Z2296 47)⟩,(R u128 Z3096 128)⟩,⟨⟨Z281,(R Z5088 u91 91),Z281,Z281⟩,⟨(R u26 Z1398 26),Z5840,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2605,(R (R Z7131 u74 74) u94 94),Z2605,Z2605⟩,Z3471⟩,⟨⟨Z599,Z5234,Z599,Z599⟩,⟨(R u4 Z1825 4),(R Z6118 u74 74),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7424 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩,⟨⟨Z940,(R Z5489 u91 91),Z940,Z940⟩,⟨(R u103 Z2065 103),Z6470,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2927 57),(R Z7703 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4626,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1178,(R Z5707 u102 102),Z1178,Z1178⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6937 u31 31),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z361 68),(R Z5130 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1495 u94 94),Z5858,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2661,Z7196,Z2661,Z2661⟩,Z3550⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5289,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u68 Z1862 68),Z6210,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z7461,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3805⟩,⟨⟨(R u4 Z989 4),(R Z5523 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2128 121),(R Z6546 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2945 121),Z4230⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4674,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1217 96),Z5805,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z2459 47),(R Z7037 u74 74),(R u47 Z2459 47),(R u47 Z2459 47)⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u65 Z427 65),Z5169,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5954,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2683,Z7234,Z2683,Z2683⟩,Z3620⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5309,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1935,(R Z6309 u94 94),Z1935,Z1935⟩,⟨(R u53 Z2821 53),(R (R Z7522 u31 31) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3860⟩,⟨⟨(R u53 Z1038 53),Z5563,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z2196 47),Z6682,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 Z3002 57),(R Z4345 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4417,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R Z5675 u102 102),Z1103,Z1103⟩,⟨(R Z2268 u42 42),Z6823,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u65 Z214 65),Z4722,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u26 Z1305 26),Z5827,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7093 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3380⟩,⟨⟨(R u4 Z560 4),(R Z5214 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R (R Z7353 u31 31) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩,⟨⟨Z894,(R Z5477 u91 91),Z894,Z894⟩,⟨(R (R u103 Z2029 103) u111 111),Z6406,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u128 Z2900 128),(R (R Z7643 u31 31) u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩,Z3943⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4592,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1151 u31 31),(R Z5692 u102 102),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2344 u111 111),(R Z6907 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z328 u79 79),(R Z5095 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1419 u32 32),Z5844,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2610,Z7173,Z2610,Z2610⟩,Z3495⟩,⟨⟨(R u78 Z632 78),(R Z5256 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u4 Z1833 4),(R (R Z6130 u74 74) u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z7432,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3784⟩,⟨⟨(R Z967 u91 91),(R Z5493 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2095 57),Z6502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z7746 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4638,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,Z5792,Z1182,Z1182⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6957,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z5137 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u26 Z1505 26),Z5862,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2667,(R Z7205 u94 94),Z2667,Z2667⟩,Z3574⟩,⟨⟨(R u15 Z707 15),Z5293,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1877 53),Z6246,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),Z7477,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3826⟩,⟨⟨(R u68 Z1004 68),(R Z5529 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2174 106),(R Z6570 u31 31),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 (R u26 Z2950 26) 57),Z4246⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4686,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),Z5810,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2467,(R (R Z7043 u74 74) u94 94),Z2467,Z2467⟩,(R u128 Z3311 128)⟩,⟨⟨(R Z436 u74 74),Z5175,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5974,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2693,(R (R Z7248 u31 31) u94 94),Z2693,Z2693⟩,Z3635⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5419 u91 91) u102 102),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1945,Z6322,Z1945,Z1945⟩,⟨(R u117 Z2843 117),(R Z7529 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3866⟩,⟨⟨(R u117 Z1062 117),Z5567,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2223,Z6749,Z2223,Z2223⟩,(R u57 Z3012 57),(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4480 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R Z5679 u102 102),Z1115,Z1115⟩,⟨(R u106 Z2272 106),(R Z6846 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3088⟩,⟨⟨Z244,Z4730,Z244,Z244⟩,⟨(R u26 Z1313 26),Z5831,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2576,(R Z7107 u74 74),Z2576,Z2576⟩,Z3413⟩,⟨⟨(R u4 Z566 4),(R Z5221 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1790 u39 39),(R Z6061 u94 94),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2731 53),Z7400,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩,⟨⟨Z913,(R Z5481 u91 91),Z913,Z913⟩,⟨Z2046,Z6422,Z2046,Z2046⟩,⟨(R u128 Z2905 128),(R Z7647 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4609,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1158,(R Z5697 u102 102),Z1158,Z1158⟩,⟨Z2348,Z6913,Z2348,Z2348⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z340 4),(R Z5101 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1447,Z5848,Z1447,Z1447⟩,⟨Z2634,(R Z7179 u31 31),Z2634,Z2634⟩,Z3527⟩,⟨⟨(R Z651 u79 79),Z5280,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1838 4),(R Z6162 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z7440,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3792⟩,⟨⟨(R u4 Z973 4),(R Z5497 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6526,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),(R Z7770 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4650,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1195,Z5796,Z1195,Z1195⟩,⟨(R u47 Z2407 47),Z6976,(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z378 68),Z5161,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1581 96),Z5866,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2672,(R Z7218 u31 31),Z2672,Z2672⟩,Z3585⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5299,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6258 u31 31),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2786 117),(R Z7503 u31 31),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3830⟩,⟨⟨(R u68 Z1012 68),Z5552,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6602,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u121 Z2974 121),Z4252⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4692,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5814,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u128 Z2494 128),(R Z7071 u74 74),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3337⟩,⟨⟨(R u15 Z512 15),Z5179,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u65 Z1692 65),(R Z5989 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2703,(R Z7252 u94 94),Z2703,Z2703⟩,Z3644⟩,⟨⟨(R u65 Z840 65),(R Z5428 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1950,Z6350,Z1950,Z1950⟩,⟨(R u117 Z2847 117),(R Z7568 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3875⟩,⟨⟨Z1070,Z5571,Z1070,Z1070⟩,⟨Z2235,(R Z6755 u31 31),Z2235,Z2235⟩,(R u121 Z3027 121),(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4494 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),(R Z5683 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2281 106),(R Z6886 u74 74),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3092⟩,⟨⟨(R Z254 u14 14),Z5065,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1364 u31 31),Z5835,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2598,(R Z7122 u74 74),Z2598,Z2598⟩,Z3422⟩,⟨⟨(R u68 Z589 68),Z5228,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u103 Z1808 103),Z6094,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2737 117),Z7411,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩,⟨⟨Z917,(R Z5485 u91 91),Z917,Z917⟩,⟨(R Z2054 u39 39),(R Z6453 u94 94),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2918 57),(R (R Z7688 u31 31) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4159⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4618,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1167,(R Z5703 u102 102),Z1167,Z1167⟩,⟨Z2362,Z6924,Z2362,Z2362⟩,Z3158⟩,⟨⟨(R u4 Z347 4),Z5109,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1472,Z5852,Z1472,Z1472⟩,⟨Z2647,Z7191,Z2647,Z2647⟩,Z3536⟩,⟨⟨(R u78 Z693 78),Z5285,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u68 Z1854 68),Z6190,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z7448 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3799⟩,⟨⟨(R u4 Z982 4),(R Z5505 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),(R Z6538 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2939 121),Z4221⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4665,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1208 u32 32),Z5800,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6999 u94 94),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u1 Z392 1),Z5165,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5870,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2678,(R Z7229 u31 31),Z2678,Z2678⟩,Z3594⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5303,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1928,Z6294,Z1928,Z1928⟩,⟨(R u53 Z2808 53),Z7514,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3841⟩,⟨⟨Z1018,Z5558,Z1018,Z1018⟩,⟨Z2189,Z6634,Z2189,Z2189⟩,(R u121 (R u106 Z2980 106) 121),(R Z4337 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4706,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),Z5818,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u128 Z2499 128),(R Z7078 u74 74),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3353⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5183,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1724,Z6006,Z1724,Z1724⟩,⟨Z2710,(R Z7261 u31 31),Z2710,Z2710⟩,Z3651⟩,⟨⟨(R u65 Z851 65),(R (R Z5447 u91 91) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2010 103),(R Z6361 u94 94),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2878,Z7586,Z2878,Z2878⟩,Z3879⟩,⟨⟨Z1088,Z5582,Z1088,Z1088⟩,⟨Z2239,Z6785,Z2239,Z2239⟩,(R u121 Z3039 121),Z4389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4406,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1099,(R Z5672 u102 102),Z1099,Z1099⟩,⟨(R Z2264 u42 42),Z6800,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z208 65),Z4714,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u26 Z1299 26),Z5824,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7087 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3375⟩,⟨⟨(R u4 Z554 4),Z5191,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u106 Z1746 106),Z6040,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2717,(R Z7333 u94 94),Z2717,Z2717⟩,Z3696⟩,⟨⟨(R u26 Z882 26),(R Z5474 u91 91),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u103 Z2026 103),Z6382,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u128 Z2894 128),(R Z7633 u94 94),(R u128 Z2894 128),(R u128 Z2894 128)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4510 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5689 u102 102),Z1129,Z1129⟩,⟨(R u47 Z2306 47),Z6904,(R u47 Z2306 47),(R u47 Z2306 47)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u15 Z289 15),(R (R Z5090 u91 91) u102 102),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1404,Z5841,Z1404,Z1404⟩,⟨Z2607,(R (R Z7133 u74 74) u94 94),Z2607,Z2607⟩,Z3472⟩,⟨⟨(R u15 Z615 15),(R Z5249 u102 102),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1827 4),(R Z6122 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z7425 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3780⟩,⟨⟨Z941,(R Z5490 u91 91),Z941,Z941⟩,⟨(R u103 Z2066 103),Z6486,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2928 57),Z7723,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4627,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1179,Z5789,Z1179,Z1179⟩,⟨(R u78 Z2384 78),Z6940,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3183⟩,⟨⟨(R u68 Z365 68),(R Z5131 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1496 u94 94),Z5859,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2663,Z7198,Z2663,Z2663⟩,Z3566⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z5290,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u68 Z1863 68),Z6226,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z7462,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3806⟩,⟨⟨(R u4 Z990 4),(R Z5524 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2163 106),(R Z6549 u94 94),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z2946,Z4234⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4676,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1219 96),Z5806,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 Z2461 47),(R Z7038 u74 74),(R u47 Z2461 47),(R u47 Z2461 47)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u65 Z428 65),Z5170,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5962,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2684,Z7236,Z2684,Z2684⟩,Z3625⟩,⟨⟨(R u78 Z797 78),Z5310,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1937,(R Z6310 u94 94),Z1937,Z1937⟩,⟨(R u117 Z2833 117),(R Z7523 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3861⟩,⟨⟨(R u117 Z1053 117),Z5564,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2198,Z6729,Z2198,Z2198⟩,(R u57 Z3003 57),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z5676 u102 102),Z1105,Z1105⟩,⟨(R u106 Z2269 106),Z6831,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u65 Z218 65),Z4725,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u26 Z1310 26),Z5828,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7097 u74 74) u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3382⟩,⟨⟨(R u4 Z561 4),(R Z5215 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1787 u39 39),Z6050,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2725 53),(R Z7362 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩,⟨⟨Z897,(R Z5478 u91 91),Z897,Z897⟩,⟨Z2030,(R Z6409 u94 94),Z2030,Z2030⟩,⟨(R u128 Z2902 128),(R Z7644 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z4122⟩⟩,⟨⟨⟨Z35,Z4594,Z35,Z35⟩,⟨(R Z1153 u31 31),(R Z5693 u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2345 u111 111),(R Z6908 u31 31),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z334,(R Z5096 u91 91),Z334,Z334⟩,⟨(R u96 Z1438 96),Z5845,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2611,Z7174,Z2611,Z2611⟩,Z3498⟩,⟨⟨(R u78 Z633 78),(R Z5257 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1834 4),(R Z6138 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z7434 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3786⟩,⟨⟨(R Z968 u91 91),(R Z5494 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2097 57),Z6506,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2932 121),(R Z7754 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4185⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4642,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,Z5793,Z1186,Z1186⟩,⟨(R u47 Z2402 47),(R Z6962 u31 31),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u68 Z372 68),Z5157,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1507 26),Z5863,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2668,(R Z7206 u31 31),Z2668,Z2668⟩,Z3575⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5295,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u53 Z1879 53),Z6250,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),(R Z7491 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3827⟩,⟨⟨(R u68 Z1006 68),(R Z5530 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2176 106),(R Z6578 u31 31),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z2951 57),Z4249⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4689,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),Z5811,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2472,(R (R Z7044 u31 31) u74 74),Z2472,Z2472⟩,Z3317⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5176,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R Z7249 u94 94),Z2694,Z2694⟩,Z3637⟩,⟨⟨Z811,(R Z5423 u91 91),Z811,Z811⟩,⟨Z1946,Z6326,Z1946,Z1946⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7533 u31 31),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3868⟩,⟨⟨(R u117 Z1064 117),Z5568,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2224,Z6752,Z2224,Z2224⟩,(R u57 Z3014 57),(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4482 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z5680 u102 102),Z1118,Z1118⟩,⟨Z2276,Z6876,Z2276,Z2276⟩,(R u128 Z3089 128)⟩,⟨⟨(R Z249 u14 14),Z4732,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1343,Z5832,Z1343,Z1343⟩,⟨Z2581,(R (R Z7108 u74 74) u94 94),Z2581,Z2581⟩,Z3417⟩,⟨⟨(R u68 Z577 68),(R Z5223 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u103 Z1796 103),Z6074,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2732 53),(R Z7402 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩,⟨⟨(R Z914 u90 90),(R Z5482 u91 91),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2050,Z6426,Z2050,Z2050⟩,⟨Z2908,(R Z7648 u94 94),Z2908,Z2908⟩,Z4154⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4610,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,(R Z5699 u102 102),Z1161,Z1161⟩,⟨Z2350,Z6917,Z2350,Z2350⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z341 4),Z5106,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1469 u31 31),Z5849,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2635,Z7180,Z2635,Z2635⟩,Z3530⟩,⟨⟨(R u78 Z680 78),Z5282,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1848 68),Z6170,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z7442,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3793⟩,⟨⟨(R u4 Z976 4),(R Z5498 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6533 u31 31) u94 94),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2936 121),(R Z7785 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4658,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1198,Z5797,Z1198,Z1198⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6983 u31 31),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u68 Z379 68),Z5162,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1583 96),Z5867,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2673,Z7220,Z2673,Z2673⟩,Z3589⟩,⟨⟨(R u15 Z716 15),Z5300,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1914 117),Z6270,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),Z7510,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3833⟩,⟨⟨(R u68 Z1013 68),Z5555,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6606,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u121 (R u106 Z2975 106) 121),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4694,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5815,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u128 Z2496 128),(R (R Z7073 u31 31) u74 74),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3341⟩,⟨⟨Z517,Z5180,Z517,Z517⟩,⟨(R u65 Z1698 65),(R Z5990 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,(R Z7255 u94 94),Z2706,Z2706⟩,Z3645⟩,⟨⟨(R u65 Z843 65),(R Z5430 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2004 103),Z6353,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7576,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3876⟩,⟨⟨Z1076,Z5576,Z1076,Z1076⟩,⟨(R Z2236 u111 111),(R Z6770 u31 31),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3028 121),(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4498 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1125,(R Z5684 u102 102),Z1125,Z1125⟩,⟨(R u106 Z2282 106),(R (R Z6892 u31 31) u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3093⟩,⟨⟨(R u78 Z262 78),Z5067,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1367 u31 31),Z5836,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2600,(R Z7124 u74 74),Z2600,Z2600⟩,Z3427⟩,⟨⟨(R u68 Z590 68),Z5231,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1815,(R Z6106 u74 74),Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z7412,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩,⟨⟨Z922,(R Z5486 u91 91),Z922,Z922⟩,⟨(R Z2055 u39 39),(R Z6454 u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2920 57),(R Z7691 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4162⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4622,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1172,(R Z5704 u102 102),Z1172,Z1172⟩,⟨(R u106 Z2375 106),Z6934,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z351 4),Z5112,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1473 u31 31),Z5854,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2648,(R Z7192 u94 94),Z2648,Z2648⟩,Z3539⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z5286,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u68 Z1857 68),(R Z6193 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R Z7451 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3800⟩,⟨⟨(R u4 Z984 4),(R Z5506 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),(R Z6541 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2942 121),Z4222⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4666,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1210 96),Z5801,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z7005 u31 31),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u1 Z396 1),Z5166,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1638 96),Z5871,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2679,Z7230,Z2679,Z2679⟩,Z3595⟩,⟨⟨Z758,Z5304,Z758,Z758⟩,⟨Z1929,Z6298,Z1929,Z1929⟩,⟨(R u53 Z2810 53),Z7516,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩,⟨⟨Z1023,Z5559,Z1023,Z1023⟩,⟨Z2191,Z6646,Z2191,Z2191⟩,Z2999,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4707,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),Z5819,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u128 Z2500 128),(R Z7080 u74 74),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3355⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5184,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1734 u42 42),Z6010,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2713,(R Z7263 u31 31),Z2713,Z2713⟩,Z3674⟩,⟨⟨(R u65 Z854 65),(R (R Z5451 u91 91) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z2016 103),(R Z6362 u94 94),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2880 u64 64),(R (R Z7588 u31 31) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3880⟩,⟨⟨Z1090,Z5583,Z1090,Z1090⟩,⟨(R Z2240 u111 111),Z6787,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3052,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4410,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,(R Z5673 u102 102),Z1100,Z1100⟩,⟨(R Z2266 u42 42),Z6818,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z212 65),Z4718,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u26 Z1300 26),Z5825,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7089 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3376⟩,⟨⟨(R u4 Z555 4),Z5192,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u106 Z1752 106),Z6042,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2718,(R Z7334 u31 31),Z2718,Z2718⟩,Z3725⟩,⟨⟨Z887,(R Z5475 u91 91),Z887,Z887⟩,⟨(R (R u103 Z2027 103) u111 111),Z6394,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u128 Z2896 128),Z7635,(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4512 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1130,(R Z5690 u102 102),Z1130,Z1130⟩,⟨Z2320,Z6905,Z2320,Z2320⟩,Z3098⟩,⟨⟨(R Z304 u39 39),(R Z5093 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u26 Z1409 26),Z5842,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2608,(R (R Z7135 u74 74) u94 94),Z2608,Z2608⟩,Z3491⟩,⟨⟨(R Z624 u14 14),(R Z5250 u102 102),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u4 Z1828 4),(R Z6126 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z7428,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3782⟩,⟨⟨(R Z964 u91 91),(R Z5491 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2082 u102 102),(R Z6493 u94 94),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2929 57),(R (R Z7736 u31 31) u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4175⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4630,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1180,Z5790,Z1180,Z1180⟩,⟨(R u106 Z2386 106),Z6942,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u68 Z366 68),(R Z5132 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1497 u94 94),Z5860,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2665,Z7200,Z2665,Z2665⟩,Z3570⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z5291,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u68 Z1864 68),Z6234,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z7466,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3809⟩,⟨⟨(R u68 Z999 68),(R Z5525 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2164 106),(R Z6561 u94 94),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z2947 57),Z4238⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4678,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1222 96),Z5807,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2463 47),(R Z7039 u74 74),(R u47 Z2463 47),(R u47 Z2463 47)⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u65 Z430 65),Z5171,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5966,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2689,(R Z7238 u94 94),Z2689,Z2689⟩,Z3632⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5311,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1939,(R Z6314 u31 31),Z1939,Z1939⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7525 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3862⟩,⟨⟨(R u117 Z1056 117),Z5565,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2204,(R Z6733 u74 74),Z2204,Z2204⟩,(R u57 Z3010 57),(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4419,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5677 u102 102),Z1108,Z1108⟩,⟨(R u106 Z2270 106),(R (R Z6839 u31 31) u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3086⟩,⟨⟨(R u65 Z219 65),Z4726,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u26 Z1311 26),Z5829,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7098 u31 31) u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3385⟩,⟨⟨(R u4 Z563 4),(R Z5219 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1788 u39 39),Z6054,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2726 53),(R Z7364 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3730⟩,⟨⟨Z903,(R Z5479 u91 91),Z903,Z903⟩,⟨Z2042,(R Z6410 u94 94),Z2042,Z2042⟩,⟨(R u128 Z2903 128),(R Z7645 u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4598,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1154 u31 31),(R Z5694 u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2346,Z6910,Z2346,Z2346⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z335 4),(R Z5099 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1439 96),Z5846,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2613,Z7176,Z2613,Z2613⟩,Z3505⟩,⟨⟨(R u78 Z634 78),Z5277,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1836 4),(R Z6146 u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z7435 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3787⟩,⟨⟨(R Z969 u91 91),(R Z5495 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2100 57),Z6510,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2933 121),(R Z7757 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4186⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4646,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1189,Z5794,Z1189,Z1189⟩,⟨(R u47 Z2404 47),(R Z6972 u94 94),(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u68 Z373 68),Z5159,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1509,Z5864,Z1509,Z1509⟩,⟨Z2669,Z7213,Z2669,Z2669⟩,Z3577⟩,⟨⟨(R u15 Z710 15),Z5297,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6253 u94 94),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2783 117),Z7501,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3828⟩,⟨⟨(R u68 Z1008 68),(R Z5531 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2183 106),(R Z6582 u31 31),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 (R u26 Z2953 26) 57),Z4250⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4690,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1231,Z5812,Z1231,Z1231⟩,⟨Z2491,(R Z7053 u74 74),Z2491,Z2491⟩,Z3323⟩,⟨⟨Z493,Z5177,Z493,Z493⟩,⟨Z1680,Z5982,Z1680,Z1680⟩,⟨Z2696,(R Z7250 u94 94),Z2696,Z2696⟩,Z3641⟩,⟨⟨(R u1 Z814 1),(R Z5424 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1948,Z6330,Z1948,Z1948⟩,⟨(R u117 Z2845 117),(R Z7537 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3873⟩,⟨⟨(R u117 Z1067 117),Z5569,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2225,Z6753,Z2225,Z2225⟩,(R u57 Z3015 57),(R Z4361 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4486 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R Z5681 u102 102),Z1121,Z1121⟩,⟨Z2278,(R Z6884 u74 74),Z2278,Z2278⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z250 u14 14),(R Z5058 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1349,Z5833,Z1349,Z1349⟩,⟨Z2582,(R Z7114 u74 74),Z2582,Z2582⟩,Z3418⟩,⟨⟨(R u68 Z580 68),Z5226,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u103 Z1802 103),Z6078,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2735 53),Z7403,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3739⟩,⟨⟨(R Z915 u90 90),(R Z5483 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2051 u39 39),Z6442,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u57 Z2914 57),(R Z7650 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4157⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4611,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,(R Z5700 u102 102),Z1163,Z1163⟩,⟨Z2351,Z6920,Z2351,Z2351⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z345 4),Z5107,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1470 u31 31),Z5850,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2639,Z7182,Z2639,Z2639⟩,Z3531⟩,⟨⟨(R u78 Z682 78),Z5283,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u68 Z1851 68),Z6174,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R (R Z7444 u31 31) u94 94),Z2753,Z2753⟩,Z3794⟩,⟨⟨(R u4 Z978 4),(R Z5502 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6534 u31 31) u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),Z7801,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4662,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1203 u32 32),Z5798,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R (R Z6992 u31 31) u94 94),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z387,Z5163,Z387,Z387⟩,⟨(R u96 Z1588 96),Z5868,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2674,Z7227,Z2674,Z2674⟩,Z3591⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5301,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u117 Z1917 117),Z6274,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2805 u102 102),(R Z7512 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3835⟩,⟨⟨(R u68 Z1015 68),Z5556,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6622,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u121 Z2977 121),(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4702,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5816,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u128 Z2497 128),(R Z7074 u74 74),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3351⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5181,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1706,(R Z5994 u31 31),Z1706,Z1706⟩,⟨Z2707,(R Z7257 u31 31),Z2707,Z2707⟩,Z3647⟩,⟨⟨(R u65 Z845 65),(R (R Z5445 u91 91) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2007 103),Z6354,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2859,(R Z7578 u94 94),Z2859,Z2859⟩,Z3877⟩,⟨⟨Z1082,Z5580,Z1082,Z1082⟩,⟨(R Z2237 u111 111),Z6779,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3036 121),(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4502 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R Z5685 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2293,(R Z6897 u74 74),Z2293,Z2293⟩,Z3094⟩,⟨⟨(R u78 Z268 78),Z5070,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1394,Z5837,Z1394,Z1394⟩,⟨Z2601,(R Z7126 u74 74),Z2601,Z2601⟩,Z3441⟩,⟨⟨(R u68 Z592 68),Z5232,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1818,(R Z6110 u74 74),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z7421,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3775⟩,⟨⟨Z935,(R Z5487 u91 91),Z935,Z935⟩,⟨(R u103 Z2061 103),(R Z6456 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2922 57),(R Z7693 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4624,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1176,(R Z5705 u102 102),Z1176,Z1176⟩,⟨(R u78 Z2378 78),Z6935,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z352 4),Z5114,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1485,Z5855,Z1485,Z1485⟩,⟨Z2649,(R Z7193 u31 31),Z2649,Z2649⟩,Z3540⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z5287,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u68 Z1859 68),(R Z6194 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z7455 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3801⟩,⟨⟨(R u4 Z986 4),(R Z5507 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),(R Z6542 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2943 121),Z4223⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4670,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1212,Z5802,Z1212,Z1212⟩,⟨(R u47 (R u15 Z2420 15) 47),Z7014,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u1 Z402 1),Z5167,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5872,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2680,Z7231,Z2680,Z2680⟩,Z3596⟩,⟨⟨(R u15 Z765 15),Z5306,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,Z6302,Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z7518,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3858⟩,⟨⟨(R u53 Z1027 53),Z5561,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2193,Z6654,Z2193,Z2193⟩,(R u57 Z3000 57),(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4708,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5820,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2502 u111 111),(R Z7083 u74 74),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3357⟩,⟨⟨Z546,Z5186,Z546,Z546⟩,⟨(R Z1736 u42 42),Z6022,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2714,Z7295,Z2714,Z2714⟩,Z3675⟩,⟨⟨Z864,(R (R Z5452 u91 91) u102 102),Z864,Z864⟩,⟨(R u103 Z2022 103),(R Z6366 u31 31),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2881 u64 64),(R Z7593 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3881⟩,⟨⟨Z1093,Z5584,Z1093,Z1093⟩,⟨(R Z2241 u111 111),Z6791,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3061,Z4393⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23321 ok23321)
