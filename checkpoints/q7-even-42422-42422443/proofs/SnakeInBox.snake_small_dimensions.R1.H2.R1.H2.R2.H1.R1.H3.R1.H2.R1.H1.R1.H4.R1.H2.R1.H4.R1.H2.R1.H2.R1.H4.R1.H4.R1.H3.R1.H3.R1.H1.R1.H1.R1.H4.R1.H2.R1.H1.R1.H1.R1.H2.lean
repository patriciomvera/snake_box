import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s21455 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113254932774940) (lf 155659) (lf 155659)) (node (lf 103915460059301) (lf 113254932774966) (lf 103915460059301) (lf 103915460059301)) (node (lf 12617996332616565440534) (lf 140750106050582) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3391821)) (node (node (lf 81000834017446539126980612) (lf 86868264140830) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 102262098411578) (lf 103916265447573) (lf 103916265447573)) (node (lf 13208364209916567371846) (lf 846773497975144484) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3506559)) (node (node (lf 5972893717) (lf 94564443062316) (lf 5972893717) (lf 5972893717)) (node (lf 12819218590) (lf 1135023662652325972) (lf 12819218590) (lf 12819218590)) (node (lf 7852564565) (lf 8117504250012521594950) (lf 7852564565) (lf 7852564565)) (lf 9060319286)) (node (node (lf 88253503491431971867082756) (lf 9298086850338686091310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 1153003977508569102) (lf 44535388872717) (lf 44535388872717)) (lf 3293463) (lf 8456634375))) (node (node (node (lf 1597603) (lf 116554675683356) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 116556688949302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1654938) (lf 103364428546074) (lf 1654938) (lf 1654938)) (lf 3178841)) (node (node (lf 3288473615) (lf 86869874933790) (lf 3288473615) (lf 3288473615)) (node (lf 3825655833) (lf 116555749425228) (lf 3825655833) (lf 3825655833)) (node (lf 909355) (lf 936852088397889584) (lf 909355) (lf 909355)) (lf 86870344515614)) (node (node (lf 102815008776339) (lf 954857686519414828) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926090784102505085681668) (lf 125352782102624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2072701) (lf 140752253075548) (lf 2072701) (lf 2072701)) (lf 102263507894330)) (node (node (lf 88859811084653856798556166) (lf 1135002772065714222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 1153042460416114702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3260709) (lf 86869874556956))) (node (node (node (lf 1368199) (lf 125352782102556) (lf 1368199) (lf 1368199)) (node (lf 7010555477762724118670) (lf 138546787516470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332690001951) (lf 140749300826160) (lf 53332690001951) (lf 53332690001951)) (lf 3457383)) (node (node (lf 1204243) (lf 9298185920734395400222) (lf 1204243) (lf 1204243)) (node (lf 104466155389082) (lf 138546787516492) (lf 104466155389082) (lf 104466155389082)) (node (lf 8389501029) (lf 1153025970560024632) (lf 8389501029) (lf 8389501029)) (lf 1135001673023848492)) (node (node (lf 52228882915343) (lf 1135001672419770412) (lf 52228882915343) (lf 52228882915343)) (node (lf 927851487757353094) (lf 792721504743063564) (lf 927851487757353094) (lf 927851487757353094)) (lf 1720444884831944766) (lf 113258758275150)) (node (node (lf 11879653541) (lf 98964502839348) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 8560027921910960783380) (lf 62128917192781) (lf 62128917192781)) (lf 3391797) (lf 954858784151683100))) (node (node (node (lf 1646745) (lf 783713203023888414) (lf 1646745) (lf 1646745)) (node (lf 797232803100295312) (lf 927843785336537146) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1585320401323098192) (lf 936856485370658884) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3252619)) (node (node (lf 954862087250813060) (lf 810742496027377708) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523341879) (lf 113258154164302) (lf 8523341879) (lf 8523341879)) (node (lf 7449927759) (lf 972891881338503248) (lf 7449927759) (lf 7449927759)) (lf 837768495663366196)) (node (node (lf 855771900802187406) (lf 7822257252446690033710) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14564270279) (lf 882808890453426188) (lf 14564270279) (lf 14564270279)) (lf 3326217) (lf 8926314592)) (node (node (lf 11611234443) (lf 98964503003188) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632852) (lf 8560280123490093989908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935) (lf 102258474139676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351037075484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 125351037075510) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348761) (lf 8117504223624242528278) (lf 53332287348761) (lf 53332287348761)) (lf 3539277)) (node (node (lf 94567664820356) (lf 7600896314765679738910) (lf 94567664820356) (lf 94567664820356)) (node (lf 103366442524820) (lf 102263038017594) (lf 103366442524820) (lf 103366442524820)) (node (lf 62129454243941) (lf 7231952429390097743908) (lf 62129454243941) (lf 62129454243941)) (lf 3624108039)) (node (node (lf 12416393367) (lf 1135001672419475500) (lf 12416393367) (lf 12416393367)) (node (lf 21475344440) (lf 7516979286) (lf 21475344440) (lf 21475344440)) (node (lf 2105561) (lf 1153040265150922822) (lf 2105561) (lf 2105561)) (lf 8926265398)) (node (node (lf 99517413531813) (lf 954858786970566702) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344237589254090412032012) (lf 87970460450830) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3277083) (lf 810734797835190300))) (node (node (node (lf 303109) (lf 6443155484) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 138546787303478) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332555767837) (lf 1153049058291286042) (lf 53332555767837) (lf 53332555767837)) (lf 3318163)) (node (node (lf 5436219409) (lf 9298086841542593069086) (lf 5436219409) (lf 5436219409)) (node (lf 12416622745) (lf 125351037157452) (lf 12416622745) (lf 12416622745)) (node (lf 1958125) (lf 7969849220534656024624) (lf 1958125) (lf 1958125)) (lf 783720902088310828)) (node (node (lf 12550627467) (lf 94565516886060) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 138546787516512) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1711436586065690716) (lf 8926396492)) (node (node (lf 1384489) (lf 7600896326860307644468) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 720660612706942996) (lf 131405666967751) (lf 131405666967751)) (lf 3309863) (lf 927836086473162780))) (node (node (node (lf 1106053) (lf 138546787516444) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 954865381221695546) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 69825364418639) (lf 140749837697080) (lf 69825364418639) (lf 69825364418639)) (lf 3285391)) (node (node (lf 10134659219) (lf 86869875146782) (lf 10134659219) (lf 10134659219)) (node (lf 139100905971885) (lf 954876377143345230) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389500973) (lf 1153042463234687032) (lf 8389500973) (lf 8389500973)) (lf 95666571755566)) (node (node (lf 10551960982613777399830) (lf 810743596881182766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 87970326233100) (lf 1646665) (lf 1646665)) (lf 3162371) (lf 116557158809684)) (node (node (lf 15637815465) (lf 9298086853637220974644) (lf 15637815465) (lf 15637815465)) (node (lf 114912791167120) (lf 1153022669609173012) (lf 114912791167120) (lf 114912791167120)) (lf 3408183) (lf 95664357097500))) (node (node (node (lf 1812045835) (lf 810734799445983262) (lf 1812045835) (lf 1812045835)) (node (lf 97318457376912) (lf 954865383100809274) (lf 97318457376912) (lf 97318457376912)) (node (lf 1876069) (lf 140750777221190) (lf 1876069) (lf 1876069)) (lf 3375485)) (node (node (lf 84022336846697872777953286) (lf 810742499382820908) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 1135020364251758670) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040714415) (lf 140752253845596) (lf 16040714415) (lf 16040714415)) (lf 954862085975212084)) (node (node (lf 10805821592) (lf 837765195719196718) (lf 10805821592) (lf 10805821592)) (node (lf 15638012101) (lf 7674701295563557027852) (lf 15638012101) (lf 15638012101)) (lf 3211535) (lf 8926511200)) (node (node (lf 12550758563) (lf 1135006070466281524) (lf 12550758563) (lf 12550758563)) (node (lf 121510330671253) (lf 828750302433181718) (lf 121510330671253) (lf 121510330671253)) (lf 3473729) (lf 6845546524)))) (node (node (node (node (lf 1204359) (lf 8456339484) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 113255469662262) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368585) (lf 1153042460952985622) (lf 14564368585) (lf 14564368585)) (lf 3490127)) (node (node (lf 81605370723245044590043142) (lf 837756399626174494) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34638441930775) (lf 113256140750924) (lf 34638441930775) (lf 34638441930775)) (node (lf 128108407095464) (lf 1153042461892509732) (lf 128108407095464) (lf 128108407095464)) (lf 113254932381703)) (node (node (lf 14563877013) (lf 927836087681400876) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 7517028438) (lf 4765294659) (lf 4765294659)) (node (lf 1777849) (lf 972891875030270032) (lf 1777849) (lf 1777849)) (lf 138547391594550)) (node (node (lf 8412526037914533249156) (lf 95665968037934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114897932) (lf 855787292823371790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3522845) (lf 927828389891653660))) (node (node (node (lf 1351813) (lf 138546787303452) (lf 1351813) (lf 1351813)) (node (lf 105015240155307) (lf 7516979254) (lf 105015240155307) (lf 105015240155307)) (node (lf 68725718556749) (lf 140748495519780) (lf 68725718556749) (lf 68725718556749)) (lf 3473761)) (node (node (lf 14026940559) (lf 86867861749790) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751532957909018) (lf 8456421452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1958059) (lf 1153029268558086192) (lf 1958059) (lf 1958059)) (lf 94563100622853)) (node (node (lf 51129237069837) (lf 94564845879340) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834058006599) (lf 8456634470) (lf 47834058006599) (lf 47834058006599)) (lf 141304224522429) (lf 9060728908)) (node (node (lf 3825541157) (lf 837768495193604148) (lf 3825541157) (lf 3825541157)) (node (lf 936862535504150670) (lf 855771900063236116) (lf 936862535504150670) (lf 936862535504150670)) (lf 3457325) (lf 1026915279751708700))) (node (node (node (lf 1187973) (lf 6862963501421172195358) (lf 1187973) (lf 1187973)) (node (lf 62125695688749) (lf 102261427109946) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332690051161) (lf 12617777246) (lf 53332690051161) (lf 53332690051161)) (lf 3457393)) (node (node (lf 29139004497941) (lf 6641611587432091074604) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551150149804) (lf 1026933971449725006) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980484269) (lf 936853188714823742) (lf 16980484269) (lf 16980484269)) (lf 95666437799982)) (node (node (lf 88521357582479) (lf 95662612332590) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028807) (lf 846773496364531724) (lf 7047028807) (lf 7047028807)) (lf 3514795) (lf 116555749425159)) (node (node (lf 3020251171) (lf 954862085505450036) (lf 3020251171) (lf 3020251171)) (node (lf 14027391120) (lf 7674701299961603538964) (lf 14027391120) (lf 14027391120)) (lf 3277113) (lf 98961147199516))) (node (node (node (lf 11476770955) (lf 9297969747952281223198) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 102262098280506) (lf 3959873587) (lf 3959873587)) (node (lf 107598678076771388835266596) (lf 140751448309840) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473789)) (node (node (lf 711652314142883974) (lf 1026915279751790636) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705567) (lf 1026937269984690260) (lf 69823216705567) (lf 69823216705567)) (node (lf 13577312605488510795824) (lf 972881979425620030) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 98964972814388)) (node (node (lf 2617548835) (lf 954858784151928878) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 8117450174931155845132) (lf 5302231115) (lf 5302231115)) (lf 3178773) (lf 125353252077668)) (node (node (lf 11068262641749675245580) (lf 954865381221548086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120960574849172) (lf 87970997321750) (lf 120960574849172) (lf 120960574849172)) (lf 3490115) (lf 102259682131996)))) (node (node (node (node (lf 1335435) (lf 113256543404060) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 1135020364117164086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1802442) (lf 990879889287249946) (lf 1802442) (lf 1802442)) (lf 3424597)) (node (node (lf 6420178585566483398790) (lf 86867190579230) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579666835947542) (lf 116554004594764) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 893003) (lf 1153025969352065062) (lf 893003) (lf 893003)) (lf 8926396444)) (node (node (lf 32437673631771) (lf 927836089694666796) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 138546921832534) (lf 13624713411) (lf 13624713411)) (node (lf 140753059381432) (lf 140751447769168) (lf 140753059381432) (lf 140753059381432)) (lf 102263507648570)) (node (node (lf 56628540153895) (lf 95665968119854) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232238784527) (lf 1153030365788028942) (lf 52232238784527) (lf 52232238784527)) (lf 3522847) (lf 1026907583170199580))) (node (node (node (lf 319495) (lf 7516979228) (lf 319495) (lf 319495)) (node (lf 131404458762415) (lf 1135032458745249846) (lf 131404458762415) (lf 131404458762415)) (node (lf 16980353237) (lf 855780696961564720) (lf 16980353237) (lf 16980353237)) (lf 3424613)) (node (node (lf 11879587985) (lf 86868264484894) (lf 11879587985) (lf 11879587985)) (node (lf 104466222637226) (lf 138546787385420) (lf 104466222637226) (lf 104466222637226)) (node (lf 7584194661) (lf 1153042462697816112) (lf 7584194661) (lf 7584194661)) (lf 94566926172204)) (node (node (lf 1279072873654419468) (lf 1026915280557473836) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 56630687948871) (lf 720657313635139596) (lf 56630687948871) (lf 56630687948871)) (lf 140754468700348) (lf 113258623926350)) (node (node (lf 7046897705) (lf 98962489573428) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 87970863104020) (lf 1712209) (lf 1712209)) (lf 3457327) (lf 810743593928343580))) (node (node (node (lf 1253521) (lf 774706004842872862) (lf 1253521) (lf 1253521)) (node (lf 7583703057) (lf 7822347331036307374138) (lf 7583703057) (lf 7583703057)) (node (lf 12986944728738600517712) (lf 972881983854805054) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359091)) (node (node (lf 83418980840614172431630340) (lf 783720898934194220) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228341791) (lf 1026933971449806926) (lf 4228341791) (lf 4228341791)) (node (lf 8523751535) (lf 140750240579646) (lf 8523751535) (lf 8523751535)) (lf 95666438012974)) (node (node (lf 105014032031887) (lf 1026916379263418414) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047094345) (lf 7231952416195958210572) (lf 7047094345) (lf 7047094345)) (lf 3211529) (lf 138547391594582)) (node (node (lf 3959775243) (lf 98964502921268) (lf 3959775243) (lf 3959775243)) (node (lf 46734814781461) (lf 8117450179329202356244) (lf 46734814781461) (lf 46734814781461)) (lf 3440955) (lf 98962892029980))) (node (node (node (lf 1155085) (lf 927828389891850270) (lf 1155085) (lf 1155085)) (node (lf 11363446580124630417428) (lf 102262098362426) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 129757943210148) (lf 120957017243740) (lf 129757943210148) (lf 129757943210148)) (lf 3383707)) (node (node (lf 1677910037) (lf 837764095133827116) (lf 1677910037) (lf 1677910037)) (node (lf 105015911243935) (lf 116556689047636) (lf 105015911243935) (lf 105015911243935)) (node (lf 13651140117477859147826) (lf 140750239809598) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 102263507337270)) (node (node (lf 93469629776035) (lf 95665967956014) (lf 93469629776035) (lf 93469629776035)) (node (lf 1663115) (lf 1153042460281896972) (lf 1663115) (lf 1663115)) (lf 3162391) (lf 8926511206)) (node (node (lf 11068532857727317475340) (lf 102261426962486) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 1153018271696814102) (lf 48934106488855) (lf 48934106488855)) (lf 3211591) (lf 102261426962460))))) (node (node (node (node (node (lf 286731) (lf 116553870311452) (lf 286731) (lf 286731)) (node (lf 103915460059277) (lf 116553870311478) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777753) (lf 1153025968278323222) (lf 1777753) (lf 1777753)) (lf 3440973)) (node (node (lf 774698310208405636) (lf 86868935229470) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973625493) (lf 1135009369001082938) (lf 101716973625493) (lf 101716973625493)) (node (lf 13208364209916567371814) (lf 7231916400593078714404) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539327)) (node (node (lf 5973155865) (lf 1026915279751970860) (lf 5973155865) (lf 5973155865)) (node (lf 4228325425) (lf 116556689178708) (lf 4228325425) (lf 4228325425)) (node (lf 7852564533) (lf 936857580453101638) (lf 7852564533) (lf 7852564533)) (lf 113258623778870)) (node (node (lf 88255274378863047984037892) (lf 927837189206294574) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140365) (lf 720660612304289806) (lf 51132727140365) (lf 51132727140365)) (lf 3326231) (lf 9060728944))) (node (node (node (lf 7158066364012550996100) (lf 116555749425180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 6443155510) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 140750106083354) (lf 1810525) (lf 1810525)) (lf 3211609)) (node (node (lf 5435957263) (lf 927828390428917790) (lf 5435957263) (lf 5435957263)) (node (lf 3825639449) (lf 1135023662652096588) (lf 3825639449) (lf 3825639449)) (node (lf 811051) (lf 140750106263600) (lf 811051) (lf 811051)) (lf 86870344859678)) (node (node (lf 10671579283) (lf 954857687458938924) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 7517028448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14020088513050675347548) (lf 1153049062720471132) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 113258757996620)) (node (node (lf 783718705347707014) (lf 98962489393204) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644899552838074382) (lf 140747018584078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3162407) (lf 783720896249823260))) (node (node (node (lf 1630343) (lf 7517028380) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 8456634422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825498701903) (lf 103366442352696) (lf 69825498701903) (lf 69825498701903)) (lf 3359083)) (node (node (lf 1543675923) (lf 1026907584915603486) (lf 1543675923) (lf 1543675923)) (node (lf 103916399665325) (lf 8456634444) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315693645) (lf 8117450199120411656248) (lf 7315693645) (lf 7315693645)) (lf 94566926499884)) (node (node (lf 34636696838159) (lf 94566456623148) (lf 34636696838159) (lf 34636696838159)) (node (lf 109964519030918) (lf 103364831576076) (lf 109964519030918) (lf 109964519030918)) (lf 14093884496544365527102) (lf 113258624172110)) (node (node (lf 12416524453) (lf 927840485056823348) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192721) (lf 7010555462912068419604) (lf 62128917192721) (lf 62128917192721)) (lf 3424565) (lf 95663283355676))) (node (node (node (lf 1646761) (lf 783713205037154334) (lf 1646761) (lf 1646761)) (node (lf 97318457409704) (lf 927843786276061242) (lf 97318457409704) (lf 97318457409704)) (node (lf 827491) (lf 140750643003460) (lf 827491) (lf 827491)) (lf 3449251)) (node (node (lf 1237015) (lf 7600869300864496861228) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 1026933973194670158) (lf 4228243487) (lf 4228243487)) (node (lf 7449927727) (lf 114361826525264) (lf 7449927727) (lf 7449927727)) (lf 98961147199493)) (node (node (lf 855771900802154638) (lf 837765193974366254) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638012103) (lf 936852085981970444) (lf 15638012103) (lf 15638012103)) (lf 3195149) (lf 7516979205)) (node (node (lf 11745452195) (lf 1026919679543509044) (lf 11745452195) (lf 11745452195)) (node (lf 121510599237829) (lf 1153042460818767892) (lf 121510599237829) (lf 121510599237829)) (lf 3375425) (lf 5771804700)))) (node (node (node (node (lf 1204357) (lf 6845726748) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 7516815414) (lf 103915728511117) (lf 103915728511117)) (node (lf 103971162662587912732344344) (lf 936831192174034966) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3408207)) (node (node (lf 1171471) (lf 837756397881344030) (lf 1171471) (lf 1171471)) (node (lf 101167217803412) (lf 1135009369135480890) (lf 101167217803412) (lf 101167217803412)) (node (lf 57731273498697) (lf 140750106165284) (lf 57731273498697) (lf 57731273498697)) (lf 102263507337244)) (node (node (lf 14563877015) (lf 94566456328236) (lf 14563877015) (lf 14563877015)) (node (lf 21475344432) (lf 138546787385430) (lf 21475344432) (lf 21475344432)) (node (lf 2105529) (lf 1153042464174211142) (lf 2105529) (lf 2105529)) (lf 125353251864630)) (node (node (lf 125906229502117) (lf 95663954772014) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827885064449117683724) (lf 140748226936846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3391773) (lf 86865042718748))) (node (node (node (lf 565253) (lf 125351037157404) (lf 565253) (lf 565253)) (node (lf 34637770711055) (lf 8456421430) (lf 34637770711055) (lf 34637770711055)) (node (lf 68725987057741) (lf 103365100175396) (lf 68725987057741) (lf 68725987057741)) (lf 3375457)) (node (node (lf 9731956877) (lf 927828393113272350) (lf 9731956877) (lf 9731956877)) (node (lf 101716906541208) (lf 6845808716) (lf 101716906541208) (lf 101716906541208)) (node (lf 1941707) (lf 855780692532379696) (lf 1941707) (lf 1941707)) (lf 810742499852582956)) (node (node (lf 837756402512576650) (lf 1135001672419557420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026937276495052932) (lf 8456634464) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 14020088513050675347548) (lf 9060614220)) (node (node (lf 2751782949) (lf 837768492509249588) (lf 2751782949) (lf 2751782949)) (node (lf 114912858267791) (lf 738678309751390228) (lf 114912858267791) (lf 114912858267791)) (lf 3375405) (lf 954857684640038940))) (node (node (node (lf 1187975) (lf 8456634396) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 102260353368122) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641437727) (lf 104466222415934) (lf 52232641437727) (lf 52232641437727)) (lf 3375473)) (node (node (lf 10403094675) (lf 1134993975838375966) (lf 10403094675) (lf 10403094675)) (node (lf 103916332548268) (lf 954876378217087054) (lf 103916332548268) (lf 103916332548268)) (node (lf 7315497005) (lf 140749837156408) (lf 7315497005) (lf 7315497005)) (lf 837765197128482862)) (node (node (lf 88521357615255) (lf 810743597954924590) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528773) (lf 140748226920460) (lf 4899528773) (lf 4899528773)) (lf 3293443) (lf 1026937272199315540)) (node (node (lf 15637881001) (lf 927840487741177908) (lf 15637881001) (lf 15637881001)) (node (lf 114912791167120) (lf 936852086518841364) (lf 114912791167120) (lf 114912791167120)) (lf 3424567) (lf 95665028186140))) (node (node (node (lf 1812062219) (lf 7600869293167915466782) (lf 1812062219) (lf 1812062219)) (node (lf 97318323159184) (lf 954865384040333370) (lf 97318323159184) (lf 97318323159184)) (node (lf 57731139018789) (lf 972891879459455056) (lf 57731139018789) (lf 57731139018789)) (lf 3391869)) (node (node (lf 84023517438318590189256710) (lf 94563100704812) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148511) (lf 116554675699796) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454063665) (lf 17181409374) (lf 62129454063665) (lf 62129454063665)) (lf 98964972683316)) (node (node (lf 10805821584) (lf 9297996778346138517550) (lf 10805821584) (lf 10805821584)) (node (lf 14564335817) (lf 7969849200743446724620) (lf 14564335817) (lf 14564335817)) (lf 3244303) (lf 9060728928)) (node (node (lf 12550758539) (lf 98964503134260) (lf 12550758539) (lf 12550758539)) (node (lf 120960776315076) (lf 103364831658006) (lf 120960776315076) (lf 120960776315076)) (lf 3506497) (lf 7516635164)))) (node (node (node (node (lf 1335431) (lf 113255469662236) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 113256140750902) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564368537) (lf 140747555454998) (lf 14564368537) (lf 14564368537)) (lf 3178833)) (node (node (lf 96217938927759) (lf 837756400565698590) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 113257214492748) (lf 31339772698647) (lf 31339772698647)) (node (lf 909421) (lf 1153018272770555942) (lf 909421) (lf 909421)) (lf 116557158711324)) (node (node (lf 12416458905) (lf 8412643133699505373228) (lf 12416458905) (lf 12416458905)) (node (lf 5570601027) (lf 138546787434582) (lf 5570601027) (lf 5570601027)) (node (lf 17248886969) (lf 1153040265822011472) (lf 17248886969) (lf 17248886969)) (lf 8926511158)) (node (node (lf 8412526040113556504708) (lf 1026916379263762478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 103363623239694) (lf 1695823) (lf 1695823)) (lf 3408159) (lf 954849988058529820))) (node (node (node (lf 1613957) (lf 8456421404) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 138546787385398) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132995575837) (lf 103365234393126) (lf 51132995575837) (lf 51132995575837)) (lf 3490145)) (node (node (lf 10805715085) (lf 86868935491614) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 125351037239372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1663147) (lf 1153030368069730352) (lf 1663147) (lf 1663147)) (lf 94566926090284)) (node (node (lf 51129237020685) (lf 94565516967980) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687899719) (lf 138546921832550) (lf 56630687899719) (lf 56630687899719)) (lf 139104127525053) (lf 113258623844430)) (node (node (lf 7046766629) (lf 927840484519936052) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656526) (lf 882793497827508244) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3506477) (lf 94564845453340))) (node (node (node (lf 1253509) (lf 774706002426953758) (lf 1253509) (lf 1253509)) (node (lf 7583703087) (lf 102262098198586) (lf 7583703087) (lf 7583703087)) (node (lf 53332690051153) (lf 127555966599272) (lf 53332690051153) (lf 53332690051153)) (lf 3482023)) (node (node (lf 46732801155093) (lf 6862972516317008347180) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 113257214558286) (lf 1564735) (lf 1564735)) (node (lf 138554371768492) (lf 972881985733853246) (lf 138554371768492) (lf 138554371768492)) (lf 95666572017710)) (node (node (lf 105014166282391) (lf 954858784151748654) (lf 105014166282391) (lf 105014166282391)) (node (lf 5436416069) (lf 7674638245168773726220) (lf 5436416069) (lf 5436416069)) (lf 3547567) (lf 1135023663256404052)) (node (node (lf 3959791659) (lf 98962489655348) (lf 3959791659) (lf 3959791659)) (node (lf 5839167571) (lf 7969849205141493235732) (lf 5839167571) (lf 5839167571)) (lf 3309881) (lf 927840484519739420))) (node (node (node (lf 13624254603) (lf 810734802801426462) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 102263037804602) (lf 1482805) (lf 1482805)) (node (lf 130307766132933) (lf 990910676015480920) (lf 130307766132933) (lf 130307766132933)) (lf 3506557)) (node (node (lf 83573018345606) (lf 94565516623916) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216672815) (lf 116555078434900) (lf 69823216672815) (lf 69823216672815)) (node (lf 958547) (lf 1153040264614051902) (lf 958547) (lf 958547)) (lf 98964972896308)) (node (node (lf 11208532131) (lf 95663283601454) (lf 11208532131) (lf 11208532131)) (node (lf 5302214667) (lf 1153029266142167052) (lf 5302214667) (lf 5302214667)) (lf 3195157) (lf 125353386295396)) (node (node (lf 11068532859376786292772) (lf 102260353220662) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775721043) (lf 140748227002390) (lf 52232775721043) (lf 52232775721043)) (lf 3195205) (lf 927843783054671900)))) (node (node (node (node (lf 1597579) (lf 113257214492700) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 113258154016822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1802394) (lf 87971265757210) (lf 1802394) (lf 1802394)) (lf 3473749)) (node (node (lf 7600770206283894702214) (lf 86867861667870) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515577) (lf 116554675683404) (lf 1515577) (lf 1515577)) (node (lf 892971) (lf 1153040263003439142) (lf 892971) (lf 892971)) (lf 138547391594524)) (node (node (lf 32437539397651) (lf 954857684774584364) (lf 32437539397651) (lf 32437539397651)) (node (lf 111063963566275) (lf 125351171489888) (lf 111063963566275) (lf 111063963566275)) (node (lf 1024123) (lf 1153042465382170712) (lf 1024123) (lf 1024123)) (lf 1026922978548154426)) (node (node (lf 56628540137507) (lf 95665028644910) (lf 56628540137507) (lf 56628540137507)) (node (lf 52232104501263) (lf 1153035863346249742) (lf 52232104501263) (lf 52232104501263)) (lf 3178789) (lf 86868263944220))) (node (node (node (lf 581639) (lf 138546787385372) (lf 581639) (lf 581639)) (node (lf 131403519221903) (lf 125352782102582) (lf 131403519221903) (lf 131403519221903)) (node (lf 16913244372) (lf 972874287273410608) (lf 16913244372) (lf 16913244372)) (lf 3457381)) (node (node (lf 14027071633) (lf 86868935573534) (lf 14027071633) (lf 14027071633)) (node (lf 104466222637210) (lf 8456503372) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389533805) (lf 140749300285488) (lf 8389533805) (lf 8389533805)) (lf 1026915281966759980)) (node (node (lf 1302559) (lf 9298185928430976794668) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 846759202713157644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104060407996) (lf 113257214492677)) (node (node (lf 11342766245) (lf 98962892226612) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 140748226986004) (lf 53331750412365) (lf 53331750412365)) (lf 3244337) (lf 95661135872028))) (node (node (node (lf 1384593) (lf 9297933719155262193694) (lf 1384593) (lf 1384593)) (node (lf 91882494582086001678942224) (lf 927843783591706682) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1585320401457348696) (lf 990896382364319806) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391859)) (node (node (lf 810731505810817156) (lf 783720899605282860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341883) (lf 113256543551566) (lf 8523341883) (lf 8523341883)) (node (lf 7584211023) (lf 936856487249707076) (lf 7584211023) (lf 7584211023)) (lf 1135002772535476270)) (node (node (lf 7010483411371519295630) (lf 95665028251694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047159881) (lf 7674674273965792755724) (lf 7047159881) (lf 7047159881)) (lf 3227913) (lf 8926511190)) (node (node (lf 11745468587) (lf 98962892390452) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 8560172037099036901396) (lf 48933972254741) (lf 48933972254741)) (lf 3473723) (lf 98963563118620))) (node (node (node (lf 42334217805837) (lf 86867190399006) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716797751741530148) (lf 1135009369001033786) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 127558718357668) (lf 140752253616220) (lf 127558718357668) (lf 127558718357668)) (lf 3408255)) (node (node (lf 3825410071) (lf 927836086473424940) (lf 3825410071) (lf 3825410071)) (node (lf 12819316910) (lf 1026937271729553492) (lf 12819316910) (lf 12819316910)) (node (lf 8389566565) (lf 1153035866970128452) (lf 8389566565) (lf 8389566565)) (lf 5100716037)) (node (node (lf 1351717) (lf 927837186521940014) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1153049057351761932) (lf 44535388921869) (lf 44535388921869)) (lf 3211543) (lf 138547391594608)) (node (node (lf 11068532859376786243596) (lf 102262098051126) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641372183) (lf 1153022669743390742) (lf 52232641372183) (lf 52232641372183)) (lf 3260743) (lf 102262098051100))))) (node (node (node (node (node (lf 548875) (lf 5771984924) (lf 548875) (lf 548875)) (node (lf 103915728511141) (lf 5771984950) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348821) (lf 891795195900248086) (lf 53332287348821) (lf 53332287348821)) (lf 3457357)) (node (node (lf 79174300680324) (lf 1134993975837900830) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996881045) (lf 102263037935674) (lf 103915996881045) (lf 103915996881045)) (node (lf 13208364209366475784230) (lf 8117360116132747804708) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 94566925828124)) (node (node (lf 10268893333) (lf 94564845715500) (lf 10268893333) (lf 10268893333)) (node (lf 175926021652528) (lf 125351037239382) (lf 175926021652528) (lf 175926021652528)) (node (lf 7852433461) (lf 1153035867104346182) (lf 7852433461) (lf 7852433461)) (lf 116557158711350)) (node (node (lf 88255274414891845003001860) (lf 954858784286212142) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458639373) (lf 103364831592462) (lf 51132458639373) (lf 51132458639373)) (lf 3162395) (lf 138547391611004))) (node (node (node (lf 106501) (lf 1135023662652096540) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 125351037157430) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332555767885) (lf 1153025968546758682) (lf 53332555767885) (lf 53332555767885)) (lf 3277145)) (node (node (lf 3288473613) (lf 927828391100006430) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 116556688949324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 614443) (lf 7231979457584931782704) (lf 614443) (lf 614443)) (lf 86870345105438)) (node (node (lf 10671579275) (lf 94564443144236) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943860034904068) (lf 138546787434592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1711436586065756268) (lf 140753058463838) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 116557158711372)) (node (node (lf 92370185240710) (lf 98964502659124) (lf 92370185240710) (lf 92370185240710)) (node (lf 114912858300615) (lf 720658413683654676) (lf 114912858300615) (lf 114912858300615)) (lf 3227943) (lf 810742494416699420))) (node (node (node (lf 598057) (lf 138546787434524) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 138546921832502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332689936415) (lf 972878685319921720) (lf 53332689936415) (lf 53332689936415)) (lf 3391851)) (node (node (lf 1812111379) (lf 86868935622686) (lf 1812111379) (lf 1812111379)) (node (lf 139100906021045) (lf 138546921832524) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693613) (lf 8560172056890246201400) (lf 7315693613) (lf 7315693613)) (lf 810743599364210734)) (node (node (lf 52228882882575) (lf 1135001672554086444) (lf 52228882882575) (lf 52228882882575)) (node (lf 113263121064070) (lf 882793497290637324) (lf 113263121064070) (lf 113263121064070)) (lf 14093884496544365527102) (lf 113258758389838)) (node (node (lf 15637749925) (lf 927840485727911988) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 1153018271562596372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3473717) (lf 95663954444316))) (node (node (node (lf 7379454317793767374980) (lf 810734797969588254) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 797232803100295312) (lf 954865382027067450) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 843875) (lf 936857584882286662) (lf 843875) (lf 843875)) (lf 3187075)) (node (node (lf 47832447000599) (lf 810742496698466348) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 1135020364117442638) (lf 8523341871) (lf 8523341871)) (node (lf 8523735119) (lf 140751448539216) (lf 8523735119) (lf 8523735119)) (lf 98964972601396)) (node (node (lf 88521290481808) (lf 837765194645454894) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399365) (lf 103363489021964) (lf 14027399365) (lf 14027399365)) (lf 3244301) (lf 7516979207)) (node (node (lf 12550791339) (lf 98963563528244) (lf 12550791339) (lf 12550791339)) (node (lf 121510599237781) (lf 1153049057888632852) (lf 121510599237781) (lf 121510599237781)) (lf 3408193) (lf 6442893340)))) (node (node (node (node (lf 1335429) (lf 7516815388) (lf 1335429) (lf 1335429)) (node (lf 130304812916909) (lf 138546787221558) (lf 130304812916909) (lf 130304812916909)) (node (lf 12691760790363645214744) (lf 1153035863883120662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3440975)) (node (node (lf 81604190059559036492267526) (lf 837756398552432670) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103366241058964) (lf 954876376337989708) (lf 103366241058964) (lf 103366241058964)) (node (lf 62129454243913) (lf 1153025969217847332) (lf 62129454243913) (lf 62129454243913)) (lf 8926101532)) (node (node (lf 10805780629) (lf 7822347323339725979692) (lf 10805780629) (lf 10805780629)) (node (lf 21475295280) (lf 8456503382) (lf 21475295280) (lf 21475295280)) (node (lf 1908953) (lf 140750776680518) (lf 1908953) (lf 1908953)) (lf 8926314550)) (node (node (lf 6641602578041397330052) (lf 95665028513838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947084) (lf 1153012773601722382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3473693) (lf 837756396002066460))) (node (node (node (lf 1155205) (lf 6845808668) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 125351037239350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332555702301) (lf 990882088713158692) (lf 53332555702301) (lf 53332555702301)) (lf 3408225)) (node (node (lf 10805715087) (lf 954849988864278558) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 7516897356) (lf 1531963) (lf 1531963)) (node (lf 1941675) (lf 1153025970023153712) (lf 1941675) (lf 1941675)) (lf 94566925910060)) (node (node (lf 15944730714125) (lf 94566456410156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404100) (lf 138546921832544) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 141304224653533) (lf 138547391594572)) (node (node (lf 3288670247) (lf 837768493180338228) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 792721505279934484) (lf 131405666967695) (lf 131405666967695)) (lf 3391789) (lf 94563771711516))) (node (node (node (lf 1253511) (lf 138546921832476) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 102261024456762) (lf 1450033) (lf 1450033)) (node (lf 69825364418591) (lf 114361827065936) (lf 69825364418591) (lf 69825364418591)) (lf 3408241)) (node (node (lf 10403111059) (lf 86869875228702) (lf 10403111059) (lf 10403111059)) (node (lf 138551150198964) (lf 954876379156611150) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980484325) (lf 882809993186279486) (lf 16980484325) (lf 16980484325)) (lf 95666437718062)) (node (node (lf 88521357615247) (lf 810743598894448686) (lf 88521357615247) (lf 88521357615247)) (node (lf 5436416071) (lf 6493992581253686394892) (lf 5436416071) (lf 5436416071)) (lf 3416479) (lf 116555749425157)) (node (node (lf 1400875) (lf 954862083492184116) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 103364025892884) (lf 14027440272) (lf 14027440272)) (lf 3211577) (lf 1135002771930857500))) (node (node (node (lf 9597722763) (lf 810734800788160542) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 102261024538682) (lf 3691421747) (lf 3691421747)) (node (lf 107598678076773038304280644) (lf 990906277968969808) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 94563771793452) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 116555749441620) (lf 69823216705591) (lf 69823216705591)) (node (lf 13577312605488510992464) (lf 140753059151976) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 98964972765236)) (node (node (lf 88521290481808) (lf 837765196658720814) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638077641) (lf 855760901323079692) (lf 15638077641) (lf 15638077641)) (lf 3260687) (lf 125353251962980)) (node (node (lf 1417261) (lf 1135006070600597556) (lf 1417261) (lf 1417261)) (node (lf 120960776315028) (lf 936836693490270230) (lf 120960776315028) (lf 120960776315028)) (lf 3522881) (lf 138546787041308)))) (node (node (node (node (lf 1597575) (lf 113256140750876) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 1026933971449659446) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311240331416) (lf 792721505682587674) (lf 119311240331416) (lf 119311240331416)) (lf 3375445)) (node (node (lf 113810124972175) (lf 927828389892030494) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307581975) (lf 1135020364117164108) (lf 34638307581975) (lf 34638307581975)) (node (lf 893027) (lf 1153022670817132582) (lf 893027) (lf 893027)) (lf 6845333509)) (node (node (lf 14563942553) (lf 927836088755142700) (lf 14563942553) (lf 14563942553)) (node (lf 97322144410151951708749891) (lf 138546787516502) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17248755897) (lf 990906273539784784) (lf 17248755897) (lf 17248755897)) (lf 102263507484730)) (node (node (lf 8412526040113757855876) (lf 95665028595758) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232238784583) (lf 140750105985038) (lf 52232238784583) (lf 52232238784583)) (lf 3440927) (lf 86867190202396))) (node (node (node (lf 122887) (lf 125351037239324) (lf 122887) (lf 122887)) (node (lf 131403519221927) (lf 8456503350) (lf 131403519221927) (lf 131403519221927)) (node (lf 68725718556701) (lf 140748629737510) (lf 68725718556701) (lf 68725718556701)) (lf 3514795)) (node (node (lf 11879456909) (lf 86869875015710) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 6845890636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130857723052202) (lf 1153035865627951152) (lf 130857723052202) (lf 130857723052202)) (lf 94563100622855)) (node (node (lf 1279072873654468628) (lf 1135001672419639340) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 47834057990211) (lf 138546921832560) (lf 47834057990211) (lf 47834057990211)) (lf 140754468831452) (lf 113258758062158)) (node (node (lf 3825606697) (lf 954862082686812212) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074416623758) (lf 972865490375082004) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3522861) (lf 94565516541980))) (node (node (node (lf 1384581) (lf 774706003098042398) (lf 1384581) (lf 1384581)) (node (lf 7583703085) (lf 1135009369000869946) (lf 7583703085) (lf 7583703085)) (node (lf 53332690018385) (lf 17181409440) (lf 53332690018385) (lf 53332690018385)) (lf 3506545)) (node (node (lf 46732801187861) (lf 783720898263105580) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 1135020364117229646) (lf 4228341815) (lf 4228341815)) (node (lf 1957999) (lf 104466221875262) (lf 1957999) (lf 1957999)) (lf 95666437881902)) (node (node (lf 105014166282383) (lf 95663283421230) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286981) (lf 8117360102938608271372) (lf 5973286981) (lf 5973286981)) (lf 3383707) (lf 116557159055444)) (node (node (lf 3959808043) (lf 98963563397172) (lf 3959808043) (lf 3959808043)) (node (lf 1744981) (lf 855765299369590804) (lf 1744981) (lf 1744981)) (lf 3359035) (lf 98961818288156))) (node (node (node (lf 10403045515) (lf 837756396002263070) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579237) (lf 1026922976333529146) (lf 31339638579237) (lf 31339638579237)) (node (lf 128108474179749) (lf 118757993988184) (lf 128108474179749) (lf 128108474179749)) (lf 3539325)) (node (node (lf 86871620378758) (lf 837764093791649836) (lf 86871620378758) (lf 86871620378758)) (node (lf 69823216672799) (lf 116555749523540) (lf 69823216672799) (lf 69823216672799)) (node (lf 958515) (lf 990896377935134782) (lf 958515) (lf 958515)) (lf 1135006071070359604)) (node (node (lf 11476967587) (lf 95663954690094) (lf 11476967587) (lf 11476967587)) (node (lf 1695947) (lf 8117504218126684389388) (lf 1695947) (lf 1695947)) (lf 3227925) (lf 7517028357)) (node (node (lf 90673421184014633310388236) (lf 102261024309302) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232775721031) (lf 1153012774138593302) (lf 52232775721031) (lf 52232775721031)) (lf 3342661) (lf 102260353220636)))) (node (node (node (node (lf 1335443) (lf 1135020364117164060) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 116554675683382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14765605018) (lf 140748227035162) (lf 14765605018) (lf 14765605018)) (lf 3539285)) (node (node (lf 1187857) (lf 86868935409694) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 1026937269984591948) (lf 3825655861) (lf 3825655861)) (node (lf 909411) (lf 1153022671488221232) (lf 909411) (lf 909411)) (lf 8926511132)) (node (node (lf 32437539397643) (lf 954857685445673004) (lf 32437539397643) (lf 32437539397643)) (node (lf 1613893) (lf 125351842578528) (lf 1613893) (lf 1613893)) (node (lf 1040507) (lf 140751984640088) (lf 1040507) (lf 1040507)) (lf 102263507779642)) (node (node (lf 56628540203047) (lf 1135002771931398190) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 972855591146553358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3195173) (lf 86868935032860))) (node (node (node (lf 1171591) (lf 8456503324) (lf 1171591) (lf 1171591)) (node (lf 105015105904807) (lf 7517028406) (lf 105015105904807) (lf 105015105904807)) (node (lf 53332690001999) (lf 990888685782925360) (lf 53332690001999) (lf 53332690001999)) (lf 3506533)) (node (node (lf 14027202705) (lf 1134993975838244894) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844155546) (lf 7517028428) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7584194637) (lf 1153049059767681072) (lf 7584194637) (lf 7584194637)) (lf 94566926303276)) (node (node (lf 17044242358287) (lf 1026915281496997932) (lf 17044242358287) (lf 17044242358287)) (node (lf 113812943986883) (lf 720660612170072076) (lf 113812943986883) (lf 113812943986883)) (lf 1720444884832075870) (lf 113258624057422)) (node (node (lf 11879653543) (lf 98963563315252) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434573) (lf 6493992585651732906004) (lf 62127843434573) (lf 62127843434573)) (lf 3309873) (lf 837765192095219740))) (node (node (node (lf 1646737) (lf 774706005782396958) (lf 1646737) (lf 1646737)) (node (lf 97318524526761) (lf 927843784262795322) (lf 97318524526761) (lf 97318524526761)) (node (lf 1585320401457348688) (lf 104464342827070) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424627)) (node (node (lf 954846693886673028) (lf 9297942734051098345516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228309039) (lf 113257214640206) (lf 4228309039) (lf 4228309039)) (node (lf 7584210991) (lf 140750643232836) (lf 7584210991) (lf 7584210991)) (lf 95666438127662)) (node (node (lf 720663361889681550) (lf 95665967775790) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13490512069) (lf 1153022669072302092) (lf 13490512069) (lf 13490512069)) (lf 3260681) (lf 9060728918)) (node (node (lf 11611234467) (lf 98963563479092) (lf 11611234467) (lf 11611234467)) (node (lf 51132995510293) (lf 8117504222524730900500) (lf 51132995510293) (lf 51132995510293)) (lf 3506491) (lf 1135006070465789980))) (node (node (node (lf 80999653353768227677749252) (lf 86867861487646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716797751741530132) (lf 102263037886522) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 129757741613220) (lf 17181179998) (lf 129757741613220) (lf 129757741613220)) (lf 3441023)) (node (node (lf 5972893719) (lf 954857684640301100) (lf 5972893719) (lf 5972893719)) (node (lf 12819316894) (lf 116555749572692) (lf 12819316894) (lf 12819316894)) (node (lf 8389566549) (lf 1153042464039993412) (lf 8389566549) (lf 8389566549)) (lf 8926101558)) (node (node (lf 55528894308389) (lf 927837187193028654) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 720658413281001486) (lf 42336231399437) (lf 42336231399437)) (lf 3227927) (lf 8456634373)) (node (node (lf 97318390292645) (lf 1135009369000722486) (lf 97318390292645) (lf 97318390292645)) (node (lf 12617996333166656897094) (lf 855787293360242710) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3342663) (lf 1135009369000722460))))) (node (node (node (node (node (lf 286739) (lf 6443073564) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 6443073590) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1153030366324899862) (lf 53332287348809) (lf 53332287348809)) (lf 3490125)) (node (node (lf 94567463469188) (lf 86869874753566) (lf 94567463469188) (lf 94567463469188)) (node (lf 103366442524836) (lf 1135009369001164858) (lf 103366442524836) (lf 103366442524836)) (node (lf 1908841) (lf 1153018272636338212) (lf 1908841) (lf 1908841)) (lf 8925921308)) (node (node (lf 10805780631) (lf 94565516804140) (lf 10805780631) (lf 10805780631)) (node (lf 175926021652528) (lf 6845890646) (lf 175926021652528) (lf 175926021652528)) (node (lf 2105577) (lf 972886377472131142) (lf 2105577) (lf 2105577)) (lf 8926183478)) (node (node (lf 99517413499043) (lf 954858784957300782) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344827939109294114947140) (lf 936836692953399310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3244315) (lf 774706000279355420))) (node (node (node (lf 172037) (lf 116556688949276) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 7516897334) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725987057749) (lf 1153035864151556122) (lf 68725987057749) (lf 68725987057749)) (lf 3342681)) (node (node (lf 5435957261) (lf 927828392173748254) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 6443155532) (lf 12416622761) (lf 12416622761)) (node (lf 109412288176133264657432618) (lf 7305766433879904206896) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 86869874556935)) (node (node (lf 12550660251) (lf 1026915279752052780) (lf 12550660251) (lf 12550660251)) (node (lf 954873085387358340) (lf 8456552544) (lf 954873085387358340) (lf 954873085387358340)) (lf 1711436586065756252) (lf 6845726725)) (node (node (lf 95668787273862) (lf 837768491838160948) (lf 95668787273862) (lf 95668787273862)) (node (lf 114912858300559) (lf 1153003977911222292) (lf 114912858300559) (lf 114912858300559)) (lf 3260711) (lf 94563100622876))) (node (node (node (lf 79791760605869320014184452) (lf 8456552476) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 927843783054819386) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 69825498701855) (lf 101165807943736) (lf 69825498701855) (lf 69825498701855)) (lf 3457387)) (node (node (lf 1812127763) (lf 1134993975838294046) (lf 1812127763) (lf 1812127763)) (node (lf 139100906021037) (lf 954876376472256590) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389501005) (lf 8560280143281303289912) (lf 8389501005) (lf 8389501005)) (lf 95666437537838)) (node (node (lf 52231030431767) (lf 810743596210094126) (lf 52231030431767) (lf 52231030431767)) (node (lf 113263053914246) (lf 990879888347725836) (lf 113263053914246) (lf 113263053914246)) (lf 2105596) (lf 116557158727764)) (node (node (lf 12416589993) (lf 927840486801653812) (lf 12416589993) (lf 12416589993)) (node (lf 14027440328) (lf 8560117993903508357140) (lf 14027440328) (lf 14027440328)) (lf 3522869) (lf 1026916379263352860))) (node (node (node (lf 1006739467) (lf 6862999530218191224862) (lf 1006739467) (lf 1006739467)) (node (lf 97318457409680) (lf 954865382429720634) (lf 97318457409680) (lf 97318457409680)) (node (lf 811075) (lf 108862389338182) (lf 811075) (lf 811075)) (lf 3219847)) (node (node (lf 47832447049751) (lf 810742498443296812) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 113258154295374) (lf 8523341855) (lf 8523341855)) (node (lf 8523735087) (lf 140751985410136) (lf 8523735087) (lf 8523735087)) (lf 98961147199495)) (node (node (lf 88521290481808) (lf 837765195048108078) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 140750105968652) (lf 14564270277) (lf 14564270277)) (lf 3162383) (lf 138547391594592)) (node (node (lf 11745452171) (lf 98964503052340) (lf 11745452171) (lf 11745452171)) (node (lf 119311307415701) (lf 720660612841160726) (lf 119311307415701) (lf 119311307415701)) (lf 3440961) (lf 125351036895260)))) (node (node (node (node (lf 1138823) (lf 138546787221532) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 8456339510) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691792317210438467608) (lf 1153040261929697302) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3457359)) (node (node (lf 81605370651179753903570950) (lf 837756398955085854) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638441930791) (lf 113255469662284) (lf 34638441930791) (lf 34638441930791)) (node (lf 62129454227529) (lf 1153040262869221412) (lf 62129454227529) (lf 62129454227529)) (lf 113254932381701)) (node (node (lf 12416393365) (lf 927836087010312236) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 125352782102614) (lf 1597507) (lf 1597507)) (node (lf 1908921) (lf 8117540284307098763344) (lf 1908921) (lf 1908921)) (lf 8926396470)) (node (node (lf 8412490009117514285188) (lf 1135002771931185198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939107644646129676) (lf 1153018271159943182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3490077) (lf 86866519113756))) (node (node (node (lf 1220741) (lf 7516897308) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169870) (lf 6845890614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057693) (lf 90170691665956) (lf 68725987057693) (lf 68725987057693)) (lf 3440993)) (node (node (lf 11879456911) (lf 954849990877544478) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751532957909034) (lf 138546787303500) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1958091) (lf 7674728336952530599984) (lf 1958091) (lf 1958091)) (lf 837764097616855084)) (node (node (lf 51129237069845) (lf 1026915279752134700) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 138546787516518) (lf 1630279) (lf 1630279)) (lf 141304224653501) (lf 8926511180)) (node (node (lf 3825541159) (lf 837768494254080052) (lf 3825541159) (lf 3825541159)) (node (lf 1071971074416656582) (lf 103364831641620) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3440941) (lf 94564442800156))) (node (node (node (lf 1646727) (lf 774706000950558750) (lf 1646727) (lf 1646727)) (node (lf 3288719405) (lf 1026922976333365306) (lf 3288719405) (lf 3288719405)) (node (lf 69825364353055) (lf 118759873577048) (lf 69825364353055) (lf 69825364353055)) (lf 3441009)) (node (node (lf 1220629) (lf 1134993975972691998) (lf 1220629) (lf 1220629)) (node (lf 138551150198956) (lf 113256140816462) (lf 138551150198956) (lf 138551150198956)) (node (lf 15906676909) (lf 891817192441036862) (lf 15906676909) (lf 15906676909)) (lf 954858787440328750)) (node (node (lf 105014166282395) (lf 837765192095285294) (lf 105014166282395) (lf 105014166282395)) (node (lf 5973286983) (lf 846767998806310924) (lf 5973286983) (lf 5973286983)) (lf 3449251) (lf 116557158940756)) (node (node (lf 3154485291) (lf 954862084565925940) (lf 3154485291) (lf 3154485291)) (node (lf 114912791167120) (lf 140750106034196) (lf 114912791167120) (lf 114912791167120)) (lf 3227961) (lf 95665967710236))) (node (node (node (lf 10403029131) (lf 810734801861902366) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 102261427191866) (lf 3959857203) (lf 3959857203)) (node (lf 107598678076773038304280612) (lf 114359947477072) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3441021)) (node (node (lf 84023517546408279848181766) (lf 94564442882092) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705583) (lf 116556688965716) (lf 69823216705583) (lf 69823216705583)) (node (lf 13577312605488510992432) (lf 1153030369009254462) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1026919680013271092)) (node (node (lf 10805772432) (lf 927837185985052718) (lf 10805772432) (lf 10805772432)) (node (lf 1663051) (lf 1153025967607234572) (lf 1663051) (lf 1663051)) (lf 3326223) (lf 1135032459349426276)) (node (node (lf 26941055082509) (lf 102259682132022) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551593620) (lf 972865490509299734) (lf 118761551593620) (lf 118761551593620)) (lf 3547567) (lf 8456159260)))) (node (node (node (node (lf 1204363) (lf 1026933971449659420) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 113257214492726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832722075) (lf 103364831690778) (lf 14832722075) (lf 14832722075)) (lf 3391829)) (node (node (lf 113811198828687) (lf 954849988058906654) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437260579666835947558) (lf 113258154016844) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1007725) (lf 140750106181670) (lf 1007725) (lf 1007725)) (lf 8926314524)) (node (node (lf 1269787) (lf 9298086849239174463532) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8456634454) (lf 13356277955) (lf 13356277955)) (node (lf 15638143161) (lf 1153042464845299792) (lf 15638143161) (lf 15638143161)) (lf 954865384510095418)) (node (node (lf 1368103) (lf 1135002771931267118) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 1153025967741452302) (lf 44535523106831) (lf 44535523106831)) (lf 3490079) (lf 86867861291036))) (node (node (node (lf 188423) (lf 6845890588) (lf 188423) (lf 188423)) (node (lf 105015240155279) (lf 125351842578486) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725718491165) (lf 103365905481776) (lf 68725718491165) (lf 68725718491165)) (lf 3391845)) (node (node (lf 14026940557) (lf 1026907583170740254) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559963) (lf 7516979276) (lf 105016045559963) (lf 105016045559963)) (node (lf 1941613) (lf 1153040263674527792) (lf 1941613) (lf 1941613)) (lf 954857687928700972)) (node (node (lf 1279072873654468620) (lf 94566456492076) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 56630687883331) (lf 140749300326448) (lf 56630687883331) (lf 56630687883331)) (lf 140754468831420) (lf 113256140750853)) (node (node (lf 7046832169) (lf 98961818484788) (lf 7046832169) (lf 7046832169)) (node (lf 1071970524325265550) (lf 990879888884596756) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3440943) (lf 94566456066076))) (node (node (node (lf 1646725) (lf 774706003769131038) (lf 1646725) (lf 1646725)) (node (lf 7583703081) (lf 102263037722682) (lf 7583703081) (lf 7583703081)) (node (lf 53332555800657) (lf 936853186835775550) (lf 53332555800657) (lf 53332555800657)) (lf 3539313)) (node (node (lf 83418980732527781374738436) (lf 7822203208151649861676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341807) (lf 113258154082382) (lf 4228341807) (lf 4228341807)) (node (lf 7584211047) (lf 1044939579771912254) (lf 7584211047) (lf 7584211047)) (lf 1026916381478387758)) (node (node (lf 105014032031895) (lf 95663954509870) (lf 105014032031895) (lf 105014032031895)) (node (lf 5973352521) (lf 1153018271025725452) (lf 5973352521) (lf 5973352521)) (lf 3178761) (lf 8926265430)) (node (node (lf 3959775267) (lf 1135006070466068532) (lf 3959775267) (lf 3959775267)) (node (lf 51132995625029) (lf 1153025968144105492) (lf 51132995625029) (lf 51132995625029)) (lf 3391803) (lf 98962489376796))) (node (node (node (lf 13624270987) (lf 86866519310366) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 102261427273786) (lf 31339638464533) (lf 31339638464533)) (node (lf 129757943210180) (lf 140751985180760) (lf 129757943210180) (lf 129757943210180)) (lf 3359103)) (node (node (lf 86871553228934) (lf 837764094462738476) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216607263) (lf 1135023662652194900) (lf 69823216607263) (lf 69823216607263)) (node (lf 811059) (lf 1153042463637340222) (lf 811059) (lf 811059)) (lf 98964973010996)) (node (node (lf 11476983971) (lf 1135002771931103278) (lf 11476983971) (lf 11476983971)) (node (lf 1663171) (lf 1153035863212032012) (lf 1663171) (lf 1663171)) (lf 3277077) (lf 8926396518)) (node (node (lf 11068532859376786292748) (lf 1026922976333217846) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 7010555464011580047382) (lf 52232775720983) (lf 52232775720983)) (lf 3162439) (lf 102261024309276)))) (node (node (node (node (lf 1597587) (lf 113258154016796) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 116555749425206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14765605018) (lf 1153018271965249562) (lf 14765605018) (lf 14765605018)) (lf 3424599)) (node (node (lf 1140973581) (lf 1134993975838081054) (lf 1140973581) (lf 1140973581)) (node (lf 31339772813353) (lf 116555078336588) (lf 31339772813353) (lf 31339772813353)) (node (lf 909387) (lf 855787295105073200) (lf 909387) (lf 909387)) (lf 774706006252159006)) (node (node (lf 10404098780955983101962) (lf 8412670155297269645356) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042086981) (lf 1135032458745249888) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007675) (lf 1153049062452035672) (lf 1007675) (lf 1007675)) (lf 1135009369605242938)) (node (node (lf 88858040197222780681601030) (lf 95665968250926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 1153040261392826382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3227941) (lf 1134993975837704220))) (node (node (node (lf 1237127) (lf 1135032458745249820) (lf 1237127) (lf 1237127)) (node (lf 131404458746023) (lf 8456552502) (lf 131404458746023) (lf 131404458746023)) (node (lf 69825498701911) (lf 96767761432624) (lf 69825498701911) (lf 69825498701911)) (lf 3424615)) (node (node (lf 7674638256168252850316) (lf 86869875097630) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103366643761306) (lf 138546787434572) (lf 103366643761306) (lf 103366643761306)) (node (lf 7584194605) (lf 140750106329144) (lf 7584194605) (lf 7584194605)) (lf 94566926385196)) (node (node (lf 52228882915351) (lf 94565517017132) (lf 52228882915351) (lf 52228882915351)) (node (lf 927851487757353094) (lf 738678309214519308) (lf 927851487757353094) (lf 927851487757353094)) (lf 1720444884832075838) (lf 113257214492679)) (node (node (lf 15637749927) (lf 1135006070465986612) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192783) (lf 6789140490831622602772) (lf 62128917192783) (lf 62128917192783)) (lf 3375413) (lf 95662612267036))) (node (node (node (lf 1384601) (lf 6862972508620426952734) (lf 1384601) (lf 1384601)) (node (lf 97318524526737) (lf 927843784665448506) (lf 97318524526737) (lf 97318524526737)) (node (lf 1585320401457315920) (lf 140750240350270) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539315)) (node (node (lf 954862087049461892) (lf 783720901618548780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309023) (lf 1135020364117311566) (lf 4228309023) (lf 4228309023)) (node (lf 8523735143) (lf 140750777450566) (lf 8523735143) (lf 8523735143)) (lf 98964972421172)) (node (node (lf 855771900802187414) (lf 7600896323561772761134) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14027399367) (lf 855787292689154060) (lf 14027399367) (lf 14027399367)) (lf 3293449) (lf 6845890565)) (node (node (lf 12550774955) (lf 1135006070466150452) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726248130400632900) (lf 1153035863748902932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3522875) (lf 98964502642716))) (node (node (node (lf 81000833945388945089052676) (lf 1026907583170396190) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 1026922978078392378) (lf 103916265447589) (lf 103916265447589)) (node (lf 57731273252903) (lf 140753058922600) (lf 57731273252903) (lf 57731273252903)) (lf 3473791)) (node (node (lf 3825410069) (lf 94563771973676) (lf 3825410069) (lf 3825410069)) (node (lf 105015844126878) (lf 116556689096788) (lf 105015844126878) (lf 105015844126878)) (node (lf 8389566517) (lf 7969930297422576746566) (lf 8389566517) (lf 8389566517)) (lf 5100716039)) (node (node (lf 55528894341157) (lf 927837187595681838) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 675618015739559950) (lf 51132727140421) (lf 51132727140421)) (lf 3277079) (lf 8926511216)) (node (node (lf 103915728511147) (lf 102263037575222) (lf 103915728511147) (lf 103915728511147)) (node (lf 12617996333166656897046) (lf 103364160110614) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3375437) (lf 102263037575196))))))
set_option maxRecDepth 524288 in
private def p21455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ce2dc85da9be334f42f14d61884a35826f7c02f00660fbc1f884030846116231dc6530c7537b626f84808ab719842ad80469baf011c6eb81809bd718e4331866e9bd304240324de78c4215e633285789bbb044c6ee465b8cda196c27c4de587f21cd22b9c6670ae5378e06180ea9bc30b5452245cb8cc6172a32ec6630cba13e22e0c66d0b81159e332856693fb0b6c17089fc8ac7199c2b14ddf822a377605c80649bb702ec0324dd9808e060c6ebc59d0ab11576023855d0c49167e330859e8ee71dc43b980649bab02c40324dd39a660c1a6e8c0fb02060ffa6e7c4c90a51373621c85348c3f198c30f45df8bde177a320c6530c8135d628f82ed1ae9372e127822e8cef19dc6c04dc99a7a19a26e3c51f05aa35d26e2c0bd07a2018c1354dc3897e35fa300c6011b8319b43164d7788ca35da6dfc4df0a7936f6126830a9b770ce42404db9891213ba4cdc42d099601ec4cd4db786d201926dac647057d161633285849b67157402346478966107a2e7c6610b9d174e31485d2894f191c2534db181ce304a2a0c51b0a8115362a6866a9b5f0ef42784dad812e0eca6cccd990c3d36ae63c853118f9150e28e85429b5318042a6862d08b9369e27285429b4b05a463e4da38a36132412785291b430c2c319c66b0cda17922a8c5510c65367e06680f69b3b136429e4267880a0ffa131c26700b6098a6cdc4c70a4514fe273851d05e614fa6ccc6630cf9148e28e85231b2f35ec69bc51d09be14fa242c4650909190e69b853c8aab155432184a69b2b0b1c26882189b2709542774d918912120a6c7c63f0cf93636224853c9b1719c4302c6530c09362625f83bd06e201ec1c64d878cd619b43264d859a62192a6c1c4d91b03147429f4d7f84aa13c26bec4cd08f135ee33c86768b6f16dc31fc6630c7d35e60e782510459191632284a69aef0ce42424d7584e20aba29ec51d0a7919e633c86688b73194c2dc455d8c92157211ac041046a068a6b9c0b902dd35c61b18b109adf05cc0c74d6d83be12d2588c041162135ae06580da9ab7032c08780da9663017402d804b16230694010834295fb31fc2758c70957b082c135428381960a0c06d4a3d81660592041c02d01051676333859c801b010400645f7837617da4f2c11302d917de0208173034900360d2800d00c9175e33285f68b27175c33685928a9f05fc2a748c5899a14da32cc51d05ea1512301c4950a56175633485af8aaa175432c82af094613e224ac495093613e4157865d0cc617622a7c433063e140403d846308e218e42a785af0c0607e4252838e83cf016420a4129908627944628b310a3a04a41698a3d162210fc2a0867b0a9a175c6ad851d087e150433b85550cd2079c5978abd0c56106c21c8afd1acf101422d4d5b85a6045c0938a8104e20ac26acc4e9076d3506091812500450d061bb83409a7b19e42ea4d2d8a3a09c415a8d4f0a7d2d7e6a98458879b34541e3c3c700ba0f3255ec42d1579266e1dd83710719079e2178d3c825327944628b310252178c2aa86771336079c6ac8d2d1501266e0938a8105b6356a094cb311ab204a249fcccd16be0e046684129966227944628d6b1502079c08b82db0616093428e8d4b1ace2cbc4cd812919aa35042eb854d0cf6150c62e84d5029a091a0f3cb3105b6079c49f4cf5877611720f3cd5d03ce356466a853119e924fe598854703cf356467c4129966227944628d6b15020b6c0ed81290a8e0b3c66c412983b624fc0f384b30962210c3bb8129157a021c03d8b6e9ad7049c16081e513360b946b4893f03be0b026b4c24f061534b628e8d2d05a61502696c51d05820794696899a83f3132c0fc4d678a3a0bbc27381d50a86353c1594d65853a0c226b1c0d507c108de045816082bf057c11b815c9ac3101422c4d5f8afa19842b54d5d8846106a6adc51d0a82356621f8b109aaf074c1594d558d0617b618585538aa617b26a9cd310c55279659889e5088e04ec0b48c508293039c0a44d518a52126c1574d4986ea106269fc375084134f629484c7157934e627f84c90a4927965988d391662147469f8a811a9215542f186691aa22cbc69e85270a5213fc26489e5058624fa6a8c2c513ca0c2414e8a3c9a9319dc6a48b309a7f34fc5978d511085352e28e8d4b0aaa19a469d85d70a9a19ec2a04d3b856213d469d4d51888e147408c842f1a961554334852709ea15041588d4f8cf6353633685d69a97147433b85409a7f147469f85d70a9a19ec6a441f980f607e26a4c4471a8f14742a04d458806108c22d4d4384de0aba69fcd3f1a830acc15881d304de24fc16489e49a7f04644214d3d885e210a69dc2b30936149269cc2f51479184e2b386650c2534de253867b0c8b19b43224d35849e139c17283070a7e34ce2f18d318cf219da696c4e705ca150a0b5c5510d0104a63bb816b1502079425a84d10a5a14bc55e893f083e04a409381691086021c5a7c07b16852cee03d813682d7147416d8b3b0a9a05aa59dc2db0bca10643bb85310a5a12d44218abd03b6079c49f8087061201ec5a18b5f02d208f40a98b4f147a0a4c59d416b8bae05ac29684b5039a0abc1388a3c82d7175c69684d1127e074c0b54d2f884a0f7a696c4b5039a05ae1598117083d05a60b4805902d534ae21c84189a5310f41b883390739349e02c805f04d5) (ReplayFast.packedGroup 6 0x3aee1f280dc8b0f031c08f80eb0afa161a75cc06d0156026a75bc5e31d6b34c46c044a78a3e3acc253867f1b013ace27b8eb19b023abe6a782ae9d5b070c0c74eab84da09ee14e827a9b6f00cc6db4ea985f6025c17e4ea79bd611b2752c06b011d3a8e69b8d8f0c7108be0ea822e8ccb0d743324ea18a863a7e6a9845c9c530afc71482ba9d3b0eec6d4899a9d37044407042bd83be0af274ccd7b0a513a5e03d81389d2b35ec2934e93880a03541f0c3d307c13a4605980889d1f041c07a4e8d8ae615ea745c0ab01113a262e1827c9d0f170c742c5051d070a7413680d504f939e616f8e789d030eec5564471898611c273fc05904d139de6d98e769cfb379c2064e7b89ce265273cc0e7053139de312840c9ceb18bc22d4e7389a20b1c29b4e71819a03c214cc29d04da0a62737ca610776294a736c4d10a6d39ae0bd831d08f939a60bf850308dd399e17a8d469ccb139c2a14e6389fa149a730c1db0439397e0ed82469cbb076c25a4e4b898e392a238c31f08e1396e2958d7b1a8d396630b867a9caf131c55b4e5589fe14aa729c26d09fe391a728c10501e1393e0c584789c9b06741164e4b8992241a724cd8f1b81391e232865c85d70bac5444e4589fe149a721c55b0ad5099e07383d304cd3906259821c9c7f09c41584e1d821603d22e3c5c709f1220e02d805f02cd199e4418e1d0cce28c270ec7eb1c7e38745058439146205a42168c789c7f287c4418a311416109452182e71c62289a70ec5471c3938f602c83d09c7704641584e3987721172109c213096938de0c58e35899e11f2719c4e9096938c62028e2f9a8e354c22d4e2d856e0bf2715c4fd080a149c335845a9c5307941804e278cf615342954e25898213ec2954e2383be0ae2710c0710105387e2c781369c3b220c51886671b4937b669584ab1b993666264852487ff36641ff4de382d2317a6eecd7b0a49373e18b833e9b4f14946bccdc905610f7e26184050a020f4c212831f07be0e1c302861a9aaf01ec5a445e1880a3442023c3210bc2011a634cc7718d20fe45f94099899a11da03ac07501313546123824903c606926a1c26f056134be18f840507a614046974d3b80ea026a69ac3751a5534b62158d29898e14a255ec42b0cdb131c29546538776194a333c4471485183605d8166856b075415a43fd8c1a187c1fe43b1895e0ec2332c317068515262a4854a8c07146c30144978a36354224ac4970929198e28d8d3a8cc3147469a465f85da34b2329c4e11a510e9623283a48ca3147c6a14649806e378a31cc4651bd918de0e38ddc8c6b147c6ab46298a36373a313c4dd1af10a0e08782828c3302d455e42b38a3e0aca236c46308d912062328480830700a40c14185805206120c0c02903010c860158320864700ac1914081804a020203ec02500f901fe012807e81db00dc07640eb806e03aa077c03701dd03a601b80e881b3009c06c408d806a0232047c035011d024601a8090834300e40d0419f8072067a192c02b0649035e01380d6867700ec19d448388ca120a2d6c66d0b59162e336858a8c2f19b430b45fb8cda18da2d3c6490b4d168632485a08adb19242b645ef8c9217ea2d2c6610b4915f6330857c8aeb19842ba45c78bde171a2dac5ef0b6916662f785988b2317bc2c843158c6a0c52303c6350c0d165e31a85968b1f18d42c744a78ca6129a2fec6530ca1170e33185c28beb198c30c45f38cc618e22f0c5e10be917c62f086268b7b17842fe45a98c5216f22d1c6290b51158633385f28a9319942a4455f8cca168a27cc65f09f10c562f88314808f158402345598abe011a2abc559008d152e2ab80468013152c0044d9f863e130c280838f00f2087c0bd84709b23135c2328d909b2b14746d342af8a3e0aba15ac51f05690ac628f82b08a57146c29545298a3614a2237c46308dd11c623184708a9f132c2a7434180860d0211ac1bd046936360ef8d949ae300fc6cf4d6f89ca36326b5c1bb1add356e0178d5a9a7306fc6b84941805e35aa0d1c0410345069602081a48687010c1a1434780860d1a19fc043067d0d160218344834f01040d3418f8062063a043c02d010d0216016808481bf00bc06f40dd805e037206dc02f01b503ce01f80f281ef00fc07b40f5807e03d204cc03d0131026e01e809a811300b404440f1807e03c2070c02f01c10636018818c832b00c40ca4191806206420c9c03103250ca60198328864f00cc193432b80660caa196c0330659184628d8d3880ef00f403b45498a9200222a2c54504a6095446e4545933a093c4a043a589be120a0b5c51d09ca0e7c2a2816b0c2101de05883a700ed0d061d2834080ef01dc04d4e1b898a05fc0f94e1986e20eec1cf4e17972e089c64c4e159c2a110c21f8ad49c2b2b7c2248b0a9c2704540b74dc188ca138c709466b9b8219aa709c19d090519e628d86789c231c5421887169c1f13ec26085258a361492706c2e105b61be2705c2e71b2d16c632985b09c130b843564e0799162f3c13b8cbe9c0b130427d8d969c0700bc018828c9c0334cc1844dff83aa371a293c51b0a4d350e0ea8d4283ff07fc25a4dfd97762d2c0968c1c8cf3149433bc6790ced183e329860e982f2d0c0968c169bf719d42a983069b2f146c6cb85249bf3065c12143059be20c126fbc1d31b8d37d6136829d052d)) (q (ReplayFast.packedGroup 6 0xd45c0435d86ba373a1a0c35f068135ae0188d6a849713a404b824a9aeb0bb47948d749f9f074c17682ae9f9b094c1824dfb84a637ec76a4e279c4e36027e5caf5097a2a6a182c2d7060a3e0a7e4c2c90a6d3f1e249849b1d613f160e0820704d53f0e05b808880eb13a403a4fc1806e03f42ad418382e2060a7dfc4ab0765064623a81909f7b02ec0b74fbb816e3afa7dcc0bb1c253ede05d83d087530ea419f41bb82e606ea6edc1071bb53ed61b883869f6709546cc8d8709e1092608681648483092425882409f63133429d46598cf6353471f45999e22166434186589f5b11347d64f0189723c027d7cd9d1aa6117a69dc0ad1a753eb67338f110b2e1a02041c06f0105344668888210862201a688c437086a2a6a32fc1d50cbd341e70a8b2c973b2e7468883971a0d161608f85850ae13de60618f789f270d4c18883951f253b2e07c8eca9eff0a947bf80e89e93017c7a44fab80560d4c6d94fa986c201927c7c06b1f1d3bde1c18ef68c4b36cc312840e9f4f04f408f422186d20c9a10bc217095a0882766c3691d993e9613980d89f4704547c44fa1816602127cfc31706ba0c9a7cec1cb00c93e6e08a8f99815a05b27bfc5d30b013de607c8f7f1ef139c60a58e709f2f019c04f808e9f2b0d8419f40cd819a03ca7c9c3fb06753e466af8f8a9d77032c75d4d5b8502356a038c07100e612d27c7c397011d3e36113808c9f1704f47524ec981963b22040c067070202027c4c02d016601927c3c3a7075a12d27c2c36b07a10c861a5831106760c842b085f89f070b5c3284eb585b63ad27c0c2e1053a374c6c0423b85923b42119c233047612d20fdc3f901d5068e01081a283e307c424d81fa9d77044475d41e780ba079a7bfce8d01ad3df6035808c8433086410f80b501093a8e4148837102a0ce47514f5f9ebe20d2751c83d106a20dc7af8ea29ef703e47bcc0c301d13dde1b58eee9eeb00c4016821e9dd301847744f73820a032406e4f71821a05ba6ebc1711bad3dbe2bf80ea9edb04340704f6b856204d42c785dc9ed3032c06f4f4d820a3d327b3c01701093d9608780e09ec70d947ae4f618cf635341584f5785b63d5a7afc837091220e27aec0b707a13d6e22488a49eb3113c5674f5785c227d27a4c05b02dd01b60368084970300dc7a48b808abb15742054f55895212b41234f53881a17bc3124f51899e11da7a4c039171a00ec5cc8f51034a00747a480f29ea300ec5cc806300be3d3e1a1801f01e53d3606480da9e970dd41d94f4980c2017c5884f47819204140794f45821a036a7a1c47d038a11da7a0cb8917e2050c62e4f3b9e760afa79fc1271e7b0b0479dc4b308413ce605c8e128c7b0c7c31e4ef99df21f2a2c4c56d0b113cde55e87be9b7711946dd4ef99df21f3a79ac54d1da93cce6cc8d871b25157e0d9855e81cf11040738bf08213042407a4f3182d231ba77ccef90f893cbe1b8839c9e5b121c2764ddd9bba14f277cc4d91e2a14f433d854d1df21f3434085510cfe17f479687bf078212f427882550f46134429d842308b93cb616387a304aa12fc27883c10f7d3cae21c853a9e53177c3418d809e4f049c69f4f2185c2360278ec48909ae364a78ccd8109420aba0f9c25503e5364e25f8d928b8f3aac13685c68c7b11b41c386070c791f1e3e387c49e2f0ce46b784490cfe183c1ce47c78f8e1f3a32ac6070ca91f1e78e87cd0f7e3c843e387cb07823c5c26c85030f7214043e084c30cfe19ec2fe8d4d09e210e478c84d104aa1e8a790cf210f7214143e08f1d0f9a13343df8f170cfe19ec3e585fd1a9a136425e83c109e209543d184390a760b1c3de82db1a863c9608b841a9e433c743e684cd0f7e3c5c33f8f210bfa1e8c0c58479090e1f2c791c4d9097a0f042764f218cfe17f43df84cb0f96095426c83c109e13c7e0e982ae9e3b3c5c33d854d1df21f2a78bc7cb09b23c5a78cc53b1e320b1416487bd03a61e8a78dc487049a13ba78cc4f50a760b143de82db055d3c5e29e8f15887e1f0a789c37706513c4617a81489e1f09541738f0d9aaa3602785cef91e0e10dc4ba4f09851a0a1c08780dc9e0f12ec2944f058316133c10c45fb8bf6193277ccef9097610ac2944f038b6a195a780c48908d93be625d8ef89dff049c1804ef99df214a277ec42f0a513bee6c2853c9df310bc3df4e4f899e393a591cd8509d904a60948b229def04c409e807e815701b405580848adf16f42b74ef587ca3762779c3db1de3030c06c4dd9821a03721dac36d07a10c962b1856101020c940f6846903290ec61d883b48b5315642d4825a8b370b9416b82dd13fd157e01c802902e237640d0855f0b36152c24781829ddf02f41e84e7f80be39fa003c0e9000e067a776c11302dd3bae1b183449dd301740b74ee788aa32d2607c3fb181d0f3e05d83cf00c205ba772cd3d1dc7178c1844d2589d634926ecc029091a12246ec496f877e0f044b74ee180c6016c1e745ed8bda195a76fcc7d18e2114c63d4edd817209a402f816e9db702cc7094ed980c609a276bcd650c663b5625d8ed389fe1492768c4d10a753b3e0d88029006e03ec6d9447388e60ca2766c47506513b2e06180d6837706ec0d14ec987ce0372763c05b09213b1606580dc9d87312c2988c5e9d8302c41e54ebf80de021203fc067011e01fc75ec5630ad1) (q (ReplayFast.packedGroup 6 0x154471c496794ee2a14537843f1a6235bc29e8a5f09ce402c4b3466b877e12ec22c866b0a5542de21b8528a16b078c80350b384da141432d5057812e13a405d80b920ad42c62a68528a15f294421b87f8a15b0b9c3ff4dd78356375a003c57d0b4a001a855c06701193b4665b8bc507b632c260ac2c71da12506086894081b715dc06c4089810e02247568fef1d22005c02c80db182907ae0438ead03d60afa719c1e51c6535f60bd84871af942a62168978a14f10e411d420984120872852c2590abd37266e48df6a14735342a68dc709361492850c4fd207511c628084708cdb13f433650978986425a84fcc79177204cc5a4509d899a4092300c60108b1426e03d8918a12f0c7c84b43c980b20f2284cc0971ab1425e1dd8fb4a12b136c1df84eca127135c2765091863a121c04c508f9a9a42360ea82ae9b5f12f46d74d799af2149a845cd2b095614ea844c37520dd421e7278b1ea10b0efc2785083878212f4278501789b213b267ac44319e93cbe1dd8f2e9e3713b480b838a9e0b393c78d8f049cd70ca41f841f99cd607e2840c42d08b941fe1e089b29f9313447e4507b89d241ea83ec4e91cbd41ee04b8244a0f3045c83bc439083541c60e99070a0eb13942248542a07b09c4176903ca0e7076c122507189b235d270fce1f0bb90826055824483fb07f410484b48cbf139c32f506f89d23972836c31d1f6941ae2188e2683eb12f4128837b03e941a6211841ea0cf07bc5bc506589b2139456e4e899d1219ba831c1d31ae9412e8258936a0c335ec6b7505f886a389e26c8e26837f3da415d41a7837e069a82ec06f1f413ac617784e703aa3ac282dc11905e23d846c05059897e12f448050579b5a12cc1235055812e058a258c4b104393f5e7ea8fd708313c666988d3d1e31121626f8484a0a72ae456f83bd1651414682889b88cdb10c4336432b865610826a5c2db1a9541464ee83bd1389413e0438ead00e6107a824ceb50b5540de265904889f340dc27c8a7c9c9b073c1278e4ca09b2ae4219883aa0972aec590883d0a9e2782824c4e506e2129a823c2e10fc941161728f5aa05b40b4499824f1329410e0598eeca083049c7f1503f9a9e402224ec51d093940f67e38fce89ef147c6a684f69eb7139c6c04f599eb211347ad4f599eb222c27c7c4d91f1d40ee21a852689f340dc173888c89471764251449d893a13e432e85df094719f478c449d8946127281cc2e512c940de16d82d9117d3a5627382e51d2a360281acce719ba0f6c5e7503385ae266276cc05d1db140c66758b95028a300227bc4f70cb540be1b2832c94eb0c7c53a502d84aa094c46d45b39ffa11842a885b2a05718bc2304e69822a05b272ec4d11cb9343e1298e6899c333842988d0ea05317f4318502784a613742785025806600c423e5023839e093c7fe502180e2021a2eac3b90719125628d82d504e212542ea85248c0709c427e8602a03f046480444f7894613dc157460387a6180a5a3c12d168d407618f8fb4a037035437b43b389d20eca80cce830e25405e243831d08ed37266e48d98a02b0a7413e45a78966086a0cfc19f0b4e15fa809c2530615252e16f830891cf252c12788e68c4f06743135011822e3fda2d1c0591ecd00262d18008a01f0dd420e500d877a3ed2805c3751b590ace16b81d50565402616a8e3e8433136c10c500789d20dd425a50059a7a18520b2c14f02c93c0e78184f084330ef4276401b8316088400d8218a0070b5c64f45b7845a16dc24141dd890e393a0bcc1dd02f1400612a830a9dcb3b9471f4217806200b410b437b86f613c27ffc01b003e04aa110ce370442393a7fec07b099607da7fdc2dd06153fe60878ec49fef077c16182be9feb0b0c7114daf89b636ba7f9c0710109087e10c806f043d3fc61ee8bc69fdf02d404445c18b820c1a195c3190655305660a8c3c9cd31374277418d9e86063419342b985f20ae260acbad025e30522e0c5c10bc9237e7f788df1285020e05b80828bf712e42448f1d0bf639a27f7c255049e267a7f6c6470581237e12988de831b3d0c0318369031a11e27f5c4bf03ed3fa6057826a9e8711f47a1818c9fcf0b9c22685409b5b13a46d64fe585c2360a7f1c1e505f20b02756c06f010d070e0e180cb051a3ab414441c39e12063c02f81c301ba0a224f8c9f105b60b5451049f194d60b844f84fe1890e13ba15cc1e505713f7e04a83b08213049c79d4105821203d408282889fbb34c469e8fdb9b0212846e34fd99c1e19a469e8d31056612846c04fd786f2008a7eac377083105e60c381789fa7136412a8f809fa307547078dc91b8d07ce0bf81d303e53f3e29286691a7a0b6c6e384a10cf136e61298db89f8b139c1298d550a853ece26184b9154138ee1378e3a9e3f09bc78f4e278976389a7c7c4bb0cf13dfe02e83429c5703ec7bf4427884e38aa718c43f1c613c5e25d8fb29def028c77b4599889a1662788c44d1e2139460648e509d67139478b449d893a3aca794c2711f9d376e01f8dda9de7028c7c741fb81fa07ea040c0a3010101fe04f807e88cf03f4779431588ce0c5277cc0b51f8911ce08580f2832307140c843a986da11ca1b1c36307513b260888ec89c9706fc0d24dbb89c236ea6e7c4bb1c95192607c8648850700bc1414619838e18623decef90f792e060868ec4806b) (ReplayFast.packedGroup 6 0x1c5a21ac53116e103c638e8ebd0d7d002e21a8033005e0fc439784390f0a131c21183ef08061da4005875b00a60144018805500ae1dfc1e883c120161d0c21e866b09b637bc27d86310ee617f4796847a81cf0b7c0a4400b80a601440b3875b0d4a1da4005805301e2039a60cc4c72161039e0738712976f00bc019843907e12df625b84c1097640943b64141828204f45f84b47971204fc5be4739976e2d1c60c44358eaa1ce421a460382de10a45db44358d3a180c3aa8785086a1bdc731866f0b86141480c46038eaa180c2a3873980a6014484e877102de1dfc3b480510066015c39783d1063e0f0463046038e261d543018c910f0a13f439c8771098235dc3618e1b0e4243f41388da7223600bc0168be316f204b434e4d7789fa1c4c6e491050e41324602880551f921b0c397869d04d610cc64846038c061e147e48d770d8544761628e029aef014c028802d0d3a1cbc0b78d768c07108c3aa8713220a1c8487e86030eb544161399105053613f4820869d0c661a9288dc4350d39446638d909d0e3d445e385909d0e213af61638f749c370b0c701477980ce027c75e90aa8e7300c4019909d0f0a1dfc3bc902508f6135c26784871e661b0a2aac4630aaa16ac70d4733a22e1ccc21f8738a22f110c22487568a4712ec2914f7583b613447ba444f889a113c39a4db79b6e38dc135511582423f8a889c2e705b225b231ec4c30c794446188833a833f067c0744d5f9abe3dea124c0b30491443e0598e68a21b01340b74e71820e39c275ecebd00f9047e2c4811e8d930a54364510b821a3ef27ccc1511f313f060a7816882cb044c0b245a19f8215aa0c0c2a50b420602884c20b04c53a2e1088e8a929f0b844a751079aaa34da7bec2df05aa224a721ce431ef9441686686f6a2072c842448b2aa203154c18650e9822635ca087c10f21d143fe2988546a1fb0b5439050fb80aa014413045d78bae0cea763c05d1d8d43e61e08936a037406c34e50f7983a04c45a550f5a1ea2eea6eac36b1ba943d60998b4aa1e30b941298caca0cf3d5410d4fbf89523efa648c02d006232448338cb8a1db093c12a86d89d13316c2988c4a8a573a2429550e985020aaa7ebc12b00323f5a5cdcb9b073634125d1cd191a1a0e5c5d150e386e23aca741cdad21c642626facfd51a82106a2f6c2530bda409a6e5c1cf1b95366e1708df49ad30b946b445c1a1d243b42e08d9b162a10fc5944d9b9b363cec09390f49b370b1c16290f5024e366c21f84491a7e2b726cdc92913aa41044c68a2709ce093c7c045c1966a2c5c2e090f11199170642581271e7e41dc79d82d305f22c0c16382c51486267c4a189eb049e141414e85c11d051d063a784fd1b351cf63a0873d0045366e3948d9b0eed43ce1708d36a1db43b487990f5a1ea22cc2238b08a1eb10fc22688baa1e7233458b90f188822caa877c07b158543b687490ed024e2c5c69f8ae7087a2caa876d0e90252049c20d84231e763cf41698d370cf61534293852909fe131c6e782c3137943ae29484c714a543a65448a79087e29c2873c45518ad304e1fa83f918253ea60218fa89c3f01ec70f8634a12f109484b4cf185aa33c2815c2db1e3d08b6271822c9d5f139c7574f038bea40aa128c4bd09ba09447818ffca1cb34dc6c783a4a1c70d7c1a150e1889a150a292c4f50a4912661e9849c872319a42944389872212641c44deb8cda37ac23850df8846352286ec4fb1f9d436e16d8eaf8cf2360427a8eaea1b30bb46c150d785b238ea86ac4bb0a4937ce34085dd1fb50ba616d8d46845b0ba46ff819d1be608b2869c1c5031d07a60f482c09aef01ec5a54d6989ce3adc6b444e189c235da868c3770635395621b84c71ca9433e06a8bae9bf70b746fd50cd806200bc14550cb897a409a6b3c4291acd375e01c8dd6a1930ee4230446b996211ac6434d3b829a34ea4a5c5531295431e221843f14b5431616d8678a1870bcc71350c1884638924a9c2e105ca254a85ec0a9014e07da7ecc2e705c21e2a17bc2f705e61e2a717c2e11a8d0f8620283e08c2f185c31645a18b4217426c5c2db1fb129be25c8431063e29bc3364a8589b2150a540c4891b7529de1df845c94df362c8064a678912424a528c1271fed121601d8039090918ce21a85270c66252a3fcc4470ff127e66c28d80911f018402f84910a310f7e1dd837107bd0f361e68a768ff30b9c71743cd94a22a1453783cd111e27e43fc8a67084a29bc340855108ba0f045404a6f94ee0f34537888e93f3399c4fc4daf86c20d0a6b3c4411acd2a0e1298dae8ff30f344478a770ff242f4541842f150229441e090c10ce6154422e8a6f888229ba860ca77217a2a0c54084bb1dfa1fe285fd0b10c5942f65288a8108720f3453b87f9085a0f046a483c702d231b2591c4d91646367285dc0b904d53c3e26c8f0ea173131c85b4f9d89f6366252fc36d1f390f361e68a7692cf0dd484c43cd94de2a041e6862b1a623f1454243cd94a22a041e083cd14be259c5378d3514ce10142128459087e2a12857c2551b5d35861dd843d1ac10f3652883bb14de10f44b383cd084610e4533840508b218ac6988d6f15090f3652883bb14de10f41c987f9085a0f327e2c43f1b3938e61728fc49ac714146b14967950629442638a83215e29dc5428a6f087e14a4334867312ce)))) (q (q (ReplayFast.packedGroup 6 0x6746cd404981e6058a005c27b0016147401980d3009238dc70d80f1074a1c443bd876f0e3e3f94231850104e219ec32d83d30eb10e9606980491c3609ec00584fd16fa0e9438e8fcf0e1d0e9602480d30016386c706827b074a0f5e3348d311b050e9627e90d481e3012406982c91ee9012607880d304f6002c024850109fa445c1d29119223a1dec866829b07b10e96005911705c2418c7ee84d90c9611f43b6424ba0c61c3a024c00b01e2092c0698e0307ae012434d911d0d16418c26f8696809303c406990cd04960e9402443d985c209546e98fe4809303c4069805300a20124016803100660154396869300f61dbc3bd847b1b6e09542898b56874b002c13d80d3219a0a6c701824b07ae0f6484e911d0e360e9438a43d985c23f7477143d784f6445c38886870dfa0e960168033063e01ec219843516e5092e069800b1b3219d42a9824b219a0a6c1d286f920821a841738308874b034c866829b00160b6c184424b9b3219a4698800b05c237247c785c11a8d03c6069800b0d5a03c4360827b09fa40f435790cd05361a1482086330d3d03c600580d30d5a09ec28e909d223a1aec35784630a0209c435f8fe50cfa19741e986b881a709ec1d284d301a61aac0298051005e00cc359868502de0c7c06a8bb281a7076c12580f109a60e940058053005a00c402a82ab08d20f5c33f867d0cf61a0c31d85c30b96154c069871109a23af410d86f9049a0b6c18540d384f6140400582e101a61bd475e86e104e2126437540d3801612e426c827b0a02118c28e8223005a00c4019826d053a366c859827d07b2034c644846d16b2157c0528f8088d309ec01786f30ef61c3c14e8f750d3214c406a8bc887af002c26c8fe50e223af437c82db1b01092e078842304f60e94280800b00a6014402a80570982389433886690c8217f469883d703b611a426c8fe50e1a00342918e0b1b7e122416986a1202e120412583950e0511a6005870f05c23f742e08e5a87af0e9426980f1084638943348d3100161afc7f286ac81e303c41eb80f1074a09ec0178033063e10c45ec84690de6035434c446984f603c433686691a6200bc01983a5063e10c45ec8deb0016014c02a8fe505561b7c13b8cc287af002c37287291daa19a46988fe50df909d626c84ee81e30e94234827b00a60144017805500ae124407886f10d2e0354301876081e3134c005802d006203c435586f503b6134475e821b0dc2093416d910681e303c4005827b074a140401782750ef61c7c25c848905b609bc24e84a30be611b41ec83d717c109d600584df09a609ec1d2850108c6014c016803100aa0aac13a84890d7e1c3c0ed84d118c2086a13ac27b0016147401780310066171c5f08bc117b62f1c1eb829d04ea197437c82db0945171e13d803301aa171c14e86868b8f331c1ee8cc481e3134c1d2827b00a600bc0198055055a0aac3088ebd01e2171c3564611805e00cc3bd87110b8f122414e8cc71fe23312269c4d3074a05fc308827b0a02118c005851d00a600bc018803300aa0aac387829d0b8e2efc1ec8c888d4b34c42df461183da09ec028802f006200cc02a825504d6321c6418c81177a0f7487f8c8489a707b41d2805100aa09ac37982550dca1bcc13d80510066015c18f86ed07a20f0465743a584f6002c0188033074a1bbc84e847b0e121bd437984870d5613f426c8f32874b002c0168031074a134c35d876d03b61364308876f09a2086c1268f810e15184600586a51da9134e13d85050016427438487430d661af436084311c12148a1d2c00b074a134c84e877b1fa61c4223ec00b006200cc84e847b0ef6121c3a343a5806200cc30886710c8217f426983a508f9134e005876d1fa61c2a1d2c52103da09ec00580310066134c1d2847b0862121c3a38728874b12b4254852103da09ec1ea800b00a200c4019805504d6134c23d84870e8e1d043bb82d31bf20e923a3c4d91b251c2601880331c691a4e13d872d063e1b04028802d00661a6c2a7807b0dea2d841679041219a27945a2427b84f61a4c3848bb70e8d1c26019800b00621c2c88b870708f6121c37e870f16fa13643ad867f0bfa13b41e087088e8f1a4c13d87470eda00cc017803108f614341f74747806200cc3a387530ede38d43604753801600bc01984bb1fca1d2e33d854d0ea614a23a3c00b1fca002c341855305c240023a1c03100661db423e84cf0d7d1a4e13d800b006200cc382874b0e9e11ec23e8487099e1adc26c8d931b0a3f921f8c4370d2509ee3a1802f006609ec1f88747084638945db87108e8f1d1c3a484231c4a2edc3b34749806600bc1f8474780161d1c3a486810aa200bc0198b708ea7108c1f8474980161d243a3c43f0e662edc6a490c10eb119ae27d8abc84f7002c382827b0e8e1d2213dc7050e8619f433d85c31a9a09ec35b8d4519221c5a13dc27b1f3a1d4a13dcdf70cd605fc136850304f5351675e8e0f0ea53246005802d006237dc35b81db0e9e136425c90dd0ea63dd426882c904361ba4630c24d1f011d26717800a8e8f1d2421f87468d4710fc22686a28e333c9c38c4b7187e235141f747438cd234c400587430e0e1c3c3adcfc50e111d0e3348d3d1a62002c3a182ed1fb51d0e00586691a620b846a38d830b8119ae374866b1c051a963348d311fca1c2a335c6e9058a) (q (ReplayFast.packedGroup 6 0x196486c46778cee4282155c0590555048609082ba8d7b250c87c890a8d771cc43c183c10ed51a760e78250894f17d473a437b89b2074c12a82db1d6a1a74253864b06f50e46170827109a63f1c1c846b98a0a09bc24c46b783a6436a0e5c0611c7907160e281cb05151ace71b8b208d5f12f41e090928d5b132c6bf46ab887e34c46ce46a99af618a2351c2db1b02353c6a146a181fa103c6f38050833f0b847008e2e80e312ac25780711f41001e0638fa68007133c23c4001835a001c2b5808d0002000c0cf469f85de399234ec1d309b209548248fea8d3713d486a4699861637c432841f980f618142d881f907111a5e25d8e991f891a5608b8d3e80df01bc095452785b6360433d8d4d0a9a149c27a84968d270954012802903e11a362808f008d1700940158371097a0ef41c546879b76363c6b744c585361462179c2f3098904e63af8695027210b439341398e4e1a1c2c681388d0f0094015860507120f043ba41398d2a009401381388d0b133c0ef82c31fee062c10f400b8016375232ec00b1f51196e0058fd68c9b002c6fa46458016350231bc00b1bb518ce0058dde8c27002c31b40238016008a032c00b00c913160ce860286970d2c262421da1a614620f0c21d03c2077c095461196ce07bc645460389c2363c83a45f389ca10f429e8d531ac1050e5c5814317e503a607d80e8878b0e642298145078a184c7cb403186ae00c2262c0291bad130e261901c83e713140f9447d885211f20bfc3bd02fd171e1708f7c8aab0bb46f9452386964442281c09f215507d625281f48037133c00d44d385c23f7225bc4bd201900160a280f901860fec0028f6e8063115401844818a9a35341378ed309360aba23ec5051d2511ee2a38c7c88d70fe45ce416d980a0e5c605404d809a012c0b64463808600f46378b89072e319a1f8c45718dd0f760058a5e801300e400481a0800b15b42f7808f000a0cea191c31106960c8a1bec025014e1562107cfc3010a083c038424b888e3a7c542417f86e2136c1ce40f181e22cb4216884c81e310ac21b883c80af0ab457d817f00ae16fc69e89f11e3d015e57d85031d56288202acc5f06063122029c8bf10fa0bb4446405181fa03aa019c3c1077a2972018c10107ee05142078de70c9100be005803f1bd100b61488f7a801700bc01680f1001600c401986dd0e420b5c02886c3049e0df43b8847b0efe121c26e84631e66193427a908e80a303c4125805300a200cc02a80571c6e1dcc1bec02d005e03c4390800b0dba3f44389402f805a092c0178031051a0b0c07886c309921a7400586dd0e5e10dc81185b10ce214a2016c02d01e21e12125c0f10efe00b43c2800b0dba092c76a86710bfa12ec813876901e21dfc1e0872e849703c437b422d8a6a1344165421783aa08b2016c0f10496014c028802f005a00c434e816f06fa085c5d58b3f02660fc4615437d81e21a74029805102de092c00586dd005e00b436190fb049e2eb45a08c37026614c461e421781e20df410b86f686fb03c4029805102de002c36e802f006201543bf826904a636345d6872104ee3f32125c0f104962edc3aa424b81e242743b883d504960df40298051005e00cc0b7901b17650df6078800b0dba00cc7e4911d0d8643ec17d859b049e3292183c19d09c1092e078872f063e1d52078c3dd09ce0b9407882531e1903c6005805100aa09a4078909d07ba139c28e802d006200cc3b6824b0e3a44746c686f30d7e073c262817f21da2d34641855506fa1ca2125c3dd049610d4379424b81e20f74273821704961afa132c4b905ca139c6dc8d851a6d03c6132800b00a200c402a80f104d2151c64340f181e21dec12983dc84cb03c43bd83dd04a6151c078877b07ba002c028802f006200cc02a826905ca2f1423e86f504ca09dc36083070e1217a43b785fd097211ac13a447d805a002c028805504d22d5c0178bc507ba03c43bd90f100620bec14682b70d3611b60968c1e84cb151c078877b07ba139c28e800b00a200b4019805503da073c25f817f04ca1dbc6588b57166e118c326872d06fa1912231c0310066409423d84b71fc110d61378eb087bb0f7400580f10db61b6426c82170d52118c162843488c7380c1ee44358d8e418c36542178016014402a82c904d2085a1f8c53118590f7600586d9001603c436d83dd176e1b3a1eec00b0d8a03c436d909d0dae014401780310066015413483f10d5205fc12a8c87190632045de853107ba32121f8c00b00a2015413480f10db61364016803109a2363410d86cb039a35d436340f188fa0b94231843501e20fc470d90cd053611b427e870507b21ada236cf8f01e10fc6240843508da10c41f8446d890211b427f8e2701e1120621a80f10e4a13f482f868c88fb03c400586cd086a1b3c33686691a623f943634463886a03c4005847d0d9a1b3c365866d0cd234c4231447d886a03c423e87171c221be427e90c288fb03c425d827a88db10d407886e909fa41aa13dc2ef04f5118e86c86c6886b118c0788749084611a47e2800b086911a625d8e9888c71d2421180f109763a643ab800b0daa03c46ce8d830e661a8c1778718886b1b4429f870681e3002c36c80f10e9e1ca4263802f00661c3c3a5853e874b10fc6ee427b83aa3aba078c70f00161b6427e853f0cf6153481d869881a7) (ReplayFast.packedGroup 6 0x418c5184c0b97ca14ec602c4ab08312fee3fb883d1072201c1bd87ae88a30fc422844f784de13da5fac3c1084a1c0a5f3c2d913fd185e76383b488b3185c22c4be58a8e31525f0ca910892352a5edc22916552f662168aae976f2edc63d46b789be132626486b6978f10dc5264bc1a09a2bda5dfc0f115750a9e15482a688a331cc63c845518d90fc622883f0879301841e44bbd8dbe1b6c45a843d11552ee60db8db287e30fc463a4bb7976e31f2228c45108a631aa5dbc45118ed2ece823883c8de31bc44064baf957601ec49b4bab97722d240968c1a97532b0c1dd8ae6974f28cc5928235132d2e8e1388a30973700f402183b097330b9c62e4b8d85f2098a5c3c2e718bd2e0e2178e4496fb131c21583bb0d852dee1c8887c96f3306433d4b7382c60adc0ae4b719bee28d253aca7514992d8616b908c854f0a9c032419f853a067a5acc5011c8d2d366a7869e95fb22741dd88a68dcb1b9452e4239824e0b3a114c22915fa0efc54b4231846208e425a4b479a4e41bc73f44d789b2135c464422987822bf2112ce17044a08a45c64b4597ae2dbc0968c2488db11b45e24b4181623e12374c12d0dd12cfe09d81688e6321e4221888684970b9c12544c189821cc236fc4470dbd0dee25e837a967b03e4778476d81661db2394c0f90e512ce61b28326830706ac0c14b37897a3c6a0fac49f03e906060d881808a5713fc2954afd95c20ef455d4afb85c6444a55ec2d921592ace15b82fa94bf0be41214a19995a2fe41488c9c800331045c580a10001015602a8c40800f01ac00349f99d7e223a4f8cd191a4a32ea4f2ccf919960c0c65d496f9b06361413a413198f2306c0988b4884bf094c12a88d884bb097c12e8064825f31e460d812f17711b06360841e8e731ce44b78b3d02662ea24b7c131025e2ce249ecefb09e106561448194927730745f9813f18f90e161c28c7a872b43dc63d438596960e1463143219a2e30446908d0b19fa0e54190476d9ece376232dc76d0cb524e6109871b8e362e6c5d1492f814602a45c7422d845a0b32493c4bb097a203a000cc411716247c5f980011869247e6248bf3052630d207fc0f901fe2fea387c70f1839244e0968b6692070a541498cc0851f300c5fa828f17f50c1614e830491e32d5c5bd84eb16ed235e5e28be509d62f7a468cd17197213ac691488fa1ea31ea421c2c1059d1efe57e8c408eef03ec3bb47b18bee0a2a3c2c303186d1dae3b58c528eff0f1c626477b8eaa058a3a5c7410e960ef44524777852600023bac1111d8907fe10681fe8ee71efc1e087c48ee31e3c1e087968edf3f54735476d801e04aa3b5cc3709d631323b4c4ab1c8112c625484b0868b1bbc37883bf1001084e1b08344840308041094767819a058a0e4c1c91fd1064e0ba81928ec3171c43a82db110d1d7e12a825311a11d6e51983bf1431169e25585a68d33094c34c475984a6400a3abd02909e11d0e3a18bae8eab042c066475385c630e23a7c4cd1e851d2e3a0889a8e9341441df907e828b05145c346f98df22aca3a1cc4304ee30aa391c3c1077e1c8a0a1c14318bd02be01e80ae8e830f041df8894828b2fb40a28c6e86430fec190473389b227e480b47319c1e13ec753472f81f62e9a379c96f0de625d2396c2550d7d1ca606180ec8e4f040407c8bee8e4b02c4389472182ae35c2023c6491d1a3b2a015c02b008d15be1cb8ef30ade148a38fc10b0cb90e2603c8388869b305c5d74001844e00020a0c34d02822d1a1a6cb8317ce051460d4005869a0e54002471d8e3a1c7c5bc837f16e51c7e1c0838319f91c7667d8b77070a345a38dcba307320e545cc46118c22328a236c46d16ad1c66129897a8e2f34dc421471582d20bf462f471386ca0f42388d0d100451c3e63d812f177514960e984c90a4a0aba386c117201d0d4612c83508e17095446b453f91fa101447f4387897a17f43028387212213b21eec11301760f7223ac1db099e12d21b4c4d90d4508d6724853e801700f400541fd818e0d5c350417382e608d41b484751ad63c4c0fe4709822a1052383c2db1c611a6616b86988e0b3acc275868687c310a47e28e5907c11c0e2028fc5087e2d7a37ece3b1a9e438237ace9b0de91bde27486f684a3073c1e082508d9b10e43668dcc8ddb0f0437640af815e019237cc48915691bde04b8d508deb3d9444780e08de726541de897c8de30f041dd881a8ddf20e440383bd102911be280846e8ddb0ef44884033806639bc53c4033806629341df8a468dd7110c68c46e9983e309c2758c288dcb284c1768ae080af2744491805714d51b86370903314f91b8681c82ef05da255a0f1d00703c63e7c7a144c5890e131236fc44508822b5a36ec6db115622fc21e88b48db73d642238443087e228a031c06300be105236cc6810aa233d236bc3c11d3d1b562238a848da305a462546c186ee0de401146bf91e21b0435f891e8d8324bc49e82e10d8238c449346c7a07e3f9235fc6bf0da2249a35fc93d1276240c35f892f0d8e249a368cd35122610e449c892f077e10f448183c71a2a10b43d846c78d8e19ec2a686d10a511b1e21f86c68da3131c48146cf8a761b36255841e86a317f430783bf212a095c1cf839d06a2390a365c26f055d1b1e71788f08d8b10ac1c846c3a17e1172360c4290f611afe21b87b08cb3))) (q (ReplayFast.packedGroup 6 0xb4c53e8b2d165628d476b89e1164e09c45df8f070ece19c433a81170c82154c69f900115c224dc6dd84871c9e13aa0eec04905a6077453c8a7b09b2360433d854d178e3c1a0eec04903fe2ca459282d31616360c34185530cf6353451990012012371c49a8117094a077469f8ade83bb1364343870503ba3e044ef41ff80920b4c0ff8201025234dc33d8d4d0a9a1a54331420180920b4c8328b970a8619ec6168ab70a9a42da0ffc04905a612ec6c1867b0a9a3c1c2118d4d09b219e427a8f25056107762438489210d0126057854700922c3453e8b2d146a0b5466c8cf919e60b3c16683f507e633bc24a866509f61aca024c5471eae336467c82cf059a01240ee8d0706ea13a404b81ff1cbd0126100839709b212ec6c186790cf613d46a6854d07fe01240b043ff8cc6125c08b8d5c872f01245cb41dd963e07745d3426b94461a1c5094049812e34fc4b3900b0246072c1af8fb7009108061008a7904d62652100c2330dc2360433d854d04023c2a1a6d009145d0bbe28284f6857b305c49942b585de2d34328427b8e7214c41a6426b97463ac2134c2c7057908e656f8a8315710806616820104f62f1a119c4d91cf5082e1058397156d082e76a8f07086e26e2100cc2d0a5104c6098899483470b6c7b08542830f0b6c0194131932e04c44c5415f8d3e353c15a4131933225f48308f0a81c704c41f28baa816b0b341678187051502be10081a3080602bc41e8829107202d40f38063104209a41e9820b02be038c38f896718520ffc612420b9042136408b81270eea1fdc28a883b097613f486240b5815e08042088eef016a41dc69f88d10a8e2d1205ac0af107220f426c89e50dc902be10081a3015e02d40f3806304d209ac0af8f730c6a142421d8e6d041637f205ac0af0402068c83b841b016a151c1f28dfc815f08040d18509015e079c031826904d608e426882330a6908e60f3877513e102be2848127022e08040d184111bda3bbc05a80af1a92223c764871d154e2aec55c8be1149902be10084111dde14246f681270346108c75d83e318e231f42d3900b0a22080405a8ded0822104c09381a30ef611cc0ac80af03820a2c11c86e1059a24fa3bdc4130199169e6838b9702c208a426c85268467105c11882330ef5080610081e70346169c2848f851a7e143446b8c7c8c6b1ce461e841c8b4f08043ba811713f223c441e88390b4e145626c82db0d46360c3eb867b1a9a18d43d78fc90592145414448f1834623c463e88f113f208043ba81e703463afc84f853118a123c64fc82010eea079c0d185091d7e223c0f38f85022e100c21188f1201624e45848af50b822adc4ca83d30566176c2ec85b10bea408c4998fc91ac6277249cc7bf0a2e402c093893891e3143447849f9840227e441e8821107620e426c84bb09fa43142d349f98a8e08043ba81e7034627c621d89f88403080483b89f0968b1bbc68c49f1840234fc2a381a308360f1c6389053185a108c29486691a6214343df812916562e5c6df4201840227962848dec840308043b7c83d10721364372c83b107a045c09387f71a96149c86f8c288b4f049c3fb447385f6058a11ccabb157229341c88a06840314246f685090346315411c81270346142462a8509059a08047648ebb01960a1471b81a31a923f5420c850d078e3e542d384730156058c372871b05a6341c56d8ad91c0a2b82100c509034608044478211042a10443b7850d08f1080628481a318fa0b3420b850d0a220a2c10088f109d224e617d805491e30f1c46bc7bf172d234669f8c28816b02d40394767985a14a43348d311a7a0ac453e8d8314f105865368c6114f902163b3816080e73afc04280730841068e28881a28dcb27c449c8adc83473ce40d143979caa27720d1c50d0346384c0f38edb1f72053c0aa82d3072d12ce269829d1dc50e5e69f8421083641dc255837707ca0f8c2a38f9508ee1c6c75186e915b9068e7dc81a2848f2dbc65680a50eed068e79f83971c2602b41238fdf20ae027402d8f391a7e39c409d8daf0346235a1cbce13048e079c69a8546848f384c0568f390a12091c79f81e7009627945cb8ded18d6143446883971d760b3416782130f6205e4478439784261c6c3728396848f142479f8e1303ce02b476d8f3913ca30a420d842107ca12cc2578b45048e1b82639c439211531ae6838c29177e10dc5538449152131862248a5c972f2cac584844915b923c609281230c9a0f8c38848d78dc21dde6568c03172e33043bb8c988d9f10e436744eba2062c9a1cbcc9f19ae33445c88ccf09d60e5c56e46e991ae1ba44784c3d895612bc7f94bb58e4e2ed257ec09f17151d063a08afc8f0b1e1463b4c3595f61d8203ac3af00ea0ec2616c4bb1cad30ae05e83b48f0b31f422a8c708b13312c3c28c42800f001c2c48f8a81d30a4407449218a7e0f044908405125130a641e88290892205232dc0cb0cb5112e36d8b0d117e112c5704c25a0ca14f2376c9010dda24ca58fcb29164a2e9c2448b1e978334445e04be981fa040c5f442b585de0ad2378c3450de10bae17a82ea983b0dd41e3447589d211d260dc22917510bae33382eb11990bd633382ed05e92fbe4e8840513b10bd617a88908e671224399497f81f62fba256c53d1b7e1394273897e848b12b41224c1990721f5c7e987e4982f) (q (ReplayFast.packedGroup 6 0x20f4044813918321eba044c00901121fdc004883d1052012441c82db1b061a0c2a9810f20021eba087c83905b6360c33d8d4d0cfe17f426c84d10476429c1648423100e1f9425e8d751bfe07343e28f05200e0662057c8150dde438a044c0090fee1f5c137883d107213640248829015e04ec16d86a31b063c6408b84351f8e19ec2ff8d4d02fe40ac3658821094a34d421c88d1102a0fac40386ef063a05ac3bc838a8093002441d8839097620f405780890092049c8208ff70a8e1f1481681310f5d022604480090fee20ec41e883909b23574293408980121dba024c00910761f5c0048bb3001213fc41e8f8f107100260248009015e2aec59584bd024e077409c8937175e095408789e101121b3457c8433209628d42668e850b8a18142d88d89204607dc5708999039a401a087c2c5208207ac1318b50811328d4595893704aa2ebc0938abb13c20a740ff84230866403c6da808915f22f6c1e38b5316b60fb40e3810e83ff2cac49b8255175e07fa100d0af0caa36220ffc1271e7e3cec87f8b8d01122d520eec12716562aec5968bbf1a7e2b845ed83c706e2151c0ee89371b1218143388f0683bb2cb40938b2b097a3fdc4f08a351a52309c14e826d0ce214ac302812d0719058621c83ea823b04746c0404980120ab4024816103ba170416282b9046614f433f85b1058a0ae44ca81271fee2adc811893283bb00240248161058a0ae40938ff7057640b416981d79aaa360a0b0c04900120ab40b085c113ba04e449981d715ea28c474286a51c5d075e0938d350872107c8328c250c8e2adc257867f0cfa16c42e58a312046366c7c08995032e093452f41618012012409c90410012049c0eb82d31b0619fc2d885fd1a7e05820ebcf3f0011058682c84d9205a13c482886ed0de63f4c8118a068273049c16381df057d04c61728661098a25ba08ec2d31e7d01260048049024e410469f854704c640b41e38131196a35a4376411b99ce30041fb8cea809300240938d3f1fee01247f1813080930b947ad867f0cf617f42a6820b04722ca2004c11d14fa00245328a7909b229b41e9804911f2095425f89f51eae3f941ec867f0cfa16e42fe861f09e20ee41e68e4d12ca402c0b08a5d0c060ce414984008093047453e8049001229b42688139059229340eb81db200e046a0ebca7914fa27d47f2867f0bfa3d5c52684bd14ca259417d82531a1e327c2438ed91c9e0cb453a8ccc8273047453c8a7d001229944d689f51fca1a94742411d823a2c3400481390091066e32b8553200104e65958abb097a04e449b8baf03a609540fb85ab1a7a2dc209ccaf9157610cc59584d102720b240cd81db200e006c5708bdb164213ac1b885010c79066e51a899904a6085c593413995f20f4c4f0851f146a0b540ff411d8012012408e813916120b6c55384bd06f6249426881db200e2b3c1de819b0592006c58387331609066e57582db13a609bc5118e87094504e608e80090092066c09c82db07a6075c55b893314620af421984cb00f6155424f90650c0e175480541d789b2360c33f867b0d0635342a9900111de24041388dc7086612740e684a50a021afc2668387200e1bb20cdc11d0a3e002402484d103b6401c8328f57033608ec164801b0846360433f867d03322bd45188129163a0f4c1388b5883331904302819907a6075c0ee83bd21c6130c58d41dd8df236ec55a41d794262b6413885010939066e26881db200e41946c0867b033605fc0cc8af48337276c4dc905121c627120ccca9b15922bcc1de90e282ff0f4c177411d846604744c581d51aea288a08ec6e10466147c0048049023a261c4ca897512ae0f4c1bd827103fe35d446d84991292073428082c90036264a08ec2fb0dc20024057811d04c640b4654813919560fd41fb8ca717ee3e7c7a38ca507b62f0a09ccaf515360dec48e411d85f61b841198049023a0b241198d810cf6353433f85b91bfe0acc08b8a3104a61d641178edd046d04760ea84351aea268a004c009009234d45368a4d14fa046e52e803321c60f32072c22d0a7100260248009165628d407290a7126e074c12a8df70bb616c47fe8aba81cb012400480af146a278414e827116562c3469a843915c20fb40678b2701ca176c2ec86410b862a046dd82791afa2c82072ca3505aa41e46a14009809200247ab8d35214e41946c0867f0d06183c2a982bd2002249480089311222112419c817f1201002602481dd04463d5c0578d35087241941f583ed1b020c74067867f0cfa19ec30785cb1a9a00243b28763161227740948b9715ba28c481586cb0672180c3438f81053212941d1839d0332039405083590b5100266c086830aa634d411182010562360433d8d4d0cfa172c2e1867f0c821a0400484850d0e120c31c826b138a1cdc0cd819906660cdc6ba8e3f1f020a640ec811b04b203942a440098272276c517834d15b609bc3658f81053a366c08e811b094a075c12b827d001213cc19a831484033604341855304020ac65118d6513a508066c0867f0c1e34d4111820105622714224833902fe26e2158d0790d4508066c086830aa6400433e85cb0b86276c517826f053a366c14c8f8104f2039485241dd9eae08cc6c0867b0d0635342a981dd12ae35944a441ff84e2141474285af0b7d07766ff86511345012602481dd161a) (ReplayFast.packedGroup 6 0x30548278a0b142e23cc1dd834c83c710b4505412d887e13647e2867f0d0217f42a8812d03d2078c22d845d080a1d2469a89b483d3049c211842d182a403c47087491b8504b67e286810aa219f42fa843f033e38e423e81a303c6117409683b91a6a402c4b8412d85661bcc21c812c8347108c2168951025b049c88a82f903d21c04360405780ae04b44ec8b1714e62ac434c899103460dd4805896720de0d7c1658fc3046624b20d1c9d9162e2b5c0d1822f20ed068e4ec8ab1085a2bbc0d185c50471068e26d83710c0a082c84b8b0e825b015c09689d5135626dc26c82db085a0dec25e83c11d4217b44728443128e13440ed9007138504b602b81a314e2292c25e83c106d2258c1588a5b088604b2158c37520de0b2c158436985ca17b2158c3751496402c4b3906f06be3f0c47b82339f6e2d3a0d1c05705b60ac40d182331a6a0b6c0d1823304de2bb406a86951ed508ce1f08ad30886139475041a385b6136434c82bd1d42110c0d190771a6a045c1ff8a108347136416d8699057a3a84221826f03460da411983c7158e31c406a8f6d17bd0da61378531065a08ce1ba823301aa3dac1a8c11708410cde0e58fbc846708cc8378984865b0f1c5638c4d01aa3db45e542bd87720f841e0900b12e5068e26c826f0346110c15e900f022e1a8a15ec3c707c22b1c06a840083470b6c75081a30e1a0f82158c057085a0fcc69a8a8f0886067c502422f822e0ffc515418785c227ca096c19f13e5015e0968187045e039402b89eb13a22fbc4e084bd07821184318862f0c1e17f42fa90271a5e25344f184cd118a0cb41654057825a061c02b40e588720392117c42301c9015e07284230872015c5448a5714d60f041ec405780ae2c0c23e83d90c2a0ee45d48d3d20163e0c4cf405786d20dd411783c108b20f648378056830f04b40c380e5084610e41584299885a078a096c299025a134415e89eb138210b425e83c106a22fbc23086310c1e17f4813894d065b076c80389cb0ca6279a15ec2bd056234d41e381f3065a1d244e342bd887e04ec21682bd137a1b9c37189a71a6a13647e282db13661d2433f86831f5e154c20384090616096412b854b1376159c19b44738eae11721ffc2d5053a3b920fcc42903f10a660c382991512295c1e0842d06a20f645354299830e04b4137829906a20ffc1ba822f20de1164581899f08fa40145b044598d320f041ec898887ff0da45738b03087a07e21b4c22906d210f456683d988fa10147814369845207e422e8aa5159a18c4307865315fd0d4669a83c718360cb621c8d35056b0e5c28483fe853310b415d8ac31a6a08a454b843d09b6283c16a829d061217a42f385e50bd6183c2e58d4d0aa20a646e3845f07f212941ce4187825a10fc0cf8187056a07e41968a4903c629a2196cd3508720f1c0198d14856b10b44f74187887e067c0f6826f05b610d47e38f190d72351c2f1862b0cf60c2c1848d4d036a0a8c1578d4309421294196845d08b602a4203818706a20f04159908905690d463a8874d0b510ace1e083bf0565061e054843f027634d40c383bb03c61cec39f85a8865b0b6c21f8d470cf635346a1811704de0abc25284a11e32178c18482a306163f1c21a819f0276108c216900f030f282c6a3867f0dfe1bec1a88a00825b04b40c38d35057a0ac44f589b117de23a44e083c104aa074c2d942b1887e0ac42028e3108b60b6c31586ab135d0ac64e781e3136907e623e8405094d078e21f86d71f8904b60c38393059634d40fc812d045e015c23e840501aa18742fa85910c5e3a5c35e846080af34d402b8b0314d6133434c898903c6259a117c1f914ae2b0c552869908fa10144bc85f5201618bc864412d827610fc0cf8c511d223db45b28bcd025a30840a68e7117262ffc6af8f9683f3108c21684290576403c5508a49022e0da20c3c187045e07e44d489c71396238c1bd89b2845f0b2c63982bc83f307cc4f588e9040227020f9c43d1ade1a042a8845d19ea1d244de4187859631cc0f983d90566061c21f8acd15ce0ac4531891908fa08a426681d303f2186a0c3c187159a2b9c114832c830f0f64117832d030e38c2117cacb045e2962159ca93151a0acc54b43d9885a10a454641f3887a07cc1ec82bb065a2a944918201160507ce21e8d6f0cfe19f434085b10bea154423e81f319ea11741df8aa083e7108c2168fb11542292447e81f3153910065ee8f6d18d90ffe6708d1287e710b42148a9887c30f8454783c115a50f861df8e8087b30efc5d442b5954a0ad44b843a3877e1c0a1cbc40307d60fb41ae8f4d1a020fe4604438b824e1b3a1a6c07b05dd0cb6214840506590cde320860f067213841ce83a106e63e3219ac3bb0c02266a199c3bb21c50cb622c847c862b147427381cf0c850bbe5bb853116e90af6214842d13690aee214842d15490ace06a850507c10ac657189cb152e24642a78acc84fb093c494427991b226344aa8fd3128d09ae168826311be328a11cce85145508ce1198aec846f0dec487423392360dec54c422f921a0dec546422d85b641d40bf867a842f0b6c35c420b877a0e1a0ffc9fd1bc107765b78cf702662f5a0ccc645084105ae172894e8273088471b8319084104c633d854d1e1502263278d0e80930a746fd400981120024024810f858a0422004c0090092))))) (q (q (q (ReplayFast.packedGroup 6 0x15c28e88ff0542294452542a185422a9a28ec51d155a3f94502451d8d06154c28e9001155914761708a048a2b2a9c44c82e70a2a23fc55686d51a66400228acaa702d214541508a4a8a2b2a9c44c844718a20b0c502819f136d14167448c5e869735342a6869b16c10a8650282a1069623fa150c2ed04e23f1c269866905422abc77e88048543134c2f182ed054208ec6b289b68543108c150843915310a861a588ff054226dc26985bf1d0a20121a5d07115590a861398391155e0f54176827103da0b245568fe50cfe19ec341863b0c8235342a98dff12e60c2c1848fc703b60964150801b15560d2c55445019b7e04a2275c3870c6111663e287c708b21f3427586691e6d13ae3de87cf05b634c469b87c888b31eec3de87cf05b61f2c22c867b1a9a37dc3d184eb0f8614040cf87b88a031f3c3e290a704761f0421187730e0513de0b4847289d71f3c78a87c489c33b6477744cb8cb60fb2262c30b0bc634c46a3416b8b3605aa18ac42f0c5107d60fa831489630b8442744a78cfa399a0b5c16b12ba0b544b644a384a61c2a24fc4bd093d12867198300893f01ec3568655071912765a18fef186d1266572825313010c1e41987ef103e0c1c423446f8976405a1a5cd9109121a3431c834b08dd0cae26c84df165d04e609c832a892f0ddc210432781be038400f8061064d12561ad85a081373dcc07080df1ed2016400b8d3f013605021d9c375076508c62858288841b083411844939b0e08620f5cff703d5121655e848385b61e3207bc0ab028203d42d180f688e7111c5cc43c585ba39321c1c383078903fe14d80fe84cf11041334459a1b21c5a1e2c0a707890bc617886fc8647155c2b08322880310fc221873487b70f6c06c43ff809e012c1e841bb83760a2a194c47906510fce00e80dc869b1d041a642959d1a2cf2147c28f05220a521f8c3e908750f661ec842d085e227a1ecc89b086e22f21cbcc991206300a1b4cbe912fe31121a6c74b117501be065806e866b288416e898881ff03fc3974295852a3252099ccc9179204cc5ae4073816601ca196c32d19690ad67aa82b4844b08946568c9304562e3a196ccb3171e32c42b78c1e842b39746b682fa8407080c10a84b484f3115413c42bd87323a9215ac1db0562086a159c727176a03f45d242b18bee09020b5c2db02d50aae60d8bda84f30d5c2ae426b8ebe239a128c1df09a212c43b484b4845f016c15541f983f20fc40f941f9877211442988c5108aa313a0f9cc6d0a6231320f4c35f1f6d015e02b800903d207cc4f689d9138207e402b800903d207cc4f6842f138234a43348d3d045e26c469f811720122692117c057001207a40f9822f13b108e61298ffa845f27b44e081271a7e07e64e5843d16f907ce0f48057001207cc58c842f1c8a19d42a981f91e7e0b4c6b28a2a83f3015c00481e903e62c642178e450cd234f41668a731f06264411c8ad715620eec2a383c719c907ce0f4800903f210bc72286750aa607cc21e822f024e3cfc1698d651a7e286a117c057001207cc21e81f9085e3914339858f03d20b341178d3f022e04dc03c82390a8e09ac62a8edd029a39c4258811b1f723d2a11cd00b12ce0d7c2a38fb718a908be72286750aa6298c50d82d51ac907ce00481f903d207cc0938d3f045d07ce02b81f2845f10bc72286730aa2306c22e41f983d2015c00481f9087a2ba40f480571a7e045c7938a8b07fe29120fcc1e900ae0024562842d03e63c9c57483bb08ba18c43078653166507ce166854719d507a6117800903d2049c69f81f3088610fc4e141f380ae00240f481271a7e08bc0f989d7136e2df44e141f3824e34fc0fc842f0d2e07ca0fcc9bf03f22722119c5270a82124c33d854d1df908be02b800903d2049c69f82ad047210fc2e0822f046508e602b800903d2049c69f819f047228145088b7d145108e60cf820b024e34fc11c904108ba094427f86971d2a256a128c75b148108e6316862b0a9a34c45c18fc5148108ce70a8f3f09fe0b4c713422f885e2f62105c42f085a28320fcc42d034507a602b82cd0276151c62a81e91a7e048c0a7905d029a39c47a28cd916ce2e546008bcf05ca0b846af850283d3015c16680090a8e0f1c67283e1087e33aa02bc0570011078e025910c83471b646b7412d878211ca02bc057025a068c58b8ab1097a0f0479f82d305f217b44c841a3825a015c15681a313aa17040cf8a26834704b402b81a3136e12f41e08f3f05f20da44a341a389b204b402b81270346078c2218f3f20ee0be40f4825f04f23e04502825111d907a61638f2707c20cb20f1c4d9024e067c71c82bd1d420b4c13481e304aa23b20f1c45d0c6217f48418473097e23fa0d1c127084610b460a900f151e23fc2218fd31c72068a096c057025a078c4f582ad0b8207e45818ac31a6a10e41e38c15085a2ea45738943072e0cd20f1c057025a078c4e084bd07823cfc16982f90bda25320f1c057025a078c0f4820b07b23c9c114420b954a12f41e08f3f05a60be42f6898883d3015c09681e3024e34d421c86cd078e08a415a41e3824e108c2168c15201e242c1148a9704aa12fc26d84f1141e195c14e9100825b04b40f189bd085a07cc69a8f3f03d2273a0f9c1f3138d07a61698e3083c710fc0cf81f903c634d450f41e383c60f1c50f838b0872) (q (ReplayFast.packedGroup 6 0xf04216807b0d3a080424e886311560b2c719836f09ae127a10fd06f0bfa409c22c417f85ce27fa082c3c10495039608c901f0b26039a057c0af023e20a408287f705b2087c3eb87e51cf217240bf80e506e5087e08280af1f922fea082c00904561f5c1628105043d08ae057883d0fca39cc13c87ae843f047c41480af107a11346d887e483eb098c00340af801220dc11587f703ea079441e8053105220e426c82e721c219fc2fe821f100e02bc83790070f5e133478e883483eb014c41e883909b20b9c41490e10cfa172c0fa87d71cf21f920fac7c51072201c25e8053107a1364173882921c219fc2fe8d0f090e16c422688371ebe11942668e4f08f21ebc0bd81f48457014c41e883909b20b9c41490e10cfe17f433d822b100e12f41bd87af09a23cac1b9817f0fae0a0c3e28d0f090e393c7af4283907a20a4029883909b20b9c870867b0456201c1bd87af09a23cac1b9817f0fae087c0ed906f00363a8a13ccfd3107109de6ba87e4845714c441e88290832087e1ba8815100e1bbc871883680a722ec02988bd10fa1e5c1ec8f070cd234c47f288be80a721f413b885700a6077c45d879709a20b1c1158f3b043e0dcc44d817b117e3f9433f867d0c76170c2388e8510da1a1445b405384f20a0c13b8857117e014c4468373055e09c443e42af9176360c33d8d4d0cfe1e5c44d843309a2136478c8eb10bfe21840ed9007055e22941a684a509860e1c45b428384f20dcc45d88bf09b2014c3cb8677117909e645f8797111a09e445e83d916f509e613b885709a237342848439099641da13bc8b9117e22ec12a887d045f0b84883422b887230520fec2db2001047e004879681df151400340eb86ae040c2ac40079882001c0b4404180d2161a003cc41000e32ea006c05708b1002e02b884a800f047c5fc83db0276010465b8115001a307c0638007171e00f4056800b02aa19740328cb5195a32cc1b38cb11f2616f42c180e903f9001e0068c1f008232dc08a811f17f20f6c07583fb1966010c1b0865d1f461c2404e80bb001232d4229843d1972001c1f2846c81d7022c0068041196e04ec075836b06ce0d8419640eb823e2fe40068c1f018e010465b811507b604ec07780651f72027465a83991d4a15ac2be80eb01f607f62888c9c81df003408f8bf9183e031c09d8043009632cc1cd80ef0afe0fd47768c9c81df15b42f78f971de6148c5ab8cb51ec632c2006c041196e003465a80ef178a3aec65c81ab88a60022077c14d171e003465a8399125e053c6568041196e045408f8bf907b604ec07c80c3000a32cc02183610cba3e8c5ab8f970ad615d42be80e9193a079c11783d51f4900360a78cad029a2e3c0208cb7022a047c5fc83db01760dac00680651926090411586c88083047c5fc813b07ee03bc60f814d171e01040868bc50c9200c42bf8cb50ada06ac13b8b56835704ec7cb83930791010677481e301de307c08f8bf907ee03f401b83db062201040b78f891702442c04e8b5707aa32d4012827881df047c5fc83f7027603bc65a811f17f2031c028857b0ae602ec08b84031dd2442c19d8bc51d961c4c76840ef87ee11540fe4041808a053c08f8bf907ee03f409d83110082286407785830be2442c773840e80830c441418c87036606ac65e8c9300820f7465a851f88aa0022188c14f195a05345c7811f17f20fdc1ed8bc5018600c465a80bb062201940068c93048208ac36943f5823e2fe407d813b01d60fec65d43db9e92310219dcf5d08d90c465e2834906d60d941af8cb719623b44659810106220e6c1fa833b0bf215cc06b83db0a3b09cc02b411f820e05a40b78f47178a052c60f80c5197602cc05d846d023e32d2271c1071f31047e09d8151171e24bc0358399011f047c047427780c23d7206dc0c31d9e09dc06d42bd925e0af20b6c16d16fd134e04f8b8888af10a438344078fda2134418881d05e621120cec4e3033a16da14ac2950c910ebe1db8725075d0e860b4875286e72be410cc219001222b210cc219089a2baa10ccaf5043238e44c342198432208402b88ad15f2273450e829d15ea3f944a58682843308645328373123a0e841628af905722bd478788ac87432be410c8a6515ee0dcc48e904115d622b47f3867b0a9a2f0431443738432299450e82c315f20ae44568ff7022e3eb45754219943a2be457a8fe50cf6353410c8dff130d086650e8af915ea3f9433d8d4d1bee247433f85fd09b20e844e68fcb03b60dcc57b82c9080e3c142748af115922bcc24482191535101e50e8af915ea3f9433d8d4d1bee24740ed867f0bfa190426c83a1139a3f2c1648e5d1e0a2bc4575837515922a0457943a184e62be416d882100ae22b486b85df0d0634dc579437386e619a457c84d314390dce1b982db15f10dce7e58af90a52108c50e8af51e4a1962046c25512160a8412a890104aa10fc7e286810aa202341d0845b0f4e10a4217837311f90e861d0808d1f8a19ec2a6825508ae24847838372874302347e286810aa210fc12a845d1f5e14fc3d3842f06e734d4484408d9f8a1a042a8843f04aa23ec1df845f04aa23ec1df83c7087e096412b8253011a04ec798408d8886136435886b51f8a1024203867f0a96183c2b3808d07420ce4482408d811a0dcc38289048a2b136416d8eb720010a8655888050a2a) (ReplayFast.packedGroup 6 0x12fc12a82750c9634c47f2829707ba0b4c173819907ff3cfc3f043dd897e09544b740af815e20ea1d7c833075e20ba13cc27906e50f2e16d81d3206d0e861d08198878b0ebc7fa83c505f20c6441443c5875e3fdc77f8ff4875f20a43fa83af10621f8c36282a0875f136441483730bfa09e41d7845887371f541a5867f073620c413c84590bfa13641d7c25321060a821cdc34b1e6a19ea1b9c67f06973f943f14279854217f426c83c11b861eb426885fd1e46121c1e084bd0c1e18141118319027613644168a6710563d4433289671026110c1b882790ef22cda18cc3190332111c2a38da4863320cc26c8199088e14f433f85fd06961eb418c842304761f540cf87e28697370c1e082a08633041415042f788560f04315845c85af151c1b742b9877e110c59142af84aa30ea153c96312ca0a9c4b6845900ae0ae44b589691f8a19fc2fe82d7084608ec4698d49055d0b5e4b6896512d23f143408551057225ac21f845d08b60efc202895f1a6a258215cc45912da25944b4813182623f12157c255097e0dec4af41f584aa07d2153c2ff12da217c27b896484d30f1c62b426585fe2bec62f40d38ef2386200dcaa1003625c455280d311fa1364153867f0b720bdc54f40d3954a2a8426c8319154a006c4b88aa101a62a741328a9e81a719f42e5826914921a144da801b12e22a9450180d3153d09a6552801b12e20b945508269153e0224501401b85ae2a8c5508aa5055e0ae424d8fb3097e2a7447e81db0696292416d8a9f1a6e19ec6a686cb003626d21a5caa1055e0ae425f88fd154a280c7f286810aa20dca157caa1055e2a9215cc2d715462a8455282a70d021544501834b06e623f47e989b5058a0ae4787889686e72a941b9839b087e0a821cdc2d715460b1c2688aa10a76108c1cd8a7715190e6e0f2900686972a9415386830aa60b5c5518aa1149209a40fe901711fa13440ed8373077e401c54642a795420a9c55242d795422a9426c82d7136a3b543348d3106333c8450142d794062a9416b8a4915423f9434085970632225c54c8f0f11fa4044788431986322a9416b904114910c665508aa512e2094c1708373033a200a17bc3c514050b5e55082d70cf60a9a16bc2db1a9a153424086630a4a383c4da811711fa2a741108e3706322a848348f06855f192c69882a79fca280a14bc4d9075d09a616d8487153e137c55084891b062a743418553200223f472782691005006e164801a84d326d4137805720b6225a12ec2d704a60d2c2f2830a8497172c2ca4209987e02945a441998f3606643cf816d0cd234c43d08fd91a6d078e180826883331e840cc845909ce078c17b85430cfe17f43ce878f0ee2432a0f1c05303c61e820ccc0530f4206640f1c43f0f290666104878703c61e340cc87890f420b6c81585df0d062a143ce420989a2076c12582090f39092e02987a108860a9a104c7a109b208240ed81e303321e2412584830a8619f42e5878b05fa37e46cd424b80a61e8426c81e3049a120c12e824a8413078c26a879b09d21e443ce87a100a6110c29e867b1a9a19f42e5867f0bfa183c1df81990f121e34137878b05da1b2c6cd8fc7094a425423f839c83c7014c1578787058e05a43ce81e309d21e441df877e83c70abc3c382c70f1606643c4826d053a1e847ec879d1fca19f42e58297032e19fc2fe84d900a607940f184d104110abe3d081990f121e2c7e9879c854f401c3c8419980a61e843ce84d903321164129878b1fca19fc12ec5fd21061e3a0ccc7a10f3a1e2c7f281990cfd078e3c7824d21050666302863b03321e1c0ed823b08460b2426890a7200e1e4c00d878f0f221e641b88d9e8333014c3d0878f0f3a136412a90830c9634c47f2878a82db1e3c26385290856014a0a2c253000d003e00783dc8257003c0cc4065801e0a9a027c00f04b9012e00787108087003c326403f801e191201ec00f0c65008e0078612802b003c0114013801e0192008c40908b5003e025800f007a010c1ff83b10eba100401e804307fe0ec439a81e308c5003e01e804307fe0ec401f8745009600f402183ff07620054009800f00221cf402784010a120512027c03d00860ffc1d8804b08ca10043918d18807f0ffc021803d0e3600fc3c1804b08ca013c095403f87fe012c021803d089213946b7867f0c1e0abc232803f0a122e7201fc03d008600fc1ff816d07f23cbc39542af889204ae02584650a1204aa0a2c03d00860ffc1d881e308d504ae1ff8043007a00fc1df839b02d9013e01e804307fe0ec402584010eba10f43a2404d885e31ea025c2af02760134027804b079600fc01e8141028a04ac22786ba88d7010c01f8c6717e231d42318de488031004232412b8022003c09d812b007a00fc62882b71e81119600480528867136449e440f887e3f1428043f58972299a1edcd1d182634321decb5f0a790ebe75a864b0e8d0e6e2358d0286f7136c842436f84c6237c003424f849e1ed213ec27d13190d1e1298458867719941d7432d80ae1faa188c6cb1b8e0a9211ccdff1be208e2157c3ff173506762178da11e0d02261298dc1033a18fc24d80888507125c1a3427989b60dc41de839e825b12f4096415f84e2057a096c4dd04a604b2125c67f1a8d08ae42e88730456230c2fd88c8845723340b48053099a217412a87a11142))) (q (ReplayFast.packedGroup 6 0xd840a78cd90276030c07c80d71ef215dc1488081818a32fa033cc551f3633ac08080c119ca01a46008071179e030c07c8b952062028c002839900a6337c2298c5519d2045451e8e6916ce220c05c80671f2e071c2b5856907c615d42b18cdd01b202041a9838104e60c94308410198aa2cfc0608069180201c45e7810106ce0d8466f81210c920fec675412199ba33940348c010afe17bc7c98cea82030f543848c54818b01a46008071179e03e401380370046145c0038ced01520d645dc403d84e601a46008071179e03e40138037197e381c01e8007015206d46d98fab06b233740c88cec81833ee462a407198aa030462a8101018a308c04e80ad172a01c46738069180204f40638ceb02360e647c8805080e3315408080b316ce02b45ca805d018a308c0348c0119d60e6477b8ce907ca01c2080cf7118a903160628ce918aa04340348ceb08a60404090811b1162059c056903082433154080807316ce33ac0628ce9170201a460083e719ba0d4c1c18f9b172904060628ce9035633aa062c0cb18aa3bd467380c50012032622a8cea818b31540658ef500d2046c62a8b8107d233741248b6707020a82060d10b19c901c6086841480d301a462a406b8756337a034ce8f1ce2308c0348ce719d605445ca8f47179e147c67280bb011e01ac4898071084101ae5e780c519ce0404035813b0b0a035a047c713206901a608380f31c3a39c4611818316ce01a40648bcf12260304675813b02a2054c0908b95013e02bc1d7843d011d060e059810702dd05ce0f681f4807332fc0d88c8b197e06bc0da81b9192e328c0b98cec805305c401481ad007202840d9855f0b7616a42cf85a50306122c0d041b383660284113855f04b5071e1b0870883830d3c1aa8cdf062e337201ec1c1007905de18b83630752392c0bb8341096900be0e38365017a00ba0ebc1bd007906460c880211d99073e0e7805283a337f405741cf85ce04b616f8a34815f1f940e78459107220f426c81d1025a1fdc05784bb21b2418c33f87af0bfa076c0eb8835099e393c24384ed200e0d120ebc839107a04b43fb90d90cf6153470780ae839f04b40e787f683a302bc3eb84ff025a1fdc41e903d0fc904b641e812d0f5e01fc41c412d907202bc41e81d11fea04b20e8c83d107202bc096883d107213641698d810cf6153433f85fd0c7602bc25d8685106a13ec712883714ce3c041bf8806839f075441e84e704ed058616d8ea0825b06143eb407d82c204b408e86810aa219ec2a681cf011601f433688311ac202ba0e7c161011601f4412811d039e110c10c41cf9a620bdc10c412d81160d1403e84db097a213441384fd14de19b409684311e2e210433884870f6e18148368f5082c30584045807d068a074441e81cf087a20ca0e7c0f103ae073c41941d786e2136c25e839d2162182a0e8c16107aa01f41a281d121c620dc25e8449086635bc33f85fd08de06dc1b884db0c1e0e7c050839d066200ec302868b0cf6153421583bd0cd612dc204832283a3058403e882908860d2c69882f682c30d1403e808b078e21342a386eb015d04b625e84930cd9034e03f87aa811701f40698521015e04b426d8345097a058403f811d0cfe19f430785fd0b963864541837b01161164126827921c61ecc11d8c150fb20f343518117083e12bc83981971b361fa20b0c07d0a4202bc41981610c1e194c423416183a2034c1a2807d0a4202bc41981d7104e0f1c0b0863100fa04b41a2840308bd0586419816107da0d740ec81cf19fd07664198c6507f23d1c5f641d786e2136c21283df1ac213ac42041d181a63ba403e83c70a4202bc096883300fa0d147ea833f1a06073e19c884681a71484057807d01a604b621e84431065034e29080af084601f41b884db068a12f409681cf00fe0474082867f0c0a183c069838c839f148405784231b52108c25e8fb503a2073c42041d188460dc429080af09b60e1c318845c825b148405784230259073e18f8439104d01f640f8819068a12f426c81cf103a047433f85fd09da121c278824d204e1164302807f0f521344533881708ee0c740e882c70fe60b6c0e7881d00fe1ea41a2811d0cfe181425e85fd204e116426c84f1049a13b424384d114ce205c23b831d03a20b1c3f98e4f0fa6123412c82570d06154c33d8d4d0d221a3c36584a503b22cdc03e85650ab60a8c18441d189a214ec73084230711073e40f8521068a0f1c40a8813087e151c68c41859daa19a4698811d9fca04747f284d91b020b4c16d83ff0909047626c811d03320b9c87087e2823b136408e407f80fe19ec0e7407f9e1e01fc08f84d9099206640c283a0839f136403f84c91e1e047c1d08198830b01fc2a68d9909e616b43498e0f1daa09d478781d7023e066425f825509b219fc33e86830bfa187c2a98dc307720c2c16982e508b21a240c2830d1ba2112479f81ce830b06140dc830c830b0d6418682a50b9a17442e9859d1b660df485e81f103a2061208fc255023d075e12a87e3023f0b840eb407f9e1e0664004807f106209e41b984590fc616e41728627105901fe787811f1f8a19fc2dc85b1097e095421f84330772066403f845920160d120e7cf0f0332402c0fe87f280ff3c3c08f83c1077e12fc12a84d905ca073c6e5807f03ed0e866c082d307fd0a5e18083a084eb) (q (ReplayFast.packedGroup 6 0x14b400240d58352019a040c19100d20dd4695826302d209cc18081af010203540e38f6901be1bd42988fec838f0c041318bad176206fe12a81a111bd020613184a3010230e20d7c273037e30dc86784a2832301a40b4827306ea41bc60a81e3058e10e47b490cf06020204368406986ea066469581af032201a483782c708b20b8c18086d080d305a403483751c6614b40d4c52f18150646057819902d209cc1ba81c720de0b2c62881a9088e0f043db82550321071e0cc845905fe1a6423987fe83831edc5fa87aa80d311640348263052d06be057819902d209cc1ba81c100e206bc0d48e33078213346388fc3205e0e142998c54838341bc7398264832b065443982d91361052622081488373131c56140df864e037c00e874e836f39e43f541b3904601f400d41af859600120d6c08d120d01fe03f87ac835701f40d440d381a6208a0a2c263028906a6408807f0f4d065616d819483430b9c258419585ce219a0c8cc4d031f371461b414798fa051c5f94183831e0fcc0ca417786da02ec009410789c618dc1d881071e9d059e5b68b6908aa2daa053cbd317a211545ea40a388460b6c00480a7022e028c7e48167087e31f40a78cf882cf0a8470f89288147105c08b82db0a6204a421f8443144e2b4c051865f20de2632094ccd5029e3142053c0090872108c05387071542068c69f8aca814f002421182a1092e289c13885551d6215444c68cf515a60dd474140a39252418c26f81288143136c6e1406d865a199a01bc0a7014601b45c480a1187e029c01b910918a100de0368b89014230fc053803709d20f1a036c06d014f2d2426980a718de059c23d84d1078e0e9c83783ad1ada05ac10a8c5c82cf2d240538c6f1b8a0822036c09d00d9028e04e8c6f014601b45c44029844e00a20b2c10902d1022e045881a82a73a447e18c4c82a31bc4057413f81ba0a32052c1b7004a029424a8502827b34fc09e8991087a260a09ec43f088625ea00ac49708420de400a4105946e28ec3f38a2d020a34c47e28a24820b04fc09e887f020a282209fc42d141104f6334864b0c56178c02b84d91e0e28e409e89f703fa0b6c35f901309a225640ed8a09200e33d450a413d824e3fdc3969083141104ce3c2800882430b3c002411b87a6194c19c840507f9045602b80c48227426c54b4101800e04cc18181dc81f712a412240f99c4603e41288be481f3077c7e082be81df2fcc07d800081db07a41db83c681d331648738c5c81b72334029843f116501be065806f03c103661508a95158a28344bb82f3157d035e83187ea81933a6408e40c5818a352404740c5818a1f6c21180af0fa2035c064819881af1f740478f270181032608287de818b023c1ba87df0fa202bc3ed811d00fe12f41e0867f043e1e92060c5210a8e027e1668004811f1f4403e87da8113098c077408192a60cd2038c26300d2001a035c511051501a622c8347049d019e602853480a305340b4404784be09f2022c2dd0111010607d80da807b0ab40ff403983f21e1201bc0bd041d00b66218beb052630ca013c28f072d003e03e87d0800b31540078027172a0284651809f16ce028c672809d000a01a46008071179e046c8188fc3040e43a40478e070529009e055800500d230040388bcf01f22d9c08d81690276053461189130081003e0028ce7005a003c0648ce4801f009c0028ce700d230040388bcf018603e408d903100a231542c180bb011e17c4007840c804f00b40028ce719d61154672802706920d3c0358ec0804f0014673802d19d6115467280b118aa01a408d8c0100e22f3c07c8027006e00f41ea903506ca2ce401c8ec11f3e0c3c2a583930bae337a01ec00519ce00b4675845519ca00f403b8c5500d2046c022839307560eb466f80470a460cec66e4047800a01a408d8ce7180201c45e780f91ea501160388bcf00d2300469d8eb91846244c09f8046807b0014673802d19d6115467280b118aa01a408d8c0100e22f3c06180f9004e00dc09d80510af615fc2b9800f1b6600e466e903508ce147406b403986ca06a401c8113002500b60028069023600b4007800519ce01a46008071179e030c3508c5500d230046759031027e051c0568c2302ca3362016c00f000a339c0348c0100e22f3c07c8027006e189465f800519ce01a46008071179e03e401c8cdd206a102c31086230af215cc394829f08cd003e0028ce700d230040388bcf018603e4022835706aa0d6c1a781c119ca33746768cdf18aa003c65f802d01da16042e98ecd1c0e0a92016c06918020a4c0bb8c96800b01a46008071179e030c07c8101000a308c0338c55005a035c8878912805b03046728ceb00d230040028c23027e019c0298c55005a01c45e785710aee15e432483fb087e337c1b080c5007a21ca033c069180233ac0028c23027e04040608ce500e22f3c06180f918aa00b402b80d7008e3de42b8857707f6159c2bc8cdf06c2031465f80e90526336464b815503ae0af45ca402d80d230046758005184604fc08080c119ca01c45e78273167a0a542bb83fb19be0d840628288800b33ac08080c119ca01c45e780691802019c09d8c55029a053c5ca8cd90146001466f836101b2015c1398b3d0ae215dc2bc802d010103660388bcf00d230040608ce500ce04046758c55029a2e54051800519be) (ReplayFast.packedGroup 6 0x41e3801f08323ba41bb85090a0e0fb41f582850651007e2848450803b05a400e8001005a3144000801d005a05a401c801f20ee026c6d28531078e04bc0a88c6e803f05a4000801d003e00b47168c5c8073000401c82c502d200740168c508073007417e8169003e000462e802d8dbe112a00ec01d02d200041e3802c804310b4750401d80a6007401082c50332000401c842d112a21a4221819f10ed00e60b4800100b9007601082c7058a0072010c053003e000401082c900722224448805f10a100e601082c900a6007c0008039119a22ac42e805f89b60efc0cd8dc2807300840cc8169003e00e40c6405d8db636aa01cc2c90072014c216851510a500e600088a710b20f2c44e4021803e0004010803910de233425986668073000400f8021007222ac43584b310f100e60b48053003e00041df82fd04d10086029886711262224221819f10e9007e00f816900020f1c01082e7005b0d34626402180020f1c155801f02d2313200fc06d05a63cf40b4801f0956105c29a8509183a11440e7401f9a560b1c1628001083214c400f82e705be286c51a8a0f144228fc51584450235007e0b48001003a1b6c63e401d84562332000c37500d2352400e85330a6200041628e33058e098c135800680030dd46a48001003a14cc0108169005a171c00f84f8805b0dd46a48001003a14cc01085311bc5008625082fc803f1d842398be6803b352421c801d000205a41ba801f1ed203847b28b471c5200e200fcd490002007400f8d3f08723fe41ba8ec5168e016475f805d039601d47cf806101963c241a18021005a070c283809880bb134407c806e80730bf42c4402d918a087200fc01d1a9210e428481110a220a1c7e488c500c6060a00ec01d000205a42848c54803b352400081690872108c034801d003e03140cc8289005a142c736402d815e3714014802d104e1edc4258405055d00b606984050ff100a6417807f1065007e00e800102d20dd4014801f18a200b46e28c370072014c02e844d05422d3c492405d926e2d3c55d4039800205a401c80db04aa217421f88548073111c22082a1169e24b2016c2311cd9007e0b48fc31f7607ac83782fd003d00a600e80291f7634fa014c01d000205a40348375005a41bc01484e104a100a60ca8028805b35240008169005a14b4034801d06ea371461b826b1c66065417e86d0805b00040b48c5480530bfc625401f986a312a00ec00102d201a4628801d00a6007c4f0844d13a5007e1188004803b00040b480388003352421c8375010200040148009003a017402d8095005a36b47ef816b05f603a41a18107003e125c6ec80a702522e445fe8cd300623342016c01d012a016402e8d490002020421c8375066e3bbc04282fb12ce017c0168ec50841017e29b8b3101f500b6040801d00b20254034802900020cdc04282fb12ce0dd4111805d1dde02dc04e805b02760e4c2108b11019a0acc02f8c43186e06d45c280910ad6173c01682a480bf144c61b8b4318a6313c5f580a5170900766a48069022a0004040843906ea017c19b83d103961c4c1af8967063605ac17d8c5f010a14b47c3812b003a05d409f405f80d204540148009000202041ba8dad02d60bec074816f021a03a4023ceed051100a62848d49087200a40f38f8480530dd40008537010236b47df816b05f602547098c4a800302046a4843906ea14c400081e71c263e146d680de800334fc09180691a9204541648ead0a62020409d843906ea011c099805f00b202c405e80cd01ba021415982fb0446259c59880010a1e09fc1598007169600a45c58bf3014a31fa014cc8f19362e7c68f81ef0051017e6a4853100d204541ba843901020b2469f8ead008e04cc2998dc502760dd402f815905f61c844b390071d060cf411e806506d2000202fcc5f02d6025c02f86f6808f00247748f49020e05340a78b81008e3bb428c87b1076a04ec6d6816b04c2091a023c0b920ae05ac1b78007008e33e206fc16b05f6317a040c069021e045202fc05f010901b62e3876105b205fa023c43f008d01a6034808104e6037c08488cd02320ab42e08b17031e41dc08b806d1cf2092c073418f96562c0c23e85f50c5e359a08cc08101be01a408488cd1512046416c8d430bba165c5958b170882039c333410980d202041ba810905ea106404081690846063617e85048213020403482ad0b82067c33340df80d2020441780af1096066417384471a8e19f42e581b681ab12cc3f5408180d209cc02b80d508b2212c04084350ff50356139904100ae34d403483af10961fec10b882280d309cc1ba80691a6a015c05780d520de410406f8255011a07041d740dfa016259c1af837520de0b2c7db818e81ab09cc034805708b2094c04080d50ffe0c143f740d589ba094c057811d0cfe19ec2fe8d4d21063e0c3f8408186ea042409382c7083a14c4038406986ea05a4034808101aa41bc17f8c351d86316c06f84d9031a1a642598951085a1194178898a831b0a9c12991070799037e06f869914fa10b452b40dfa152266206ac08102d209cc1658c0b01aa098c17f8c37037e312a06ac4e904e60204165806902d20dd421c80df200e42d429b80d501c22d1c0e585070ed503568108273059614dc0b4827b1ffe063428581930e8502060b48375010238cc06a853301bf)))) (q (q (ReplayFast.packedGroup 6 0x19e4f78a5700ce04f452784fb027d04f652b8067027a269c27f813f85c23e3c529413d827a295c03383cd029a04fc727848714a612ec11a90e512de0a9c0cb824d09d2076c8398ea90485053652b83cd11ea43cc33d854d00ce293418a87f0827f0b8452b413d948e295c03387f114a629342218d9d085e11a209cc26d202904be2848f71025e3d1c1f283e7017602cc1ea80ad1faa3dfc1d8871b0e3a01d400f8a91085e0c82097c1e71ee104ae10282b08253146c729400180020b5a090c0010931046e000832a82330004493411580020fc2089c00107b10446000820a807b000401e40b5800202d2087c001178104260009052820f000442140f1800203c207dc001059d03e60008a2881d3000456a40e7800222a2071c001110903860008b2881bf00043fe40dd8002211206dc001101d0366000884881af00044f440d580022cb2069c001119d032e000884c817b000452240b18002231a053c0011195029600089a08147000458940a180022c6204fc0011515026e0008b1481330004520409580022b92048c0011339023e0008ae8811b0004562408b80022cd2044c001128902160008a8681030004597407f800221c203dc001087501d60008a9480df000456040698002227a033c00114a9018e00088dc80bf0004495405d8002216a027c0011181011e000883e80770004580403980020b3201bc0010a8d00ce531843d14e500a63988445088e286a010c00105a1007e400807d1035007600081208033000404f40159fee00740438019002e005200ec001084600748208169003e02bc010847a803f108c00e904103ca0b041698e2902d2007c01083d51a7e0a0c5a480371756038c63380251ca20a141408c7506d200ec1a78bf1185e311c1fc81b11ced008669f8bbc803f41047fb801f1a7e112a00fc0010042007c55c8d57126900865d78b48803f351c33d854d1a5218a4480401d9fee00741808f3c803b002469f8001003a1164203801f0c5219c433486411a624114183401f80421eb43db87b306661ea200ec01f00420074014890f087e2462014c4430071008615088fb11aa241447582f312150076010801d12322de4256402180020eec22e862d0a9a42e449581a31289007e00080211ad204f400f801d01b2068c4c740218052008474e899b027a18242da9022804300045628a0f004225e2014c01d1436260c010c2dd1b45007e35484ac803b00044c08ae91ad2245a007c0010a8e0222000c01d0052015c02e804f0052007c01084d9008e003c00082a107c210b401982010886058447b404f803a00a402b801f00421364023800f000208ec21183e114a2017c08b804f0886296c3638a1080bf0074014805714a2003c000804704760f84150801f078e108c85382c9004213640278443092e04e4563822115a20c7c66d404f82c2061c75040298042003c023801f07360f140144033846e296a010c01f00420b6c0278047001e000456984431b2a1a042a88063054100862e08047009e007402b801f000201744fd8a6114a600cc17084e50041013e417800f803e003c02784e500be019c03487b501ae1fea034c06700be013c0078047003e35bc34085510cf635340318a53120e3ca45054067803e013c00e806700ae35bc34085510476017c00780470146018c5294067809e003c023801f00ce1f6c85388230be62032033c01f001e017c3fd82db01a9017e00f800f008e10fc000805f0fd601740cf808e809f003c00e80011036015c027805d14c1013e023801f0002003c00e881b00ae10fc16d80a31a8e08ec33d89151a9a3ca450b400f80ce01bc007801f008e10fc6ce86810aa2000402780332102291a027c01d009e01ba033c00f003e011c21f8d9d0d02154400e8001077e019c03481ab0fe20b1c60a838b08461c0c0d940698002007c023843f1b3a1a042a88067077e19fc2fe80a1001e007402b845f08ba1014211801b047631cc16288f480cf018c03e400f803e011c21f8d9d0cfe17f40078069077e0282007c01f008e10fc000806900ea06ac03d8067074608b4211823b001d01ee000807500fa007c0d5804700d20b6c21f8d9d0cf6353433f85fd214e023c13786cb1f8e12941bd8705101501d6034801f05b6011c21f8d9d0d02154400e800100ae115c262806300ce429c0d64069803e0b6c023843f003a00040348067087201bc02b84c504760a64046406f8002022c400406997ea115c400406789b2006c0d9842d07820582031c42d19e9017e00e804f80ba015a00fc01f008f002400e401f803e0004408807d1095007e000805f078e0aac626805f00020aac1e3801f1e920594031804f00ce007402b80b30eda011a027cee9003a015c76e804f21d20434144406789a200041e3801d1cc21da4210814f02d63342031c15321762d8c6718ca1022610f4496825521dd0186287828a80bf017c00f800105560aec1e381f318e1017e000801f003a015c16483cf1dd21c240318e91058a017c24b833f00ce2a5c00d82a100c210f420281551739019e15d807b05560bba031c9231232018c485405f9d220aec08b814f00c2017c491891900c724b41dd843d0bc1018654b801b14ae0a84507843d080a33c202fc07b1676059c2c686051336286c16a8a6280bb043c00e4039887a24b200fcc73003a015c21c80670a5e) (q (ReplayFast.packedGroup 6 0x12414280370a320054029810d029e01cc0288d7320cd014e07d803700122edc00c8133022a38dc30b40499d760124097803718f50126060812f0eaa00dc02980490005014e0048127022e10bc216811100ce1b1c046404f80ea0422024ce2d01b9011e12083bf000e089438c81210262260a022ca5b01d228440a38ad6803b03740014005801600dc00e8047009e0be422c807100a601143f7800500920312022c053003a00dc023804f05f201140384053803a032c08e867f0bfa011c02782f908b2094c26e811901b613c41e080ae809f0554023c0af008e0c644194047815e000c2208169010101160c280c50009003600683db180e0fdc684403b85ce0b7c05e403980060044016ce2d1ae20372015c0fd03f60d3c1fc8e7c802310840b480370022387449d80028023000c49d802b1ca2000c008878503a100ae1ba80770792000c30680f5028100a602c80cd016602b405c809d00b605a409d80fb016a0ad40d2816b006e1dda010c0b50085007e00f87550a31007e738815700aa1d546158784801f0bec60e90988003000c007801f006e008403e8000804301f4153401f80060be409f400f855a04fa006c32f1826303c1ed4003801600dc006800f003e21cc76a866f0b86221c00180f1115d000e006801f001e21cc4438ed50cde170c27f81391d5605ec33885fd0c761a9c25d83d5004206640688003118605f426b88c9025212241fa8f0100520c4c277806f04b200aa014c00d027a014a001c003090e232445086af00a500860078020803f014c00684bb001e007c27f88651fca054433d401f801a014c26c84bb21aa0e943348d311fca21ea00cc0370031003e0078199022600dc023401585fa01b46f1400f801e005444580530846003444986970015005600a82c3018100560068423007618a4339858f00a6066400f88b50052109c4578015009e2282014c03b005a0dd400684230c5219cc2c7819900ba228200fc00d084618a4339858f00a6066400f802d087e0dd4210804f0541007e3348d311b7e38bc440400f801a0ab400f800f00d209c416a80631af2045c85185e5007205a46b2800b1a7e1d243bf401f801e007c01d800d0052133c71b818b03320c74034903d1142011485c4069801a21dc263800f055a01b44438d97110100a60348105001a383c3348d31110e362c17481171a7e00a40294069855a0b5406f400f801a007c01d800f09ea0ab40368fc71e3219a4294806382260662022c6691a7a371c24d84370cea154c3348d3d0ce2181416a8dc7039a12941c780791b7a086a007c00d09fe13ec44388c310e6133c71b8e4f001622840cc831d090e232485c8437008a19c4431860503b612dc007401f801a074c0298063110e371c2ef86750c520c5400f4063801a014c16d806309ea3c6433483150331018e00686b71b92220202ec3511675013e08b8b3a801b002c06980e305c2360c33f85fd001a013c05883f500d20f04029400d81c6002c006805d023e034a007d00701cd0036006868500fe038c14e80d305c2002c7008d82801b038c06982e101bd0006045800d001e0254000400f81160034052800f00c500367fa800c801f02540f6800e812b0034045800b1fea11640048131006e05cc46c408b801a030416180010586003c00582d308b20f5c785401b8036043a03ec223028900ee03e805c802304ec07b400b806e002c09d8011055a17046d2400b812a004409382ad0b82022c820800b1c5e19ec2a6803b001234b440680571dfa29446e740958116004401d82ad0b82014c46681531c5d004600882eb01bd024601b8de28023022c01d801d001210bc00885c1151238bc33d854d21d5004601d842f01160e443be8781162e06e477e82d50cd219cc33a8d3d0aa2154c71f83090616045c0088d3f087a2b9a037c35306b21302008c1b50d86116c0088357015203ac2e9806e8117289c01d866701160ab479385c11416285c5be8a30811700ec4fd8a4305b60074004842f087e08ca005c0011fee002a042c3d500f501be0da831103a607542d4403b813201bc01d80a7010a015c06c4085824e29447f1800e80df00ec053809b010a022c17680e1087e01bc04a8d3f06ea045c0af8091012e13a41d980ed010300dc63e406f80de41d433f860f0ca6020201dc08b0136113409d80c9094e187c01d40c981ae026c072811b0b32045c06440e58136113407240d78136035c73c844d0b96129a01dc0a70cce00ec04d826701c1039604280e501b1055679f801c80eb0f041df807482a315340a841538cf61534696889c82a33bf40b6414d887a286a016c02d0db9039e45380e71146014c0cc842f0d2e22aa0a3c42f072103c6742819881bf00dc38a40dd828e317a064c015083501f603e8052818300dc002407d90ba06840cc8855087e150433d854d2172214a023c16918f5006e21684290035007e0788810803b00dc00c80df003e032c16d83af015e10fc6a3867f0bfa007406e80d900fa121c2448e4f008d01f635780da803f02bc0a684bb027e037c060825d08b2076c03e80c9023a10ac33d854d1c1e20242678e4f200e121c15c801e80fb204403e837508ea210409e8846829b1fac06f884b0d8a203209fc0370039037e05787ff0ff61fc41d780df08561a5a010c0210009031616180c4827b12243578d870cd5) (ReplayFast.packedGroup 5 0x3040068e8b00c100360038057001204ec00180c1006e34fc287828b0f6208440008ef9008e31c2003c0110007030400a8037000e000c0b48e2d170d001e01b80070182015c004800d001e004c4478edf06d6020c05b82c300ca0082009c14f1e72144476d8100801f0034003801307da003a009c037001a2edc004400f801a00dc003814b00a20cdc00d8be31a3630446908ba10062345a006c07b0182003420880131f721d5409380fb1eee2d041e38f8502c6016c559800f03b62c4483d4013801a10441f184130eaa0f540048057006e001c060812701f6006400e80650026318c6388c4903120d4c1e18bf317760104618401d824e03ec20b8123024a1d5402b801d156605641068dad017e080c11f821302f2012a00ecc5f02c6024c0b54019829e14440148e12801b00dc00380c107de199400c8009024e04cc0a58051001a1c6c1d880448033072c39283c7066e03345b9800f02c500560608015006e006404f801d0076049c001401d856e049c6f14019802a035405e80a1006e001c08b80c1055a00f4804823901f6177469e80a50aa2165c2f181db02920c24001829b016a007c00c8c5f004e3d240d24019807e0ddc0a7815917e6247c63e804307ee08fc21e8423096a023c23083b91f7d005601b80190976030477e86750aa619cc2c786691a7a10bc0038117026e04d4012801d0276015c1398127004603ec169814f0e422acc0ac819d0612404c0268bf3006a2e2c57e8c7d049a095c14d80ff082e030c28180151c5603bc23a8d590ad6402453f8d390ab6123c63f40238182006401b801d09763bf43348d3d000e049c07d8023005a0132011c0c101f6015c09d84bb1dfa19cc2c78117085e04dc03c800702960144774802f02560ad4011828a805f00dc25d8efd0cea154c0b58edd033a0c2412c829b03761dda016c127022e317c63e816b002a025c82a900b20fa1d5400f807b005e0fba00ac01520120534515401d800605a4016401981820024232812d1c5a024200ad0c70065001e0608015056e00dc7a380071fea015c4a0801c800f03046ad8049002a00dc28c8f47056e006401c842f000e049c00182e71bc500e60608d5b0092005401b85191e8e0adc004846502d2050c0e48054803303046ad8049002a00dc28c8f47056e033c00c800902d200e200cc03700323c1c003805300be03e40518255045d014e08b840f0cf6162c09a4007811202f40508255004e001c0de8d39217631a200cc1170ce6163c09a4015809203046ad801904e60a1407d81ed002a00dc559816b1e8e14646798cc1191a040c0d38027193205c40c04015818203ec0ed8d5b0032))) (q (ReplayFast.packedGroup 3 0xf840278697045100467708176801f000c69f400d801a001c0008037000601ec69f83e5078e04ca006c007000200dc7a3800302ba02ac1ca4001801a000401b80031bf900060068003006e000479c8fb90a1a1ba2000c037001a001c02b800300020aa4874816f0176143c3744001800e015c1458519038a00040c58ee909210006003813b0002030479f80fa801b001c02b813b0006030400680b320860042006c00700ae003403580070276000c06082111d1600040ad810b01e6005c043400d801a3d8c1f7807b001d0046145821100023884083400f800600dc387400d8182003401b85190c321efa006c00700ae) (q (ReplayFast.packedGroup 1 0x2c00080030835000600380570182003401b8001050204bc28c810d1e8e0024001800f1dd60044009813b1a0a30346138d13018e021401540138846) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21455 : (runProg 6 (evenMask 217) (s21455,get4 s21455 0) p21455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21455 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4838 u78 78) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,(R (R Z5443 u91 91) u102 102),Z1107,Z1107⟩,⟨(R Z2215 u59 59),(R (R Z7256 u30 30) u64 64),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3672⟩,⟨⟨Z251,(R (R Z4961 u91 91) u115 115),Z251,Z251⟩,⟨Z1326,(R (R Z5577 u115 115) u120 120),Z1326,Z1326⟩,⟨(R Z2634 u59 59),(R Z7502 u30 30),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3885⟩,⟨⟨(R u4 Z561 4),(R (R Z5131 u102 102) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5784 u120 120),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u57 Z2954 57),Z7819,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4324 u91 91) u102 102)⟩,⟨⟨Z885,Z5266,Z885,Z885⟩,⟨Z1937,(R Z6916 u64 64),Z1937,Z1937⟩,Z3428,(R (R Z4719 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4861 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,(R (R Z5472 u91 91) u127 127),Z1128,Z1128⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R Z7359 u30 30) u111 111),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,Z3725⟩,⟨⟨(R u4 Z340 4),(R (R Z5001 u102 102) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1400 32),(R (R Z5668 u102 102) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u53 Z2729 53),(R Z7646 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4062 u91 91)⟩,⟨⟨Z637,(R Z5153 u120 120),Z637,Z637⟩,⟨Z1734,(R (R Z5842 u112 112) u127 127),Z1734,Z1734⟩,⟨Z3158,(R (R Z7850 u64 64) u111 111),Z3158,Z3158⟩,(R Z4418 u127 127)⟩,⟨⟨Z940,(R Z5312 u127 127),Z940,Z940⟩,⟨Z2002,(R Z7033 u64 64),Z2002,Z2002⟩,Z3493,(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4893 u78 78) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,(R (R Z5504 u91 91) u120 120),Z1176,Z1176⟩,⟨Z2408,(R (R Z7433 u16 16) u64 64),Z2408,Z2408⟩,Z3789⟩,⟨⟨Z387,Z5045,Z387,Z387⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5703 u102 102) u120 120),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u53 Z2758 53),(R Z7704 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4182⟩,⟨⟨Z720,(R Z5188 u120 120),Z720,Z720⟩,⟨(R Z1814 u115 115),(R Z6781 u16 16),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R (R Z3234 u59 59) u64 64),(R Z4540 u120 120)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5362 u102 102) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,Z7093,Z2044,Z2044⟩,Z3564,(R Z4774 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4930 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1229 u96 96),(R Z5538 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7462 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3854⟩,⟨⟨(R Z492 u78 78),(R Z5076 u102 102),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1560 32),(R (R Z5737 u112 112) u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2818 53),(R Z7754 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4258⟩,⟨⟨(R Z755 u111 111),Z5225,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1853 68),(R Z6840 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3359,(R (R Z4654 u112 112) u115 115)⟩,⟨⟨(R u117 Z1059 117),(R (R Z5402 u112 112) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2159,Z7168,Z2159,Z2159⟩,Z3613,(R (R Z4799 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4843 u78 78) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1115,(R (R Z5448 u91 91) u102 102),Z1115,Z1115⟩,⟨Z2249,Z7279,Z2249,Z2249⟩,Z3679⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4968,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z5583 u120 120) u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2667,Z7514,Z2667,Z2667⟩,(R (R Z3991 u78 78) u91 91)⟩,⟨⟨(R u68 Z580 68),(R Z5136 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R (R Z5798 u107 107) u112 112) u120 120),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u124 (R u123 Z3084 123) 124),(R Z7826 u64 64),(R u124 (R u123 Z3084 123) 124),(R u124 (R u123 Z3084 123) 124)⟩,(R (R Z4342 u91 91) u112 112)⟩,⟨⟨Z901,(R Z5276 u127 127),Z901,Z901⟩,⟨Z1946,(R (R Z6943 u16 16) u111 111),Z1946,Z1946⟩,Z3446,(R Z4735 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4869 u78 78) u107 107) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R (R Z5479 u91 91) u107 107),Z1137,Z1137⟩,⟨Z2361,(R Z7397 u64 64),Z2361,Z2361⟩,Z3756⟩,⟨⟨(R u4 Z353 4),Z5010,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u124 Z1436 124),(R (R Z5674 u102 102) u107 107),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u117 Z2737 117),Z7655,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4122⟩,⟨⟨(R u109 Z645 109),(R (R Z5161 u107 107) u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1761 u102 102),(R (R Z5848 u112 112) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4498 u102 102) u120 120)⟩,⟨⟨Z970,Z5329,Z970,Z970⟩,⟨Z2009,(R Z7053 u16 16),Z2009,Z2009⟩,Z3505,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4899 u78 78) u120 120),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1180,(R Z5522 u102 102),Z1180,Z1180⟩,⟨Z2418,(R (R Z7443 u16 16) u64 64),Z2418,Z2418⟩,Z3823⟩,⟨⟨(R u65 Z415 65),(R (R Z5050 u115 115) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1544,(R Z5710 u112 112),Z1544,Z1544⟩,⟨(R u53 Z2762 53),(R Z7729 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4196 u91 91)⟩,⟨⟨(R Z728 u16 16),(R Z5201 u112 112),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1818,(R (R Z6790 u16 16) u111 111),Z1818,Z1818⟩,Z3317,(R Z4562 u112 112)⟩,⟨⟨(R u68 Z1015 68),Z5371,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7127 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3574,(R (R Z4779 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4940 u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5547 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2560,(R (R Z7473 u16 16) u64 64),Z2560,Z2560⟩,Z3873⟩,⟨⟨Z514,(R Z5087 u127 127),Z514,Z514⟩,⟨Z1564,(R Z5752 u127 127),Z1564,Z1564⟩,⟨(R u117 Z2848 117),(R (R Z7765 u30 30) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4274⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5231 u120 120),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1860 68),Z6850,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3384,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u117 Z1067 117),(R Z5413 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2180,(R Z7191 u16 16),Z2180,Z2180⟩,Z3617,(R (R (R Z4808 u78 78) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4848 u78 78) u102 102) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R (R Z5455 u91 91) u107 107),Z1119,Z1119⟩,⟨(R u124 Z2282 124),(R Z7289 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3686⟩,⟨⟨Z306,(R Z4975 u120 120),Z306,Z306⟩,⟨Z1347,(R (R Z5656 u102 102) u112 112),Z1347,Z1347⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z7563 u64 64),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,(R Z4007 u78 78)⟩,⟨⟨(R u68 Z587 68),(R Z5141 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5807 u107 107) u115 115) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 (R u123 Z3088 123) 124),(R Z7834 u111 111),(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩,(R Z4362 u91 91)⟩,⟨⟨Z914,(R (R Z5284 u107 107) u127 127),Z914,Z914⟩,⟨Z1950,(R Z6992 u30 30),Z1950,Z1950⟩,Z3458,(R Z4740 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4874 u78 78) u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1157,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1157,Z1157⟩,⟨Z2365,(R (R Z7410 u16 16) u64 64),Z2365,Z2365⟩,Z3761⟩,⟨⟨(R u68 Z367 68),(R (R Z5022 u107 107) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1470 u30 30),(R (R (R Z5679 u102 102) u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u117 Z2745 117),(R Z7666 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4141 u102 102)⟩,⟨⟨Z661,(R (R Z5173 u112 112) u115 115),Z661,Z661⟩,⟨Z1770,(R (R (R Z5865 u115 115) u120 120) u127 127),Z1770,Z1770⟩,Z3200,(R (R Z4512 u102 102) u127 127)⟩,⟨⟨(R u4 Z984 4),(R Z5339 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2025 u111 111),(R Z7073 u16 16),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3531,(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4907,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1186,(R (R Z5527 u102 102) u115 115),Z1186,Z1186⟩,⟨Z2455,(R (R (R Z7450 u16 16) u30 30) u111 111),Z2455,Z2455⟩,Z3829⟩,⟨⟨Z452,Z5057,Z452,Z452⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5719 u107 107),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u117 Z2788 117),(R Z7735 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4218 u107 107)⟩,⟨⟨Z736,(R (R Z5210 u91 91) u102 102),Z736,Z736⟩,⟨(R u4 Z1828 4),(R Z6819 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3337,(R Z4575 u120 120)⟩,⟨⟨(R u53 Z1030 53),(R Z5381 u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z7139,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,Z3585,(R (R Z4787 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4950,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R (R Z5555 u107 107) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2585,(R (R Z7478 u16 16) u64 64),Z2585,Z2585⟩,Z3877⟩,⟨⟨(R Z540 u91 91),(R Z5096 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1569,(R Z5768 u112 112),Z1569,Z1569⟩,⟨(R Z2883 u64 64),(R Z7788 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4294 u115 115)⟩,⟨⟨(R u1 Z814 1),(R Z5248 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),Z6859,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3412,(R Z4690 u127 127)⟩,⟨⟨(R Z1097 u30 30),(R Z5421 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2187 u105 105) u122 122),(R (R Z7199 u16 16) u111 111),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3629,(R (R Z4814 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4854 u78 78) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R Z5462 u91 91),Z1124,Z1124⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z7303 u16 16),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,Z3710⟩,⟨⟨Z328,(R (R Z4993 u102 102) u107 107),Z328,Z328⟩,⟨(R Z1364 u59 59),(R (R Z5663 u102 102) u107 107),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u53 Z2724 53),(R Z7604 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4034 u78 78) u120 120)⟩,⟨⟨Z602,(R Z5147 u127 127),Z602,Z602⟩,⟨(R u65 Z1692 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R (R Z7841 u64 64) u111 111),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩,(R Z4394 u112 112)⟩,⟨⟨Z926,(R (R Z5297 u112 112) u127 127),Z926,Z926⟩,⟨Z1986,(R Z7021 u64 64),Z1986,Z1986⟩,Z3467,(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1164,(R Z5497 u91 91),Z1164,Z1164⟩,⟨(R u109 Z2380 109),(R Z7425 u16 16),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3778⟩,⟨⟨(R u68 Z377 68),(R (R Z5037 u112 112) u115 115),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5691 u102 102) u112 112),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u53 Z2754 53),(R Z7684 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4154 u107 107)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5179 u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1782,(R Z6733 u16 16),Z1782,Z1782⟩,(R (R Z3207 u122 122) u125 125),(R Z4526 u112 112)⟩,⟨⟨(R u4 Z990 4),(R (R Z5356 u102 102) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R (R Z7079 u16 16) u111 111),Z2030,Z2030⟩,Z3540,(R Z4768 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4917 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1202 32),Z5532,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2475 u64 64),(R Z7456 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3833⟩,⟨⟨Z464,(R Z5064 u107 107),Z464,Z464⟩,⟨(R u32 Z1556 32),(R Z5732 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u53 Z2808 53),(R (R Z7740 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4238 u120 120)⟩,⟨⟨Z745,(R Z5216 u91 91),Z745,Z745⟩,⟨(R u4 Z1837 4),Z6831,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3352,(R Z4614 u107 107)⟩,⟨⟨(R u53 Z1043 53),(R (R Z5389 u107 107) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2145,Z7148,Z2145,Z2145⟩,Z3593,(R (R Z4794 u78 78) u115 115)⟩⟩,⟨⟨⟨Z228,(R Z4955 u91 91),Z228,Z228⟩,⟨(R Z1309 u30 30),(R (R Z5568 u112 112) u120 120),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2608 u113 113) u122 122),(R (R Z7483 u16 16) u111 111),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3881⟩,⟨⟨(R u4 Z548 4),(R Z5108 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1593,(R (R Z5773 u112 112) u127 127),Z1593,Z1593⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R Z7795 u64 64) u111 111),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R Z4314 u91 91)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5257 u102 102) u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6880 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z3422,(R (R Z4706 u115 115) u127 127)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5426 u91 91) u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z7237 u64 64),Z2198,Z2198⟩,Z3644,(R (R Z4821 u78 78) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4839 u78 78) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1110,(R (R Z5444 u91 91) u102 102),Z1110,Z1110⟩,⟨Z2242,(R Z7264 u64 64),Z2242,Z2242⟩,Z3674⟩,⟨⟨(R Z275 u78 78),(R (R Z4962 u91 91) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1328,(R Z5579 u115 115),Z1328,Z1328⟩,⟨(R Z2635 u59 59),Z7504,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3886⟩,⟨⟨(R u4 Z566 4),(R Z5132 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1611 32),(R (R Z5785 u120 120) u127 127),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 Z2955 57),(R Z7820 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4326 u91 91)⟩,⟨⟨Z887,(R Z5267 u127 127),Z887,Z887⟩,⟨Z1939,(R Z6917 u16 16),Z1939,Z1939⟩,Z3430,(R (R Z4720 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4864 u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R (R Z5474 u91 91) u107 107) u112 112),Z1129,Z1129⟩,⟨Z2348,(R (R Z7361 u30 30) u64 64),Z2348,Z2348⟩,Z3726⟩,⟨⟨(R u4 Z341 4),(R Z5003 u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1406 32),(R Z5670 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u53 Z2732 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4094 u112 112)⟩,⟨⟨(R u109 Z638 109),(R Z5156 u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1736,(R (R (R Z5843 u112 112) u115 115) u120 120),Z1736,Z1736⟩,⟨(R Z3179 u64 64),(R Z7851 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4472 u102 102)⟩,⟨⟨(R Z966 u115 115),(R (R Z5320 u91 91) u112 112),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2003,(R (R Z7035 u64 64) u111 111),Z2003,Z2003⟩,Z3498,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1177,Z1177⟩,⟨Z2409,(R (R Z7434 u16 16) u30 30),Z2409,Z2409⟩,Z3801⟩,⟨⟨(R u1 Z389 1),(R Z5046 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1531,(R (R (R Z5704 u102 102) u120 120) u127 127),Z1531,Z1531⟩,⟨(R u53 Z2759 53),Z7708,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4186 u127 127)⟩,⟨⟨Z722,(R (R Z5189 u120 120) u127 127),Z722,Z722⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z6783 u16 16) u30 30),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R Z3235 u64 64),(R Z4550 u127 127)⟩,⟨⟨(R u68 Z1010 68),(R Z5364 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2050,Z7109,Z2050,Z2050⟩,Z3566,(R (R Z4775 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4936 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5541 u127 127),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7467 u16 16) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3861⟩,⟨⟨Z493,Z5077,Z493,Z493⟩,⟨(R u32 Z1561 32),(R Z5742 u127 127),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u53 Z2819 53),(R (R Z7756 u30 30) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4265 u102 102)⟩,⟨⟨(R Z756 u111 111),(R Z5226 u107 107),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1854 68),(R Z6842 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3373,(R (R Z4657 u112 112) u120 120)⟩,⟨⟨(R u117 Z1062 117),(R Z5407 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2173,(R Z7169 u64 64),Z2173,Z2173⟩,Z3614,(R (R (R Z4804 u78 78) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4844 u78 78) u102 102) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R (R (R Z5450 u91 91) u102 102) u120 120),Z1116,Z1116⟩,⟨Z2264,(R Z7280 u111 111),Z2264,Z2264⟩,Z3682⟩,⟨⟨Z281,(R Z4970 u107 107),Z281,Z281⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5586 u127 127),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2669,(R (R Z7530 u30 30) u64 64),Z2669,Z2669⟩,(R Z3994 u78 78)⟩,⟨⟨(R u68 Z581 68),(R (R Z5137 u102 102) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5800 u107 107) u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u124 (R u123 Z3085 123) 124),(R Z7829 u64 64),(R u124 (R u123 Z3085 123) 124),(R u124 (R u123 Z3085 123) 124)⟩,(R Z4346 u91 91)⟩,⟨⟨Z908,(R (R Z5278 u107 107) u112 112),Z908,Z908⟩,⟨Z1947,(R (R Z6945 u16 16) u64 64),Z1947,Z1947⟩,Z3452,(R (R Z4736 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4870 u78 78) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1146,Z1146⟩,⟨Z2362,(R (R Z7401 u16 16) u30 30),Z2362,Z2362⟩,Z3758⟩,⟨⟨(R u68 Z361 68),(R Z5011 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5675 u102 102) u107 107) u115 115),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u117 Z2740 117),(R Z7657 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4126⟩,⟨⟨(R Z646 u78 78),(R Z5163 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1763 u102 102),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z3183 u30 30),(R (R Z4500 u102 102) u120 120)⟩,⟨⟨(R u4 Z973 4),(R Z5331 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2010,(R Z7068 u16 16),Z2010,Z2010⟩,Z3527,(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1181,(R (R Z5523 u102 102) u107 107),Z1181,Z1181⟩,⟨Z2419,(R (R Z7444 u16 16) u30 30),Z2419,Z2419⟩,Z3826⟩,⟨⟨(R u65 Z418 65),(R Z5052 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5713 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2763 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4198⟩,⟨⟨Z732,(R Z5204 u120 120),Z732,Z732⟩,⟨(R u4 Z1822 4),(R (R Z6792 u16 16) u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3325,Z4566⟩,⟨⟨(R u68 Z1016 68),(R Z5372 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7131 u30 30),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3575,(R (R Z4780 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4941,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5550 u127 127),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2576,(R Z7474 u16 16),Z2576,Z2576⟩,Z3874⟩,⟨⟨Z515,(R (R Z5090 u91 91) u102 102),Z515,Z515⟩,⟨Z1565,(R (R Z5754 u107 107) u112 112),Z1565,Z1565⟩,⟨Z2878,(R (R (R Z7767 u30 30) u64 64) u111 111),Z2878,Z2878⟩,(R Z4278 u107 107)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z5233,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1862 68),Z6851,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3385,(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5414 u120 120) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z7192 u16 16) u30 30),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3618,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4850 u78 78) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1120,(R (R Z5457 u91 91) u112 112),Z1120,Z1120⟩,⟨(R u124 Z2284 124),(R (R Z7291 u64 64) u111 111),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3689⟩,⟨⟨Z315,(R Z4978 u127 127),Z315,Z315⟩,⟨Z1349,(R (R Z5659 u102 102) u120 120),Z1349,Z1349⟩,⟨(R u53 Z2721 53),(R Z7577 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4010 u78 78)⟩,⟨⟨(R u68 Z589 68),Z5142,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1668 1),(R (R Z5809 u107 107) u115 115),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u124 Z3096 124),(R Z7836 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z915,(R Z5292 u112 112),Z915,Z915⟩,⟨Z1977,(R (R Z6998 u30 30) u111 111),Z1977,Z1977⟩,Z3462,(R Z4741 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,(R (R Z5492 u91 91) u112 112),Z1158,Z1158⟩,⟨Z2366,(R (R Z7413 u16 16) u30 30),Z2366,Z2366⟩,Z3762⟩,⟨⟨(R u68 Z371 68),(R (R Z5025 u107 107) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1471 u30 30),(R (R Z5687 u102 102) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u117 Z2751 117),(R Z7672 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4142 u102 102)⟩,⟨⟨Z670,(R (R Z5174 u112 112) u120 120),Z670,Z670⟩,⟨Z1773,(R (R Z5868 u115 115) u127 127),Z1773,Z1773⟩,Z3204,(R Z4518 u107 107)⟩,⟨⟨(R u4 Z986 4),(R Z5352 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2027 u111 111),(R Z7074 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3533,(R (R Z4763 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4909 u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1191 32),(R (R Z5528 u102 102) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2456,(R (R Z7451 u16 16) u30 30),Z2456,Z2456⟩,Z3830⟩,⟨⟨Z456,Z5059,Z456,Z456⟩,⟨Z1553,(R (R Z5721 u107 107) u120 120),Z1553,Z1553⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7736 u30 30),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,(R Z4220 u107 107)⟩,⟨⟨Z737,(R Z5212 u91 91),Z737,Z737⟩,⟨(R u4 Z1831 4),Z6823,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3339,Z4582⟩,⟨⟨(R u53 Z1032 53),(R (R Z5383 u107 107) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2086 57),Z7140,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3586,(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4951 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R (R Z5558 u107 107) u127 127),Z1288,Z1288⟩,⟨Z2598,(R Z7479 u16 16),Z2598,Z2598⟩,Z3878⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5098 u91 91) u120 120),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1571,(R (R Z5769 u112 112) u115 115),Z1571,Z1571⟩,⟨(R u57 Z2917 57),(R Z7790 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4298 u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R Z5249 u102 102) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1887 53),(R Z6862 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z3413,(R Z4692 u127 127)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5422 u91 91) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2190,(R (R Z7201 u16 16) u64 64),Z2190,Z2190⟩,Z3633,(R Z4815 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4855 u78 78) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R (R Z5463 u91 91) u127 127),Z1125,Z1125⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R Z7304 u16 16) u111 111),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,Z3712⟩,⟨⟨Z329,(R (R Z4995 u102 102) u112 112),Z329,Z329⟩,⟨Z1394,(R (R Z5665 u102 102) u112 112),Z1394,Z1394⟩,⟨(R u53 Z2725 53),(R Z7626 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4042 u78 78)⟩,⟨⟨Z605,(R Z5148 u107 107),Z605,Z605⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5838 u112 112) u115 115),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7845 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4398⟩,⟨⟨Z932,(R (R Z5303 u115 115) u120 120),Z932,Z932⟩,⟨Z1995,(R Z7026 u64 64),Z1995,Z1995⟩,Z3488,(R (R Z4746 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4887 u78 78) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1165,(R (R Z5498 u91 91) u127 127),Z1165,Z1165⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z7429 u16 16),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,Z3780⟩,⟨⟨(R u68 Z378 68),(R (R Z5038 u112 112) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z5692 u102 102) u112 112) u127 127),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u53 Z2755 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4166⟩,⟨⟨Z705,Z5181,Z705,Z705⟩,⟨Z1787,(R Z6754 u30 30),Z1787,Z1787⟩,(R (R Z3209 u122 122) u125 125),(R Z4537 u120 120)⟩,⟨⟨(R u68 Z999 68),(R (R Z5358 u102 102) u115 115),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2032,(R (R Z7081 u16 16) u64 64),Z2032,Z2032⟩,Z3547,(R (R Z4769 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4919,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1205,(R Z5533 u107 107),Z1205,Z1205⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7457 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3835⟩,⟨⟨(R Z487 u78 78),(R Z5066 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1557 32),(R (R Z5733 u112 112) u115 115),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2809 53),(R Z7742 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4246⟩,⟨⟨Z752,(R (R Z5218 u91 91) u120 120),Z752,Z752⟩,⟨(R u4 Z1838 4),Z6833,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3353,(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5398 u112 112) u115 115),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2151,Z7150,Z2151,Z2151⟩,Z3594,(R (R Z4795 u78 78) u120 120)⟩⟩,⟨⟨⟨Z248,(R (R Z4957 u91 91) u107 107),Z248,Z248⟩,⟨(R Z1310 u30 30),(R Z5570 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2610 u113 113) u122 122),(R (R Z7485 u16 16) u64 64),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3882⟩,⟨⟨(R u4 Z554 4),(R Z5127 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5778 u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u57 Z2951 57),(R Z7807 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4321 u91 91) u102 102)⟩,⟨⟨Z864,(R Z5259 u107 107),Z864,Z864⟩,⟨Z1928,(R Z6883 u64 64),Z1928,Z1928⟩,Z3424,(R Z4714 u120 120)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5427 u91 91) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2207,(R Z7247 u64 64),Z2207,Z2207⟩,Z3647,(R (R Z4822 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4840 u78 78) u102 102) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1113,(R (R (R Z5445 u91 91) u102 102) u107 107),Z1113,Z1113⟩,⟨Z2243,(R Z7275 u111 111),Z2243,Z2243⟩,Z3675⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4964 u91 91),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1331,(R (R Z5580 u115 115) u127 127),Z1331,Z1331⟩,⟨(R Z2639 u59 59),Z7508,(R Z2639 u59 59),(R Z2639 u59 59)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u68 Z574 68),(R (R Z5133 u102 102) u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R (R Z5796 u107 107) u112 112),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u57 Z2956 57),(R Z7822 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4330 u91 91)⟩,⟨⟨Z888,(R Z5268 u107 107),Z888,Z888⟩,⟨Z1942,(R (R Z6936 u16 16) u30 30),Z1942,Z1942⟩,Z3441,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4866 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R (R Z5475 u91 91) u107 107),Z1134,Z1134⟩,⟨Z2359,(R Z7369 u64 64),Z2359,Z2359⟩,Z3729⟩,⟨⟨(R u4 Z346 4),(R Z5005 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1418 u60 60),(R (R Z5671 u102 102) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u53 Z2735 53),Z7652,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u109 Z640 109),(R (R Z5158 u107 107) u112 112),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1738,(R (R Z5845 u112 112) u115 115),Z1738,Z1738⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7852 u64 64) u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,(R Z4474 u102 102)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5326 u91 91) u127 127),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z2004,(R Z7038 u16 16),Z2004,Z2004⟩,Z3501,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4896 u78 78) u115 115),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,(R (R Z5508 u91 91) u127 127),Z1178,Z1178⟩,⟨Z2410,(R Z7439 u16 16),Z2410,Z2410⟩,Z3803⟩,⟨⟨(R u1 Z392 1),(R (R Z5047 u115 115) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1533,(R (R Z5707 u102 102) u127 127),Z1533,Z1533⟩,⟨(R u53 Z2760 53),Z7710,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4190⟩,⟨⟨Z723,(R Z5192 u127 127),Z723,Z723⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z6785 u16 16),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R Z3237 u59 59),(R Z4552 u127 127)⟩,⟨⟨(R u68 Z1012 68),(R Z5366 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,(R Z7117 u64 64),Z2052,Z2052⟩,Z3568,(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4937 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1231 u120 120),(R Z5544 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7468 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3866⟩,⟨⟨Z503,(R Z5079 u107 107),Z503,Z503⟩,⟨(R u32 Z1562 32),(R Z5748 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2820 53),(R (R Z7758 u30 30) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4266 u102 102)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5228 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1857 68),(R (R Z6845 u30 30) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3375,(R (R Z4659 u112 112) u120 120)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5408 u115 115) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2175,(R Z7172 u64 64),Z2175,Z2175⟩,Z3615,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4845 u78 78) u102 102) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,(R (R Z5452 u91 91) u102 102),Z1117,Z1117⟩,⟨(R Z2266 u60 60),(R Z7282 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3683⟩,⟨⟨Z302,(R Z4972 u112 112),Z302,Z302⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5653 u102 102),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2672,(R Z7538 u64 64),Z2672,Z2672⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R u68 Z583 68),Z5138,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R (R Z5801 u107 107) u112 112) u127 127),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u124 (R u123 Z3086 123) 124),(R (R Z7831 u64 64) u111 111),(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩,(R (R Z4350 u91 91) u115 115)⟩,⟨⟨Z911,(R (R Z5281 u107 107) u120 120),Z911,Z911⟩,⟨Z1948,(R Z6970 u64 64),Z1948,Z1948⟩,Z3455,(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4871 u78 78) u107 107) u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,(R (R Z5488 u91 91) u112 112),Z1151,Z1151⟩,⟨Z2363,(R Z7407 u16 16),Z2363,Z2363⟩,Z3759⟩,⟨⟨(R u68 Z365 68),(R Z5014 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1447,(R (R (R Z5676 u102 102) u107 107) u120 120),Z1447,Z1447⟩,⟨(R u117 Z2741 117),(R Z7659 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4130 u91 91)⟩,⟨⟨Z657,(R (R Z5164 u107 107) u127 127),Z657,Z657⟩,⟨(R Z1764 u102 102),(R (R Z5852 u112 112) u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z3198,(R Z4506 u102 102)⟩,⟨⟨(R u4 Z976 4),(R Z5333 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,(R Z7070 u16 16),Z2013,Z2013⟩,Z3528,(R (R Z4759 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4903 u78 78) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R (R Z5525 u102 102) u112 112),Z1182,Z1182⟩,⟨Z2420,(R (R Z7447 u16 16) u30 30),Z2420,Z2420⟩,Z3827⟩,⟨⟨(R u65 Z424 65),(R (R Z5053 u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5716 u127 127),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u117 Z2784 117),(R Z7733 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4206 u102 102)⟩,⟨⟨Z733,(R Z5207 u127 127),Z733,Z733⟩,⟨(R u4 Z1825 4),Z6794,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3331,(R Z4573 u120 120)⟩,⟨⟨Z1023,(R Z5375 u112 112),Z1023,Z1023⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z7134 u30 30) u111 111),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,Z3582,(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4945 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R (R Z5552 u107 107) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2581,(R Z7475 u16 16),Z2581,Z2581⟩,Z3875⟩,⟨⟨Z517,(R (R Z5093 u91 91) u107 107),Z517,Z517⟩,⟨Z1566,(R (R Z5757 u107 107) u120 120),Z1566,Z1566⟩,⟨(R Z2880 u64 64),(R (R Z7768 u30 30) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4286 u112 112)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5234 u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1863 68),(R Z6853 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3386,(R Z4678 u120 120)⟩,⟨⟨Z1076,(R Z5417 u127 127),Z1076,Z1076⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z7196 u16 16),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3619,(R (R Z4811 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4852 u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,(R Z5458 u91 91),Z1122,Z1122⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z7295 u16 16),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3707⟩,⟨⟨Z316,(R Z4991 u102 102),Z316,Z316⟩,⟨Z1358,(R Z5661 u102 102),Z1358,Z1358⟩,⟨(R u53 Z2722 53),(R Z7587 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z4029 u78 78) u115 115)⟩,⟨⟨(R u68 Z590 68),(R Z5144 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1680,(R (R Z5812 u107 107) u120 120),Z1680,Z1680⟩,⟨(R u124 Z3097 124),(R Z7837 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4374 u102 102)⟩,⟨⟨Z916,(R (R Z5294 u112 112) u120 120),Z916,Z916⟩,⟨Z1982,(R (R Z7000 u30 30) u64 64),Z1982,Z1982⟩,Z3463,(R (R Z4742 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4883 u78 78) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1162,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1162,Z1162⟩,⟨Z2367,(R (R Z7422 u16 16) u64 64),Z2367,Z2367⟩,Z3763⟩,⟨⟨(R u68 Z372 68),(R (R Z5028 u107 107) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,(R (R (R Z5688 u102 102) u112 112) u115 115),Z1473,Z1473⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7677 u64 64),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,(R Z4143 u102 102)⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5176 u112 112),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1776,(R (R Z5871 u120 120) u127 127),Z1776,Z1776⟩,(R (R Z3205 u122 122) u125 125),(R Z4520 u107 107)⟩,⟨⟨(R u4 Z987 4),(R Z5353 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2028 u111 111),(R Z7077 u16 16),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3534,(R (R Z4764 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4912 u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1197 32),(R Z5530 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2459,(R (R (R Z7452 u16 16) u30 30) u64 64),Z2459,Z2459⟩,Z3831⟩,⟨⟨Z459,(R Z5061 u102 102),Z459,Z459⟩,⟨(R u32 Z1554 32),(R Z5723 u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2806,(R (R Z7738 u30 30) u111 111),Z2806,Z2806⟩,(R Z4226 u112 112)⟩,⟨⟨Z739,(R (R Z5213 u91 91) u107 107),Z739,Z739⟩,⟨(R u4 Z1833 4),Z6825,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3341,(R Z4586 u127 127)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5386 u107 107) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2136,(R Z7142 u111 111),Z2136,Z2136⟩,Z3589,(R (R Z4790 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4952 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1290,(R Z5566 u112 112),Z1290,Z1290⟩,⟨Z2602,(R (R Z7480 u16 16) u111 111),Z2602,Z2602⟩,Z3879⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z5103 u102 102),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1572,(R (R Z5770 u112 112) u120 120),Z1572,Z1572⟩,⟨(R u57 Z2918 57),(R Z7791 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4306⟩,⟨⟨(R u65 Z843 65),(R (R Z5251 u102 102) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6870,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,Z3415,(R (R Z4693 u115 115) u120 120)⟩,⟨⟨Z1099,(R (R Z5424 u91 91) u112 112),Z1099,Z1099⟩,⟨Z2194,(R Z7226 u64 64),Z2194,Z2194⟩,Z3641,(R (R Z4817 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4857 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,(R (R Z5466 u91 91) u112 112),Z1126,Z1126⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7306 u16 16) u64 64),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3715⟩,⟨⟨Z334,(R (R Z4998 u102 102) u120 120),Z334,Z334⟩,⟨(R u32 Z1395 32),(R Z5666 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u53 Z2726 53),(R Z7642 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z607,(R Z5150 u112 112),Z607,Z607⟩,⟨Z1712,(R (R Z5839 u112 112) u120 120),Z1712,Z1712⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7847 u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4406 u120 120)⟩,⟨⟨Z935,(R Z5308 u120 120),Z935,Z935⟩,⟨Z1998,(R Z7028 u111 111),Z1998,Z1998⟩,Z3489,(R (R Z4747 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1166,(R (R (R Z5499 u91 91) u115 115) u120 120),Z1166,Z1166⟩,⟨Z2406,(R Z7430 u16 16),Z2406,Z2406⟩,Z3782⟩,⟨⟨(R u68 Z379 68),(R Z5040 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1497 u125 125),(R (R (R Z5698 u102 102) u115 115) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u53 Z2756 53),(R Z7687 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4170 u115 115)⟩,⟨⟨Z716,(R Z5182 u127 127),Z716,Z716⟩,⟨Z1792,(R Z6764 u16 16),Z1792,Z1792⟩,(R (R Z3232 u59 59) u64 64),(R Z4538 u120 120)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5359 u102 102) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2033,Z7083,Z2033,Z2033⟩,Z3550,(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4920 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1209,(R Z5535 u112 112),Z1209,Z1209⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z7458 u16 16) u111 111),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3837⟩,⟨⟨(R Z488 u78 78),Z5071,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1558 32),(R (R Z5734 u112 112) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2810 53),(R (R Z7747 u30 30) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4250 u127 127)⟩,⟨⟨(R Z753 u111 111),(R (R Z5221 u91 91) u127 127),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1848 68),(R Z6838 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3355,(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5399 u112 112) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2154,Z7159,Z2154,Z2154⟩,Z3595,(R Z4797 u78 78)⟩⟩,⟨⟨⟨Z249,(R (R Z4959 u91 91) u112 112),Z249,Z249⟩,⟨(R Z1311 u30 30),(R (R Z5571 u112 112) u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R (R Z7487 u16 16) u64 64) u111 111),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3883⟩,⟨⟨(R u4 Z555 4),(R Z5128 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5779 u115 115) u120 120),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u57 Z2952 57),(R Z7814 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4322 u91 91) u102 102)⟩,⟨⟨Z879,(R Z5261 u112 112),Z879,Z879⟩,⟨Z1931,(R Z6902 u16 16),Z1931,Z1931⟩,Z3425,(R (R Z4717 u120 120) u127 127)⟩,⟨⟨Z1103,(R Z5429 u91 91),Z1103,Z1103⟩,⟨(R Z2210 u59 59),(R Z7248 u30 30),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3651,(R Z4824 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1114,Z1114⟩,⟨Z2247,(R Z7277 u64 64),Z2247,Z2247⟩,Z3677⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4965 u91 91) u127 127),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5582 u120 120),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2666,(R Z7511 u64 64),Z2666,Z2666⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u68 Z577 68),(R (R Z5134 u102 102) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z5797 u107 107) u112 112) u115 115),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u124 (R u123 Z3083 123) 124),(R Z7824 u111 111),(R u124 (R u123 Z3083 123) 124),(R u124 (R u123 Z3083 123) 124)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z895,(R Z5270 u112 112),Z895,Z895⟩,⟨Z1945,(R Z6940 u16 16),Z1945,Z1945⟩,Z3445,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4867 u78 78) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R (R (R Z5477 u91 91) u107 107) u120 120),Z1135,Z1135⟩,⟨Z2360,(R Z7387 u64 64),Z2360,Z2360⟩,Z3732⟩,⟨⟨(R u4 Z347 4),(R Z5008 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u124 Z1435 124),(R (R (R Z5673 u102 102) u107 107) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u53 Z2736 53),Z7653,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u109 Z641 109),(R Z5159 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1760 u102 102),(R (R (R Z5846 u112 112) u115 115) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4493 u102 102) u115 115)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5328 u102 102),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z2007,(R Z7052 u64 64),Z2007,Z2007⟩,Z3503,(R (R Z4756 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4897 u78 78) u115 115) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,(R Z5521 u102 102),Z1179,Z1179⟩,⟨Z2411,(R (R Z7441 u16 16) u111 111),Z2411,Z2411⟩,Z3806⟩,⟨⟨(R u1 Z398 1),(R Z5049 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1535,(R Z5708 u107 107),Z1535,Z1535⟩,⟨(R u53 Z2761 53),Z7728,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4194 u91 91)⟩,⟨⟨Z724,(R Z5199 u107 107),Z724,Z724⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6789 u16 16),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R Z4554 u107 107)⟩,⟨⟨(R u68 Z1013 68),(R Z5369 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z7126,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,Z3570,(R Z4778 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4938,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5546 u115 115),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7471 u16 16) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3868⟩,⟨⟨Z512,(R Z5084 u120 120),Z512,Z512⟩,⟨(R u32 Z1563 32),(R (R Z5749 u120 120) u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u53 Z2821 53),(R (R Z7762 u30 30) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4267 u102 102)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5230 u115 115),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1859 68),(R (R Z6847 u30 30) u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3382,(R Z4666 u112 112)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5411 u115 115) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2177,(R Z7173 u16 16),Z2177,Z2177⟩,Z3616,(R (R Z4807 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4847 u78 78) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,(R (R (R Z5453 u91 91) u102 102) u127 127),Z1118,Z1118⟩,⟨(R Z2267 u60 60),(R Z7286 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3684⟩,⟨⟨Z303,(R Z4974 u115 115),Z303,Z303⟩,⟨Z1346,(R (R Z5654 u102 102) u107 107),Z1346,Z1346⟩,⟨Z2678,(R Z7560 u64 64),Z2678,Z2678⟩,(R Z4005 u78 78)⟩,⟨⟨(R u68 Z586 68),(R Z5139 u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,(R (R Z5806 u107 107) u127 127),Z1659,Z1659⟩,⟨(R u124 (R u123 Z3087 123) 124),Z7833,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩,(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z913,(R Z5283 u107 107),Z913,Z913⟩,⟨Z1949,(R Z6981 u64 64),Z1949,Z1949⟩,Z3456,(R (R Z4739 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4872 u78 78) u107 107) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1153,(R (R (R Z5489 u91 91) u112 112) u115 115),Z1153,Z1153⟩,⟨Z2364,(R (R Z7408 u16 16) u111 111),Z2364,Z2364⟩,Z3760⟩,⟨⟨(R u68 Z366 68),(R Z5020 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1469 u30 30),(R (R Z5678 u102 102) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u117 Z2744 117),Z7661,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4134⟩,⟨⟨Z659,(R Z5172 u112 112),Z659,Z659⟩,⟨Z1765,(R (R Z5864 u115 115) u120 120),Z1765,Z1765⟩,Z3199,(R (R Z4510 u102 102) u127 127)⟩,⟨⟨(R u4 Z978 4),(R Z5336 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2024 u111 111),(R (R Z7072 u16 16) u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3530,(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4906 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1184 32),(R Z5526 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2421,(R (R Z7448 u16 16) u30 30),Z2421,Z2421⟩,Z3828⟩,⟨⟨Z440,(R Z5056 u127 127),Z440,Z440⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5718 u107 107) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u117 Z2786 117),(R Z7734 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4214⟩,⟨⟨Z734,(R Z5208 u91 91),Z734,Z734⟩,⟨(R u4 Z1827 4),(R Z6808 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3333,(R Z4574 u120 120)⟩,⟨⟨(R u53 Z1027 53),(R Z5378 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7136 u30 30) u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3583,(R (R Z4783 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4948 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R (R Z5554 u107 107) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2582,(R (R Z7476 u16 16) u111 111),Z2582,Z2582⟩,Z3876⟩,⟨⟨Z518,(R (R Z5095 u91 91) u112 112),Z518,Z518⟩,⟨Z1568,(R (R Z5760 u107 107) u127 127),Z1568,Z1568⟩,⟨(R Z2881 u64 64),(R Z7781 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4290⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5247 u102 102),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1871,(R Z6855 u64 64),Z1871,Z1871⟩,Z3390,Z4686⟩,⟨⟨Z1088,(R (R Z5419 u91 91) u102 102),Z1088,Z1088⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7197 u16 16),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3620,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4853 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,(R (R Z5460 u91 91) u120 120),Z1123,Z1123⟩,⟨(R u109 Z2330 109),(R (R Z7297 u16 16) u30 30),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3708⟩,⟨⟨Z327,(R Z4992 u102 102),Z327,Z327⟩,⟨(R Z1363 u59 59),(R (R Z5662 u102 102) u127 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u53 Z2723 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,(R (R Z4030 u78 78) u115 115)⟩,⟨⟨Z599,Z5146,Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R (R Z5813 u107 107) u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z3098 124),(R Z7839 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4382⟩,⟨⟨Z917,(R Z5296 u112 112),Z917,Z917⟩,⟨Z1984,(R Z7008 u64 64),Z1984,Z1984⟩,Z3465,(R (R Z4744 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4884 u78 78) u112 112) u115 115),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1163,(R (R Z5495 u91 91) u120 120),Z1163,Z1163⟩,⟨Z2368,(R (R Z7424 u16 16) u30 30),Z2368,Z2368⟩,Z3776⟩,⟨⟨(R u68 Z373 68),(R Z5036 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1476,(R (R (R Z5689 u102 102) u112 112) u120 120),Z1476,Z1476⟩,⟨Z2753,(R Z7681 u64 64),Z2753,Z2753⟩,Z4150⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5177 u112 112) u127 127),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1779,(R Z6489 u64 64),Z1779,Z1779⟩,(R (R Z3206 u122 122) u125 125),(R Z4525 u112 112)⟩,⟨⟨(R u4 Z989 4),(R (R Z5354 u102 102) u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2029 u111 111),(R Z7078 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3539,(R (R Z4767 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4914 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1200 32),(R (R Z5531 u102 102) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2465,(R Z7455 u16 16),Z2465,Z2465⟩,Z3832⟩,⟨⟨Z462,Z5063,Z462,Z462⟩,⟨(R u32 Z1555 32),(R (R Z5724 u107 107) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2807 53),(R Z7739 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4230⟩,⟨⟨Z743,(R (R Z5215 u91 91) u112 112),Z743,Z743⟩,⟨(R u4 Z1836 4),(R Z6828 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3351,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u53 Z1041 53),(R Z5388 u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2141,(R Z7144 u64 64),Z2141,Z2141⟩,Z3591,(R (R Z4792 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4954 u91 91) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R (R Z5567 u112 112) u115 115),Z1302,Z1302⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7482 u16 16) u64 64),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3880⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5106 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1573,(R Z5772 u112 112),Z1573,Z1573⟩,⟨(R u57 Z2927 57),(R Z7793 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4310 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5256 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6873 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z3417,(R (R Z4694 u115 115) u120 120)⟩,⟨⟨(R Z1100 u30 30),(R Z5425 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,Z7229,Z2196,Z2196⟩,Z3642,(R (R Z4819 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4858 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R (R Z5469 u91 91) u120 120),Z1127,Z1127⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7342 u64 64),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3719⟩,⟨⟨(R u4 Z335 4),(R Z5000 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1396,(R (R Z5667 u102 102) u115 115),Z1396,Z1396⟩,⟨(R u53 Z2728 53),(R Z7643 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4050⟩,⟨⟨(R Z621 u45 45),Z5151,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1729,(R Z5841 u112 112),Z1729,Z1729⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7848 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4414⟩,⟨⟨Z938,(R (R Z5309 u120 120) u127 127),Z938,Z938⟩,⟨Z2001,(R Z7030 u64 64),Z2001,Z2001⟩,Z3491,(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4892 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1173,(R (R (R Z5502 u91 91) u115 115) u127 127),Z1173,Z1173⟩,⟨Z2407,(R (R Z7431 u16 16) u111 111),Z2407,Z2407⟩,Z3787⟩,⟨⟨Z384,(R (R Z5041 u112 112) u127 127),Z384,Z384⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5700 u102 102) u115 115),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u53 Z2757 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4174 u120 120)⟩,⟨⟨Z718,(R (R Z5183 u115 115) u120 120),Z718,Z718⟩,⟨(R Z1813 u107 107),(R Z6779 u16 16),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z3233 u59 59) u64 64),(R Z4539 u120 120)⟩,⟨⟨(R u68 Z1006 68),(R Z5361 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2038,Z7084,Z2038,Z2038⟩,Z3563,(R (R Z4772 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4923,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1211,(R Z5537 u115 115),Z1211,Z1211⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7460 u16 16) u64 64),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3841⟩,⟨⟨(R Z491 u78 78),(R Z5072 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1559 32),(R Z5736 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u53 Z2817 53),(R (R Z7753 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4254 u91 91)⟩,⟨⟨(R Z754 u111 111),Z5224,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1851 68),(R Z6839 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3357,(R (R Z4653 u112 112) u115 115)⟩,⟨⟨(R u117 Z1058 117),(R Z5401 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2157,(R Z7162 u64 64),Z2157,Z2157⟩,Z3596,(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨Z250,(R Z4960 u91 91),Z250,Z250⟩,⟨Z1325,(R Z5576 u127 127),Z1325,Z1325⟩,⟨Z2623,(R (R Z7488 u16 16) u64 64),Z2623,Z2623⟩,Z3884⟩,⟨⟨(R u4 Z560 4),(R (R Z5129 u102 102) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5782 u115 115) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 Z2953 57),Z7818,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4323 u91 91) u102 102)⟩,⟨⟨Z882,(R Z5263 u115 115),Z882,Z882⟩,⟨Z1935,(R Z6914 u111 111),Z1935,Z1935⟩,Z3427,(R (R Z4718 u120 120) u127 127)⟩,⟨⟨Z1104,(R (R Z5430 u91 91) u127 127),Z1104,Z1104⟩,⟨(R Z2212 u59 59),(R (R Z7254 u30 30) u111 111),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3671,(R (R Z4825 u78 78) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21455 ok21455)
