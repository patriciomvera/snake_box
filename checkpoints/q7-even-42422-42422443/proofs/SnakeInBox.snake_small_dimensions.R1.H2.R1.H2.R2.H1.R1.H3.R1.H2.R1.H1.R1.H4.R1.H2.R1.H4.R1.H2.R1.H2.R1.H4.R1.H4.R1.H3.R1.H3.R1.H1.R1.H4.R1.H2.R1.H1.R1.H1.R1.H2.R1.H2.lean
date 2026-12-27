import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 103915460010125) (lf 11543412780) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 120958896332860) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941707) (lf 999900283352317988) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 9372026952319524274228) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 7010510422517748121612) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 1044956072446328892) (lf 974965) (lf 974965))) (node (node (lf 1515673) (lf 1080987064797626464) (lf 1515673) (lf 1515673)) (node (lf 33538661785629) (lf 16643981396) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029675210) (lf 7674701296663068655630) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9187586568371679461560)) (node (node (lf 10846892702916925472774) (lf 126450682986524) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 1022413882368851988) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229124) (lf 990910675210141716) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 91277957880799342247591950) (lf 9150395804158429397038) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858300615) (lf 1044959921408114758) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693613) (lf 8560081975002093977638) (lf 7315693613) (lf 7315693613))) (node (node (lf 113809185431691) (lf 229383) (lf 113809185431691) (lf 113809185431691)) (node (lf 6936804533563976614036) (lf 131953878499386) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540295949653041234) (lf 7674692288364302270476) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 2023635) (lf 8560226106682844512324) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305586188) (lf 16107044871) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 2089151) (lf 139652607492186) (lf 2089151) (lf 2089151)) (node (lf 140202699579599) (lf 7674566191972782178324) (lf 140202699579599) (lf 140202699579599)) (lf 9408965512754617893054)) (node (node (lf 3825541157) (lf 1117019159478976540) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1022424878290599968) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 6789194540624220913696) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359023))) (node (node (node (lf 598023) (lf 3539301) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 125356003328046) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 6124958620587021942796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 990896383437815856) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 1008901980485435397) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 139651667968076) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 122060555780108) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 1044957173300133968) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528777233) (lf 810742494416699420) (lf 53328528777233) (lf 53328528777233)) (node (lf 1515681) (lf 139654620758136) (lf 1515681) (lf 1515681)) (node (lf 15101321425) (lf 6789194534027151147028) (lf 15101321425) (lf 15101321425)) (lf 3383707)) (node (node (lf 3959791659) (lf 12482723870) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 846767996055027750) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 7674692299359418548256) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277113))) (node (node (node (lf 1646761) (lf 3482023) (lf 1646761) (lf 1646761)) (node (lf 16174686381) (lf 8265069185507607035956) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 990873291277369356) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 999903583229427768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83417800140907063963435012) (lf 1080976068271767559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399027) (lf 1117010363385823316) (lf 34638710399027) (lf 34638710399027)) (node (lf 1117015867454570648) (lf 990879888481452046) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2023655)) (node (node (lf 88253503491431971867082756) (lf 1144016568389681180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 124809469067276) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 7231970434992514236436) (lf 1892579) (lf 1892579)) (lf 3195157)) (node (node (lf 26941055082509) (lf 1117019159478976542) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 1044959919931719728) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 999913477223612448) (lf 909421) (lf 909421)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 8707709976289488486564) (lf 8855473077860397006892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 1044938474623098940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 999902482375606308) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538930286613) (lf 112162668904506) (lf 33538930286613) (lf 33538930286613)) (node (lf 119861130453186) (lf 7010555458514021908492) (lf 119861130453186) (lf 119861130453186)) (node (lf 974931) (lf 990900782423916606) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 15033171975) (lf 14563877013) (lf 14563877013)) (node (lf 103916332548268) (lf 123159664394326) (lf 103916332548268) (lf 103916332548268)) (node (lf 123160135155916) (lf 990900779202691086) (lf 123160135155916) (lf 123160135155916)) (lf 2089211)) (node (node (lf 15503532199) (lf 1117010363385823260) (lf 15503532199) (lf 15503532199)) (node (lf 127007486173379) (lf 1022425976996937748) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 1044956069761974292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 112161863598126) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 124809469624400) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 999906880556400678) (lf 16175177901) (lf 16175177901))) (node (node (lf 927837190414786698) (lf 126450682544135) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9002857884217955877012) (lf 139650460008506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 8560136003903971360780) (lf 14564384979) (lf 14564384979)) (node (lf 1859763) (lf 7969930297422576746566) (lf 1859763) (lf 1859763))) (node (node (lf 10478020867438799912972) (lf 1144050653250650119) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 140200551866543) (lf 136354475212896) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621446862) (lf 8560009907512451268628) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 16712081633)) (node (node (lf 7046897705) (lf 1144046255204073500) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 124809335013408) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 7969786161343779700768) (lf 66527500755045) (lf 66527500755045)) (lf 3178801))) (node (node (node (lf 598041) (lf 3457383) (lf 598041) (lf 598041)) (node (lf 62125695672361) (lf 131953073193006) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 990869992742436876) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 990906279042613296) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 11677319175) (lf 11879456911) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 9150548944137946316878) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 6493920524759159963662) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147495) (lf 127558248792168) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756950164750401552) (lf 810743593928343580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5033746499) (lf 1022405085738827788) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 7969786154746709934100) (lf 15101305041) (lf 15101305041)) (lf 3260681)) (node (node (lf 11745468587) (lf 981897974504865822) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 1022435873809694758) (lf 5167996939) (lf 5167996939)) (node (lf 136904835916005) (lf 8560136014899087638560) (lf 136904835916005) (lf 136904835916005)) (lf 3391803))) (node (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 6493974566855176880140) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 999917876880801848) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 98966248267908) (lf 13825515598) (lf 98966248267908) (lf 98966248267908)) (node (lf 11585104751533025091626) (lf 1035951066443415636) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1794139) (lf 999889286759481358) (lf 1794139) (lf 1794139)) (lf 66527500640313)) (node (node (lf 125905692565667) (lf 1035940071326973980) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1022408384407977998) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 999902481301864468) (lf 57731139018789) (lf 57731139018789)) (lf 3391773)) (node (node (lf 90673421238059478307651596) (lf 16643981342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 1022431476971077688) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 8560262115688654241824) (lf 892971) (lf 892971)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 9372026947921477763116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1022431477776384068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 999907979933827108) (lf 2056363) (lf 2056363))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025196665124454420) (lf 1144016568389894202) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 999895883695128588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 679987) (lf 999913479236878398) (lf 679987) (lf 679987))) (node (node (lf 1523850) (lf 15301910628) (lf 1523850) (lf 1523850)) (node (lf 69823216705567) (lf 9372026971011221946454) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195727) (lf 990910674807488526) (lf 123710025195727) (lf 123710025195727)) (lf 1720444884832141422)) (node (node (lf 15503581351) (lf 1026943867054456860) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177416278210) (lf 124809334915092) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108203214782563847118798886) (lf 7010501426313609642016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3473761) (lf 1613957) (lf 1613957)) (node (lf 105015105872015) (lf 1116988373153251374) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 124809469689944) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080994217999302828) (lf 1044957170481561638) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1140973581) (lf 1089566) (lf 1140973581) (lf 1140973581)) (node (lf 1515687) (lf 117661435084876) (lf 1515687) (lf 1515687)) (node (lf 14967038163) (lf 8560145011103226118156) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 999917877820325958) (lf 8121131109) (lf 8121131109))) (node (node (lf 157234323775502) (lf 95660598870044) (lf 157234323775502) (lf 157234323775502)) (node (lf 1564857) (lf 136354743648356) (lf 1564857) (lf 1564857)) (node (lf 193520556769360) (lf 7010501419716539875348) (lf 193520556769360) (lf 193520556769360)) (lf 139654621692128)) (node (node (lf 11879653541) (lf 1116987273641295902) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1022413883442593828) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243881) (lf 6936804522011184791584) (lf 62129454243881) (lf 62129454243881)) (lf 3309873))) (node (node (node (lf 1253509) (lf 3391851) (lf 1253509) (lf 1253509)) (node (lf 11216124826914660876304) (lf 139649654702126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 6124985642184786214924) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 122060556075056) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 1080966172666970119) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 125358150811726) (lf 12416622761) (lf 12416622761)) (node (lf 103972048106303450790821912) (lf 999880490666328078) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 7986798679)) (node (node (lf 11208532131) (lf 927840484519739420) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1022418279878557708) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 6936804515414115024916) (lf 15101272225) (lf 15101272225)) (lf 3244301)) (node (node (lf 11745452195) (lf 981902372551442462) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1022420481317765168) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 8560145022098342395936) (lf 136904835899593) (lf 136904835899593)) (lf 3522875))) (node (node (node (lf 1171595) (lf 3252619) (lf 1171595) (lf 1171595)) (node (lf 3959840787) (lf 8855464075059188760628) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966672) (lf 990879888347234316) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177961) (lf 999903583497863228) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214797333) (lf 688135) (lf 2214797333) (lf 2214797333)) (node (lf 12685107379) (lf 1117018059967332436) (lf 12685107379) (lf 12685107379)) (node (lf 1558312547387064394) (lf 6789194530728616263694) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 113643491687329514818043960)) (node (node (lf 125906229502117) (lf 1144026463994478620) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 1022420479036063758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134706081112293) (lf 999903580813508628) (lf 134706081112293) (lf 134706081112293)) (lf 3522845)) (node (node (lf 103915460059301) (lf 95669054717996) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 1044959920468590648) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909355) (lf 6789194542823244169252) (lf 909355) (lf 909355)) (lf 3457357)))) (node (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 810743596075876398) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 1022431477910601798) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 1044957170347343908) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863667727) (lf 126450682527751) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973625493) (lf 119859250413626) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 990893082486964236) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 1044956072580546622) (lf 2007267) (lf 2007267))) (node (node (lf 18143888187405) (lf 15436128358) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 125358956118106) (lf 1564859) (lf 1564859)) (node (lf 140202833862863) (lf 6493974571253223391252) (lf 140202833862863) (lf 140202833862863)) (lf 14093884496544902529086)) (node (node (lf 3288670247) (lf 1080989262411497500) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 1022413883174158368) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 6789149504627947126816) (lf 128108608413863) (lf 128108608413863)) (lf 3440941))) (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 16846143708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 8560118009296671146032) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 11543085061) (lf 2214731789) (lf 2214731789)) (node (lf 1564839) (lf 126457528238156) (lf 1564839) (lf 1564839)) (node (lf 16577650887) (lf 990906276626694156) (lf 16577650887) (lf 16577650887)) (node (lf 7852564533) (lf 999917878491414608) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528793629) (lf 136347495153692) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548473) (lf 136354877866086) (lf 1548473) (lf 1548473)) (node (lf 123710025212121) (lf 8560027921910960783380) (lf 123710025212121) (lf 123710025212121)) (lf 3293443)) (node (node (lf 15637881001) (lf 1080959575597105182) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1022435873675477028) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 999900283083882528) (lf 66527500738601) (lf 66527500738601)) (lf 3522869))) (node (node (node (lf 1384593) (lf 3375473) (lf 1384593) (lf 1384593)) (node (lf 11879702673) (lf 8265060178308352278580) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 7010429357724455305228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 990895284463042616) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674638256168252850316) (lf 112159112200268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2039993) (lf 139651802185806) (lf 2039993) (lf 2039993)) (node (lf 136903762043081) (lf 6936696425724523053070) (lf 136903762043081) (lf 136903762043081)) (lf 17114783975)) (node (node (lf 8338730055520019054755) (lf 1080962874132037660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1022425976460066828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 990893083023835156) (lf 843875) (lf 843875)) (lf 3162383)) (node (node (lf 12550758539) (lf 14630469662) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1022431476434206768) (lf 13893198019) (lf 13893198019)) (node (lf 8855486620552901755048) (lf 990900780410650656) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 1663115) (lf 3449251) (lf 1663115) (lf 1663115)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 6936714439023520940044) (lf 5839167571) (lf 5839167571)) (node (lf 16175145137) (lf 999913479102660668) (lf 16175145137) (lf 16175145137))) (node (node (lf 5972959257) (lf 14630469637) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 15435874388) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 999895883829346318) (lf 14832853203) (lf 14832853203)) (lf 16712114393)) (node (node (lf 8412526040113556504708) (lf 13825064988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 999907978860085268) (lf 134705812644005) (lf 134705812644005)) (lf 3178785)) (node (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 936852083230507068) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 8560081973902582349860) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440975))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 119858310889516) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 124809335242812) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941675) (lf 8560118002699601379364) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 136351522422836) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698602707) (lf 999890386136907788) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 1044957171957956668) (lf 958547) (lf 958547))) (node (node (lf 1777817) (lf 1080987063388209159) (lf 1777817) (lf 1777817)) (node (lf 12685107381) (lf 1144050653250650196) (lf 12685107381) (lf 12685107381)) (node (lf 123709890977997) (lf 7969849201842958352398) (lf 123709890977997) (lf 123709890977997)) (lf 1040507)) (node (node (lf 10847144904496058220550) (lf 131948912214044) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118210990497987) (lf 1022418280415428628) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074085041039229092) (lf 999917874464882708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 98967723868206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945547) (lf 1022435876628267088) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315497005) (lf 8560118003799113007142) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198713999) (lf 139646432673799) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759972) (lf 9372026955618059157562) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 7969840193544191967244) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 999917877686108228) (lf 2023603) (lf 2023603))) (node (node (lf 1279055281669775380) (lf 16643981317) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 17114325167) (lf 125359358771296) (lf 17114325167) (lf 17114325167)) (node (lf 1008928926708973774) (lf 7969714097152671875092) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 2089209)) (node (node (lf 7046766629) (lf 15435874332) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 1022431475360464928) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 6936768493214165762080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943))) (node (node (node (lf 335889) (lf 3359079) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 8855473078959908634670) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 6493893502061884063756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 999903582692556848) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 1080959575597105157) (lf 5436219409) (lf 5436219409)) (node (lf 66524279119913) (lf 963883575726997582) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 1044956069225103372) (lf 66526963769431) (lf 66526963769431)) (node (lf 136355885383860) (lf 122060556402776) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10625473221738958618640) (lf 1035922479140667420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1450145) (lf 138001326563388) (lf 1450145) (lf 1450145)) (node (lf 15101321377) (lf 6936768486617095995412) (lf 15101321377) (lf 15101321377)) (lf 3178761)) (node (node (lf 3959808043) (lf 1144016568389681182) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 1022420480646676518) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 7969840204539308245024) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309881))) (node (node (node (lf 900812294652559492) (lf 3506545) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 16174686377) (lf 8486430114392524308532) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 999880490532110348) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 999907981276004408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980732527781374738436) (lf 13691297868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 14362001492) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117012018962432152) (lf 999887087736193038) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2023639)) (node (node (lf 88255274378863047984037892) (lf 927853678659469340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 1044959917515800588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 7674692292762348781588) (lf 1859779) (lf 1859779)) (lf 3227925)) (node (node (lf 33538393350157) (lf 15435874334) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 846777891659677752) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 8560226086891635212320) (lf 893027) (lf 893027)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 8707655931444491223180) (lf 9150620983040286703660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1044959920737026108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 990896382632509476) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 8855364999165921312826) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 7674638245168773726220) (lf 48933972369477) (lf 48933972369477)) (node (lf 974899) (lf 999907981678657598) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 1035953267547095140) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 14832845004) (lf 999907978457432078) (lf 14832845004) (lf 14832845004)) (lf 2056411)) (node (node (lf 11745419427) (lf 14362001436) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 1022431474555158548) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1044957169273602068) (lf 1892455) (lf 1892455)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 97318524477583) (lf 113261375242286) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 1044959922079203408) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 999907980068044838) (lf 15906676941) (lf 15906676941))) (node (node (lf 113261375783055) (lf 131948911771653) (lf 113261375783055) (lf 113261375783055)) (node (lf 9002857885867424645268) (lf 9150512914241415659596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 7674701295563557027852) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 999913479773749318) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 17046683653) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530088654) (lf 6493992585651732906004) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 2040049)) (node (node (lf 11342766245) (lf 16643981340) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 124809469231136) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 990888685782564896) (lf 57731273498665) (lf 57731273498665)) (lf 3211569))) (node (node (node (lf 598057) (lf 3309929) (lf 598057) (lf 598057)) (node (lf 62125695672337) (lf 9372026949020989390894) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 999877191997177868) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 999913478297354288) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940559) (lf 12080021509) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058262794264) (lf 117661569302606) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426865689) (lf 7010429358823966933006) (lf 66526426865689) (lf 66526426865689)) (lf 8121147479)) (node (node (lf 123156108083344) (lf 1008901980485435420) (lf 123156108083344) (lf 123156108083344)) (node (lf 5570617411) (lf 1022407284762116108) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 990888684977258516) (lf 123709890896033) (lf 123709890896033)) (lf 3293449)) (node (node (lf 11611234467) (lf 13825064990) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 1044959919260631078) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 7674701306558673305632) (lf 136904835915977) (lf 136904835915977)) (lf 3440955))) (node (node (node (lf 1155211) (lf 3424627) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 8855446060660679245876) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966728) (lf 6789122472035066576908) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194345) (lf 7231979464182001549372) (lf 16175194345) (lf 16175194345))) (node (node (lf 1761433) (lf 136347495596039) (lf 1761433) (lf 1761433)) (node (lf 11585104750433446281258) (lf 15033172052) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1558312547387064394) (lf 6936723447322287325198) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 13872496543863466164312)) (node (node (lf 125906229436579) (lf 1080976068271767580) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 1022413881966198798) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 8560136008302017871892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440925)) (node (node (lf 90673421238057828838834188) (lf 1144050653250650142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 1022435875017654328) (lf 59928820162573) (lf 59928820162573)) (node (lf 909411) (lf 122060555943968) (lf 909411) (lf 909411)) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 124809335308356) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 7969930278730879074340) (lf 1663147) (lf 1663147))) (node (node (lf 918828891648401540) (lf 1089543) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 9150548933142830039098) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 6936804511016068513804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111830139851395718072385586) (lf 990910678028714046) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1785994) (lf 15301640199) (lf 1785994) (lf 1785994)) (node (lf 69823216607263) (lf 136353804124246) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202833862875) (lf 999917874062229518) (lf 140202833862875) (lf 140202833862875)) (lf 14093884496544902529086)) (node (node (lf 1035923583082487970) (lf 15033171996) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1035945575462789314) (lf 124809469132820) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108203214782563297027211302) (lf 990882088712699936) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326247))) (node (node (node (lf 122887) (lf 3490145) (lf 122887) (lf 122887)) (node (lf 131403384938639) (lf 11677630510) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 138003609223256) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 6936804530807277813808) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 245767) (lf 2214731791) (lf 2214731791)) (node (lf 2023609) (lf 119860458373196) (lf 2023609) (lf 2023609)) (node (lf 14430134471) (lf 999906878811570188) (lf 14430134471) (lf 14430134471)) (node (lf 8121131093) (lf 8560262136579375169606) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 98959536406556) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 139653278580836) (lf 1564849) (lf 1564849)) (node (lf 193520556769312) (lf 7231862348601457147924) (lf 193520556769312) (lf 193520556769312)) (lf 3162371)) (node (node (lf 12416524453) (lf 11543085086) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1022418281489170468) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 7674674284960909033504) (lf 66528037642341) (lf 66528037642341)) (lf 3227955))) (node (node (node (lf 1384581) (lf 3457387) (lf 1384581) (lf 1384581)) (node (lf 11879702701) (lf 102266661453876) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418129) (lf 6493920523659648335884) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 1044957171152650288) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 12482723845) (lf 11879587985) (lf 11879587985)) (node (lf 16711622837) (lf 126457662455886) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 6125039686479826386958) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16712130791)) (node (node (lf 11476967587) (lf 98961684070428) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 846753702403866636) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 7010591491709087449108) (lf 15101206689) (lf 15101206689)) (lf 3260685)) (node (node (lf 12550791339) (lf 1117010363385823262) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 882802290632196144) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 999906880153747488) (lf 136904835899561) (lf 136904835899561)) (lf 3162431))) (node (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 11289668610479358230546) (lf 9150611980239078457396) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609906933904) (lf 999887087601975308) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177937) (lf 990899682778054716) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825410069) (lf 14362001413) (lf 3825410069) (lf 3825410069)) (node (lf 12685107371) (lf 15301640276) (lf 12685107371) (lf 12685107371)) (node (lf 1558312547387064394) (lf 6936768483318561112078) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 13872496542763149099064)) (node (node (lf 6641602578041397330052) (lf 1026933971449659420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 1022431474152505358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132933) (lf 8560145015501272629268) (lf 130307766132933) (lf 130307766132933)) (lf 3359007)) (node (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 855787289937690684) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 6936768495413189017636) (lf 811083) (lf 811083)) (lf 3490125)))) (node (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 34637904994319) (lf 8043591159733843034158) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 1022435875957178438) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194637) (lf 6789194543922755797030) (lf 7584194637) (lf 7584194637))) (node (node (lf 81604190059559036492267526) (lf 136347495137287) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025317) (lf 123157785346106) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 999900281741705228) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 1044957172092174398) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477269) (lf 15435874311) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325103) (lf 126458467762266) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099727) (lf 6789122476433113088020) (lf 122610245099727) (lf 122610245099727)) (lf 17114783967)) (node (node (lf 3825541159) (lf 1117018059967332380) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1022418281220735008) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 6936723457217891975200) (lf 131407143297191) (lf 131407143297191)) (lf 3457325))) (node (node (node (lf 139271) (lf 3424613) (lf 139271) (lf 139271)) (node (lf 8781505959783715651726) (lf 9371909855430677545006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 127558584336488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 7010609521500759752752) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 11543814188) (lf 3288473613) (lf 3288473613)) (node (lf 2023615) (lf 131955086458956) (lf 2023615) (lf 2023615)) (node (lf 9076798002144061571270) (lf 999913475881435148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 8560262142076933308496) (lf 7852433461) (lf 7852433461))) (node (node (lf 53328528793625) (lf 245788) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548465) (lf 139653412798566) (lf 1548465) (lf 1548465)) (node (lf 15101321437) (lf 6936723450620822208532) (lf 15101321437) (lf 15101321437)) (lf 3416479)) (node (node (lf 8560118009301034123428) (lf 11677319198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 124809335046180) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642313) (lf 8560118000500578123808) (lf 66528037642313) (lf 66528037642313)) (lf 3178809))) (node (node (node (lf 1646737) (lf 3408241) (lf 1646737) (lf 1646737)) (node (lf 16174686383) (lf 8486421107193269551156) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573325) (lf 7231790286609372577804) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762097385646) (lf 999902483717783608) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1220629) (lf 1008918475643289676) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 1026938369496236116) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 7305631307199385174030) (lf 136903762043033) (lf 136903762043033)) (lf 17114783959)) (node (node (lf 1351717) (lf 12080021532) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1022431474018287628) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 999900282278576148) (lf 811075) (lf 811075)) (lf 3211535)) (node (node (lf 1417261) (lf 15033171998) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 936845487771353136) (lf 14698537163) (lf 14698537163)) (node (lf 9150634525732254580904) (lf 999907979665391648) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195205))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 126455917625396) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 7010501415318493364236) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 990910677894496316) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 14630821978) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 1117024657037197396) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853195) (lf 999900281875922958) (lf 14832853195) (lf 14832853195)) (lf 16712016089)) (node (node (lf 8412526040113757855876) (lf 117653516222492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 1022405086275698708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 990906277163565076) (lf 128108474179749) (lf 128108474179749)) (lf 3211553)) (node (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960662733) (lf 1022431477239513148) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958125) (lf 7010591500505180471332) (lf 1958125) (lf 1958125)) (lf 3457359))))) (node (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 130304812884109) (lf 123156845821996) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 122058407960636) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 7010609514903689986084) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638579221) (lf 9372062981116543303732) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134467) (lf 6789194529629104635916) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 990899682912272446) (lf 958515) (lf 958515))) (node (node (lf 10805780629) (lf 15033171973) (lf 10805780629) (lf 10805780629)) (node (lf 12685107373) (lf 17046683732) (lf 12685107373) (lf 12685107373)) (node (lf 123160135155916) (lf 990896381156114446) (lf 123160135155916) (lf 123160135155916)) (lf 1007707)) (node (node (lf 10847144907794593103878) (lf 136347495596060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211393167559) (lf 846758100450377748) (lf 118211393167559) (lf 118211393167559)) (node (lf 8707908163813707907236) (lf 8560262109091584475156) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 91277957943849737030778894) (lf 9371756733043346669614) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 124809335406672) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 7010609516003201613862) (lf 16175177957) (lf 16175177957))) (node (node (lf 95667176464522) (lf 98959536406535) (lf 95667176464522) (lf 95667176464522)) (node (lf 9002857885867424759956) (lf 136351925076026) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1540295949653041222) (lf 990895281510252556) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 2056419) (lf 8560262135479863541828) (lf 2056419) (lf 2056419))) (node (node (lf 1279055281669775372) (lf 16644087928) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12819325103) (lf 126458870415456) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465621479638) (lf 990879888884105236) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2089201)) (node (node (lf 3825606697) (lf 1117024657037197340) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 1022435873407041568) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 7010555469509138186272) (lf 1908841) (lf 1908841)) (lf 3457327))) (node (node (node (lf 598033) (lf 3408231) (lf 598033) (lf 598033)) (node (lf 62125695688745) (lf 126455514972206) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 7010402336126691033100) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 7969876242132420296752) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 11677319173) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119897) (lf 1117005965339295822) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287332425) (lf 1044957168736731148) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 1044956074325377112) (lf 2023543) (lf 2023543))) (node (node (lf 87046200935750735069642768) (lf 1116987273641295900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855787295642878112) (lf 1022395190134030348) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890961617) (lf 7010555462912068419604) (lf 123709890961617) (lf 123709890961617)) (lf 3211529)) (node (node (lf 3959775243) (lf 1117004865827602462) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 1022425978204897318) (lf 5167996995) (lf 5167996995)) (node (lf 108807751488355205353373736) (lf 990895282852429856) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326265))) (node (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 8855364995867386429492) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 8559955859918876213260) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 990906279579484216) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10201768068) (lf 1080977167783411719) (lf 10201768068) (lf 10201768068)) (node (lf 94905178124558541550665770) (lf 14630469716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 6493992582353198022670) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2039929)) (node (node (lf 88255274414891845003001860) (lf 1008918473160097820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1022398488803180558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 7969840197942238478356) (lf 1859747) (lf 1859747)) (lf 3277077)) (node (node (lf 33538124849165) (lf 16107044894) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 1022420481854636088) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007725) (lf 990910676015448096) (lf 1007725) (lf 1007725)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 972881979761164350) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 999903581887250468) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661720085) (lf 113262180548666) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 7969786150348663422988) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 7969930293024530235454) (lf 811091) (lf 811091))) (node (node (lf 14564139161) (lf 1117018059967332359) (lf 14564139161) (lf 14564139161)) (node (lf 34638576082975) (lf 126458199326806) (lf 34638576082975) (lf 34638576082975)) (node (lf 15034196172) (lf 990906276760911886) (lf 15034196172) (lf 15034196172)) (lf 2056379)) (node (node (lf 127005338427555) (lf 1144031961552699420) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 972858890016981012) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 6493992592248802672672) (lf 57731273252903) (lf 57731273252903)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 131403519221927) (lf 963865983540953134) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606508239) (lf 124809335472216) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676909) (lf 999913477626265638) (lf 15906676909) (lf 15906676909))) (node (node (lf 113261375774858) (lf 136347495153671) (lf 113261375774858) (lf 113261375774858)) (node (lf 1515699) (lf 113263388508236) (lf 1515699) (lf 1515699)) (node (lf 14967054551) (lf 990896381021896716) (lf 14967054551) (lf 14967054551)) (node (lf 9224480056518695862450) (lf 8560226107782356140102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1288063580436160526) (lf 17046741118) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 12819341489) (lf 126459138850916) (lf 12819341489) (lf 12819341489)) (node (lf 1843297) (lf 6789140490831622602772) (lf 1843297) (lf 1843297)) (lf 2040033)) (node (node (lf 11879653543) (lf 1144050653250650140) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 1044959918857977888) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 999895885037305888) (lf 66528037642343) (lf 66528037642343)) (lf 3244337))) (node (node (node (lf 79791760605869320014184452) (lf 3342697) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11215841098488869093392) (lf 136351119769646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 5903624713299868942348) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 990910677089189936) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 12080685108) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289616048152) (lf 119860592590926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769417) (lf 7674512145478718750734) (lf 66526963769417) (lf 66526963769417)) (lf 8523800679)) (node (node (lf 2617548835) (lf 11677319196) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1022408384273760268) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 999895884231999508) (lf 15101304993) (lf 15101304993)) (lf 3326217)) (node (node (lf 12550774955) (lf 688158) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 1022418282294476848) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803301) (lf 990896382364074016) (lf 136905372803301) (lf 136905372803301)) (lf 3473723))) (node (node (node (lf 11476770955) (lf 3473779) (lf 11476770955) (lf 11476770955)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (node (lf 8265082710607389065360) (lf 7010483400919983849484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194321) (lf 7674701321951836094524) (lf 16175194321) (lf 16175194321))) (node (node (lf 1753240) (lf 688133) (lf 1753240) (lf 1753240)) (node (lf 11585104751532957909034) (lf 1035953265466703956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 190223699632210) (lf 7305658328797149446158) (lf 190223699632210) (lf 190223699632210)) (lf 13872496543863466164280)) (node (node (lf 99517413531813) (lf 1117004865827602460) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 1022418280012775438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 7674701299961603538964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473693)) (node (node (lf 97318390292645) (lf 17046683678) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 124809335210040) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007727) (lf 1044956070567280672) (lf 1007727) (lf 1007727)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 139649520484396) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139655) (lf 124809469526084) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023323630321834) (lf 999913477492047908) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 98959536390151) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 117660227125306) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308434414017740820) (lf 7010591487311040937996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 999917877283455038) (lf 2023669) (lf 2023669))) (node (node (lf 1786042) (lf 1080990361923141639) (lf 1786042) (lf 1786042)) (node (lf 1432179320012783646) (lf 139652339056726) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123710025162959) (lf 1044956069359321102) (lf 123710025162959) (lf 123710025162959)) (lf 1720444884832141374)) (node (node (lf 1384489) (lf 1144037459110920220) (lf 1384489) (lf 1384489)) (node (lf 1035945575865450695) (lf 1044959918052671508) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 131407277777095) (lf 999889287967440928) (lf 131407277777095) (lf 131407277777095)) (lf 3195179))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 1144009971320127534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 1044959922616074328) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 7010591507102250238000) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 139646432690183) (lf 3288473615) (lf 3288473615)) (node (lf 1564851) (lf 123158993305676) (lf 1564851) (lf 1564851)) (node (lf 14967038151) (lf 990900779068473356) (lf 14967038151) (lf 14967038151)) (node (lf 8121131061) (lf 1044957172629045318) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022470681) (lf 102258473943068) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564833) (lf 9150666050922397696102) (lf 1564833) (lf 1564833)) (node (lf 193520556703776) (lf 990882087907393556) (lf 193520556703776) (lf 193520556703776)) (lf 3195139)) (node (node (lf 15637749925) (lf 95663149137950) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 846766896543399972) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 7969822190140798730272) (lf 62129454227529) (lf 62129454227529)) (lf 3375413))) (node (node (node (lf 1646725) (lf 3506539) (lf 1646725) (lf 1646725)) (node (lf 132503030849709) (lf 9371783757939645825076) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553310987325458780586000) (lf 6789068428839538032652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 7010609525898806263864) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071633) (lf 12483338298) (lf 14027071633) (lf 14027071633)) (node (lf 1515689) (lf 131955220676686) (lf 1515689) (lf 1515689)) (node (lf 123709622509769) (lf 6493974567954688507918) (lf 123709622509769) (lf 123709622509769)) (lf 16712130775)) (node (node (lf 12013838499) (lf 1026919677798285340) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1022420478901846028) (lf 14161600707) (lf 14161600707)) (node (lf 8302034753247350751392) (lf 7674674278363839266836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293453)) (node (node (lf 11745452171) (lf 14362001438) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 1022424879364341808) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579048063176) (lf 7674737335355692335136) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244351))) (node (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 1482931) (lf 125356405981236) (lf 1482931) (lf 1482931)) (node (lf 8855446076609772716176) (lf 8560009903114404757516) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177905) (lf 999906882032795708) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972893717) (lf 14362386518) (lf 5972893717) (lf 5972893717)) (node (lf 12819325099) (lf 1080990361923141716) (lf 12819325099) (lf 12819325099)) (node (lf 122610379350227) (lf 7674638246268285353998) (lf 122610379350227) (lf 122610379350227)) (lf 16712130793)) (node (node (lf 8412490009117514285188) (lf 1080977167783411740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 1022435872199081998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132901) (lf 8560172037099036901396) (lf 130307766132901) (lf 130307766132901)) (lf 3408159)) (node (node (lf 103915460059277) (lf 7527082324569524437036) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 882808887701962812) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 7010555471708161441828) (lf 811051) (lf 811051)) (lf 3359055)))) (node (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 8264952088618760306734) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758518798) (lf 124809335324742) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194605) (lf 6936768496512700645414) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 229381) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 125356808634426) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788998) (lf 7010609501709550452748) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007219) (lf 999907982081310788) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477261) (lf 16107044869) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325179) (lf 131956025983066) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 6936696429023057936404) (lf 140202699612375) (lf 140202699612375)) (lf 17114718431)) (node (node (lf 7046766631) (lf 15301640220) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 846764697520144416) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 999890387479085088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506477))) (node (node (node (lf 204807) (lf 3457381) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 119858445107246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 127558584352872) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 990895283926171696) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 918829990421299246) (lf 5435957261) (lf 5435957261)) (node (lf 2023591) (lf 9372026965513663807564) (lf 2023591) (lf 2023591)) (node (lf 1777753) (lf 990910674673270796) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 122060556337232) (lf 16712114405) (lf 16712114405))) (node (node (lf 53328528793617) (lf 139646432690204) (lf 53328528793617) (lf 53328528793617)) (node (lf 1548449) (lf 136355548954736) (lf 1548449) (lf 1548449)) (node (lf 123710025212065) (lf 7010510426915794632724) (lf 123710025212065) (lf 123710025212065)) (lf 3449251)) (node (node (lf 1400875) (lf 12080021534) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 124809469263908) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 7010609512704666730528) (lf 66528037642281) (lf 66528037642281)) (lf 3211577))) (node (node (node (lf 1384601) (lf 3441009) (lf 1384601) (lf 1384601)) (node (lf 11879686313) (lf 8855355988668131672116) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595533) (lf 7674512144379207122956) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 7969849224932702535736) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 1008918473160097799) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 1035945568885194836) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570696) (lf 7674566188674247294990) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2089207)) (node (node (lf 29140078338083) (lf 1144013269854748700) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021443) (lf 1022435872064864268) (lf 55531042021443) (lf 55531042021443)) (node (lf 811043) (lf 8560117993903508357140) (lf 811043) (lf 811043)) (lf 3244303)) (node (node (lf 26941055131685) (lf 1035953265466703902) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 1022435874480783408) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 7969930276531855818784) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 9150666023434607001652) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 999889286625263628) (lf 5704933443) (lf 5704933443)) (node (lf 16174948529) (lf 999917877149237308) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253525) (lf 14630469639) (lf 1253525) (lf 1253525)) (node (lf 33539064504349) (lf 16107044948) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967070931) (lf 7010609502809062080526) (lf 14967070931) (lf 14967070931)) (lf 16712016057)) (node (node (lf 1368103) (lf 123151745450012) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1022407285298987028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134706081079461) (lf 999913476418306068) (lf 134706081079461) (lf 134706081079461)) (lf 3244321)) (node (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 972880880249536572) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 7969822192339821985828) (lf 1941731) (lf 1941731)) (lf 3211601))))) (node (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 6936768500368374268044) (lf 125355869110316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 124809469460540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 990895283120865316) (lf 2056431) (lf 2056431))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 6936768482219049484300) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 999906882167013438) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 15033475168) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 119861129461846) (lf 12685058221) (lf 12685058221)) (node (lf 15034196186) (lf 999903580410855438) (lf 15034196186) (lf 15034196186)) (lf 1007675)) (node (node (lf 11745435815) (lf 688156) (lf 11745435815) (lf 11745435815)) (node (lf 118211393151171) (lf 1022420479438716948) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003056068993060733092) (lf 122060555845652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260709))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 97318524510375) (lf 102266258800686) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945543) (lf 138003474939984) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177933) (lf 999903582021468198) (lf 16175177933) (lf 16175177933))) (node (node (lf 113259362508938) (lf 5637390343) (lf 113259362508938) (lf 113259362508938)) (node (lf 9002839869819446395028) (lf 9372062984415078187066) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1540295949585891398) (lf 999902480764993548) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1859795) (lf 1044957172494827588) (lf 1859795) (lf 1859795))) (node (node (lf 1279055281468375052) (lf 16643981319) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 17114325179) (lf 131956428636256) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465621479630) (lf 999887088138846228) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 2089185)) (node (node (lf 7046832169) (lf 16107044892) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 120957017284640) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 7674638256163890004000) (lf 62129454243941) (lf 62129454243941)) (lf 3506479))) (node (node (node (lf 335897) (lf 3424615) (lf 335897) (lf 335897)) (node (lf 62125695688721) (lf 9150666020136072118318) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412365) (lf 7674485122781442850828) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 7969930285327948841008) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 11678031918) (lf 10805715087) (lf 10805715087)) (node (lf 1405154423310975000) (lf 13825114190) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526963769429) (lf 6124985643284297842702) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 1044957173837004888) (lf 8523817079) (lf 8523817079))) (node (node (lf 10625756950164884619280) (lf 11543085084) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 1022398488668962828) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 7674638249566820237332) (lf 15101305049) (lf 15101305049)) (lf 3227913)) (node (node (lf 90067113590792198824411146) (lf 13690830878) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107537483) (lf 1022431475763118118) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404901) (lf 999902482107170848) (lf 132506789404901) (lf 132506789404901)) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 8855234388183685070992) (lf 12080283700) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353737) (lf 6051252709085342334988) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 999913478834225208) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12080816260) (lf 13825064965) (lf 12080816260) (lf 12080816260)) (node (lf 11585104751533025091634) (lf 1026943867054456916) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1117015867454455960) (lf 7674584203072756809742) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 66528440164409)) (node (node (lf 99517413499043) (lf 1026932871938015260) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115941660810297348) (lf 1022407284896333838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 990895282047123476) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 90673421238059478307651620) (lf 1144046255204073502) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 1022425979412856888) (lf 42336231399437) (lf 42336231399437)) (node (lf 893003) (lf 999917875270189088) (lf 893003) (lf 893003)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 124809335259198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 8560145024297365651492) (lf 1859755) (lf 1859755))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 12482936890) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 990888684440387596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811059) (lf 990906279982137406) (lf 811059) (lf 811059))) (node (node (lf 14698373259) (lf 15301640197) (lf 14698373259) (lf 14698373259)) (node (lf 69823216705583) (lf 131955757547606) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 999913476015652878) (lf 123710025195735) (lf 123710025195735)) (lf 2089087)) (node (node (lf 15503515811) (lf 14630469660) (lf 15503515811) (lf 15503515811)) (node (lf 963883583378350274) (lf 1022435872601735188) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 108203214782563847118798918) (lf 6789140497428692369440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3440993) (lf 1351813) (lf 1351813)) (node (lf 96218744414351) (lf 1008901980485746734) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945487) (lf 122060287008856) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906480301) (lf 999917875672842278) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 245765) (lf 1187857) (lf 1187857)) (node (lf 1564857) (lf 13690896460) (lf 1564857) (lf 1564857)) (node (lf 14564384967) (lf 999903580276637708) (lf 14564384967) (lf 14564384967)) (node (lf 2007157) (lf 990910678565584966) (lf 2007157) (lf 2007157))) (node (node (lf 1288063580436160526) (lf 17046683655) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1564861) (lf 131956697071716) (lf 1564861) (lf 1564861)) (node (lf 53332287299617) (lf 6936714443421567451156) (lf 53332287299617) (lf 53332287299617)) (lf 1974497)) (node (node (lf 15637749927) (lf 17046683676) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1022408385884373028) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243913) (lf 8560081971703559094304) (lf 62129454243913) (lf 62129454243913)) (lf 3260721))) (node (node (node (lf 1187973) (lf 3359083) (lf 1187973) (lf 1187973)) (node (lf 11216124826914795094032) (lf 9372062977818008420398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418185) (lf 6051198665889813790732) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 999917876343930928) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1144013269854748679) (lf 11879456909) (lf 11879456909)) (node (lf 1515701) (lf 123159127523406) (lf 1515701) (lf 1515701)) (node (lf 103971162662587912732344344) (lf 990873291411587086) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8523800663)) (node (node (lf 2885984291) (lf 1144009971319816220) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1022413881831981068) (lf 13624713411) (lf 13624713411)) (node (lf 15101272273) (lf 8560081965106489327636) (lf 15101272273) (lf 15101272273)) (lf 3195149)) (node (node (lf 11611234443) (lf 139646433132574) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 846773493613166640) (lf 6107521035) (lf 6107521035)) (node (lf 132506789388489) (lf 999903581618815008) (lf 132506789388489) (lf 132506789388489)) (lf 3506491))) (node (node (node (lf 13624254603) (lf 3506547) (lf 13624254603) (lf 13624254603)) (node (lf 3959840803) (lf 8486529193584326639668) (lf 3959840803) (lf 3959840803)) (node (lf 8855378520966094717072) (lf 7674566187574735667212) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194289) (lf 990896384243122236) (lf 16175194289) (lf 16175194289))) (node (node (lf 1253401) (lf 1089620) (lf 1253401) (lf 1253401)) (node (lf 12819341499) (lf 1080989262411497556) (lf 12819341499) (lf 12819341499)) (node (lf 190223699632202) (lf 999890386271125518) (lf 190223699632202) (lf 190223699632202)) (lf 13872496543863466033208)) (node (node (lf 125905692598437) (lf 13690830876) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 846754801915494414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 990896381558767636) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490077)) (node (node (lf 97318390292621) (lf 9150368781461153497132) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 124809469427768) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909387) (lf 1044957170078908448) (lf 909387) (lf 909387)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 7600869301964008489006) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1044959921273897028) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 999917875538624548) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 123151744991239) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447589) (lf 9371909862027747311674) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486509076) (lf 7674674273965792755724) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056437) (lf 122060556189758) (lf 2056437) (lf 2056437))) (node (node (lf 14631256202) (lf 15435874309) (lf 14631256202) (lf 14631256202)) (node (lf 1432213954964602910) (lf 123159932829786) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 140202833862871) (lf 6051252713483388846100) (lf 140202833862871) (lf 140202833862871)) (lf 1720444884832075838)) (node (node (lf 2751782949) (lf 1035953265466703900) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865442498) (lf 1022407286104293408) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407277777063) (lf 6494001599448057430048) (lf 131407277777063) (lf 131407277777063)) (lf 3375405))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 9150548926545760272430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 15235530972) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 999900284157624368) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 918828890909671468) (lf 5435957263) (lf 5435957263)) (node (lf 1466535) (lf 125358016593996) (lf 1466535) (lf 1466535)) (node (lf 16577716439) (lf 999907978323214348) (lf 16577716439) (lf 16577716439)) (node (lf 7852564565) (lf 990910679236673616) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022470673) (lf 123151745007644) (lf 18144022470673) (lf 18144022470673)) (node (lf 12685090993) (lf 131956831289446) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401054597152) (lf 999889287162134548) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227907)) (node (node (lf 15637815465) (lf 1008901980485435422) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 1022420480512458788) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 990893083829141536) (lf 66527500738633) (lf 66527500738633)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3285391) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 7600977391653600460852) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461298454544) (lf 6936642381429482881036) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 7674692312553558081592) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 12482723847) (lf 14027202705) (lf 14027202705)) (node (lf 1515673) (lf 136353267253326) (lf 1515673) (lf 1515673)) (node (lf 136904298930391) (lf 6789122473134578204686) (lf 136904298930391) (lf 136904298930391)) (lf 2040055)) (node (node (lf 11476983971) (lf 1035926877187244060) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1022424876948422668) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 7969822183543728963604) (lf 827491) (lf 827491)) (lf 3326221)) (node (node (lf 12550758563) (lf 1144031961552699422) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 936845486160740400) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 7969885240535582031904) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935))) (node (node (node (lf 1400971) (lf 3424633) (lf 1400971) (lf 1400971)) (node (lf 12550840499) (lf 8855473082258443518004) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 6493992581253686394892) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 990906279847919676) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825475609) (lf 14362001415) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1117019159478976596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967087323) (lf 990888684574605326) (lf 14967087323) (lf 14967087323)) (lf 16712114409)) (node (node (lf 8412526037914533249156) (lf 1117005965339246620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 124809334865934) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 990900779605344276) (lf 134705812644037) (lf 134705812644037)) (lf 3490079)) (node (node (lf 103915728511141) (lf 8264952087519248678956) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 891816086956720188) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 999895885305741348) (lf 614443) (lf 614443)) (lf 3408207)))) (node (node (node (node (lf 106663500660868) (lf 3391835) (lf 106663500660868) (lf 106663500660868)) (node (lf 91277957943850287122169894) (lf 8855247898978539700270) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 138003609075782) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693645) (lf 999895885439959078) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590043142) (lf 1089564) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702859460773) (lf 126456320278586) (lf 134702859460773) (lf 134702859460773)) (node (lf 1540279456911474758) (lf 7231970430594467725324) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 2023651) (lf 7969930296323065118788) (lf 2023651) (lf 2023651))) (node (node (lf 33537050976269) (lf 16107217008) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 136354072559706) (lf 1564847) (lf 1564847)) (node (lf 140202699612367) (lf 7010483405318030360596) (lf 140202699612367) (lf 140202699612367)) (lf 17114587327)) (node (node (lf 3288670245) (lf 1080990361923141660) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1022420480244023328) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 8560036935707285307424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522861))) (node (node (node (lf 335879) (lf 3506533) (lf 335879) (lf 335879)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 5903597691702104670220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 999902483180912688) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 963865983540641797) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270054) (lf 136353133035596) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348821) (lf 999917873928011788) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114357) (lf 1044956073788506192) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528777241) (lf 783720896249823260) (lf 53328528777241) (lf 53328528777241)) (node (lf 1515697) (lf 139654083887216) (lf 1515697) (lf 1515697)) (node (lf 15101321433) (lf 999890386673778708) (lf 15101321433) (lf 15101321433)) (lf 3514795)) (node (node (lf 3154485291) (lf 1144013269854748702) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1044959919126413348) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 7231970441589584003104) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227961))) (node (node (node (lf 1646745) (lf 3457393) (lf 1646745) (lf 1646745)) (node (lf 11879686289) (lf 112162266251316) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 7969660049559096819724) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 990896383974686776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1026932874152804428) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1080981565829988436) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 7969714093854136991758) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16577781975)) (node (node (lf 55528894341157) (lf 12482723868) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 124809334849548) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 7010609506107596963860) (lf 1876195) (lf 1876195)) (lf 3326223)) (node (node (lf 33538393350181) (lf 15301640222) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 124809335144496) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052578913616040) (lf 990906277968871456) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293509))) (node (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 131953475846196) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 6936723446222775697420) (lf 5704933395) (lf 5704933395)) (node (lf 8892402629997261095088) (lf 122060556173372) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1319065) (lf 1080987063388209157) (lf 1319065) (lf 1319065)) (node (lf 33539064438813) (lf 1144046255204073556) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967070923) (lf 999902480899211278) (lf 14967070923) (lf 14967070923)) (lf 16711884985)) (node (node (lf 56628003282983) (lf 125351037141020) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 1022408384810631188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705543946405) (lf 8560226080294565445652) (lf 134705543946405) (lf 134705543946405)) (lf 3277089)) (node (node (lf 130304007577741) (lf 113261241024556) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1022435875286089788) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 990893084097576996) (lf 2056429) (lf 2056429)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p29227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e6017817886df00c41b7436d80620db21b9c03106e50dc6018837086eb00c41ba42f78e1a0bda2c2c55f0b0916262af85888b0318942c04fcd8c523f32768c0311da11cce39980129ff70e6c7d24ff9814a01cc03a86149fef13dc08a4ff58726158c1aa86ac9fe7183c0ec81d70d5a3fc6242801e86af0d5c24444258c7a1642114c0cb084a08a2210c42106a60e42114c075014d089e1148227057d3fbe0e9832504753fb6310815f03cd3fae382870316413fa62b2860f02ee082a7f3c5570ab22cb27f2c3c3088e106a7f1c6cd0d9e2c327f0ccad1ade04646e64fdf8c963f761e8843e9fb71b5c15f8f9d01d60b6c0314fd99b0e04646604fd79b2a349c1458db89f9f1f443ec8fce9fab221441b4fd384c208427e8c0f31e453b7e13081cd04151e6e430879a9ba30f2c7694d9183863b7a6b9c02d005600bc6c847fb90c21fea658cd73196204646e84fcf91223d5a6c8cd311b22046463d4fcd805600bc12a81c904153f2e08c889e9f8b1afc7e24ee99dd21a4a7e2c02d005e09d47e24bcb832e2f2a7dfc04d1f7e02127e4c2d91f8f0c6415f48478c8e167a40ec81d110e20ac29845818abe16023fcc84710f21fe22e6c27b057d160635e85cd0b0120f6430883c9f8b0b641534fc38c7a163a3a3c8710e8e01327d2c4571f4a01327e0c10100c53ec60a38fb109a521a644188690d251d8644087609f7f1d3c3a24fbd8efa05227ddc0f71e453ee612782cb1f6f1efc3d6446988d2018a7dac6b910d721e44358692903321c440c4fb38ef21d6643f87589f632064438877c9f5f1b4424e88150b1d1d3e440874e9f5b03540314fab8e16141a7d4c80309213e967d287469f4f20647d2c8710ffd1e1643887849f47032c0314fa184aa3e7e326823a89e70ba47cc84f29f3b0afc7cdc10101d93e663e887d9104d3e5e29a873b8e762072409c87910253e563ec87d09f27094c11b4f9184a608ea424c86110911c4e38187130d160b927c7c12b1d1d3e3641685329f17198c12082369f1312042764f878e0e13ba7c2c7ed110620b23fac8870fe93cb62ac8f2c9f071b3431e87109f03064411c4f7f8192029a7bec3790b1d39b6311807d1cd9181e13d86069ef70f442034f798772018a7bbc77f0e931d2402647bf90e21efa3e1c8290f853dd624084a09ee716642ed48538c6e1c422fcc8530bf13dc63148f5987b63d627b7c64d046d3db61d38f229ed7121c00f4f69889219927b3c1d30c293d96443881c8e2f1c0c38b4f6380b6017c0a54f61871a37727afc6410e2d3d7604c8ce29e2b192c78a48338132341a39fc73f10653b763868edc9e43013479082cc89c312fc25044dd89ba017c2704f5b8e1a0c9c2eb4f598c9618521ecc3dd07b2007a7abc7030d9a18f438945938ab2164a7aac5610ca20e3436f85a29dab15842b28192909f3b5438847418e82213c2fc4f538fe620d43ce48258e7e20927a8c883103d3bb603c83df003d0f5e386827b1dd90f4e1eb83d3003d3d3e388847188e2207a7a6cf3711153d2e2b18565003d3d2636787108fe321843f84f478c3a11241e1807d07dd3d160d481a31bf53d0e44288588f43187479a86630f42221c42c4f418c5e3c5279fc6371e7b1c0c3894f3b83a608ea79cc55f0c5a3c5279bc879108d3cd60df8243043d214642885f89e5b0de42c948159092218440a47198e323cb410f4f338bf2208c43088528c0f182c3038eec842b17a42fb8665042a106a798c47909391c4638187108f4b21843d24f2f8e06070c18782250e323cb63d2886111193cae0558f2980ae03b2793c6d71e4b0b643804f2385960134790c7c10e93215c3a44f1f869a0e42116c597045a064a155c02f035605440bb42a185421a741554f1d84ee0bda766c6e301d937763708ecc9baf3c746eb839b1bb936be78f8da1035236ba78fc1a5034e36ea6f1cde31bd20ea46ee4de387560e9c6f14f1d873a0e9c6ea459b8ac2166c30a4f1b82a205d40b98f198d820a9278bc15102e93b2e1a983d1071d10c62188ecb072a0e4c213834d080d3b2e1d683af080d10c62188eca9e2b1c340e686149e27069416342f58222044c17a84ff0c293c46385808b011a3c3e0e4862f1e1b0f5430a4f0b8cee11d2784c08b011a18bc10446fd877a1bf433b85dc811700ac045478391021e0a3f1c87f0fc53c1e17681310f931f2444187749e0b0c3404c812c9e070ef40314ee990d621e43e54ee18e16144477447ef8e060c4477a8ee50e311cf61b086b700fa155c2b7883b0e7a1e643f78ee10bee0fc2780c05709bd21563f985f90e7e21523e3c8870f8d3bfe77785308e77221c41544718e762222235c46b00b611c2736c44707860fba735ce6b193a0fa47364ee18c463b8276dc5570d72188476d4efd84ee0aa277dc4bf0a613be62af85809def1b8c35644eb8e0619041e587110d1213aa77ac70306220bfc0e082e89de70b741524ef184f61ab2777c88510553bb618c82f69dd71c2c241851b1dd30f6c2804ee78e1a09ec17b4ee591123b8e44187c89dc301f40f54edf84d60b9276ec27b03a60bda76dc15f0add3b6622385309daf070c276869105d93b562fc888910a3220c4284ed38e0a11ec2754ed1869a0eb435e8370910b221c4424ecf80fa0492766c5610ca606442d14ecb86a60e5a2ebc6dd0e4117562ea80610bad) (ReplayFast.packedGroup 6 0x12fc57d50d59fe60bda869c19321a3006408950cf8bde13c2866c1bf211940661699018a183209c4128f95111e430238cc6430e31432e0ad856ca193194436f838d0b3926a606f89a8a18f057c35c856ca18b17dc17650c386261c52860c3110e2e1c542f8868b05d942fe18990be9e330b3c13a8f18a17f190c38b501984ea4062811c2d90dae212c18c827b0e1a181c17b9023068a183c0eb81ad0d5a064c85ec6f70b39418e1829062a1771b2443550b9861a3c4285bc53b0a0d42d60e4820ca1671b0435650b183921852857c4e90a0d299623d84ec8adf0d842b74a5d94ba111c53250ad8796191420f50ab85e21ab2854c47109dd429e4028888a14b1b7c35650a388b60f4482bc65120ad42863608ef8a13f17cc278509d89222014408506f8cae41ba521c6431485423e18d908ea137130425050998982123a84bc1710b05425619d823aa12716942cf5091837e1d02847c1d320a9423604c864504453dde7bb8142a1171d1c3ae508980c201742735087813219147f244e188f21382779c6bf1de54216309820ca1070f2c04c86450835420653f82fd154141fe1e88522a0fb016402e814aa0f729fc1808a0ea0f31cfc43e507780ae11d283ac277054941ce1998720a0e3080c30a506f86461c8281dc479207541863208f5f088e41847f2506d82e241ae3168588a0d3196430a50678d9e12fc38a8eef0a65419619c8700a0c7073417b5061825614d282fc2770d590a16403882910d6124414286eea0bb01cc056505b839a415282cc06d01153fa61ea8fe8a0af0e3421c505586063c72829c31b2045414635d886aa09f3b9438a504d910a13c42f78710a0970d8430f86b708f2123c4048803107a1f942b5849d209316941bb859ca08f209427650458b4a12f4375504382aa05ca820c61f097e1adc23c8361091e0fb43f88808a07f193c36c903d8b4616740d785de870b017c241838509aa3b3425d4eb99d720fa465f436386c61f5c026503b8982127281cc86d206f1bac81ac80f10e540ce315836b1df140c6381831104d63cf4817c869111140b616082a29f7f0d847df502b80e20292814c6b10b521bb2813c1b90bb91ec63d88744a04b041c074502383a60bda810c0710159407e3a287b1049d40762d48f2f8c3e3cba7dfcfbf1da5406e0d4819b0849403609c900ca0331afc152501780e23dfa80ac071014d404e22d83d10871404612c825700c5403e13582ec9d9f04e4767500d89da402e39d8532a01315ac803c48f101620fa802c0cb0155400e3fd8822a003131c29840d581aa052a7fdc3c709e13fa628185009fa706947914fc9836205ea7e1c1b70bb1097612f825d00c53efe247880710413ebe35984c70dd53e263a287b104a13df62878f3589061402797c3610ad53c6e26186ea9e23070c1764f09836e1772783c0c9015510ee304843a9dbf0d341c94ed789821baa769c3c71da5364601b8ffa910f008c7df44f38e0e13ca10ac64504291c66381871891071c1c7834881861a3b5a43fc55f1fd121e62ac8fae8f43090c3d04877805e3c6a438c02b1e2121be0158f0890db1b447be48678c863cba39ec6230e7910962ac842490c31c1c6c8485f8ab23f0a42bc6291fa521363148ede909709ec7e448438e063e2241cc63b1e690ba638382e88ad7155c2b540e1804a03822c7c5590b1d058e013816282cb009c0b24161804e05821b2c02906c90d8e014836286cf00a41b340838046020a03fc02300fd02060118080810b008c042409b8066026a04ec0330139027e019809e830700d40c14181806a06020c2c0350309038e01280e286fb00dc1be437f806e0dfa1bdc03706f50e0601b83808e2b1c0c38a45918ab216423b4c8830ed11fb644187ec900b220c4024835910620e23a5c8870e95203e44388428fcb221c4074773910e1dca3c3c8570f0d1d4e42b87528f5f215c3d7427390e209ca39bc8710e6d1f7643887dc8f1f21c43c7476390e21d8a3ecc8710fc91ee63ec87b88f3f1f643cf47718fb21dc240bc835102d202e41a880a8fe720d43f94777906a1dda3b7c8350edd17e643085f89077218442f482990f221da3dbc8790f6d201e43c88068fc321e441d47d78fae1f82400c7d710991fa63eb88008fb71f5c3f447d39052212a3d8c8290f611e4641487908f1320a43c441c79102071a39ac8810e691ece44087da8e6721fc399479590fe1f4a3c5c87f0f151a4e43786928e9b21b4349474b90ce1a4a139c7b304e5071e3ca81c6809b1d3402647458e9601323a1c74500991ce63a1804c80271ce400947378e6e004a39ac73500251f463e887d911223cf27ffc31105ce1a4438182e90bee1a2c2f88f3d103f2224441881f09e13d7e3818f5e85cb1c1c17242ed8e0e0bb2173c70705cd0bae38382ea89df1c1427744ed8e0a13b2278c70509e115b62ab856c8adf155c2b748478ac2211a7efc45d1fbd3e860e48fa0845b06b41164ffd8c823d2278ec70d1e393c5e0d58f168dfb06e437e47218e121c822ebc7090bad05d601781748a031c2c280409180560242046c02b011905662b2815886b3158c1ac40e5805a03922d1c5610b45039e01680e6811f00ac04740938056024a074c02d01d1160e2af85828b0f157c2c345a18ac216822cfc5610b3d16762b0859c82e700bc0b9417b805e05ea0bbc02f02ed)) (q (ReplayFast.packedGroup 6 0x83c887820c95db197c5d14a7385a64752538c5ad15d929be2af856114de29cc2d68a709797304460b83a118552ebe5d78bcb177d19e633c85d4a42703e40788b8ea423031403480a4a41f00bc015820e97ff1d243748bfea21f157c2b2910ea41b0424273520b854a47e607e80e494fb157c2b086e923f129e653e8a78970f482c5c3828716f9482e144828b176d2f0e5e1828916fd2ffe3e082c897f72fec2978bfea4130ff40464baf834606745d74c1187520e946085207817203045ad49698e8e1d0c3a8800d8ec200324b3c9690b52259a570c40106e52b6e56d8ae0a40348045aa8119170d480608d9200a40b0a648ea5203985614bc61a4b69806a00cc5b45201823a2d1a255c3b1095530a65d58c290a5e30c28ffcb8f0a5e2e2a8fecc250cbe2f7a8afc61922bd265e2af8561132d47ee08280e8934b048c3b787ce933f2bc42d38af6932f26944cf85ad0b66265a8fcca7914e629f62d38a7ca3ab157c2b291d4a3ef2fb43748c2c97431f1c3da4add8ad22e824c0c0bf1f1125fe4c085a912fd2b6e2af856115ba16a456d499f8abe15844cf85a9133147d65d491f3984a14bc61651f18abe15940da8176a3df06d410550098c3e0d8480451ed890213b28f5c55f0ac60dc28f4c04f00b2034406b887e8fa71f4c3a244ab8ac2158c2558392a3cf0fdc1da836ea3cb00b48e849a58abe15844cd89a50b4e26820ddc1870375478e2af856112b2255c2d38954a3c3222477182e6a3bf0c3c7e78860a3bb2d7c08c8b90a39f473c38051db97522d7c08c826d172144be068912e8f631ec412651d9855608da8ebc0d108d947560d98176a3a706b40c951d180d63d2a8e7c55f0ac2017c02e85d8a39b0f2c27751cb877a19ec8e4c0d708e5471e31b86c71e79425e36090969ee70ecc7b951c58e8a1f0c78951c38bf6180c11d47c58b8220043e282caa3830aac8db91bf8c5a3be27b9c1af1ee524363748569121946f61a68370a3770f6c21f51b9896612e435647539d9a1d4a8dbc15102e546d6067808a9c3b087470e51b384fe075c17b51b18b1206d477c51af8c5e083a8acc6b122b142f636990bd0d5946b66538e0903c238fa8a6c4c70d8e453429951ab818e40aa7b5c61303ae3dac280516f86c245ba8d4c1bd07ad469e1ea8500a34b06cc0bd51a390e61bba436c55910d9468607f80ec8e771cec800519f8b1e1bac1bb84bd0975467628e8720a3370ddc2228438a07318e42ac85ad2071466632a85d6a32f120c25d5195871a1b7c25d4fbd8e8e3ef28c9c6d71de146462d986eaa31f063c00f4ef18e1a3bc28c6c88b10521baa8c5c1cd060a0f5a8c4c6c102e2461e18382a2a30b064c15f518387b610e28c0c50f1fd145fe3a8807ea2fb02ec126807f22f71d3c3d55157a2ae1baa8bcc6eb206a163a8bbc82910b945d6374848e8e9b17e43a65173a1ea3cf28b8c83d104545be2b583ed22db1fcc41f516b8b921c028b4c3791ffa22343fd8418a2cf1c2436e80e2a2cb18dc30d84510cc1458e0e082e4927f070449f51618b4a0904331515f8c6e1b1c2d991491e79097e104820f04be02327bdc45b1ef540b6446888b107a20a42b686ed02b640b28a8d1511119457628784baa2b720d442d5107a20e222a8acc5b30ad5455e41a8874a19720f486551558f3e21928a9c211041a059c0e7801ea2a320ec331514f8d421c028a6ceef0e21452e7a18710936b04e44da50978c5a425a8a4cf430cc1451e23584750196110a874c393071e3b2c874514580d20314045808d22260294858c3d10cb242c28a1c653046d450600c80c70316029289fc103095e03b2208c5fb0c12102a204c4110c0210223b3c0e1058e1f0c3b3513d820a039289dc023017a1ce289cc595086e0e4289bc6030c26103289ac29901d111063608588887710ec22051338c9e1c823abc7d70ead44c602b84e4a25f0ff423a512d81a211ca7eec6551fb944ae2fd8609081942c631790b0a253018402c8472a24f0e7c3a3512584ea442a891c6e10ca606442cf47898c02184c10443ff87e60ffc30a47558a9e11d20aac6510dc2167a071c2750d59012e0aa8176808b0124022804b02c21e243b38755001b0384004807e80170124022800b001a038a159c49909bd0ab615982ad0d591d4e15b86ac81c701fc3a980e2a24315ec1b8511f80d6023288ec0770225446e0b2911983061e2c3c051178cee11ca88ac0670139444e03480c5014d1c4e44287c70e25444679e8ee505c9443e0d88176a21b0f64874510b8dae0afa7bcc0311ef144266a18d2f03c2315a883c8290dd9441640b887ca207120423c8ae4a2031d2c43950ff816a02cc6d350fd818202dc66a50fb8dc2168a845c3a71855027e845809e9c9b1e243a245c58e8a1f4c2e24e499b5639342978e48a1f31b347ab8f4d10bd088e0e182229dbf0eb476f50f786e2102a87ac829111543ce0fc8174a1e32e541468bbe8f930c340e18f050f920ba277bc70d04f63bda136c10901d10576136815d0521427684e8afca16f13dc85b50ef897e037c876c479092143ae328818f0b4543a63288614a1cf01ac08950e580e2044a871c6431e79438639f8532a13b12fc23c84e10d76037c84e50df897e14ca3b2c61f0add1d4e3a98764a1bb0d5424450db878e0fc2268c74909a14366363871489a3206c26850d78986) (ReplayFast.packedGroup 6 0x1f431181e8a65b3ccc769532b9ace329408c8dc4a653130458a5327823e3712992c10701c93da631c8f68a64716b4331532188b610fa98fc6551eb54c7659e931b965e16a459b44038b662ce21fac3f50806185298cc83b0cc94c5e08d811d18c94c56036808ca627046c08e8c54a6234604089530f84be01ac107530d819e024a985c5fb0c12101a984c63b0cc505ae0b5801ea60f0c9476e53058036044a981c3a7260301343f48454a5ff1b2c26086eea5fb0e2c00f52fb8cae3d6a97cc0d124d94bde2d38b3aa5eb08dc11a865920294bce0c89142a5e3037c6c449a993522a02977d235202a032c8954f7f846e3dfc11f52eda36a08d2975cee70c16175a974c6c90c6a16b42c890350dd94b9e204840d00620f4a244c01b09114b96382847b10d149ae359926aa36316248d88172a5c709ec241810f090e3e740c5801ea5c3189c32583d11fbe10e491a91bd08154b7e7a48481103d432e2d986b10c3245448e38241111a432c10452dd907a20ec2b681df0cc54b6e0c88f9ca5b306443709123057e169416086eca2c3194c11b91610b3d4b5e2d28662a5ab17c479e52d387c2007a967c18f02b1091e24383df0a0109168a891c7048a091c44692cf0f4a00d40198224a5a33b8c17652cfa38e223441e9159111620a48a885b30d8e4b2c37580fb126a1f0478952cd8c96144421f52cb8b664b2688391c6a58f06e42ef51518c6e18648e385b322a13e2e3299123032216947c552c5839a3b9a961c1c90c521852279c7170e2a17c42f7868909e54b066ee9123257f0ecc1c74f158c520f6c78a52798c86026493c8f3ca303120c8c052af8032072c12f527580d60242234d0f5238d119e2338468a2c709ac93a510d84d60bec8b14a718b6629c286ac56122190e6638690d486c70e641b15221833a48827b5c1d91ed542f62b090bc8ecf03cc3b350398da240e27f9c70d1fe522063838880a55303ec95444a38982128a90bc5fd242d45a632091689f7f1adc7df487f8bfa21fa3d0c63b0f4121de0d58876a30f0b3c8c3522f817648ba859c55f216549460d79250a0531b2481443858a220e12217c42f20094a7e0da929ea3d317f48f451598c3245625f2c5fd17c944d60839134a2730ecc89c512585a64492436c63f10d943ae37090eaa22b02c488a50f3836243ca87fc0b721fd43f606190fca0371b3480d44258d9a109242fc6cd10bd212e36b884a818b0314957523580d248d28dec3ad23794af61db91eaa2671b64899506d8d8241b2210c3af08413c7e1d68f1e9e2f00bc78b52bb864e3b9a95cc1191aa142d612a90b4a31309d416791888b97026432283131e7a22343d287fb044a17dc20f41898dc219441c685a3031243ac864827b0e1a158485e85cb09623fc407583d90886028414d52b7877e139a95ac1b102e549761b6925d06e14ace1d380c30e714ac60688092a55f01a4889865901494ab680a92ab8cb240aa954c6e9059542860b990a102e9058e0a68162a54f1af42c147578eae0d92952c0cb085e4052951c601087d4a8632c843ca53f15ec0bb529d8c5219fa94dc0cf24d94a66064902a808b182c30984428017002c022529781a20ff488f52958cba11ba81fd03f0ba91dfe3d7877e811f03440474f03836e3c0a949c07900ee1852948c0d7036e19ec133528f84f2007a946c64b07a2189c30a4fad81fe3eb282fc70d20bd4a2e0648ff8a5130f0c1f652878d12123a8c3c275230d44c61d78390847b016c8984235847a182c11a528591221c5a941c6570646074c1a1823aa5030cd49185267a4ce101a768cf4b1da20d34356827f003d49e693c812ca4ff158c2af805f06e149f60639014a4f7120c28e8500a4f31ddc44752778036044293ac2fd05cd49ce1a1867ea4e309ec19e9052a4df0334936c06b011549ae36884c1207149a63878730a4cf18bc0458408a4cb191c2ce526386f2169c43c526186f216a443c4ecb9d9a487c356481b8e92206c26943f988763b7c9228ecb0ca210fa047c3f9011d497e03380b1010149763158582830305340c0525b87fe023292cc3b100c5495e01b8fbca4ab1974235520981a2482290ec42f0196029a108c28b2439081e10386030421494e20980a6a4a3165c0c9864d0bb9493e27b8506a49b0ee41b8524b87660e4a924c173237e05da923c401011942ce13a90b2a48b0d341d6836ca4870fe423652418db61484918523f87360dea15dc2b505761ab291ec77b029148ee03480c5011921be035886ea24f00dc893429b802a018a149c29b05261ab2006c74f00190dbe02b805b09cd0d3e1a7836e86c700dc1a383629e170ef42a48f0aa47319442cf406d80da01bc30a5121877244828dbc1ab236d48de08180eca46b0314045523380560334031475587761d52918c6550e41128e36584790d661bbc43987e5094510ce21984370c2948be0f08082a45b00741c48192a457017402f85990bb948a60cd82c6a44f15e41555225820612b407652238e8a1f0c1635221806a0e7c2c687450f22060a90fc4b101d948760d082c6821304240724f0180b63c0290dc47308da4866313840e9e07035c781493580520e8c3a44931927a24d41878930a42f183c2af856517ca023402c80cf02ee082290ac835108930460388f4a97cb183c6084b87970e2ecc5f2828d1705305e0598b729823))) (q (q (ReplayFast.packedGroup 6 0x1b1c35993dd216628fc32181c31e7a22344458889107a201c4148ee31dea0bb41748a050d220be48c48b23048a2c9c1308345026649e456793df16124bfc0fe917515694f7e775851b014a1432859c15d16564f4c54d93dd13260b3c13a86c70d664f6c446888b111221244148ee325b23bd45928a05216646245848b230b523b5a9eed3a5162d4dae9eb8acea1671c2c13a84830dc642cc15f936b16454f6e38a8b2aa7b3182c10653d7813204c29eac18b057d4f4e13d93cb06060b3c34a920aa7a34bf41b48358a79f18bc9e4c25304154b4e12392d30a014ef60e986e309061c2c77893510c561b0a9b5c17d21254bae0c58f7ea5b7190438850938b521092822d0c9208a46527d0c629041929ae13086291f42072453546e78b52431a2c9c63d0b25107e18790e282bb1b74373827b064e462c3928a05164e18740ae93ad159e4f2c4c9863914da037c20f8b09277a193c4ed92db277e28fc3d1885d048606fc04c90930cc5107e36e832727964eb45678725164e462c502851d276e4bac51f89db2042039c19d93c882bb1b9c3728507278e264c53680df02ba137458484c123f236020aec6e7231628144c993c714da0c0406f8b1708f60c9c3599241159e37444118821104e1e943fd883b100e1edc3b8849102ba132c58b832724822b3c1e58725164e18e48c58a0513264f1c53683010c3a24144ed936b147e048c12181bf013204dc331841f04414f3698391b303254f2e8c5827b06060b3c15f91f926b14f26121809919914f1e193911d20a94e4e02e80eca127424c110536b84f6414c32b833b1a0743947f746e786421b7435986e5022a4eb454d8acf0e4a2c9c37384dd16124ef426089db272628fc18680992042340a373c6dd275a2b3c31c8993153614749db86e7226628fc5368b2503860bf413586c90b5a0bac3e687cb109220a49b5858ea78b06948e250f79e564f0a373c2750dba4eb438484830a3a4edc8ce90b322661c9416785fb0c120afc93d850d24ee044400c806b0326018489490f68d2709ac3598821104e209440387b71f2a124414782eb0dce17d434953bf8d96130423c8813105212748248ed6a7271b2c260847922464e4c2d293bf0939401680293c3861a026468153c18392094c97953bfa20a3b5a9decb27159e2c249358b24a777031c05353b9835a099a799c1c1061a090c8464a599e6637424c8c99114b14ede28e832aa76b09f400f4a6ba2260832530c61307be0f84907801e932329ac2248a6092cb25941b0899082d711040b54295852a1ab29d9c50d1dd54ec6017802d05514ebe32b919ca75b147c918519d8db646729d5c6490bad3d3e07e80ec8f033d3c769473384e209bc399878102c1427e4358f51213d4ea6325845d0cfd4dfe44291c6a66311749bf9330a74f1c2c3268f0ea74b430453253a388e229929d0d0c11ba13d9e3268f668107019c0588082a5871934961539f876e139a9cec10f1e954e6e9498110a7330cac28f92c083fb11740fe40a588ba02929cbc2f30c294e562e3867ea663189c22e93309f333e64532539386ee0de46ee8b24a72311741e8840aa71f05f49b2500ba016374239dc44b0e7637429c6c64f0b39440636591011dad0dd61db837490ab2154944481d888e20747694441806200bc2c4416b82d611029c5c6db0975401e3598361200e4d3a7dfc47b1f7d4cf623c933ca12f11e484b53899efe4e1e0c58eeca70b0f5420651759e5e0d848ba53838dc20afa85dc55921754e062608ed726e2123a0fec3d10c96189c26092ff1dae123c24882c10b4a0d6c06d929d081607f40fc82a0814b0f44325862708723f7c8de80a508153fce3718ff2a6ff48d421e40a5810e0224052537d8756206a9bdc6510b394de694786aca68311e49a053778bea1a3c17251618cbe3a6a0c6c18d22c1453e34d914ea6eb0ea43a353738cb210fa9b8c5a506b63be29b7c3a310354db607984908d471a743518700a44318ac953441fa442107a245c6eb091645629b5c6eb06ee12f47d953698b4a448a991c63526450fbe1e383eea6cf05440c953658c6a16b436485909f671b6c8cb41459f6605123eec025005212521b2c7ff0fba0d929b1c5ad0d921bb29b0c62b0b094d7e19392ea8f4305f43d053418ab24d02009c79100254d762249288a6b7036c248516d8c4215aa86dd16d21b54d6643b82a0a6af120c35653558a1e465a8d8c01d06d246c276bc6b31dad4d4e27885f705d14bfe35992fea13311e484c52e58d664b929a2c63926894d4632c83db0c294d3e1b09158a693064415f4dbf8b664d226b0cdbf023235829a6c77102454d2e32c84389daf1b2c76b53498c3a15b442087e10f3e21740f385f10cc54d1e30c85b30cc14d162248660a2b718e42d9861906c211248ac906da2b6198212fc4f10be621aa0b8c17120da006c12f534389822c3a9a0c6d110d5424e0be9092a67f16b459652e58ab21b24972532d88f618ec0e187070c363b4c99686870d1e4cea99ec4c109214cee3838821104e21ac7ca85f505d94ce6383932d878e4cb228cc51924614cde3008613041d4c861e893208913122408b5335805e00ac103432b8cae0cac2eb458387ca1992220c441266a160a84dc3512669425e365909aa0db41b484b933587720db2999c61b0c322ada998c3d108193c363138f0ca65f) (ReplayFast.packedGroup 6 0x7ec29b812f088a02548e1867e83f704e44ce41678d82277c3609387153a51045998af302ce4e9458c41678e5e1b0435f8b3128824e1c54e82cf1d32290459986430d3629ac2888fe907b61404188899d12221a5c59793332766281c183927723f20a84088816700ee01c403581fb22a617ec2a4843e83f7471c446883b048207ec33190d521953a6634d8a6b0a223fa41ed86c1270e1a6434b8659063e044403b807125264b3411d82530c6129ae3608ad1288a290435f8b3128822ccc3639387153a267432087ef140e0c4418f82cf27820c1c1298a6b068a2cb42ea8b2f0a9a16b474c54458d821afc598944116661b1c9c38a9d0622190479e888f0eee4f5aa20c6c10e1e5102883c9bb048626ca57dd38715492bd6363910726e12bbe06193c494e32bbc57d85a915e9267e538899ea8872bf458085b315e551063938b328fa716b42d38b308b871f4c2e1543f9da645c43b2543d87620e4aa1dc3db0a3e1402a1cc071022150de36a8700a29318dc8a488529f4309847d04117a526045a96fc63725bd3bee2238efaa86b1b5c380514786b20ed48a3409b80ce026aa19c3d108ba101a834c1d320d14f8e1e384ee847319340e4825527c608e2a18c3c70bf113ce18884f28dcf18843734f678e1a3d9a2b7c6b70add4e669db93989e1f1c2c787532782324c9a8d8c62b23614d4638593509e1b1c2c78652cd88be4b32954c1a925514e563129394a85f1b3c9fc50a58e1642929e0c31f27811d9635b87648b271b342c953918c4e4e42797c6b71e5d4b3e13e92cea18f1884863502d8d6240b2142c6b5050950b62d285a90b3a2ceaa15c0590bbd3f667ec8dea927f070c49f538d8db24e3276fd2351dbe4e42a14c45d0871509e2898fe8a84b0bec50a541980be5062a11c5610c8e19fc036826123693d7652489e515aa04e47ae4f859f0a14c2a0fc361283d171e2e3858488db015c23654218a1e120c1ed8eeb232a151482b485587862152a0fc4472511507630c941b8b6646448bb9416a833015c23754178c72112c33054158c6a1982a09c9e30b5a2792172c1c305c93da630d8f68a823456c59953478c72112c9a350c59dc63d44862540f88961992a06c4510c36199299fc6370cc127f630d89fca2f745ec12650cba636432c99f540b8e1615843298f0ea72b191c9ca50c5a18a13c2a04c5570c3e5012a03c609081d50163838643038617e2a01c707038218742fc51918d62464252bc45114ad500635892dc9fff07044f844f39ffe3b942794a0394d20c1c50153ff8392193412a8236a7fb3e5444887cf104a12048678f3ca7f7112456353f98c823cf29f9c64327e54fde17e8a22a7eb49dc1c841ed83da07ec30a53f38c8228aa851c51521454f467f883d327a2007a866c24321990da631583d306d2007a42fc5ad10bd0da61b48406a7031acc9c053f186024cbe0df8243265d05ae360816aa4cb0f4493250a58ac24292147c0df05fa0a3a96ec5b325b94fbe32393bea7db4bf42d153eba7461c4299ec6b326793e4632b8f90a7d3015c13353e780b24bd20fec1fd238d429624190a4a7cb122c8e35049878619848248418831b07440c653e3a476082a9f0c7d105d93ece28e8fb2a2b316cc8ab9158a03b1acc80e53dda042341a9edc5ad0b1d210e42184711e914f4e31b8f48a13f1c14388888b213e2222970c45d25c14406359847922014ef61868860a7670c4477a8ee5238d4dee370937aa70311e49c0538786324f4a9b8c63726d71b1c388533b861e471a932c64b08ba4cc48de8406a3c319046064ba184d607040af82eb17420a42888c31122193d2e0af83011a5d1d2e365874a8927130423c86b3100e20a47a58492a1670c3c32181c322213d2e9b88ed69dd30c448278ef49b0f120c77b4c0d8622478479e474b8d6611e4260874b1f512b3e435882109e1122e2d985570d8e1c0c359888d111620f4414848b10d52ad613a82cf057d097e38390b92676097c3e5449da33a182493d41fd91123b8c886415d82ba2cac36381fd14da2ad41858319093a2a6a55acab513b51a4e23d80df0d6609ac17e869309e217dc2f98ee905d52ad660681fd14da057459586b30dca0c441898a9b147e039c4c980df156a2b3c26e8b090982360c27b8d80959f241c0878f4b03a609ec36386e50dc6120c77b86c31b0e2b3c96d888d1116212441492d9164a42cc7bf82bf0c9a0b049b18b26a167241c0878f4b0e1a05f40c593651dda2c9c3128f669b0f4ef49d94ab59656141c9328d87104a1494293888f1ec22ad2606c9db21662a6c0fe8a6d02ba2cac36387030d661b949ed888d111622243d28f511326037c932936b09ba2c2423c84c1181a0a129b5d18b140a29b44c9830104f62cac48386e326d628fc32181bf01ce357c19c82bf02fa089404c8acf0a3635c29b5c4830dc609ec3869053021e3d2c778873106721b0c31282bf270e3d9a932ca65162d42ce0fe8a6d02ba2cac363849d93264f6c772916283fb057459586c70d660a044c981fd06160c6418f8a9b147e276c32181c327ba3cf44458889111e204c4148ee30eee3bd41768a050d2246245918245164e42cc58484c11dae12742d285a906ee2c943709264a167276c51f93df26d507f60ae8b2b27a62a6c0fe831113b52ad67c18b2483fb276c9e98a9b13260b3c140815d1656)) (q (ReplayFast.packedGroup 6 0x2c7c9d38a1313563bd47ca88911ebd0a7e35f908f154a2c0414f8b1f274a27a214fc6bf0d2e1a6412a90b11426423c55289e9053e3bd44d5429f8d7e04c412a845d13d2059c34b86992162284c31083d10c4e423c55286af0f9a1f3c41e876f053e16942b5835b2722101c03d8503165226ac09c82ff02490a7e7ca88910622448c7ab8b3884ab1afc0b38b0104722afc14f89e907da2b5c8478aa50262249c491865d0d5e1a6434b8255163e0f6c9618a1326662ce4366863d0fde26aa1f8c4bf091d0fb630f87030aae19041e187410bf220dc4468f2f1e7a1694366912316710a7e35f908f154a0c444f44255878e11ec30f83610e06155ca1f8ed31f7e208c410883d0fe217e44038f2f07e20fb431e849503460ea405e80f50b8508e635f82391426070455281bf211e293211cc30702621afc14f8a4d04aa1a5c34c92c30c9a18a45808239163e11ec2fb85e9037a059c3578209041a056c03d856f157e0fcc94e85a509e245c42b6456f86c2436c3b2429f8d7e2c0411c8b1f08f617dc4f484f1104a223c85f42398d7e1a543d386970d3204c435f81c3149a070450992c307c209549d386290c9a06f4360856f053e08e4105808d030e064402d80d10bb64a722b7c6bf026206f40e18a4d0382284c34c86290d2e4b0c5808167274e2afc1b082550bee17a43c4820d02b601ec2b7883f0fe60fc210ac7870f8104c635f8b010d7e296444086bf163e04c459a8a4702ce1afc10a8abf23022c4c7fe888d10921fac28c8b388fd704c459a8a470d7e059c10a8abf23022c4c7fe888f0eee223441d883d08f2140c4f483d50c6e186438185570d5e1a5442a835b1ba60ddc3f585a50cc215b43318445082a101c2fc862f03ba284a6e9c1311ffa222c40986cf094d21560988ffd111e1ddc4458813111a20f423c86cf02ce2cd430c86bf0d5e1a542b585a50fd60ddc25347eb8b3a194c526831327ad085631b86190e06155c1b0844907864d7442a87eb0fe622143fa88631f06106410a8b3906ee37745264a478c6e059c36086bf0d5e1a6c34a903d111a222c41e8807208214447708fe9157e26ac1b08f2f0b4a169c5238b391626194423c859d092a46f42a685491ba646ec08c923b1965410635f8ad6a07b1afc38886cf15ae1afc81e9421162540f67c186bf16712cd635f8b3c94b349a4098488182621afc4409268948f16942d390c91671220609886bf148e2c049c38aa511022ce436689e906224e8c79e48818d7e29649c38aa5148e04c499984d5149a2c4c36789e9061e3cf44448ee31ea2220226ac6510d821afc34d86950a2a46541c684d52079291e09886bf0c7a18dc3218b352666291a7c8c30f0e2d296635f8b010262059c2ab86bf167a2b5c30c8a59154a0c0c1e586391ba21c0c41191a90bf1296635f93a113d11fb631b87168a33169c43641318a3250540b386bf0d361a545808b3d0fda2c7ca138b2906424eb456b863902624ebc5898479097e4ccc9318b3882631afc34a89e9149a04c43d3cb0b154904c635f8695275a2b5c04c830d03862ad40be82250f4e1ddc09847ed82ce186435f8b010aae1c143f68ad70c720f2c8208a4d1f220c7455281c314b13e4630c8557265a18e47c850418c721c9c1918b291f23112c7c847ed8d7e27a434a87ed0fef0c8491847ed8d7e2c043938b2908f6148458984bf201a26aa28cd41502ce1afc34a8b01167a2afc30c8519149a1fb456b863908920f0c2ab872706462ca47c89041163e4ebc58947ed8fda0f1c58f832327591fb659e87270646510228cc6bf167a505435f8b0102ce2afc1b086190a322b5c84387f70fda4d72843c6bf13d2421c996c727165114660b386bf157e2c04357869528762c7c1e3932d0a3251069208b2916261144820532d86160c749968aa4a8771c9c34d850d2875505635f8b40a7bf169ca0a4f918e0a0f2c6e888230ff617e420d81bd012a415455281c3038229347c88a12a7673d943e38880a71f193478650458d5e1a6c8225333859e0c7c85651538816143286ac321226542b634e8695269140de41187fb2159400e01b80350b25125e0128029092d2c2e18c93ca95e71c9c0ae4a6b8a6614c407b80c124451e8e18e90550c161c8210fc64d04b619fa0fdc4ad09b9059e36086bf0d5e1a545798b3102ce05742638a6b16660c843928b2f03f6290455a817d03222cb436485ad206e4d920fdc6c113be1b048a98b2d14d62ccc34a8af30d7e2cc41908725165e18ec86a872102ce0574263869d20062c2c9df87a3105e4ccc76b92ff0b4a0b042cf817d1e9e4e3c54e81c3061a087c32f81fb0a6d4e3e181918b26b1400e290919d15a22c642258dd12006420a999c87b10e61fec3f29097161614848ce8ad11632112c84151538d821afc5988af302ce05745358b330d2a0c843928b2f098e1abc36485ad0dd621ec55a8849271d43563608a6b16661afc59883210e4a2cbc305871d0c9e195c82a8b2d0baa290454e89df0b5a0c3474d50cb86424eb274cceeb0a1a4f7c9704a6b8d8229ac52086430d7e2cc43638af302ce0574263890f12260a04357914d0e22222c44788290e7e3ebc3778531035203dc06083a9244529ae36086bf16621b1c579816702ba131c4ef908f153a0c4438a888b111e20a439f87771f5e16948918b2d0b5a2cbc326825b063e) (ReplayFast.packedGroup 6 0xba605086c705d20fcc9d1817e85d34dc438a89e50626423c524417f8d5e059c05083f302fe057404b84cd270e2a8454c93710b660fc42458af5111a222c2608691107a201c54a917523022a22171c4c108f24982170c3870871091634d869522b9088e28a9044812f02840bf83f302ba1b1c0b386950446025c4dd831f26662ad44f1817d0b5218f42c88f3711164dc425240978622025c86c80a0812f02841118311048a025c0bf83f302ba2234444883d10923b8c1748ef505ce06f42f481c505c2059c05085b305c61cbc52442e38142059c2d986c126661cbc98d42e181420b7c0b382810d5e3cbc2b5856d00520d740ad82e12006424c0cb873285c30b844f88a290c5e0c1c107808702210b869998a0d1572094c31783070411091605086c702ce1a544a6831f26662ad44d1817d0b5218f42c88f4d1e79088e04b80a10d8e04b632181c3061e3cf44448ee305d1025e050817f07e60574397816701420fcc04b84cb07e202841f980970996125c0b3817f02ba0b841114097892e059c05083f302fe057417082810d5e04b404b824504471354445881305c61354445882901421b1c36086af26361baa04bc12d092e059c05083f302fe057417086c70d821afc357869522a2247426a888d111620f43d28849102620a42d185d5166e4c6c849901d0c7a163c378817d1576066c55a831f1492425c0e18223161e423404b8ad51b22145422d8ec08b47059c05083f302fe0574170849722a21354445881305c70b8c84b8b0e825b125c0b380a107e605fc0ae82e10d8e1b0434d8695097a13040969151161e135444682e3107a212459b931b1e5e18f42c78abb06ee460425d8b1d0a2a4e8456a44d581421b1c79e90c30c7a29249998b36825b02841f984c10d5e0a040b3817f02ba0b841228b0f092e1b1c38a888d1116212441482e3166e40a480d812c85c722247a8888d02ce4ccc26a8a4915aa374458e918115760f0ca04412d911e1ddc490891d09923c4c3e08749017e02d409642458d8e4dc430c863727ca4b2c8af888d05c6069478980c325ba09142b7c7c10f5e093224bc16701420fcc0bf815d05c21b1c14086af115e22cc266849713c91336050817f07e61256397815c85c30b841888495094b1cbc4f2449787e24544965915f0992132c577449589164dc21f9c9cd270e2a3c18880a111da23c4363816705021abc1f98afd07e24544965915f01f60e9c57743f382fe1cbc57543f18d8e4dc487a919082ff4e1c24a83f107e6223c3bb888b1052204c446883b0ff6059c36086bf151e125c0bf8af9094a191c3288afd28862b1c30c9416894b02843638695099a16942cf859d02fa0ddc2e58ac721922b8c26184a4899b070c321831111da23c405086c705021abc37686eb01f613342b7817d0e32219c0d28097238915be05084c315c61a542d18377071a2b1c04c841d0a5e04ba0bfc3f107e622344458829111e1ddc24a8a8f092e0c4447688f110920284363816705021abc2d49093205243e4375817f01f60e7416387c10e9204f404b812e892f212405081670d3a1a54519849715f2424c814817d05820c7c15f4497a66628ca24ac3f107e6223c39f888b092a02840b388290d8e3ebc2dc85a90b6e1abc26386ef100e0a042b7849714d64ccc464456f8142131c1408764892b0fc434a80a107e6222c0b386c71052131c8c88faf0b4a16a424a83110d5e1bbc2dc85b7111e1cfc44687a50502190c0e1856f0132089401a817d0f0e167c2e147878502170c1408647123a29aa2b7c16701420fc41f9888b10521b1c7d785a9098e46442b787870c8e194456a4787966e192c569456f8142059c1f883f3111620a43638faf0b7216a42db86af098e1bbc447873f050215bc3b2c91b0b87245c535456f8d2a02841f883f31116059c3638829098e46447d785a50b5212542dc85b70d5e1bbc447873f05024efc2cf817d10ce00cc2b788f314d515be86488e714d512563638a9f1542191c9df859f0b3a448c54a817d06ee289c86485cb15190fce05086c71f061c5485f8311153e4ccc51343f181421b1c1f8888b111e1cfc41480a102ce0a0435789cd115e22cc2638faf0dde16dc2dc8a6a87e302843638f830e22190c4f1933313750f263678988878b12fc8764255861a0ba211cc0cf223d04c61c6905721d60f62052c0a525c1028635f80a116821c9409840a18d7e1a5412a8a4d01420c2c18793cb1549028635f8afb0d7e095452689e9078a2c4c36790c3111e1ddc05093d715ad028635f8255149a27a41e28b130d9e430c0508239163e222c4038b010792140c4d58b290272419a1e4c13108ba0f5431386bf16021abc34d8ee1080e2ca41ad83f084731afc12a8a4d13d22c0411c83c8878b1afc36081310472095405089e9149a2c044d583c9163e46041e28b2915ae04e493c8f050d164b443ba43c994ca209c4128f95111e0bb434590c2878b460428d8e9881431afc4f482df04aa293432182391602249c491813102ce155c14086af157e187c99c8b1f07e62b5c1ed89ab078a2c4c775850d259a40ac0508110878b190c38185570d9e11e486187ef111a222c41e940910d61d9479783c9078a068c39943f188f20fc21f9c3c328120fb644690be853f09c478842558d7e27a435f829f15ae423c55283110262095458086992742)))) (q (q (q (ReplayFast.packedGroup 6 0x55c05084c70ad6402c6e88f6510564004060844b10461e9423d86af0b96201c24880f102ce123c1ae835f0a461b243ee88290fc201ec14085910c8a1a5c0908099006e0dfc3f387e30f861ce42dc86f303423c4c914856d0bd2088234bc72513c9164603d8725059e2cdc8568a488ad702840ab84c708f615ac0508157098e11ec2c8807a8b97055c23d80a1098e01ec4108dd10b2215ae4e58537a01a25e2291c15708f613a405084c700f6059c14086af100e20a424787dd1f5e1bbc1af85a50b5216e42b584131ba23d94415852d0a6e4e3489984b50a4515ae0508157098e20a40b38faf0b52169423d807b0ad6164692089d5201a262a2b5cacb15a64e3425a91328a6f246c53544cd8b5221b2265c72500f51326190807a892b0cc4150444d8e4e01ea0abc07b0e4e055c03d8695089a1fdc563444d939a055c9c38a8f00f611341958a32889b104c109830d013240841908d0682af2bac03d80a102ce055c572851f0a3a2b1c57186cb098650743928afc82af2bac03d81670d821afc3928afd288618640ab8ae30a422b1ca0b885b1ea247320abc6bf0d8201ec392944301421abc36584c3024a053e43987e51ee904d61e58f050eea3d4477184f10d223c4204bc6cb06f218fc266407b80f6025c58241258d963c6a090c099206e374206ec629216901ee0ab80970142059c2ab82810d5e01ec59f892f125618640928feb1642037426484cb024218e41e586f1104620f441d85f90ada198c330814f033e1132090c097014203742608b150996132425e84950a5a059c03d8b3f0c3224ac49781570d5e1a6c34a8ad90a2a465425d8b3b06ee1b2431a858f108a3cdc424883510ba21ec9a7856d0cc6198481481a101864c0206ec4950a5a025c0928b2108f63fac4f6892b125e01ec59f81570142059c14086af135e401c560853715b2048406e887b1dae464458a86c921462cea06ec6190aae20f42b5856d06be0372090c47b0bde18d42788b3b1042428c4148ed71629037641d847b0cc619840cf80c308aa1ffc3fe87850e8e1d3c0a7813501ba17e424883cf101a48bc3b881208a6f2c8423d8feb0c3224ac4978557050218e41e58dd10a6e208c41086f3107a20ec2fc88070ad615b43318661029e118c1af81a1089b1134726453790ea3d4437845338c32505c225885d10c61f84414873f0ad615b4379853706be068409d813d24450496092849580f61afc39841dd82723b5c83c90de824b04940b3807b012e2cfc30c815701421abc34d850323023b8458a8ad909821b2c9358ed70c72456459d887b10e60d6c41d87e50cc6198481d844506ee172c6ee862f025f29441218a14824b059c03d8097167e055c05086c10d7e1abc5608f2f06c204948ad883d02ba2b6443d85111dae2c5409794210baa3a9a0a7c19f03ba053c0b0446389964db4379407b812e0284357816702ae01ec5608125092904be36091bd06ea0912092cf2f107a21ec2638faf0d12402203dc097025e1d942c8835b08c601ec22e8ad9012e27b4050815d088a0ba40ab86af0a6220c4417882d105620f440388291dc61dcc7d786f30d121a2c160849101b61ddc04b89ed037a055c0b386af0d2a049450a86210ada056c15082f905d62c2c5544125839a07245548f0514a101ee04b89ed01421d942c8835b08c60ba40ae812f0c26189c0ab81670d5e102c4d7813900f61bac870887c80f705744d7813905d21a242998831105e20b441e880710521da424886f301b60b0403d82a102b607cc2b68621142901ee03d82f902491646050872f05d205740978157012e059c3578591142a45b441f883d101621ec9438fae8b2327b40de81cd03922aa452889af061a04e47c68ee3100a0bb4348848e85c71b248cf412f812e1ccc34c8697251a025c0508f0d0c66191c32682e302ba2b6459d8a51059e04ba171c0970142059c8c08ad916760b8c58a412f812e27b404c80a10d92055c34e86951f5e21ec43988490ee616440be82bf061604bc3bbc139135d118e31384630b951d9604b873393da0284590872f08f60574174900d135d1bc66e88b208b970f5428184068b87184c20341578142025c58286f105d2057434a81670b960ddc2d98b3f0b522cec495892f0b7216dc1408157162a1b2c9f7903b105e1f944398a6b25fd055e04b8167014216a459d86950b962c14378815d0b4a16cc59f86c1237a0ba43998b210eca2b643bb85c3108e1a643238f0d0716055c4968077003d1dde04b8b0502ce187ca0f84471f091d960508097160a0ba432381670d2e1a548648b150d961ddc8258ac08e671a543238097160a02840b386970eca2b648648b150e66170c3bbc62708ba508c9c8476588f61a5442386470d5e1a746e8881d10423d942e188071056189c248853101b6111433f833f067609849ac473389821b2c82546f18142059c2d980970e5e2cfa2e5c5a90b662cfc59d86472859170e04b8ac10b4702845578695270e2a2439382e90c9e1afc9998321145244cc0fd85a315664eb48ce89c721ee2ab22d1c4e90a0a3a4c18689c68aa3358464f44698d8e11a21f9c3f31ead135618789ba88d311a48c844cd8b5245e2252c54f0aa2378224bcf65209911c66e8847125b50fce7ea901c85d3131c0ae417fa7f62aba04bc4cd07e605fc04b80a105d22a84245d3a326e1) (ReplayFast.packedGroup 6 0x305a264cae90b522b9a0a5cc131f7220fc264927f018e1814306855f0296154c2a18a77237a10e253bc60d0bfa444c7c244c99f7220fc7c68c1314ee0cf42644a7795ba3efa264c54d06820d0c34f92bd0d321c0430786a90abe17f42b2856314ee2b848f591fb041a01842644a778d521a641528a79170e29bc53b8b9494f3157c2b2907d02ed29de6058be10c1e17f41048bbf246a077c5b1811f128129be2b08a6f14f22d5c2d98a76907f3e347dc883f182644f45bb92bd15ba2dd45b28b790d3e181435485fd0d320cf41a1834116e20a9433f8b6d0e020a2453e500b8e5617627c6cf8d182540261f18372a00f0c148294a798ac229e45374fc38abe158c1b98c2507c6100492f8b5a8cf7157c2b0867b1f853e162068f84a003157c8de4fbf8c0a17f49394f858abe158c1b9483f9f0a3ee441f8c131f4630da41fcc131f7e20fc8f54fbf812a304c302860d15ba10fc60992bd0ac23c7c353869f097646827dccf8517553e8e2af856315c13e4e1da91ea8217042c0a54f8598263e148f585431ec53e362af856324993e1685b8ba89ecb47ac02f80e49e93158c609855f06e524ae1d8892a9e5f03340a54f2d8c1a17f48a94f1b87fa1432785c3bb2419259e2af856112cd3c167a68f829dab0a040734ed38cee1752753c3fd25613a6602e80e4982b031c0a54c13982a3a649278c129d33304c29d8c14905718143078ed51c9a0c7c4154e4d81fe052a6e9c1ad04563b526b0c05d02e932b643a86ea842303cc1084c9f805647425eac6a90d322204152910e96d702cc05f8b6a96af16a42d38b3c966b157c2b0872d0e5e1752585c02d18212c0e08c8b4a95f72a1c579c9af05fa2aa2577caa9284a2a1a576caed07560ea46114aeda11630d256ec55f0ac6479a569c5610ac60e4c28d839095672d5c5ae848d168d24864908bac91e723cc5ee4a859732077c5cf4a6b80b611840464a5982ea0a5c1064a47835e064a4e8c3bf0995272602d805909950cb634f86a9065a0afc2b0856513911fce12d87f29393098c12d819293531a7c34c86770e0124ae2b08563095e0e4a493ced5057d245e34f86a904c6096c76a891692432b745cb491ba5ee2cca48bc333057d23f601381a11f7923e61458bb8828303dc0a08f2291ef0c1c0ba48f3970212345ea48e780b601642ec48818abe15940fb81b102e9219e8fe8c3a90ab2eb45768b98908f08340ba4845977615a4609483f8c1a157c2fe8563076a20d62068372905b474c15f482b818e08ea40ec2890516381a406c36f077611ca3ffc9a915fd1ff64d68a8501be2c0a3fbca87135e037c5824143817203c408c81428fe719347f744678776119c27347eb87763e8a3f2cf831e9a164a3eecd931b56078463847d182ba2ca23d7c01d031e0e423d3c5fb25451e1e44f830111991e1636386b305d2125c8d147778906469a3bac3c322d11dce320936a82d318b40b492ae8ee33d3c80c47658c5e3dea3b1d18b24e91cde18890c31dca3c42399c0cf01ae44da379ce6f195a047c6b746f181be318a360c0df1b05175e19085d68d7f06947dc46498d9e438a282c4f70a09172e08c8c9c8b6f12049fe90c505da222496a45a39eae3d3421245918d9e3cf2226c6d1089915ae03d870b0c1a0f849bc4097890e180404b453388f64142290c521065509560e182548a47034478544cb8ac2157c2ed416b839205aa264c1750545128e4428f65092312048678f48889b18fc79641dd8d76037c148416b8cae3e4a0b3c70b26ad055e18f823701d640420a7c6910d120c3c3e88f10824337740c884350469028603d802f005a0a9a04bc3e107aa05aa03dc0970142055c09084c10d961abc03d814f0dd501ee03d8725024202840b385b90b6e16cc0ab84c100f61b0434a82812636113448e89210c9e4efc1bb8727105e057453584a2812f025c264807b0d2a432c34a807b03ba193c05081570d36132ca13815d092204820eec12100f61a6c26594270142055c0ae81670d2a432c0ee44cb899602840ab812109821b2c03d81670d5e50ec5698aad0b52455c80e44cb8142055c09084c10d9601ec0b386950c9e412c2d1449193964efc417849083bb272c56985a903ba25e2248c49112f11326050815702421304365807b02ce13243f288732322148a264c1210142055c03d872702ba1b2c270409780f61c94050815700f62bcc35781670142055c09084c108261b2c03d8695283a279404b864f277e20bc4d384918272437a247c7630e6e00f4070444d8b4a16cc9c6931a812f2cdc04b8ad486bb0f44a144161833e09343d687850e8e00140b041218142055c090844d02b9048603d872502421324247849102ae01ec050816705021abc34a8b0711ee23cc58793ad06ba2b2a248c0a102ae131c03d8167248214cc26593b70e4a1242265c53300f649040508157098e059c36086bf05021abc34a84cb0baa124428e8ab50f4605f42b58ad315aa1b249b29035232115ae263856b1236245c1ae8b368ad71b242d4941d1d3629241868aa089232b3458d8491163914ce03d92410142055c0b382810d5e193c8ce88fd11f22b341ae85238e4a2c72247c4c9024202840ab84c700f6059c34a848f13b227548ce86490c9e27944f184918d925072247c48f13a249044e4448fa75a272a1aec4c70b6614ca090c07b0642)) (q (ReplayFast.packedGroup 6 0x1543f0882916ba09a496c89190dce24443b0862b0b0a1cbc5ac4b5d91de249405088cd168e238c5ad88d510522d7444f80df05f21edc18d81d30efe1b1c359805300aa0a440af827b12222d4496c855f0ec2222448c864d1e1a4b9447d4b5d924a2d1c4718b5b260e23525adc0a1119a1dfc5a888891dc6443418888b096b316947d7890696a300ac01893710ee6247c9c888e8969b01f406f8c60968f2d1c00a889f00fa22ec5398110968f014402a892511de0f8c0158b4709ce0ba42868cbc968f2494477802d005600c45a384c111ea2d34631848d19652d363bf89250d8e23bc28a850f11d223ec3208780968f2d1c028802b00aa330465e84ad09c52d1e01585470a7632fa5a2c9110b66247a581ced91dde1dca576c27b1ec22ba60c886e11f392b86344885295bb486c204490b9216103a53ec5571f6929e60f18df694ef130c36586ee94e70c1433d4a598d7a41aa485c3d108e523e607b8d568eff1dfc00a811091370de479848878d9216b47d74881a24624623bfc77f125920d628f80a68eff0ca4028801501da4ebc08947418aae1d043cb8fec8ec300bc018862b0882161435e85dc8ea31b8c03d827502cd19ee1299334814309d416780a08c3f01ec13a93b085670d1c02687db05660dea2a9c0c92771123e1f488e088b306bc1d985990bb100e63bf8146800b00e400380050006000401d828d023e123c8bf43738cbe0ea480f414b8c3e45ba083cbdf016a2dda070c42701c1021605c8c9f010a481c06e8b6301662d146e98b4d020e2d642c68c110012157c2b0802f121615a45a54107885603862b08563226103761de867a810b02fc0608b6b14fa2f64034920917bd02060ca81a70352068c0838bcc801b157c2b08ed28013304c95e8c130abe158c926814b0abe15842b28009010206541b9800d186a02140d381a3033a2f745e490f308b203740c9400d982620d42af856315c20204070819d06e60024609883515ba052c2a98bc70a5e00322a9c2b100111166900888116062df2083c60f0abe17f42b28bb114b2475206ec55f0aca05d44408a7301ba265a006c047008606542af856505622dfc5a68baf23aa05d414081db02320032070c3730102011c02181950012304c41a8add0296157c2b29203172a041c8ea817505020a5c0ed8c0b023603845b1800d801a48f21b9c08100124814083c2b1175d021661a81a3177102068fc80811f1a306c042814b182620d456e8c23018230d42af856324262e3c01291270efa0dcc2008a7716b90216609855f237a304c8f58c13106a2b74576808101c22d7400482c1110e1d847a483e30296308c060855f0aca017c03080e5242647fc3a181190e9e02140ed81751772079419c8bfa8103304c41a8add0296154c0a580810012304c41a8add15da3e343b080f90abe158c08380250e861d3c1b98c13106a2b740a5852f00620f8c200889b16b5041e0a580810a5e0024609883515ba47fc08387508103304c2af85632012304c41a8add0296154c41a8c1315ba2bb400480811f1a23e43b0814b01f20b0453c8ae9110e01343f48459264a2e2222ccadd264a104c5c58459082e197c5b2901717012ba67d18c1294f320d46098add15da00240408f8d0ec2052c07c855f0ac6009402687470fd21df453b8ae118262b745ad84590cbe0cfc5a74a77829604640a448f98ec2052c07c82c118262b74018855f0ac647ac1b9805f0802481c4438743009a1d3c3f4845516b61d4444dc11924be2dca443c025004e008c5748b468ec30ac453c4553815e154c9038069248d0206609855f237a052c609883515ba30ac060920301f22bb42af8563184200dc0708b630046221c3a1804d0e9e1fa48f5837300b60f8c040925f08aa01949298b7881c3304c7d188348013304c41a855f0ac60384004876115c22d8a3b0cc13106a0384004869f0d321c040a58a7715ba2bb42af856306e646f41f1840116b22d745ad8b51006e1ba429780c123f22d1c012876081c3226c0d381a903462f340708bb291372fc40d281a117c22efc070d1f917a90026070814b14ee304c41a8add15da0024443814b0172008c609855f237a495c61048878296304c08c8f65172900260a58c130012221c08c8f651705221e609883515ba0024070814b0172008c53b8aed2002495c5f3400981c2052c34f86990e0229dc609883515ba2bb400488871eca2e3a443c14b0172008c609855f0dd246f456e855f0ac647ac1b9805f07c61d443b0803723f22e223b0c55f0ac201343f484590fa62ce23a8c0e517150026070814b0172008c34f86990e0229dc609883515ba2bb408c900100121ba444d8fbc8013002460d40e1829629dc609883515ba2bb42af92031f0a47fc60c8beb001246f460d40098352052c08c80b90046304c01b91270ea2008c3a187610abe15942b191eb06e601841f18081110e00240ed80e102ea23e260cc14b182620d456e92031f0a47fc08c80b9004629dc018852f17d206a47c68c19224e1d447e18b7398222dca7c6d00118253e167b28c12906b304c7c98834982f104c04e4b718abe15845b884ca978b06e47bc4b7193521762574cb4b240a2d4241acc130abe158c2fe8c9f0c1a20d2573c3a708aa3e9c267477f8efe093253ec0bf01722d3a53cc037006a2f1253bc0f9107f03dc5f545538182) (ReplayFast.packedGroup 6 0x90c723446f88be1c9c39180a9005a00ac2d985a515ba2442016c04f00aa005c24a84730bb20144017861d118e241c45d844b005a23bc27382e91c2500ae00a88e3119a1ad4054804f00aa005c24a845f0e4e11cc2ec802b0062104446389070896505c42e885910521fd409288f5064222c48ce908311f502a600b88e8802b005c4748b510152117c24a80150892111c3938900802b0054121861e802b188c0df804f092a1764029801504ce19141e18055002e0f8c2378bdb17ae214442d8665123d02a645d8015892a247c0278055092a005c1f1846f002a1764054802f089200b46738099116100b600a804f0bb2005c05488cd005a00ac01785c7199a1a041038d63067e0a1c6aa4681865e0cec6b6821b1a8d171e466828d0516171c72b802b192e0cf444f81191b65171e015802f06720cfc1034017802e171c496461f892a247a2e3c0510642490407645b9851636322c4c6dd064e173224ac72508bf005c496444181be131c6c043e780f6459a1f2c64b08be14448c140219a8a322408c8da4802f028446685890042005c2ec804f005e014c1f288bb04ce16e43c38df287cb0f944928589002e247c5a88643005600bc0188441092a471c488888d0c5a20ec2c285a50cc6199c30d84452316238c46a840b16b64cda1f2c589002e1764027802b005e014c2e3826707ce2d4402780170bb2014c2e382670882247c8c583e511a90f9e17c933707cd171e2c48021005a00bc69585b91be60a2416c8df08b7300ac0178c77005a34ac19e8fcb1b1916260108017123e2d443218241048622ec99a82f9060a227c46a830f038609ac1e087130d021ed42dc82908043005c48f8b510bb2013c016802b005e00c402980210482099c19d833f266e0a8446683e7124a1b1c35a8495122218b42c2920f0b4a073446a830f07820a1c9644495a2a21106187918b11a90f9e00b891f16a2190c01580310e5a220448389110b12186442c8665088a1144471862f0815008600b891f16a2008412188bb266a0c1c17c8305119a235418783e590c2088e7ca88910fd90086010801716a21c3c24a89250e621b1c11183e710b1088e22086c7002e247c5a886430e0600bc01886630cca16945a28add0b0a088c471862d07d20f9445d8bd32121110600b891f0c36187447188bb266a29cc5ad88d48447110447786af10e6200c33186650b4a16b456e891911c60fa47b488e92132088c47a4495802e247c5a886430e5a162442c849512221af4220c02f006211042c3861725ad16265a88885217e22c224ac61911de241c028803100aa198c33285a50b4e15a4225891911d2432447a84df097e3912010c89f002e247c5a8802d005600bc010849506760cfc15088cd051a0a2c64944958056125412188bb266a0c141838339065e2354466830f0516325224ac02d005600bc24a8207190e22ec17f878711aa160603d8efc892b00ac19c8c85051602844664021802e247c5a8802d0056008462b849511aa1d844668787050e22ec62a833f26691256015802d18ae00bc18782fd18b212544664021805a00ac19d832f18a63164121830f11760c1446a401796a21764016802b002e014c4268021014223342c0889f0b1207840af89110b8e23bc0c980df18a2085c1978c588b1316045a8889f065e0cf42c48d728b73037c47745818e561604010884d00a200ac02a89250b72078439788ef09ce0ba465145b996a2160405088cd124a1b1c1e088d5005e0c647028589862622c22c0c84d05f216042dc402180420be42c485b98c3e23322c4c021109a1606140878680432d4432e85d9002e00bc01880530142233401085811222249431285c70b0a1b1c35a85890326169434a869d0782235418c82bf05821bb443983e7910a430c45843c184d642ca010c0a1119a2d4442681bf0c861c0c310815f1fda1d043cc87e11db6431c1d283c1112600b40158021005e1cac19c832f067a0cec4928df11bea36346958c770b720b1418980b902323dda1e0c3c1005600bc0188df318f219f433a83e70816238a426c84d005600bc42b88ba909b22ec426872b12492136015802f16b6213446a4b5b8d8e0be45a890b304d60c1c4664b518bb2231a56ec02f00624d82539c02b005e073418291ae8eff037c99e45c78c4a171a3b0c02d005e01ec1818efc8b8f00bc01885c68e7b349c6be852f1b0517664778051009e00b4015802f006201542ec908f14e6233445d877f1222057c3b08787113e1cf406f88e307aa34dc07684f70a1e146c56e47618bb229cc45d908f119a1dfc488815f11de1d84016802f113e037c69a872d0a0d1dfe3b086bd16a2238c2ec8a731176423c46688ef005a00ac44f80df00fa318433dc72d0a1917664778761005a00ac017803100a601547e2867b119a227c06f8b5b117607247e6888127824f2448f89110bb218bc3bf88e306c235d25adc89f119a00b4015802f03b60c247a58c57122201f435e8b5111c52d66446883b267d2d4601780310c5616225a3c6370cc529660e9832525e52206017803114b11dfe2d285a7110119ee3b08fc5119a0be498388d505f619ec45d4581806224442c0891e8ec31d845a3802b005e238c45d81c9279d1d864928b4711c61dfc3b0888b16a11d864778925168e238c5ad88d506360284466877f0d8e1acc017803100a6))) (q (q (ReplayFast.packedGroup 6 0xa241468dfa91fb03dc47e4b7182062dc25a8c1a926e926c613d8b508f0b11ec3c24939927201f44d84dbf88f62472555cb3d08a2112c5554dbda1524daa6d2c5eb213d365e1ac801e9aeb16b41714741878e1d026b9c07b0ac21b840714d6987a63d026abc1c91a67157c3168614852b01ec14a4d1f82a605ca673c1a9004a03cc8934ccd81ea03e407d8d1a99671834302843c992b01c403b823a92d300944b44c8581a20ed4921457b877a445a1b2c3a106ca11521a7c151045a0ee42bd8f1703da0f4c1a74c7980ba4fa263bc7a5219925769e990a7078925468b18ee50b21252606f815f1a6924ce499895d12a220cc4a44c6d8192018a635cc6319360a2c63e4c599f320baa62bc1af00c5315609c8a65269a209a4d2c139134a0baa628c1390f9130ae7a893e29793047c08e8d26971335c47388caf023e2e2253cd1ad14f2077c0f28c9094f329e463e4b899ae239c47068b891855172e2e58c6d1b7a047c68f45cb8b96046c5e44c4d994e35a408c8dc6986b39d46b4848d1cf930ae146894098470794610c569140d306e030805d09bd17162b483a50b89306632591ba982717c44128ffa98230bf41e04bfb9c0a39541458d5e97d713ec08945cb8b96357a5f3c139229909e613c817497bb3c5c1534879a07216b4341887897b706947de456b87be15aa2c7c5a7218d126e3658f37105242ec2c7849b0dd52f661e3845117af04e47cb84ee97a735a41458e089793347c08e8c58978f047c6354bb9a63222325d9c65303a60c940c888d51efe01c411f4baf80be41da5d0c1b503720a9a5c5c26b14f9290e31e863714852b3e06881f300da496a2c1c61b1076160c2fc4a8b8906146c09845eb8bde17ac567478783a60c943c349238abe1af4356491da08e17c2482c6cd13c51f3e31692a68e7309d41514373804a03c405f8738828b069c1b9409b8162051404d45f1911e1c544478717171619042f8868b111e1fb4491852d0e1e24143e784e9123a149c1768e97064a2a2a48ecb8b111e3d5c3f68923166e1b3c48e4b8b911e1fb449186431491248e395888f21b2248a5c4ccaf03ca38325c1c69105cd248e38a86cf1eae3d7c38b864311a524767b08b0e920b14b485748d396722c4c5268f6115ad232e8de80c4917303ec91143dd83564d9a1c6c3bd08e9063e3288f55071a43240c781af026224641ee905708860ef406580eb00c504c68648f55035e063c1c686e10ca204c425d810307b200542214013806a004c0c0479d84864c223b7c70528610a4606b91cb206611ca094c62b0e1a18547a081d92362007a093c923024e0c1418180290046009c012884b236e039c69a8c4f1a661004286412782520c1c17c8023004e009444e88d3119609ac093876b0f6e0a4435d88ec82530be40118027004a241444e88d311720704395891d0c3a07ac3ce876f025204e44574b8180d60442436c86d1e9a3ff2491c72d12452dfe36a935496f305f442547eb8ed2222200ac0150fd52dce00a8c1088cf0054233456b802a15aa5b8c01524b1055e00a8156826300540984b6b802a4f425b2c01527d90da600a836896bb00549da4b5b802a4b4a5a8c0151fe52d1600a92fc95db00549714add802a3eb20c4c015031129ce00a918e94c30054947492d802a3b42492c0151ed5247e00a8f02873300541cc4919802a3fc2488c015202121fe00a887e84bb005412e4907802a3f6a1ecc01507b1240600a8eec87a700541e9401f802a007a031c01500c523ee386870b022923d610681cf039a0442477c44d1e9a50ba474c1391bd5238e32086cf0e223bbc77d48df8cae193c0c947858a5a1e12310c621280122de03d88b68a671c1429945b78d9e16da09ac30d026922c632588b08c4701dc31140878892021a46dc70d20d10cde1de8b70865b0cdc196414f8c86053a46cc6b321310a3e35d828e91230bec44845538456154a46ac32515d900160f280048303065c0c0416b864605aa04dc0b10135233603d9074918f01ec82f48bd80f6461a151c07b05450aa603d82a8854b01ec15246c380f61b0a12bc31f04ae061c11a48bb80f640b212fc30d04bd22de13a920a85eb4a4c17a48b187a24cc244fc62724c905c6316817091271ac46df4833862620ca147c26b051d224635c8ba08d271c1434948818c022982430c6cf1dd1217636392c886c700a41b1485b8c364d7242bc351249921463fc884d8b323fd23fcc07b244d1f8677881108f6b1aec8774787802a043c30483db27111d8600a939c8e8343047c346ed8bf6180421e468186323a5a062c45b202610ec062912a8c8b46d49ca4623802a075c00f42a780f60a9a30fc101243e0ab22ecc02301621ce216dc2db2215171e02d80590bb91256365863906f216b42c787f9083111be31c844b0b5a221c8bb866688bf3a2468284171d1d083e01280231899079e00a939d02cd02a630c86cb0986506a050c63910761fec2249048810f0f0c31c841880ab18740df824303cd014e31781cf010e082a028c06b2622447a027c3250c9a00c60e98236805f0cc4831402d9f8200560508014805717ec305820e802f335410e8d96802b125448f845f0e462494054804f00aa005c24a845f0e4e11cc39180150bb20144017803100a600b401585a50b6611bc45e88db11be112c2c284e711b218b41748267116e) (ReplayFast.packedGroup 6 0x14c2868507060a18bc1ea84830e16136c36a84d91d9249dc205816f82de0dc2044c3052872027c28686ff00a60cbc183862f09b2136c11a816f05561ddc04481ba80a70cf402941fb916a400c45440538e46027c92785070df21b542418d15065e04440388167021209d432e809f09b244bc05880190a1a0fdc01182690df20fec77c8507088a1bfc37282f9097a313c184805302b60aac9248235225212bc5458be103f627345828a330626316a0fdc1fb147e2cac54d8a6d23be2c920fdcc5b03f614c441787b703ba288c543830f14a507ee49d89af0446257a04fc09f1b42027c61f81fb1bf11f463e8897c9b43040c95b4ca98cba1cc261fc09f182b1974406832f24821cc204fc09f0df612b46fc4c0f8d563e7247cc0f111f1049e37281268f3b18743ce4b7f81fe3052255c4ab1b1d2dde0d28dba96cb030461f4163832e058a1aec64b06b92bb626b8b7e925b06ac654477783924f22231c6b308c5058601381608b5f0c94576414581860512159c70d1259041e36f8b64813f197426c87771ca2136c37f8da1065e0cf42098009005230ec5d48bdf17da303c0d380f7074a027c042842b0566307204fcbdf034e0024014855f0ac2041c5bb821b025600cc2d7809e9ca311ac8968e509df734dc0f08c62998b38640f08cc48eef197477d84ad0eed3bf654f85a71539383e7a2819f1c1d088e18882229df71be4254919302293b266b686ac9d37345408a4c5b9d1635c47308c5b1d35088e11182e68eef3bac3bb846a9a1300dc0198d08856700dc1594e51a57a37226fccebd1ca2197c7644da18df64ada6c7c60d0c0a10fa627cdf9189d345638690aa99e3197c68a4c8184323202672cdfb236e36ea664ccc919e20a2c6724d8da0da15b26bbcd8f1b1a06846d04cb5996a35da5a3cf3f1e862d1a777ce9122c2390a3b2d23b0eca48d2776c5fb0c0608da5d8cdef176236b2774cb5d270536666cc80c1017e392a6cccdad018637826c4cd991b65036606c8d889d0735346c5865f1af938fe71f8e830cbe39e273acb8118c1395694d8c609a6b359c6ac82871a6935ee37c87308f9f1f3c6ef4cb9999e330c32f89dd0f9f35ec08c8cb882df1f3c0b782011ca939168a586649b97186430e8a069b4f0bfc4d94da3819640aa661ccc31bd915ce2b985d49a97186c4b740b19a9602c2645cc8b1b4d36268f780629a83281c2d38a0c99db3504676448989fa12226b6c06b05e20442634cc691b9535561ea907e9a8335546a082871a55352e05f8e448cd317eca03414d8cd239d2009c14d0025350e4b78d19889225e212fc48104bd097612e930c995706cc8214c6fa3e2082a634ccab023235b2629cc6918de314c08e8d4298d3368c634811f1a31321e123930498df046408d8c8698bb31746378d209987362408c8cc2999f352c6d54bdd97ba2ad263acc6d18e931266248cce9a97323c08c8d4a9d6717f430684069b9317f4306840e84f309e415242a19d66372211fc2b7047d09e613c82a09d8b09d41524d9fa36e410c15f4d6b8e461c9c26e4d5599da0a341448df09a8f0cbc39044e380b6015c2714c979aaa046464b4c8b991604646a34ca982a2237a627cc4f1d8a37c40d18e3893bb367c6ef45af8b5e16d44ee4c6f823e31ba636d317195204646b54c5d8236047462e41b7836e31b2255c4ab19653b6610b821b19a532d608c8cb49da703dc7904ed183de07fc30a4ebf866a1c82046d26701193a066f68e8102363622759cda30cbe3702719c601210932b62fd93d898c331847198d2490d31ad44348cac98c34cac08e811b18c138ce9938c7098eb3724694811f18e90ec61d8839483e307c48384df38c5e1032624c1191891298e13a82a694b7296c2248a62837706ec0314ced9be638cc1458d4298b70e7c7e84b2d95562ca24fed1330bb916e668c85b91b411f4e30e89fc88071f4c2018b2c97c300dc01a803319d907de88781b103ee410c3564023804a00a40118c5a809749240258eb28ccf199c5f04a578cba26442258a56941716cc5054c4f9d8a3afa333c0bf0ccd2f8633380c3017631ba5e8c025004e008c6274bb18cbe37825a7c009040e2d3c5e88be118462ec22e1c6030b85367e6d5865f1bd919a605f86689a43367c6904e759cea19a26c7c19f034a363a73ac0c31ce93b160d3819f034a37e47014ebf9bf236ea759c5650d5937e60ca91c11bf536ee0d081a91bf1367e68c865f1a5136666d0865f1b7517662ec8759222933d63c1816499bb33746ae81a31a5933760d081a91a7133562978e4e91f3333447c4c479b32367a333c66701720304645466798d202f46d340b18cce33540588c689887310c6238c3f817a02dc61f4c4798de02c466e4c43817203040598c468cd343fc87e8cf4811f0ed40474667817202cc62145e18cd21784333408f81a2023a744cb4506b1242e48584749ceb02d466e4e5787363aca1d6c3ad00c5395606c80629c8f3afc2978ec4984307846104e45816a02ec61f429b85ba1cc2047c29b011d2ffe1d58bfe9c471d3c000807e998f085c10d8cc69c43034423a4e1b8c4e50ca272c3b1095e040c2724c398a5a1c2c2838c389c271c2438585249c1317f4306840a9bf737ec70481a70332388a704cdfb1c36067471c4dfb833606a40d28e209b3306740d48d989b3f367c0cd8dba9ba7)) (q (ReplayFast.packedGroup 6 0x647a78f1880330c6439886bd1e4e174c2168b810222006407381731cea29e44a34153863e0c64015806d06161114398877102a616942168e7f116a372c17a442d8e621c2c27e82b50de90bd657788b11169054e39887710dae0bd48a7943502a6140217ac3d507b611aa0a9c0e706161c2c2168529084e167448382f50c0618c41ff8c6112be24fc0a989ae805701b4516802b23160d14129870b1a7a13f439886d701c62b3c0738e7512be24c41868311129d00ae036873110ae1af4316870b2316462445b8f2727362e0408886690056006494f485780da1cc48c588b70c5e103e1ea870b273610b45c08501081e215c8a7442d885a14a2516c333145a18b48c58a37970223d2516cf4f145928c68c58b80945b462c51646f58dee1bd43564a2d866601b439880ed00ba40640888b81003205dc10348b5a102269a0a9c6af1486054c4448ee3145a3a047f38efd1fc6403c45a85a714f528b6771895f201e256a483cb37167e1b344d39081120d22de5d780ec91632d643f6489f81a2447a3c4c06d0e61191602d942a89b73f2438184db0c8a294c54a8a9d151e1b3c9e98479097e057c4458a7d050637f2322c31105f626f226dc9b3062227ea22ec27d0dae248a176c9f905da27ea1b8c4db06e10e7e1cf8ea881c701ec071443d9c8e37b2203cd11025637921f9c3f3098e12fc51b43f39462130c516415394861c5a036c70b07e6054c69e84fd0a52101c21e862700da4e1221ec3f302a634f427e8407087a0fcc0a989af12760c64567831308634c1c4a6415382a60fcc218892507ad10c61f984fd080e10c421ed3871be110c61f992a50fe61cac4a689ab135e261c49d84c706260c6474944078c52098478a85290f1101b6313864b113e22c4036864508610fce385845d07e6189c9c28d3d228a0f54535929b0c4e101c93b85290c9624ac21e924d272a10c2376c2cf116d0fce22e8d3d0e1613fc1f9825b258649d43768c61264a0c7c1a246ed9a7a13fc38592c30e5637e412d831f059e0d121f9c45d1a7a29ac93a83f31be23184072805f00ae14a427e870b0c9649dc9cd902b0dda35cc1c943f39b8a34f427e870b07e537163958df89b7724c4663c31312990fce3958d3d135e13541f98acf0c4a3712535c45d1a7a14a439bc629198d11b6135873688cb0064850445d88da054e22e846108ca189c1ea870b048e14043368677181a1a6c949801f0396054c936925d2431117622e852891c736ec4c64673a3f20a92236ce0d08da039438586730cda4a4c5358c61135e262c4bc898711c625ba535ca6b23ad0ebe1da83af06b137e66fc89ae87e726bc26a8d7307e538363398cc687e7261c4b789af133a26ac1f989a285af0b5c16a80629bf324ec4af89ab128e30fc4ad4acf9d263a3c2978dcc89ab13544e08a278626289a26ac31109a90bb61358f111ffe0bb23c4c70b0a0234f43048acf0f1129064a693f7144d22d64ef8a9d148222d453a4be5a42e01ac5f24df181ce49d46304dc58a52192c17a4b8b8e0e2e2a6ddc4bf1cf52c0e31b884291cf131c581438d91ce0e326d5c4270a51369673d8dc50a5e39da69ecd3d1bd51716232846100c511b602f846c8347068c2e24da18396007a69ecebd0a5e3b0a567cacf1c65332e3858f70998f1c2c325939a99230f2c40f93f8991f2ca40ae8aea95132a342238a88990335c4730828b1c1930363368c0c80df48d404892b100de10fa624cd4d02323242622cc4919c13106622821704363102622cc811889316e6638d3d0432332a4fac28b03c227d22e1c6270c2607642e1840f08ca022a61fc311221a3b9486c4c1588f63692606c6730c29110e3258442954702fc05c8c909497292c6d580bb18e1292e05f80b9191d241e5508a7f07822922319c6b50d66299a26cca4b09b218cc35486990daa079a26ccaa3060e18cc19d832f193e136430786a90bfa21fc10580590356241a551c30905ba18cc354855f0aca136408482a71e2e05d402c832f120d292e3198507095a30da4fecf952509279e38186cd205e3e0a495c627275118ce391872b0c65249e13586cd23c122a600c81108c670cf40298b2715fa269c3198303021229fc06f892a8c67014c57e89a7167e0cbc550892704da29fc31980df0a1a22a2493c2f90ea227942798b1c8c67014c5508afd134e2cfc17c84bd061209b453f826b0d76037c49389e728163c3c59b86330d9a30344f249e79542292426d8643038642cc38986891f5124ae4f281391a4a42dc693492795fa269c06f8507115322a46b748b5829e40c2454caa1105f0c444f244db95420c3c52443719546279c1868a4a80a70cec029409f8d3a0afa029c053013e0dc495e8c9f1e590dc6197833900a6197434f86050c1a183c35484ad12562dcc221823b2252249a029c053013e19741b88731065e0efc95b924f00ba27f21b8c6fb00a7014c60a83710a1a027a1b8c0530cba1cc419786db095a040c390939f08220dbc936806b060a04420ddd41313d105be0d181a91bf60aac6f84089850205e2029c33d013e143428383d50daa1be4241870b00a61364044851b1a2a05bc18482951d9249dc088925d00e2104421f416f8daa1c2c2418d1507aa136c26c862f1d9249dc088840b00e205ba044c09f0a0e1b5437c8483011234543a8830881130224810809f0df2) (ReplayFast.packedGroup 6 0x3d9a6accd5901e203e46c24d599bd203d46944c8d991a36a26a9cd710232373a650cd63194204646e044298852196a6a6d39f0815352608c8cbe9a8b351471a828b1be9334e2cc8a4699270ce41a08c60945b28b4669440f8cda103a01cc0bf0071288664993131441295e52b8d5a944328846d84a1f842e287a67ece251c76086467e4d1f9a3e39f263fcc7f1a7604646cd4d318e1a4e5a66cc21b203d333650e86e9192532366a48119191908160d486e9199a3ec40198cd883eb07d410286148ecb102498587652641348e1d3839b1d5d33ae01280271a2d3336374937c87430e846758ebb074a3a7a498c9310b32171a1d0c3a7074123e647c8ccd1a45328e6518e3e9a4736d468dc0f301ee348a1d0c3a107523a92679ce4f034e3b1a675c3a307563a82670c3a708aa3e9c2694ca39d06046c5d84a1d943a370a5e3cbc71a3a03d46e14c9b806a00cc6754bc781f203c46b24a21978e346a143cdd31a620a1c6a94a1f843633aa50ecd650232328a50dc5950cb528666308c7d188a0cec6704a17943a286c50b8a1f14421cec50c4a579b72046464d44d3874e134a4c8ca571321297670e8cf294af14b452b8a5c91371b4444d4cbd9b02379408c8cbc91c712fc4714d1f9cf214bc6e34141898a0502172c30f13fa0b92688c8591a1722149b84a939c6e37dc1458d4c93f727ec5498a5293f70c0417e89fa985730ac4444ce18436333a66dc6191b190e5e7a18ffc86ab0d541cb4cc180fa037c2608c5e8de301f43784c999ab236dc08c8c989927324c95c8db0996b039c6304c7d85de3f82037c64b246a3f7c0374393803a0e4a626c6e126f648e41c48a728e671ccc1334c49950e0c0450a4c41904a223c3b941e98c3a090c0df81e897a715643a549e78ab2279a5e4c80711b12ebe9f88f531e8d100e201931c95270bf417f89f88f7b1b1c3678a928e6b1cd43de4bab84160c223a5c26b0e9521a6135886897270904991474b81be1d2a517cb2902ba28ba5c1cb8326a5052e35b814a96b31b4c32980a18c360282584c4490ee916de13585b686bb189c7ef8edf06b92bbe782909295bf47e41534ac98da61af48b54ac5996a3762561c0b726012aae20f8a9d9dca0a4254acbab172604645b04a7d97a6396a535cc491b59290e65d8d7d0232378213fcc4d179231cc08d8c6282b3075c13f81589483333c10d8c44945b316c08c8c40932b086c10e8e1e92f701f4635494b80fa31f20b7cb7702de380c0cf8e38927f1b743928321246211ca49bcac3098e2b22498c3b32456315a0b7c1a702dd241e004835b1c1123f66db8d250516364a471cac509862b0a239c05f00ae11ca45dcaab098e130c56f844b158522de6ab81c923b11c0634c869f0e0122c630086090cfd225e16e89bc80d301a4908818b003d215e01b80331a1519a621c92ab0875136e36b80e2880f101c74944cb83321ec2236c6030c1619fa1c6c0370066336a16ec9b305f6270208ec019023a149461b411d80321d8408e838d05ba215c601438d80120d6c5c08dc885bb1aa45f291f9112d047600c800906b6047416e8eb325f2372216ecc030ec21aa434c869f0abe15842b29275099611b45d491f30e560e3438082dd00d9132e6308df1264a03946b082a288db136c616411d80120d6c08e8c9f1b91047635486990d3e2f9408e87311de60b748e780e4823b2f9430785fd261e05b4302872b1f42098444f911f0cfe016c2654019823a11b400c93871cfe462c3344897859e0a9208ec46d00322e046f58e7f198204744c947898b6622ea3b8c31103f911b600c846d0ee21e2491a930706324a641a282cf204a31844c9477188da00643c480ed1f363d3c02e805707ae4c1c13d8319054a49b41a28d1f18c231e433e8995112e24dc4a583130ee1215e4c98a0505fe2a6a236c01908d91e267a78e75132511b68c588fb0a4a14a427f84fd10ae11b4961878890af22c48c5834504a6215a458d18b063e215a236c2cf08d9215e47d846d01c61b5c088807719961cc23c4c253063e00aa3b8ce931b9a397c6828e0b1d1e02cc1d388fc805700ac1a2446d93b62c2454d8a6d165628fc367846c8cd328144c9830114d9174e16c834489b7136c26384bf1311136e26d89848ba306a489344db898625ea207c0d1081e4ac216dc2db1a21103e82c83fe80330064207442da3f23182207c11505db44741eb42db9a1a14bc6704291861e3c42036c95f12b60bec4a3402b85b21cc200cc01905b21e2200cc06d003234f439884fd05b61af48c982db00560a4400c8acf1a7a01b43988da50d7a13f427f870b0dae3c9c2e885c901c62bbc29492770fc213541c9807125410b6e00c8291068a34f427e806d0e620b6c08791b30a52007c811884b260e06b491642db80560a441a28019159e34f403687311b4a13f438586d701c622d426d8aee852301b400c8731005634f418584fd1b4a1c2c36b831901c62bbc45a87ed11123b8c18f831906660c2c6d28a4105da090c72441538c3a251a00cc06d005600641a2873102a64c1c45b870b05b61af4148862b0cb24e6a16dc019068a01b4015873102a64c1c45b8771081e185c0738e550ee2054c983844512be0b6c73782f511c62c1217ac31112750b6e1208aef116a136c31b8bb90fd9054e06b929104ce1a8c0d682da803301b401581530666))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a64455872d0a0e41940dac60f0d5217f42b080dd0dfa0cdc5d081b50ec22eaa455cc9f0e5a21fe004835b1e591dde38d8c9f07e51c6e396924e8cf303ec07c8b9a8c3f043c00f461190fe0c22216c1ff003201ec216870d23f2187c466442d83fe2e047fb842c89932ca40ae84c88bb3045488e8f1c82c307840b045c3859e1ce20ffc33d03fd0cb664f91f907e507fe00c832d0e620ce419781ff0606142428e8114865b07fc19685c3095a07fc197833900320c0c1408c9f1fee2dcc05891f911f2176464c45c383fe0ce419780190a133d3c183869f0d52157c5ee44278dc612c407141ff867a07fa211cf451c1e2ddc71c41ffa3f200640ff830317010bb664b8db283ff00642e181ff05da1cc20ffc5c31f561c942e18423084e07fc28444278032170c21184f501c612dc21386270a19170e21180190606045427e832f06720cec2e183e70e61170e64c85c3022a13fc47d80190502303433394390bb319746678fe1188a086c23945c3a44a23e2176c2ed07cd11ce0d2824f1f6e0b1a211c60b0c22180c00c830327350e36471893685db13d428341f980120d6c93a92f91d65006600c8c9f03f107be02f805d0bb900660f781f90032462c937401983f201ac0f7918b24da015c00c873101da07d628e8112803307e40f7918b25f249b494d927506321c348a287250fe6006417981f5251a149c27b92251376323c5678e4904360b6a00cc6270632462c30383d7068a19fc00c84f705d9006602c805b0b860dbc00c89b10aee176c15884b521f507d60fc81ef231649d4313870d228a1c9432e926d00ae03a402c92f92536053418c82f306724a3421385270dc613dc27f9225096a367c0fa88f9191e04e45678e49087a35dc1c68ceb1bc6336466b8cdf0dd2108a220ccad040e38cc79c8176884f14947ac852888471afc7e988ad062624a208fd20116922e7c08f8b7a85df01e427f811283f307bc0fc86a90c1e0bbc17b924f067a039c1f9d1dd175107e692781f885df0c640f741ffa51a149a0fcc1f903fe0bbc39883f324fa01c428f811287e741f40f7833523661cc41a09283244a0f5c2c483f300ee334c8d08fb302250fce2c48193234212d49c642ef83fe0d0c17781ff03f207bc1f98edd03de0d048d983d704f601dc23691a1096e044c15f89c5148d0fce21381fe85df0cd40ffccb503f30cf4073924f03f10086010865f196107e60ff81f903de0c14398833b06721c741f990e50cce1f3c6678c99034a07bc1778fe10e620bcc622823b0066086c21188f9145e32f422083a70896230a220c033197a0e9c2ec8c71025614bc4db43f3999e07bc1778fe10e62434417992a5188a08ec10d8423145e32f41f992412252285c0b98a4d11fa11044da4423897a108c02989b888473f84622812b244a37920ffc1f903de0bbc27b84fd09fe0cec398871b0a3e147438e8d151a62039c0ff8f29202907fe0ff87cf199e3f8462291c3043613743618a2f0c5622ec65e41ff88d618ac36141f983de0bcc38680e7249e108c39285250a4e07e43e790e503de493c19d8a4b01ce333c19c82ef244a12d469181fe8847039c0f782ef249e3f8432e82f3060a1c3427f833b06721c9460681f5199e199c64c87770f9e330c91288f9084632f4374852f1a4a31c43fe893906261afa211cb290dd232f20ffcc99034a3f8432e81ef0fe63114019821b244a28bc47c8cbd19b214bc10741f9884630320fac66b0ce234c20f7c0e703ea0d0c0fa811508e619dc38584ff09ee4a6c0fc81ef04c20cfc455851d0e3a07fc6998561170e19e45378e8091570984398467789ee3182239c33b03eb2e040fa90251fee324a1c7c4d515f507d608a81f50a3a46840fa838f0e3e0d121c7cb8108e619dc08a84f709fe07d428f851d0e160c2438e80e71be6076c3338ccf19321f3c0d28b2d13220b141c78cc30cbe09443d688ab16a2240c472844711c122ae47f88ab0272083a1c7c38f0e6f017c076438fa4ee0e3c81f855f0c5a4e6a239c677022a07d428f851d08e603b233bc72503e908f6145816083eb1cc411e8a5d03e908f6454811509ee49dc0fa8f6320fa039c39b823d13f639640b986770eee0db47038d671c7a32947398e7707d227d23bbc62727091cde0fa8629067a23d233bc1f5084f3d8c83e8adc847b0cf40fac73101ce045427b81f518c20c240fa811509ee1ddc32580e70e1608f49528427158a076c32e8ccf1932069405882510f5a1efc314867719864aa4673939b23b62e3a11ec11503ea18a43bb864b253a1cdc3078c6e83eb04543bb873109ee146c56981f524da08f4184801883eb2b4c32583db0e1607d46b24ad389ee00241ad8e1b223e227c91d805b15a632ca6b2c4f70a36047626e811c81273ca404947778e62045427b84ff0a52039c385865d1702333c6308c99065e0c240d281db0eee40846b280b10cee094466187ad0f7e4aa42568cbc9acb31841848777191e40840ed8ccf1932069432e85290cce1f3c91284b511f232f41d3852f1a12083c7c447778c5219349ff8d630eed07ce0f98d33055527169ca89c49aab0ea41d38e56938b1b0c852405380a635aa49cc939138907fe0ff80cf1c264c546aa8ed082170dbc0854d63916e46da461c8c3203d29760668e4c943f287c52e4d618d8e45cc3774a2d8436085c5164d5b9dda) (ReplayFast.packedGroup 6 0x2069028336801b00340028c3a801b0224006800523ea002c0448c8e80170014136872f00150186002911f07e5002e8fc80890ac2157c2ea8005001230b461d8b91091a0a8a002c00509be07cc040833f122d001600281f30016041406a861080170014046920503e6022433985650bfa00241ad8c9f0c1e002c10690a100c248342af81790502065478b84df0a0a20fc5858b69001200a461e8bef17fe30c2046cc9f0c1e17f4005820d0ce6137c046400b800a157c2b2800b053a230c0bc400b811200140f985fd0c0a19cc26f867b0cfe3c2c19c8505193e20fc32e8b0b001200a461e8bbd17de30c414486e903450016002834300160014307855f0bfa0374106811f07fa2d3c45681f90d520ff4154860f052e27ec19a82f6823f0374044800d0cf1037600284df03e6022434f86050bfa153c06e867f1d7e1cc206ec005019a002c30786a906820a948f8886e80170cf4002c0dd0016047c00286a905a60cfc00240dd800a4a6c0f984df000a0984040c0890d3e1814839873080170cec002c0090052183c2af85fd0ce6037464f820d023e20fc1fe8509169e22b40fc8a07000a0e9404085230ad219745a58b7d04a203c43d58e23130100160fc8009177e2e545b190f1033e0014078896906be002a14bc55f140e02242b08941128a250c2d490f081bb19cc34f86a9059a0a5c19780dc859b17f4302867303e6137c33d867f0a9e0ce441582cc8cf7022434f86051a8e1cc233cc90703e61432339c089001a18460f98c9f10fd183604489c885a70a945ea82d28a9f07cc78d45238112157c2b08a0716ae282c50445098c1e17f4104800906b6157c45d43fd8d52157c2b283fd02f10b3630786a90bfa0b3226fd24f03e715242a381f2854702242af8561133e0a8a1fec6fd054907ce2a691f90a76327c0f98089023e2cd461e872f132d0b4e5c3895a854702242af856114e10a2604480090abe00cc5ba8b6d121a2d9a0f9cc9f120e14ec34f86050c1e1aa42b085650ac6142c3b08b731b1e0ce4197833b047607cc8cb839100c246120f9c5092726184206ec6b703560afa044c08909be0372046c08d180d037616c87010eee0222046c0090abe30f45b08c231779022606e810905b207cc5ea8089170e1aa4153808d12b509b629f8c3683e7022406e86a90a460a8c0f9826d01b907ce0f98ba903e60374004835b0a461a6437d8c4f01120214395828905a507ce04480dd0d52148c0f982a382120a920f9c0dd04da1cac29185650112183c2fe82a303e60ff4106855f02f22e1c004835b0d32037437d8c4f107e0b4e04680090abe153c4aa835f12a507ce16981f30d52022433942d385a607ce15189070cf20374046800906b6181430686a50abe17f42b286990a461bec33f8bcb189e19ec0bc81f304da153c4d3800906b6037437d8bcb011219e4372802910aa1c6c5e180351f7519ee004835b0a461a6406e86fb189e2f2c2fe86050cfe022433c80e7170e153e04686e5001200a48f1889517e23b4c5d645238dfe037219bc0090052153a151c0890cf6037437f872d0d52148c19b826d05461cac1dd860f0abe17f42b287551c42016442343378112037437d86ff0d520a9439583368513300c5f6828917210cde1dd855f0eaa388402c91e902f60cdc601454f97523b4c5f645238bfa181406e86fb0cfe19ec04688aa866f00242af8c3b1776308c5af41f983be078c5a540898676037426c854f01120eec0fc42cd854e2eaa044c33700120d6c5e586790a4615842b180dd09b250f437280290abe15945d48c1d17be219c61d8037034e1bfc5f680f70e92068c4c087c11776076c04482cc8a9f0374291808d00120d6c37d854f0e523acc455c8670012157c4c1899906c225aa26cc4d709b120ae3b085068e372fa45e6865f17e11ade004835b0d3e1a9c352855f0aca1a6447b804a8a4703742a384d9246d0cde37d80dc836b136460d40dd81ba0b64380872d011a00241ad860d0bfa06d4072805d23ca0cdc205882a836b037416c870111561c6a06ec2d90e021cb4004835b0c1e1aa42fe88e1036a0a948f8852323ea0cdc4d483bd01ba0164437890a8a470b640da87010d520a948f88b870b4a023430785fd0e3611144d480dd0a460824004835b0abe15844aa895712a625644a086b711e62acc6e5863503c2363238dc8e10e3630a20dac8e105b21c04396800906b617f40da91f5066e26a41de8059193e242a0dad24f0a1a141c61483fd03692386396808d1325230e18380e691772e5c4908a85140d20ae8fa882a852f00241ad869f0d4e1a942af869903660a5c02548ad8012157c5aa8bb71842302a41fc085173202ec5a4482b8012157c4b2897c8dfb00241ad85fd0aca06cc8504679810a2e8c0618b988a0b19e441f8ba4811b1bf404684df86861bfc39686a920fa0cd4415910a811b023408486fc8237136426f408d811a141408f929718062ea408d8b908a0b1bf4396808d077613640fcc10309bd023637e8109011a327c54a408d8dfa1cb4004835b0d521bfc282808d09b20a949278eb317ca07e2282c00906b618342fe83f308161412046c6fd0e5a00241ad860d00d61c6c780808c895748ec25548ab9d320cda37ed1f90df9148e1fe85228dfb1bf41a087010eef1cb42af85611ec641f480546fd8eee30dc64f811f0d3e)) (q (ReplayFast.packedGroup 6 0x7bc18586370a16462c3b184f909f6043c104832d22464c1c0e98fe3067603b402b92f502fa062c00f835906ee1c44446888b1092201c2c98b3914f62c343bf8af8841326cc4f489d5137a273466089c683df07bc01082038ec62e020fcc3db26e500862e58c69067600820f7c333065e328a0a4c02118d104361c58a72820b0f2474a40e184fe08e46514039a3f200e206cd343167900e6393810d0a1600e4287872d01b20014285848303de0ecc49885a50e161d441fe8b81022201dc0388149077646542ca815712660384579893d12e225844a7830d1cd503860828dbb01c23cf436389aa82930ddc2d2830b04a216544d790f913450366396850b0072143c086852d065e0ce419d8461000a120c0f783b3126249dc47c875106c20c246b68b5d01d6076c333806500ee01c411a80d90f4e080c4998fd702921dec3a7807f18d507be25d86df03de3b32086c727021905a6899924127e90436002850b00721d44396850b0072143c1a38169021a0fcc24186e3232e0ecc07581f9068a097448883710b950436285833906760d8c00284830dc60d8434e82b71ada1f840388235021905a6199832f0a16120c104831b09f605a413f43478e5a142c01c850f074a0d1c1f982ec83f300141d9870b204e0ab4963859503f10fce241810f236613ec1f94347874a1cb428580390a1e0ccc18c8209800a142c241870b056a0aec25584c90ae215e43058209068d132636190a50ba90e9639683a50a1600e4287832f06720cec2308309000a120c3718361232e1a746b683b301d61f8403b807101b218b43d38b4115822b64a088b0488c3142c2878362874b1cb428580390a1e0e9423082ec89571c2c12844618a160ff6241810f09f60c641fe4447938226f44e682fd18690ff68d983f3803e0d641d98b450777409c7848344874b1cb428580390a1e0cbc19c833b074a0eec28543c99d2235c4743848d02fd0eee00284830dc60d8434e82b71ada1f84038823509aa047a1d2c50f06720cbc1b1c2f106c31b8c15f8931232d0d7e31b851101c21c4201cc5a50e5a00e439389a7135e18dc1698711111620a44d589871dae262a169c6c7079100e6396852d0a761c9c01c850b09f21c2c002827501c635cc5d085dd00be3b32154ca57278a29aa01cc50b09f213ec01c835f05da0aa4169834486bf00e41af4169a23e05a493a435f86320bb21a3d27504fd0bb65c0827e85a74b149838c7901d90aa608791b304f6007c1ac893107663e74370902682d3043c2e3864502d23ce400f865114360d6214ec319055100e619c833b065e00e2086c371023d00e601c82d30a1613ec2d2870b021a0c2414e8b81023e13541768875100a2d045828a870efe2c52176c2ed061a2a445538ed7152d043601c82d30a1613ec27c830505e649d4086811f065a0cde3fb8a15158209b403e8c5e865b0c4c5198a2314521bc44f842d38a1613ec38589e513da18dc169832d1e7a0cdc184829d09a90cde4f284fb09f20c141799275021a27544f489cd220e1304646432d9116201c4de89d513d21dfc4e640398a1600e4196927706122e0408f83370fee09b46c142ed85da28d219bc3110f7a169426a92c10392171c54f92f502fa109479b888b25b62a32196c4fb09f20c141799275021a047c1728b3f14a22a1c50a8ad9175e2b02176ca4f1dae28ea172c313148629245158449145104360878bb30b8e4bd4498818b1b2d00e647c89ed065a49dc18481db021a2e0417280230cce0bb464581a509aa084c96080392496375c6ea80370f61043693b89e5054604349608c690b8e447a196c30524ea290c172c10d13c90b4e36386cf13a50b36558844915950aa618f82a393da27a436389c1137630444de429d8cb2355c0e482371ee610e214bc1a50f610a261678ec484db2d049948b0484a3001415d86c303f315c49cd41f3800a0aea0d3c0051b0d068e0118551143a31fc64d819b26dd05e60029192823f354c657410d939611244e341058c6e19044ba40e192de269c30d888d1076346433040dd88b61d92046c64305c90226393893e810b1a842d7400d834a0032040c6a1181d018607d8d1a8097427c2f685ea80270ecc428400d85823392005c31112a100260138012800b0014005800d0112042a002c04b23f2001461d8c2d00122e442468089001a0d048fb8b008097002c3068e4d001b0014006800b011200241ad836f2112012c081806307763acc00580890ac2157c002908901c230ec2648c2500120204030896706c2111c1f4897309562d7a040c061011200242af808d12d90186044800b06de0182025c005001a002c044908901c230ec5d4808500120d6c2b085630546012c1f18eb30b8a118470d80ef021a0e445f68c1d03520d8a025c00d0096002c04480052112038461d836f01ba0186084806080970014006800b011242240708c3b0ac2157c00483a506de0d6c34f86a70d4a1a6457b8af1108a16ac0258281011223ac0028ba9010a2614040806081c302244e840dd8abe15844bf408d86c2266a006c005185a0024006848d23f22e42006c009000a002c04485610abe003426491f5175230b461b80e1183a0d1c01b80f9010a0e9401482a30cfa2f7c0d3804d0fb61f5c1b3808d093213442d4837e811b0034002800b011215842af84c9185a2b6c261832d1309) (ReplayFast.packedGroup 6 0x35c4089812b00e23342070c00d0e5a14ec2818feb0e5e07ec0708ae5160e2c7c58e847909821b3c9b883f1185e05fc44540e181c22cf458781370bde210a070c63701c22c0c36393eb15c507ee7f5826d16822c8458a8b050d96440c61791ed022a20849c38285150d05fe58c880710520a14315938100f629a2017c6370c7a2cda006c00d0a1649140bf800d005e49141ad872d0e5e25bc4c589ab130e269c46c880910161fc443e885b1dae25e42d285ad26f6268a0bfc50f047100be393802e81b32ce41bc8b12805f0034922850b0e5a14ec06c835b005e27340bf823913a905fe4f488d91006202c442887d1ffa3b5c4e583db07ca10e432881ba829300140fd40d98e5e14ec06c800d042a142a06cc005001a14ec922850b0e5a47e40fd850b09f649141ad8245270e052457e8a7f01b21b020a4c50b09f649141ad86370632462c3b182510d8e05243888a43111605fc5e482cc829310ec21c86690cb2194406485c7065a0522128cb01157e2a0c3788a12848b2cfc5608b41160a2c5446c880910161fc443e885b1dae2b642d684390ca22cea11cc6e3232d0856922927706da017c108cecd232e03b2102c2150421080e1ed934a83f709146c341ef860623320f5c63d0b520b8a006c72f0019068e55282ff1425051e90a86e6826f279436384ef104e20947ca888f2186292409b8aa125b63e0c56a88d5166d04de4f286c7218629241888ef51eae283c9e08b36820b2ce45d98a4c81c32c4c5818b4081271c9c4d740398c6a4f6a017c72713d900368fc800d134e001400680930e5a142c01c802f0ea226ac29683a105120b3c19d88f9130e262c450889d098236645d88cf31f7900be28584f5005d024e00689a7001a1c9c4d7850b0e5a003429d89ab0126038424186e3232e0ddc49d895b12be0c448e381fd111a251c424823910be268c8ca810481c31b1c31986371276261c4c5895b12be11e42608c2f2061024e002850b00721cb4006853b13561d8c18c827b021e024c37191971b0e0ddc0f786c303f60afc0be87e51345024e4b789871316130475c8ea2805f0014289870b01c635cc36289af0a26143c288802f06be16b44d1402f92da26b44c4897716122682006c0390a160384393800d0a760014017828107421d4414482cf065e0cec18388f90126199c01189e5026e2cfc188811e826f2344154400d8e4e1cb407080390a5a14ec4f28203001a04dc59f811f06222a82006c50b026e2794101827b231613e427d810f04fe0ce419d88f914ae00340a386e3232e0afc1bb81ef02fa46dc0d18a81157a25ec50841a38fca2cda0a3cb3d074203b402f8057028e2c443ff8aff0982360a0a3c667023e290c0118147082631347d28d91006a1f9448a414785ca4054891823503160e546cb4137967a0cc41978319116a2e046668c7481c3001409b850b007214ec396872701c21d440d1814705d9068e00287510dc609ec6c3831923161b0c0fd82bf236e161430183d7028f0cec3fb8e8281c30e840d1814701c20a0414482cf067623e40498023125e199c15440e1861203820a3c147060e0a220a3c205028e094c12887f7150e2aa458a826d03d62c12128c7fd1d05051e57d814717020084128825710061f1c554825514a1095e12b830d14aa2a5c3bf8a9084af289451d877f14690946527830d154d051e5c08146840b27ac4df89d7139e270c06f84c103d71c1c5c6874a83474e1c8c58763066d051e199832f18a631d432f8c5d194100be18182770b020a940d98331005e41548d98603214104de002872d0a1600e429d852d03d61b8c8cb8751028e04dc18f81a304a2081418482ec840b0c441298a53151e037c74141a3800a448c18f83770ea21b8c13d8763260e043c19c833b057e05f40c5801f070e290c74187e502fe037c52d4137800a142c24186e30ea2465c24c820509aa09441988333065e0ae411c88f913f60a8493a8111026e31b45108071199a068a128cb81004108e6002870b06660cbc15d86c30c5a28da102c00506ee1d44371827b1b0e0c643b1810f0d8600840f7831303f60afc0be87e5148907ee8c5831906720b5477391b302e6180c2c24147800a07ac285875109321c3c1d0829d03f6084c8918147040a076c12989bd088e22cc4e689c7115e06ec19c80df1ab235fc6a78d5d08a60a5a102c3a1112e0c245e392750222008c63a8a1d194201c432f8c4318a6081419f8a20828f084c1d082df0ec64c1c011802106720cec18a88f90cce1f543ca87bf0ef2051c6d78d211b121d1c16380df114d07ee00286e3232e1d4438781fb0545082630483e114e6167a0fdc0050ea21c3c14e918b0ec6043c0f789bd139a271c4d981bb01be01f463241ef84f61b8c1c58a73168a0afc19c91b283d71c3c1d081ef05020a249c38275059e0cbc19d830711f20a9c0f582390412008c01086670622235c15441eb84ea0b3c153815b05120c1c3e982f9270e142c4f489d5139a271c4e089b300fa07040f587991e6e20a40fd8ed7224606ea11cc289060e0cbc26a80930041082691d809104ae470c23241fb84ea0b3c1538289060e0cec140870b0126008c33384f91ae607ec1ee8dfb0e8e488c3be81471b1107be38181ef04121354891823906222a945298a8f153e037c2d68d8a847327a44ea89bd139a27045e989e28413))) (q (q (ReplayFast.packedGroup 6 0x15a44468527097a1fc4241928906b60a4a307c6010ad61b5449d89791a321cb41e186390c360fb44a686530142223438b89930616183c0834601893a26ba2b5c49d135e24ec4bc8d1913160f0c7fe877507da22344d18b59129912564d184951315127624e83e30a76143224ec49d0e4626aa24ec9790dca12744c387270fa21cec4c7449d930e1b9468c83e30cba1c9c23582e91d6e014c26e836f1cee1b6c241927b093a447c2b586010c260c74199820d00d918b617485308ae30c3c12185708b0b090c2c245fd8c5617f230ac17d02a9184630c87888c1f216443188850fea1cfc830460d8a960032302cecd057d17f61e883308bef444418889fc8bdb112c36691488b770c849d5422384d6088a2a4ca9d0a91167e2cf8dce89170c443f642d1891636e20b6c2d102da1ce2285c6e301c5129626b843a831f2ad43718f4e824b049487a8f8281271b7455a403981261cbc2f686c70bee143c8c0893b134e352c252887b10e6212441d888525b6430c4bc894d031e0f6c32c8039134512966a5889d11421b1c4c386b3097a14b437786eb0b5a16ec4d185ef1a86161428584a48bef263c2f686c7130e1acc25e89a70bee14540c789a30b5a1bac68588728bef261c23d85ed0d8e25e41e5881f25b517be28a818e8bdb135c4d54285954636b405d8c7283cf09ec14281e7010a03b402b902a8b330e2c1d986f70b3212cc7fa45eb874e0eac75645db896a36aa2a6c4d9246d15263218f908a8f47e480c453b8a7615242a685470875037646580dc8b9b137469e45af8e4e276a2d5ccd51c95122e2458e668b3f3a542978e90807318d42d68039233619822cacab507ba2b7a2c9c72300310a6e181829b0689039607286768b0f379c6a48d828b0b18dc72245818c324f7a2b8cbb9238d15a677f87108acb31dc44645638c564e122b0c3190159110e31c940e83af043c1ed851b0e16192c31281370662188c0eb838705c2368c221455f89061c2c36a89228aab1b1c8c691c6854f1aac1678109054d154688389e48a9f01ec53080e0839718bc0e581368297169c0a5453d8d764d021f6c64101320fb2056c413015a20ca29cc7f901c1148e411888d15c213c2285c0f7017e2f6a284c6591fdd13ae411888d09d50f361e683608a0b447495d44e78a3a35aa26fc723191d06362549236820f1b8c7c581910ca606340ea810689b70f1c96f44d186de1364780411b8236139a1c9c3b319a616641c944c9840e32b471988b68957448400e929e891714bc7344465923a17c43448691104a13bc2fb85ef27c1118e26c943688c319643298f1e88a7435c593406d93f601b21ffc53d07fd106e1298d028527248c35e8587237e1a8c1498caa87db106c3fd83ec888f186c9a2442d897e10b221dc00d0aa90fd682e83f5015910e60e0826b05f63162219c30d06262582216c8171ee9109e87d85da881f13f41dd42d385a6263436589ac839f073c6d040179db2005a11fc1f3047d0ffe29c800c87fb46ec21d865128790f6640a889a85c30f64170801e853f0a7c3b343f580ea04da1f9c63b038642e4347876e801b152400643f1a6fe21621f3c0cb20290016002842687cb00146ad43cf800a10b21e6c0051a610f26002840e8777001426d43a5800a4e3a1c5c0050de90dc60028c0c86c7001466540e3800a038a1b0c00527350d7e0028e9a83e300140f8434f800a35a214ac00505290d1e002834e825300140944337800a0fd2198c00511b507b600281ec855b0014156432d800a3b2a18ac0050ea1059e0028166822f001408b42ff800a3d9a172c00525250b36002928a858f001485842c5800a4d42161c0051e190aee00292c28553001494642a3800a231a150c00508650a4e0028292853b00148dc4297800a1d4a142c0051de109c6002914484df0014874426d800a0f9a12ec0051ded095e00283fe848b00147fc4239800a21c209bc0050c29038600286ac801b003428180e1026e263a0bfc1c3201d04de39380e10e5a1cbc4d789871356122c4d340e18e4e0382082c119189503860068503020a27640bf872d001a140c0828b1f0d8e038411c8acd0c824b6c4448ee3026e2a6418887ef22c629a450186ec826f0034281810515ca14ec9c3831914d2039c06f81368473140c57290a30e5e08e458e8b1b163e1acc122888d11162124414936526c605f4160827b04d909167c18b1a820b0414396817f01c2003428182850e5e0974446888b111221247a882571fd6428c1228829100e27a44e688b3115e27044f289e3037611ec35986932176118c9b184f104de09c480d82c7079a0f3c39a425d8e5e0972142c72d02fe0384006872f04ba22344458889109220a47a882572146278c4f489cd13ca4b949b286b304d205f49b182c104db1b8c7e3425d93d24dc44f2425193d2095c62089ca820b0034281811502fe1cb4070800d0e5e09741288825111e42fc7c1810526e21dcc56a425d89320f8c296841321464e1c12e888d1116222441d88291ea213b453284ef0d061a2447888ed16022be45338afd0bce4d8c2d69323267e0b0c16286eb01864c0a12ed0bf1f06234c9b88b3684af27346e889ca84a347345328ac6848b1b1c36689e08473140c08a421582fa1b8c2e6417f801a140c0bf811483f70be4376417f8a76140c4f693870632039c3fb81379a4e) (ReplayFast.packedGroup 6 0x33a20fbc65905c907b63358671026d0356386822901960bfc06a41b7801a3df20d9c99519de085c67c41a9a34203fc01341a181be31520bcc08502f1067615192770a9d060e00c893a818b460428883db0e16140c3158f7b018a116c206824700d60dac137836907f2074490840b5816a06940c14199919a09e431280be832f3b144ad419584fa4f520c2ca5101322b620c1c21b0f6105d63298f8082cb3d6c46f858882c746cc220415d839208342ff84c8828720746ff828d1cb104d629d87308253189c2054101a36622a207ec72b0e5e323c1a1872b0e5e0f3c13080fd0676395433e81091a7903f68fc834304c21cac07e929b06860cec13f40fd87fe0f3a05dd3072055020e05d821b22f6020a07cc4fd054502a64bc89ab0152269a07bc96f0296269a078ce13081e149206bc6491116204c25040d58156192c12240d394820302067ce271c86086468340cd890e0d62016c52f0059032662489ae818331f463040bf91f60d8205ec29503ed02e61ce85ea81270c8404940b78a8a1832059c70710d1027e3828c1481370f4c094409781fe0cb2047cb1d154204d456a40698622289a028c28717f5012634a809e808f08ac7834043877e315a016c0f901822b9c0ae8ce080530eac7e94027819a014479740258a960352009c04701ee2ff40098bc1005204041578bf3004e2fd40218b85004a06540ce819918122f3c7bc891f01a603240678bf9173a2dbc5a9852f023204ac10e809a804b010c5c28025004e2fd4014810100262f0401a80f717fa011c2ae855b0ab2060c3c9878b0f221f6c02481b300d22f3c0168bf9074e44ec3a28b53015e02dc1d68b6f17ee444c209837c805b0ed406b802c80d300a402481b30aba15640098bc103061e2c3bc8043170a00940138bf5055e2fcc01a80f717fa011c9598bf9076a2b740168b9d01a2032c5a98b6f0256050a024c55d0ab2004c5e081830f1a1e0c0138bf50052040407b8bfd0aae2ed40b181db00920e9c1d58bf91812247c0dc8bcf011e07845a940498aba15640098bc103061e343c18557176a058c01480430f2620043c88b85004a009c5fa8101006a011c3a280af178a30242df824b0091010e0148013178215742ac855701ce44d41408bb5032e446a013c02723f22e12013c0f717fa0e8c01482af17e6004c5e0855d0ab2009c3ef8791030606140cc8213043a2f3c94c8b6e8053004c5e080f717fa15742ac8be30336060c3c687b323f22e140148bf50746009a014cbe300262f040cd855d0ab2060c3c680f717fa1e4c4008029181247e45c28ec50f06010c2558bb4808715742ab828b02c900a62ac85570dd206a41d585c080270ac45f180f717fa011c2ac85570026302437481a907561f12013c55b0aae12341b3401385622f8c15e82b7168615742ab801301e20af415b8b430d3601a40598043179e004c0d782b117c603dc5fe8047006e0e7404b8bf9018600a45fa835122421ce45da80e7004e2e1414593c4812f0ef456e8b9d017e00a45fa909b07ee3002034c043179e004c0d782b117c603dc5fe80470ab6156424c84b317ee00dc1ce837f0fce1f8c3e18f130502039c5c2802506e64acc5ce8bf9077a2b72021c09701d6247c5fc80b9096612145fb8043016e02f45b7806916a502e604b801305622f8c15e82b7168615742ab850b0172038204bc01305622f8c15e82b7168615742ab809701e3038407180b98ff2039c5da8b85051608140b24097857a0adc5a1869b012e010c059cbf70766213204bc09717f203048d08b9c812f06bc1de8add173a02e40598b5316de08ac908404381ee2ff41ce803700260ac45f18047168615742ab802917ea0d1c39c8bb501ce009c5c28743051633d2014c0f717fa0e7401b80470ab615642ab8029126a01343e087db0fae0dfc1b384c1091a0b2476a8b84802706bc1588be3057a0ae415b80f717fa2d0c02180f1034206945da8bcf02a20d1c1168bf50532004c0f68bf710ee367c0ba80fd0aea06dc02d85cf04ce089c09b809706ad0a662588c0483db07b44408356836f156c2ab891f036e018c5fc8b6f01a6033c20b8b9d16a614bc1f4836481ef040c07684ad180903c65a1819b035206845e08c09176a0adc15e853880930cfc5e740478aba15640238049173a03c407b8b8517c60ac40738bc1223215742ab82988093011c2ae85590aae01245fe80f501f62e145f182b11782060c3c6878301ce0a66140829902ca2ed2024c049008e03bc5a1855b0ab2468489f8ecd093212a45fb80e306fe1f9c3c8856917820ac45f180e701e62e122b4c55d0ab2060a24ec22b253112560ff86ed003111ae0878b5c878716943d0429380aa45543ce414b92f212740a582930c7226bc4d5898f0d8e1e044c34293930e12744d7814b1356186c68c89790786239c149894713261b1c2358585129a1e1c5d984950a763df2235c49d135e052c4d5861b1a3225e41e18293128e257c235831512b61dc449d446b8c3634640a589ab12f218e424e89af07860a4c4a3895f0ae225344c5926b134649dc9604293935e26ac36392db135e26ac31c888d107619842d689a3278225341f6893a8297261c396860f12f20f0c68c8293133a052c4d1429387c6143424e865d08d6183c4bc86010ad61b5431c8d190c36264c4d185ed0d9a3e0c75e8c270b4a)) (q (ReplayFast.packedGroup 6 0x1b418485a5002602ca0fec4c10d6603ec31b894712be0c3c99d81fd1ac211a42aa888b1112256c4ce85bd1dc601ec315829f09250de639682d286c31cbc169c993015226bc16989a727a6222c409834b8d9e0bee2708986824b1ac42d4812485a7261c07d872b093202a4169895f1276264c18887150527222c40984e081f726bc054c72301f60454296849905f635ac32e893b12be26ac19086dd09864eb44bc80f701520a4c164899d13462534574939927820a6434e91b085f71c944d342c98826084c87b4293934e0de431f89931356130c43c4215a246268a0b5c02703f6256a07dc7271325009e013828100da268c07d816b06422bca0b5c30b12be4f044a6893b04d6471c4448ee3217103ee4af826b004e268c140806d01f626bc9e0894d153a4cea07dc95f022a1c9c4c986d90c9e44cc384865d275a147407b8979131635ac49d940b0c5e130c4a683f52785009e140806d05f2162c0268af301f60b044af826b022a0c8439389930dba257c38385ad0ab24eb44bc8987220211bc4c58241233a03ac1a28027195903ee140858b009a2bcc4af806d0d6a4ba49b1817d10e621f40b5873f129a0c8436e8727132603ec4c793ad12f2261c225862c81f74ecc49d404d934616b436380fb009a257c49d82c9129a0c6c149897925b621b4446898b15ea2124160821526c90b26861888d10760b22149c04d12be0a4c1ed831b0cb20cc430b82fb111a4dc217dc84910764d94991817d048200c2149c5ad0d8e18dc388888d109220ec9b2817d05262534164c79d2316251a149c31b0cb2106c0188153172503ee3598986809b16b42ac88a1113a1b1c31b8703052624ec1888b471e7e43e442e83610aaa0694446888b11120e7406180fb1dc622e4026911104d61f6c3d890bb093650141a58415247d0a4e36385e90c32054c4ce918912b624ec1888f3f11123b8c80741a38d1a1a2442741558a3e4c7a02aca13000b00145a089ab149a00140ed865d00aa068c0aa837b0f2e4cbc55f873113d221842798b1323022c7a0aacaa500ab001432e8731149a00144d5938715060c044f48313063201545898243001e390c19d8e7080ab19744f48313150606fc31d82430c3a0b2436785910e622d1c38c888d11162b5c2d2817d0f36204c0aa93f11672100c55f858d018a440c2534005949a0c840ed8243000a01549c381a31355015654182fb077d00161908727073e001454182430dba0efc58083b313d100168998b290e12001458986dd22661c2416780051ae601540ad838080ab11dc121861d052601542d287990f3e4e34409886506ee4374221849f275a0e321cfc39f0752090c19083bf8e4e2a944d5801913d24c7c9af833d06760ef6810826687530ea4580439f8dba0c841cf43a9837e1b74190872707522ca21d9c30d0872443458f87cd275a1e947998ad6875326ac1cf8a8304d6037c4d289e8873f0b3c13a8594870347e4531437b83860c3c321871286bf1b743d14143939a1cec4ec40b99aaa050c05c8eba869307644d88b6b0d850abe720812b19ed09ce0ff833d1bcd079626189e883c747e408f41c780662b0a0cfcaeb1d263a142468d6e82870ea41d5839e81eb369427b8d1e81830c1c11540bd855e3d3c7624049834a067c700401786421b7489991a12462175c39187250e123cac7a780ed1f36017c02e80ef01123f5c1ca85dd018224b46cf8be1188e1624040804903b62e0417680bd041e199c13387b11f12005c01040c1864244cc391872501da017c04481030bba378a04eca390c6e1b3c04e8a4d0e5a28fc388888b10261384519409da6e2222c40990971465019600c895a8023050c69a400f8a1e003c4ec8011001e145c1e584ef03c631044f64011801e14544e5400f877a143c08a82df0766084c2a085430a7e145c7f583ff093214b425b84b521ce47e43e78cbd158a044c87280c118c22d94691806503ca04ac1af809d174e349463886af0eba1d6c3af80f50fb220643f4837b0702133c269845508ae003c0088349069618d436480df00fa0fac0e382730e990ef628783ff0a86150425a90e723f22b143e790e5082e07921d9c50f07fe150c28a902103ca0ecc2a084b523f2439c56287cf082e28aa0f2d1f903c90ece8fc851507fe40842a1850f022a439c50c43ada1ce0302172c66f0cea0b920f2d0e71889078e39689e88297258c0a5897483bf0eb40f18c8903be31ea0f1c1e503c637d21d6ce051c76078464e43a39022204c7a8888b09210dfe2948de086fb0f6422643738c2618241f092eb12010dae630832f1fc10d9e7aa83c3219107a60df879b0b0607a21b2c6cd0b1e3f5442942e784d60c44173435f89620d7a1b0c63707e219821abc0850f0e14021a3c3110b6d0cb628c92150b1d0b2618985650c910a6616782750dc20c7c9a442958a223bac05b943903f1097e35a826b04bd06c60d88d9e851b007c48c8e88850f343c2978d1282cf1b8c0b3427984d61ad44354277943e33f2102c12b0409033e0d980ce84df195c79d42679c86095e67c812b1b59091613b8ade845b095c44f422b9e9e0a22114c6d30b41089e254850a843b16ac6d6413785ca2fac09b409f8d661b1c04f847b0f0a09a424b82c1054a200c9ad404b8d1a1a3c0254219885a223a10bc33d05110836102821b1525081667d8cd10516) (ReplayFast.packedGroup 6 0x2c72053c0cb06561c8c39380a68197032c59f832b0e461c9c11581ff134d032e5878299166e1b449c38aa113ca0c440178f3d11123b8c11580c7934e0c1c77a8a0e817713b458e400b8016269a053c019134d01fe225841320423d744d340759b8e33fc0958e7080e70ccc8d98047035a237c1a7873307ad011e397867d0e56323c19d80fd1276096c4a6826106660d0c03980750b7634f42cf850708664e1c0234075a3f2493c395833b04c203f41998343067e1c940cb8ec5023a1b8c0d8801080e71cac26e84ad01fa1cac1998c8f067609841318265187204241728101067e19bc0cc895b256a00440818b710a0e143400f83d30199011e07a80c90626167c27b8ace8083135c0db403f87563c8a01eccd30726116449884b308b900ee2d38b2280370ebc8e440158f161e3c3dd87d505960c5c3729268800f50e4810902b0196181c05d40038b3e323a000c0c72042000c00084bd0036031c0239113042608cc11882bd0316001c0758071014e4eec48c801f019612ec1a994390e1a0a8c0748d6302c210ec48482d1097a0874297873d197600f470a400780e2031c79480a680070ac400d40018036031c03982b9056e0ac415e807501ce000425783b115d23caa000c037183e35e47318003000206340704003806e031c8898cb7023249f46ed4001806e031c8898cb70206006c0038003000200ec020803f0ece0a2c70881ab236e0aac00a81db0ace15fc755807f1d3a0fa43ab407580e6039c00d82b11cd2031c8898cbf008e393c0398003000200fc6c180750ece0a2c70b91b703b645f4109902080eb031c8898074807b00ec01e804103c208f203ad27d0b0d01ce03d801b018e00dc15b82bd00ea01cc795819106aa0ec461980e280eb307c7588227246d01ce2578c330539006e063801b204100d632e8134803700dc01a8e2b018e444c641831f02b24eec00d807300ea0d0c7768e1f046e3dbc8a18461227244c4714840b1c6238b432f848e82b350e401a8d9d063e031c8898c83006e38ac0e98159046e118471483e7227e38b4208843b1c5e14bc1ce4159a02e031e06390e4817701c48d982e101da015c05d40c7806a00dc38583db070208bc9208f35151647e413880c7019610ac05b8e4d1af232dc6ed811911461f9444c40c78e1608bc1c0827107b647e4920803702b235e433482031d1632dc06382a10232376a0acc22f03e212740ac870b070250e413891f900e2120c9208437097212bc17082a32282054421d89090b3e06541508587148614bc7eb8161114a0c4c46742a19276331c45141f182b20e04a1c822f006a00dc71584b9070e11ac15f4159870250e4117807109060f6c3858035006e0ac41568e2b062a10dc215838705c2188c0808159054207c42be91a4845f0e041cf82bd05620f6c38591f904e2468491b80ed2872127402f805703ce4ab4815807b1ac6084c1178357066200340b089091142161c2978a4306e20fec23a4161807600f40208c731b5a3f5c0b08d94873f00d401b8e2b085638b41c083db006a47e469f870b010209c42808c83234248dc6ce800d1c5e14bc08c8992873b0fa446e4381863250e21bdcb33142a057c54340cda73e03321bcc20d19010bfe4d88ee684b3199c95280b083fb02cc4f641e58dc216720c1c1df13fd050e3c382fe814709640518508816707f44f2872713b61c8c4f481e51396050c1bd883b06f226ec0fe89e503061e744d9918b138202cc4ef9189137a09ac0f289cb0e4e276ca0b85e50bc6112c2f0872313d20c8442489cd220227548ce864f2042039c4f1893b26ca037c0be8c5a830707f44f2872713b607944e5844b0166277c391832106f620ec3fd8379137618ec2d281bb271a44cc1bb84190bce110c0c1855083cb1c8c4f483210dba07f432a9241275a27544ec81e5037627349df882114c9079639181fd13ca1c9c19086dd246202cc4ef837b10760de44dd879d1366060e8c4818281671c8c4f483210dba1c9c4ed837b107620f40fe89e506f226ec31d85570c3216cc9a386b10cc615b44e5855102b649049d6918b117a27544ec89c1137a120436581e501650dee2d781fd13ca0dec22589cb0caa14b417a893a86f714b441885310e4627a417489cc86f31c9c49d83618cae0bd639182d3892a175a14fd36913c507f632e869683a307440ea801e83d3003c49d41b58c2600749678579041105ae0da90888027004c4c540d78e4626bc009898b1276257c06b84f3062a263a06bc2f90a8d02a61838546802702a44d7895f0026035c39589a70c6e24ec18885911116256c16c86cf102609ac383898708f214f45c584a11346267425e8ac88027004c24c80c081f702f489240d7802605ac06b86cf12be03ec4a6895b078226ac013872f134d05ae18386ec81af264c367895f01f6253418789ab0986261c23c80d681f7004c4af8253039205ac18f93c101f6268c9ff817d11de168c4bc85a506c624ac49d898f0e8225ba0b5c2f512bd03ee02689a680270b4c39681fd06c203ec367895f0e0e004c4a68643061e438c44688891dc6269c4a389ab048625bc0b5937703d1004e1b089a701f6004c14c804d809a26aa009c0fb12be256c0368309002626ac1358707130e01349b4910083fb0d8407d86cf12be269c4c3847906f226ac02684c103fa253414c912312b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c00d833f04264a6403283430032139c27b893b13260b6c04c814b00e6162206ec01106761412044cc8f0a0e34f2032c31d0dba0d7c00ec0f90bb1004600e918b0e4e41f4032831d067a46cc1a087230e4e44f40f7801902e6256c85b801080cb007419e935e803b0c9c005806504861c9c10986dd01ba48c439091330c161c8c1af918b04f60bdc81080530672039c2c491b7003a03b49c9805f00ae02242ee926d01f6264c4fb820d004100762c491330dba48c4393821309be03ec894816521a60074898919681f7167c10d828719c50376005806504861c9c06e8723060a07fc4a340658166084c03280fb064e4c7c1de40fb8e461b74059810900ba487c151871f0e3a01948fc87270426002c16980dd05aa256c029858901f606ac07e41098e461c7c38e80b300ca47e439382130dba002c169918b270e256c06e833900a603ec6cf80fd9a8a16e40958cc881f7264c36e9021275a141c2178e4881bb0d1495d8f9b00ee07d2032d1f90e4e3d8c19e907d01fe0c743918341246646cc06e81ef02e64d7c676806481eb090c4a3409f898e027a025c6870095037682d816281b70ca413740018002215a066c6b103d5032e34e823e818f14740b440c59d9a082205ec30b145902b610980ac817723ec1e640a7821a03b2051c2c70a19023e2d2842480ff140c06280dc802f037c0738d248017269c0518b27002e002c05380bb167e49044f2813900fe023c1b08a4880ff269c05380bb167e002c9208ad5002e2c7405189e5239a208c3fd8b27278e1c8c16980190cae181c524833d00fe420a05dc9a713ca02ec55080a3164e005c58e918b270e41ec53f81a115f902ee0518b27002e2c744178464814f0c2c0518b27002e2c7418c83211542119459f40a3802e04543938b3f0a76005c00589a7001e028c4f2831314924e1c98380e7067a439c7ec40a38016269c007853b0d0100be29d8eea802f002c18a802f09ee146c56a850f002e2cfc4f280a7149240841898099164e028c18c8d04814f002c18a8a7f005e146c56a8017167e2794053918b27822a8445a8927166d029e017800b062a143c4d3801914fe13dc00b8b3f0a362b5432089e50906283c053825d10961af48fc8afd236e252459740a7941e02ec53f40a39542269c45a8c50805f00bc56a8017167e27940518a49014e2a840878560814f27940178ad50146292404c800b062a29fc00b8b3f04d6070c18988828147002c18a8a7f002e2cfc0178ad50c8227940518a0f014e02ee2fb8aa0814f028c507800b062a29fc0178ad5002e2cfc9838bb3134e039c17c8b370d9a029c8c08abb24ea1bc457e40a780160c5453f8017167e2794593813925b622243b480a70245028e8c589e5002e2cfc550831100160c5453f93c1166e3d5c4448ee3014500be00b8b3f13ca002c2418131166e00bc55083111eae2224771831514fe028e45a82e6805f00bc52481d30016043c32c8eeb01460e1405b815703160b82051d307064a043c1ed83310cb23bac241833b1dda062c00f82e1070e0fec8a3402f8016279400b8b3f090604c459b86cd21862224771802f1542269c1898315063229fc07380a71ae100be00b8b3f13ca0c4c005817f062a29fa00bc00b0e4e2c9c36d851d20de29244f285d70642195456a90210132341c1868aa126be269c19e8f5c8017002c5248017167e190c58789e50d9e0c4c79e88891ea222343d280a3164e00bc0be80bd15420c648c59387141e06fc112809915aa29fc4d38afd01ce11e406f80bb0a2235c205ec9a70016292400b8b3f0c862c3c4f286cf06263cf44448ee31822095453f82f90455028e4d389e50016292400b8b3f161e1b3c0518aa1182229fc167841f11123b8c4458807018e3b1414880db0d0a0f1457e40a3802e2cfc58786cf001629249c38a7f13ca430c44588070f6a2bf200bc727164e2c3c3918453005e27944d382d3027224b400b86ed04e60a9c13640178e4e2c9c09c8723001629fc00c8016805f00bc59f83210e4e2c3c3918453167a024c53f86dd001629240518b1d1f3a09ec55083210e4e2c3c36e93ad15aa1c8c229800b1492279491b82c881471ad458786cb0e4e2c9c36e80a304f62a8412f89e48147120436582bf058212848828a76805f2c3c367800b1492269c0178a7f13ca30448618aa11116204c42580a31679029e06f8afc81472c3c84b8afc805f279416789a7005e162c58786cf001629248619387111a2224550883d1dc63bd455580c7141e1a1476285c301f646245c0818f02b62cbc20183330ada185c47a402f966e1b8458786cf001629244f290c311123b8c0178aa101462ad406380bc81472cdc370802f1542002c5248b0f0d9e29fc60889a6805f0c6413d8f9c80172c3c4f280cb14fe029c59f86cf005e2a84188800b166e4f04507904f2221002e4f28a7f0c7a002a017c02f161e029c59f80cb14fe0c7c5d9918b03a62cdc507810f134e03d459e80cd01fa05f457e80e70982037c1be8ad50cb2028c16282390c562aec03e8b4d216e318a07ed30706760c7c0e98f2925e903365078a7f019a0aac7e493e702f503d64d38b0f014e2cfc36780cb14fe1cb484e8b26819b2cbc0af8b37167a100c2ea81250dce386459388370a22203c2668ad4805f2c3c4f280a7167e032c53f8b1d068e2a845d9802f1086) (ReplayFast.packedGroup 6 0x264448ee3111a20ec0fe801513d21b1c16f800913b200f404689bb09aa0a44096817f0d2209a417c89bd192218444e589df016646244d940b3811e00543ce8367031d02360048889011a050c4ed803d111620a4446883b002a27a418580b313c6221c4e64143807a00244458829111a20ec42488890282023c37181fd002a27a43638703011a0c2c05989e3031e15649b2817d156a26f435a827908ee07a417140b38282023c9e081070c3a26ca046cee313b224ec8b189bd1ea207ec5c1403d8012276416f81fd007a13544e681fd1b7e023201ec167008e00244ec82df11123b8c7a8888d1092023c371801513d207f408e831f02b202cc4de8299156a278c075817d030e424c21289df0b4a037401e81970285056618f800913b22234424888b03fa00544f486c7278205844f1817d0ab205620b3c00913b22234424888b03fa00544f486c70bea070c0e089bb13660c7c9e0816113c605f40acd09313be46244de826b0a662732025c1c90095002649d88891dc607f40478315137a09ac14889bb002a27a4363831f0d6a222c38182fd05d617d40e081c510d626cc9e089e300122732025c70b02b206641b9400985fa09ac44587b7111a2124371828f03ba11fc23e82c100124d940254141811e07f432186410c7a26ec4e58f6113c504fe8c589c0816709ac16e82ea81534e1c4de408f811e00544f489d5111627344099096811f07f400a89e90d8e023c4e08f830e22278c3218bb31375023e05980a9139a02cc0fe801513d21b1c20f89bb05be2754047813f2782225a09fc299011d02ce13589bd03fa00544f486c7083e26ec7c1829913c502a605481fd002a27a4363841f137627543e582eb038226cc9e0808f139902a64ea81fd002a27a436390b313762734414801513d207f438186b308f23b5c85d829e811f11e400a89e90d6607f44f389e2811b01944ed404b8e1606544808158802b07f4025808f05be0b643968015015227344ed89bd0d7624ec09a80df12ba275417e808d13764f044f180b3067a136418f80e704a604fca1c8234827f26f404782fd03fa1cb44ed86bb026a037c4ae89d5011a26ec18f86d705b2065402584830e161b9445988af030e0adc2af838b13be05dc66e85a71a5235740a08d8481670c7c129870b068a2974264408d811e09ac04681fc815302a400ac9cd0e5a276c09a804b03fa005418a89d50d9e0a4c9e9401583fa273439689db127626f406f81350d7625744ea808f05be0c246d389b305b21b5c07380eb002a34741a18f63066a41f49198d9f2211005616c89bd01be023c6d38d5103fa1cb44ed81350d7625744ea89b3016604cc09f816704fa0ad415b802b1abe34ec95a830f033634bc00a818082cf012c047855f1122277a047c04b0dca22cc45781fd138209ec4e6918b13661cb44ed813505b2212c9c3893b01ce46dc4de86bb01be25744ea81670abe1bdc4ef8cdd1e96057c19d833d1a7234b46958d170b6a092c7dd404b93b2012c4e6872d13b607f409a808f13aa1b3c10c93d2811f1cb44ed81fd026a18dc04789e30312272c275844b1ba20f2c3fd8825083217c41bb8ddd09a906264e0872d13b607f47b084d508c9023e0fe93a31f05012e0d189c703fa1cb44ed813513b2212c8c5938702fa46dc4d989bd00960f2c4e589cd037a27540c489e31f060d9444689df1092023c91041bd8d9e12fc1d18f74809704d48c589b30c3a4e1c4de831904f607f431b87030a46273435d847b009613c42fc8825037a06fc44782f713761c4419d823c834707f439689db026a18dc4ec83c70a464b7c41d89d5281a09040d189c1231627348838781047b296448241a383fa20ec31b861b034626ec18f810713c630ac7c141a3878e1c0c18781c30346304a11cc25113b1050e9f189c68023197400840058cba001200ac65d0029002e0a1800a846f19742b941ed83da002a094c1290015035606a800a81ef197407b42318cba35ea117c35d0015075e0eb800a84571ca400542278cba506210fcf6f0015011e023800a84130f9400542038cba10a20fac3c9001507c610f800a80df01bc00541ef9832002a0f5c8b1001506ee236800a836f1fcc00541b1874a002a0d6c65d0c8906ae7cf800a83430dc4005419986c6002a0cbc5c5001500ae32e802a831f19740dd418d8cba44b20bdc65d18f1013e027800a82d319742a9416588ce002a0b1c65d101905869ff800a814b0294005415b8586002a0acc2bb0015055e154800a82ab3f7c005414b8cba177209ac72b00150496336800a823b1934005410d8c96002a084c647001503e6314800a81bb189400540db8cba196a044c725001501ce32e85de80cb1cbc00540538cba18c201ec67f00150076392800480230a6c002c7270dba0c740089231000a1c8c89985c70af60194386800b003a4d7c075833d00a60ce40448589007a084200ec31d002244cc002872327261cdc2ee401180ca1c8c18e872700221b7400e894c800b0194008894d00161c8c18e87270dba0074039833d060a137c06d800513dd036e899870f03fa291409c85ad1bdd01ce36e831d0e4e1c8c0328011129a4d7c00ec1ff003a0062032d3070cae0c7419d80db192a439497d93af1e5220d200dcd0d1f1e377a008c01106764d7c18e8011067646cc06e8901021e007c243872302aa)) (q (ReplayFast.packedGroup 6 0x138c81540b38012227c6d18fd9002603b48c5817b011a099a055d1f901a9028632c80650e5a144401a824706ae0c7c011943903a24254376408f811e008a01dc03b1649024e13680b2809f1c9c0048093009e0284647804f0e760f2c2258bd7130d02866478ac708f60ba429b409380122b94027872705d20c84049865705ea263a049cacd162e112c51e830d0132024c8028e8c81270dbc0b180ab1a01013e00280a1009e18bc049864f0e12045a027c09300aa013c56b8b1f0e4e2ca422583cb01e60022049c7270126195c17a89aa81272ca458f8009000a2a94050870900aa29340e1830d01ea2b5c32a83d103962c0453288271f2a095480782f9150605b40c9809281eb0f2c22580f397ae26aa050c009157e186c58f8005154a03cc59c86d90c9e4f8c411882701423e5456b804f07e62932079cabf163e0014552932d0c6a156430d83c708a24f8c5ec88230fe220ec3b7940307de503433081c3038a16c48be40d7833a008a06ac32f06320a2401140c78046035c65440bf862a008a05ac26d004502ce0028022814748dc37c81a6810707345c04077860e01da03cc24f0f5a407c03c8ec11d5617447334079828a0e6c75a4077860a008a036ca6d087a01a653d85a714e9009e06f8a32804b288c18089f08047008c19a8023067a008c1a191fb004e22a408a88fb0012009427b8543016e028c83e8f6300d202cc0d48e6f1ace50e43fb84d50622044456e91c303ee39dc9738a8880d3009401380230146045427b834323f601b40d4815d071e1bca012c02306860094036802324ee22a408a88fb23422e0424181cf11022d6c041853b20f9009601188a9022a46842418b5b0a763d8c0128723018e042c9c540259152008c08a91a109062d6c29d907d11f6044403b8b81068601e404181731ec603fc766802524fa49dc05f829700d205d40d58391046212ea034c1150046468424188fb004a0d044548b5b0a7641f4088807717020d0c03c808302e649f48fd8133001202d406a80691066060a06acad90f922aa205fc02324fa0d0c8fd8341001209dc11a80b5944629440348050804b008c1a0834323f622a408a83db234250e407f8b811d9a120c79a8131004a14ec0fc843f20fa064c6568d9f04ee29f45114083995a02d410340238046045401380831702039c33b40b7826a019400c40b59a6605da041c023004e039c1764023865e02dc0738b81004e047c05b802301ce02fc5c0830903b6009c004943900cf019c095810519a1019e19d82670162083c6398ce31a4e019c19c8a5680cf086c019806701e6069405a8083049a0f8c22787a914861d6460b9254816f008c19d80e7017e2e0418481db05f249dc08a88fb004e002427b84fd0032096466786e5065e012c7f09225197a0ce40598c9911f204e40d2820f016e330c1c58b5d00e23114165821b0add02de32f83ab0f9e4a9462280330169008e0738b81004e008c2a080b71fb1008e013811524ee0c245c080bf01ce008c29f80378a763f62011c1db001a10ec6498c9906d632f43e7833b09fe003c28888f9074e333c6f9865f19864afc562803701da017c02b836d202a008c05a8c44819704a428640bf861203e405f810924ee073c1978047287206ac5c0820b07ba04d401380650032022400481e3019e01a4528404b8e4e012a059c009153629b41118b2a815304d403283ce814b149c007852a81471c9c2c9404b8e4607fa013c11512b6009c04481351356257c1358009135e30fc4a380a3063e012a051c5491299009e009811512be256c1358009004e1c9c8c089af01ee0c442f78295134625347e78f10804f004c08a848312b6257c00480a3135e147436d872320de26ac4a686b5004e18ec9de87cd0f9621244148d7521aa268a051c70b12be256c1358013001218dc2fb8947014a3bac2a480a312990296004863712be17dc009899312f2112c07b848b111e1cfc446883b10921fec3d286370622261c29a8531098a04ec09e84bd05d226ac36a80a5129a070c1f680990bce089420e941702fa0ddc2c685a50452268a052c94711422274109940b134616044ce86bd1e4a169421284cb0bc1023e18a8012811b03d44a6404f864249048cc86550dba1c246ee8121032210d41c4833f01020afc06581d51dd100f61428a5708e629aa00aceeb0a36075c052850c801307f400a89e90d8e05043888009138202a404680650166023400a804f137600f44d980470012270418c828104f622343d28141011e1b8c4ed80d50b4a06ec1eb833d067224ec1e782bf01ce05f48db81bf1fae32041068095246a088463581191df50356445882903fa00544f486c71f5e2732059c08d00ca02cc49d808d002a013c4dd803d1366011c140801923f20a046d192f9036646dc53c8339041902ce49d8281002a00f44d980b300320c0400489c1063202343868e71067a07d4073811e81670234032404f8012270413d9007136600244e08bb313c602344468849107a00544f481fd270e06dc02389bd009e1b9c0be89df084a03742d280d503e1023600489c104f6222c414888d1092023c371801513d202341928bb313c64d940be82bf05824e1c9b186b51379023600489c1111a20ec0a0808f002a07f44dd918b1366441c30e879d0cca16940c790c91396112422589c713b6460411c403d827e) (ReplayFast.packedGroup 6 0xdc794808a806f1b94009908f003200dc1ff85410a1e039c013d08f0032084c1858c450f9e318429f8339067600cc09580ed11f23cec11a8ccf041e062c02f814524a2330a00ad18b003a0c2c0098047004e00540e9908f036e087c8db80b7002628540d88ac100fa1c2c1388c49001a2cac09c8ecf0eda1fc47368ad9058a03741bd8b7f18cd0056013918b003a004c9c3809118922a1c0068b2b02721fdc8fc8b0502461dac403877f162a00540c2902119a1009e8c5830b00260c4c04689f1270e288c0128091001a28fc09c8099004e40848d58007021a31cc179807d02b628a2013c00d147e27c40098027012a28a403e833d194d02560aa8094804f004c0068a3f027247e40138d268133003451f801300de02569f98be7146502469c3808f816e004a046c04703a6087c8c5908f236e05f438581b704e2074c0d8801317664c1c00582f901ba0194047808d14be29b453d8ecf0fd63e0a047ca0d15de281a046c6e5002607fc046815f0132252c55c408d8dca004c0ff8ab700fa2c8c09c833d18e5004e009809b128e027c4d78009011e024404a830b062602344a689ab008e074c847821f1766002c4ad817d134603744ce8099828e424a04ac01300ca264c04c809f135e02344d586c7014225e43208f3d111a1fec048808f0026074c0db81b1012a3f944b74099817e023c048810f013e26bc00480a112f225348108099015a13dc68240bf8632023a050c08d13560244047809f135e004c86c888d1116212441480a11316120c0eb851b151626744d186e30199028604f89af002601944c9808d1356436444588130d8e0bea048c091011a26aa048c09f135e263c363809112f211c44c34091931e023c3868013013e26bc0048091062625340e9815712de0f1c0238a59134618f46de4091813e26bc4c780910141023e04781148143264c6df8986813f004c044409b8026022400980652316008c0098135011e01dc4d7898f1356264c04f89868123004c032408d802604d2027c3ff0019013600280be80270234048895f0026013c3968727062a26ac4d7898f0d8e013400482990bde0c444a68979029e3242027c09b135e0c840488013013626bc920897901422534391895f00120264186804f131e14749ee404f89d2013a050c0910e46004c4af852106464ebc027409b81221c3c0634091a70e0236011918b0136008c002895b135e251c05089ab009a02444ce815f1126090452c808c812302844d58023000a26bc0268ca9018a03240e9831b01220cec97940c98b4a008c00289af128e2534688879c818b008c00289af014226ac0268947018a4dc44a68023000a26bc44687a500120c4c86688390c2a25e2062c0a1004600144d791230099028601189470e5a028406280d501e6267435e80c9000a26bc2e48f83134503ce4c98023000a26bc31b895b0d72057c07985a519b6112c4bc8f831ec2268a079c023000a26bc4ad8365042903560118005135e031418d80a10c6e251c0a9895b111a20f441d80d5133a163c08389a281ab223441d80c5004600144d7872d1326054c06a85a5282e45944bc85fd12dd035635e8023018a0284064d3070672118a062c023000a26bc4a680c9111a1e9406240c9a17e0022050c023000a26bc396899313164f4c44588130696262a04dc023000a0be405080d50192026c4c58ca927a622343d29307018b251c4a680c506260022062cb791071028617c802308620314011800501aa032400490bf062622343d280a1128d03568c58022818b008c8c5809b0046001465482f90192251c06289a321921bdc05940c580460014654895b06ca267435e80b386320bfa055c50f0019026e01180050e5a462c0648637135601344a386c70156262c04d80b28157008c00280c90d8e251c31b82f9015602ce4ce8621111a1c42055c9470122253400490c3062622341b387a5014343344bc409b80461cb48c58005019226ac18c853b05f2256c01191b30136263c017800d021e03dc2a0836881371ad436387030902128c96f93d310e617cc445886b130e0a0c97f409180460c6c829865323661a7404d80f712de00bc2f7898f09b6262a041c3bb004502060748e54808300bc07b800d0b4a143c289802f010201045824081801a15041ff80370012143c017872d01023ca480a808323f219da041cc4306720cbc19d801b080e47e47f08ccf074e311464c8033025606941078d2501be22e2040d11f24ea06b48c580770046020c0b84041955e2b8c5638397088d00de2a1800d806e008c0068039a27a085a01bc27b0632003429d833d124a0bda006c02f0e1600dc18a84832302008c13d800d008212941158aed07be1084113838b0189003601b83150046069c3718483005e1b0c01c843b029200341238f7d16b606d48984039806e0c54011810f2302462c04880e70a763f6401c403781da020402b8037146249b201bcf4f063200dc00940819e9e00bc3858727246e03b421d800d00ae091c03f83570c46187c77380a11fb201944a6802f07ce03b402b805f1f363d3c94a8fe901020544122833b06f2256a050c22d24da080409292cf01b501fe0098b811fb100be39380650e5a144401a82471dc21aac055802f227a0d0419e8101054a187c011402f8156144403f80650e5a00d412380a1005e47e4059843b07fa))) (q (q (ReplayFast.packedGroup 6 0x1c34166802f004e0c2c00e802b270e023c0034001a3f2004c013800103fe00bc0148339003a009c0008ca90e1a47e400981ff05e6002419d827b231600bc005830b0022005437186e1057a3b3491b805f00ae03bc81580b104ae3f6405e84fb034207b40f78dfb072a2f8452b858700f21afc46084c3117d0056185800b004e00bc8c5827b05e6000400e8ca90672004419d8303057e46dc8fc801303fe0bcc647801502d61344081811b008605941db8fd903d6032a00ac013001204e400a815b0a1a3f6200ac8f9021a0494810866705a208747eb80fb08e5004600981ff24da49d4037805b00b2015c0ad860501da3b3408d8109232e1ebc0c940018012002c09a80010022439a000d18b0606212c8db870d0a9a47e416c86d70dca0bcc0098027067609ec017800b003a00541c586f7035e166400d803b1fb2000402784f90b2e434a01dc4fd09621492000c66717a223e400482571486295c2c3800100923db200dc6d703ce439200ad18b0606212c8db854d23f204d40048013004e0cec017800b003632e485b850d07c600ec810902b0826015c0768499002900ee19d830b04ae290c32f8cc500cd006e013833b23160c0c42591b705b21c3436b827b0a9a453c491816f026a002400e8013001647e45e8802f1b4602c400d803b1fb100fe2cd8202803747e447c86e5002642dc00d85db1932330c684803e809f14341fd813680770044283402f867a0f5c0ec86130c0e09ec18591b30682009c3869387002641f407f8ecd01da4474302839912324f345a2828d03ca42f42bb801906920dd41084027804e00bc006830b067a09ec88e82f6804f00bc00693870076009c089403b805e00ea003c30b000d00ee009800d067a14ec87380e71fb100ce4168344805b3e6c01680ec805f4e1c396918b0a82019429d85430616004c007802f01ce3e6c72a8344805f462c9c3833b067200bc00980e701da0bbc02f805d00ae49b42068cb90c5601ca017c013270e00248c5800b0616007493a80e701da32e402f805d00ae052c81586e1188a034c6cf812b013a1f744f9402d82f60d12014d0e70a0e3f62013c06b006d006e85b8cbc802f006400940158b0e2ec40168a4280174c1c19e908f01ce0054372800b003a005c65490e5036d005e00590e70026002400580150dca14ec00b800f0a82439401340179fb2004a00ad1f9260e0cec00580150e5a004c00e90e721ca06dc2848035014a3f6200ac0170016423c0098009260e462c00e833b165247e4536884b05b243948db8509002a029410240178616423c0e9800b21a24c1c8c5833b23f2005c8db93e702e5005e983852d0016423c009800902720054541801906723f5a00ad3070676004c004830b003a04d487390e50a12029463982571b2a0784033400ba11e074c0098bb3001209ec8c5830b003a1c340878085002a49c400580170e5a212c36b91f9236e248c00d8b2b0fee0dec09c8d1680371c3400e81d3211e462c0098bb3021e002c00b808504f61b5c491884b236e47e4396838b05b2002400d8033005200bc5024033801201a401d81391fad00be5758a6d1646037c0af8d36805304e46f7401b821e00740e9908f2316004c5d9800b002e212c0c5801f0e1a021413d86d71246061c8db91f901464c1c396833b07160b643c384f70052006c50089f91a824bc2014c01304e2487465c401ba11e004c8fc930706762ecc17c918b003a142429480eb096a0d641ad802900b60ed49368667003500a647c8063015e006c0c68c45199e32f464c8cc317a200cc014401b801202e4036863711f203f400d815f1db620dc42088850f721c447c1868b03ba2be200dc90f12262b445918fd30896399200bcb4114262a0c59c8ca9001a00bc02780ab0a822b5c5898f83065a03644468b310fca1fec0be80871efe2afc97792ed0ac5002e84781d300261e1c004918b0e1a011c0db8209036204d40058271236e2afc5098a8301ba01f4598806502be2ca409c8c6680230054385830b04f6462c02a872d1096004483e833d01fe043c30393cd01da029c24190bc802300748c59387002a015442591b723f20b6436b872d0616004c0089211204205a45e885d30a9a043c6d1902b03ce23e433380570d361af437b80ed02de313428d84bb05660e8400b8313025e246c729401791923c8c52b4011803a0c2c00a80550102174c13d801123f2004c16c854d11f2005c05884f704ae04bc18989f11192231451f82490b0e295c79184c51465005e185801500aa02040088ea7029a1c2c2e9854d23f20b6447c84f9003a0e2c27b927504ae100409783a1062628fc46488c51fa60b42008c01500aa0c2c04091f90ba6004408782f1002e006c04584831e51006e185870b0716005c97c89dd003604ac67882ae802f004c62280d3146604ac00b8a228103004c19d817b021e46d40728037802647e413f401580261b94046809500261b9400a8037011a026400e8091231600bc02780ab0136027c19d817b270e020204fc185025e33da04dc313013902662a18095a70e0062048cca9005e4082046c6e5002a007404640378dca005400e8037011b00346544037a11e1b9400a870b002600641ff802f021e150401b901704e24eec80a805701d21f3c667853f0cbe330c0d68563008100de009908f0dca0064087850f2316) (ReplayFast.packedGroup 5 0x111400186550a3e50e48dd40078a3e323c94085cc8007137c044845108962ab2000c003067a462c9c3831904f6000c07f80072342004c1a08605236e47ec937800107ae447405580191711000e001918b001649b48738057015603b2005d1f900260c64000853b1fc1000e0018007270e0c648c5800125f2004c00c81e280070044283800b000e4e1c009801900220c648c58001000603b402b926d03c5000e27d80eb034e000c647850d0d86167c3158d4c800749b402d811b0005002e0039387002600648fc800b0632462c00085cb24224a6c936807504ce0dbc00d4011800e4e1c18c80010026006474b400b800e0004983801323f207fc00583570759002e983833b03a60c6400e870d0a1a002c11d8031026e439415e862b0d86079a005cca90239001e18c80010e5a001c19e801323f200540898011002e212c2a691f900020c64396833d002a044c3c381790dee1af4005823305b20cec8c59387236e108c0c5801f11f249b497c927500ae02bc1f180ed0932008485b84b5159e02e4682845f1d1e049c0e340218dca321c2cf8401024e0e84484881b1e463972008c27b000e007400083190e5a0cf48fc801502261534179833b23164e1c42591b7026a0044967802124da4be493a805707aa03b40d3855f0dee002c06d851b1ddd0086009833d0632000400bcfe109ee047a00ac013021e01ac2838fe080231c348fc80130a9a0bcc396833b067a04d436b884b063209ec8c58001003a007c08983df090e0e2c491800b0bf600447f080210a1a0fdc01f83588023007c08983df24da4be493a805900ae064c076828d08022b3c7208a3f04862812005c2f3067a04d439683192316000438680bb00a6002c97c8337080a2b3c0cf400b802604d4396831900021c347f0804f0041001e8c59387109646dc16c831904f60004386905323660f5c30381d901ce0144008834324de077c4fc40018e1a0c2c005802f231609ec00091b307ae181c0ec8009000e212c008c6d705b2005c01980eb1232029c85e400780020f5c0ec8613061646cc13d918b005e002c00b86e300220a34003833f00650046185800123660f5c0ec801f069a0052003c30b001600bc8c58001002e46cc1eb81d9068a00440038257004e246403a801f270e184c1ac84e507060b5c00d80d1006d006e64780fb004a004a00bc02d1f36005a00ac00107ae001c0088045061646cc0ec801f0c0e00bc013801d06a2005400d8ca9008e06ec1a281b90aee0ee41588426803700048c5802f00160c2c38680b3055a00b400bc04706890056000802f004e321401b4011a70e009c00b400780020f5c30186070016)) (q (ReplayFast.packedGroup 4 0xc02580090002008c19d833d00ee0014003800b0a4a12c447d850a8017000c03b833d06760024000804b000a008c00381ff062a03c2003c02304ea01ec00781150e16122407040058dae1b8c37081ff006a150429f811503fe001493a8f4f008232e2002cb81270a102411b8f4f1971000e0048001022a003400280030dba1b5c6544003800a1b840048001067a04540068023062a0cec19c832f00ee022409a8c8f0272001c008822f00060dfc94b800a802349d4005c023022a0c5414091f9246e50e415e88f9019e00f2003c009022a00344748c8e800b00240008023067a045418a88fb01c647e427c807e8007000c27c8009000a0004011870b077600240008035036207540884005800a000c27c80070e161114008802300f6020c64784dd006a011c10e80c303e613746478047043a008c14082cf018235cc168822f001611cc79580fa80230004004400ba3f20182003c009000200e4011400589061c2c00480010a16008a001c003009a0222001c003000a012c00940058112004400184f50d561a6c3858005012e004c8fc8e748007022400280b50e46111400180070112323c22584f9191e0e346b58ec2800f147c7ee800b00221c8c003401181260222005c089000a1c2c36d848300e2035a003c6a109f2001a001c089000a) (ReplayFast.packedGroup 0 0x130006002400086ed0045000e19e80030152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29227 : (runProg 6 (evenMask 217) (s29227,get4 s29227 0) p29227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h75 h77 h78 h79 h91 h96 h106 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u73 := (R u77 (R u75 (R u65 Z424 65) 75) 77)
  have u11 := (R u75 Z493 75)
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s29227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1119,(R (R (R Z5155 u62 62) u106 106) u126 126),Z1119,Z1119⟩,⟨Z1968,(R Z6553 u46 46),Z1968,Z1968⟩,⟨(R u117 Z2740 117),(R Z7519 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨Z1288,Z5414,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z6809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),(R Z7764 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),Z4658,(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨Z1517,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1517,Z1517⟩,⟨Z2342,Z7003,Z2342,Z2342⟩,Z3102⟩,⟨⟨(R Z938 u27 27),(R (R Z4863 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1790,Z6122,Z1790,Z1790⟩,⟨Z2607,(R Z7163 u46 46),Z2607,Z2607⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z1152,Z5205,Z1152,Z1152⟩,⟨Z2004,Z6646,Z2004,Z2004⟩,⟨(R u53 Z2760 53),Z7576,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z311,(R (R (R Z4043 u62 62) u78 78) u126 126),Z311,Z311⟩,⟨Z1335,(R (R Z5582 u62 62) u126 126),Z1335,Z1335⟩,⟨(R (R Z2212 u11 11) u47 47),Z6842,(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,⟨(R u121 Z2937 121),Z7806,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R (R Z4715 u62 62) u126 126),(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5837 u62 62) u126 126),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2444,Z7076,Z2444,Z2444⟩,Z3263⟩,⟨⟨(R u4 Z984 4),(R Z4895 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z6318,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,Z7423,Z2663,Z2663⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3783,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,(R (R Z5301 u62 62) u126 126),Z1182,Z1182⟩,⟨Z2028,Z6718,Z2028,Z2028⟩,⟨(R u53 Z2820 53),(R Z7656 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4225,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,(R (R Z5707 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2245,(R (R Z6878 u46 46) u47 47),Z2245,Z2245⟩,⟨(R u121 Z2981 121),(R Z7840 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z773,(R Z4752 u78 78),Z773,Z773⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5872 u62 62) u126 126),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2488 128),Z7107,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3341⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4977 u62 62) u79 79) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6409,Z1871,Z1871⟩,⟨Z2690,Z7447,Z2690,Z2690⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),Z5366,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,(R Z6744 u46 46),Z2068,Z2068⟩,⟨(R Z2880 u64 64),(R Z7702 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z461,Z4499,Z461,Z461⟩,⟨Z1448,(R Z5758 u106 106),Z1448,Z1448⟩,⟨(R Z2291 u106 106),(R Z6942 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z885,(R Z4825 u78 78),Z885,Z885⟩,⟨Z1729,(R Z6018 u47 47),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7129,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3413⟩,⟨⟨Z1088,(R Z5048 u79 79),Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z6486,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),(R Z7476 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1124,Z5183,Z1124,Z1124⟩,⟨Z1972,Z6561,Z1972,Z1972⟩,⟨(R u117 Z2744 117),(R Z7528 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨Z1300,(R (R Z5530 u62 62) u126 126),Z1300,Z1300⟩,⟨(R (R Z2131 u73 73) u106 106),Z6820,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u57 Z2921 57),(R Z7778 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4667 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5800 u62 62) u126 126),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z7018 u46 46),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u91 Z952 91),(R Z4873 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1803,Z6142,Z1803,Z1803⟩,⟨Z2611,(R Z7168 u46 46),Z2611,Z2611⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,(R (R Z5256 u62 62) u126 126),Z1157,Z1157⟩,⟨Z2009,(R Z6662 u47 47),Z2009,Z2009⟩,⟨(R u117 Z2783 117),(R Z7609 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z330 u67 67),(R Z4103 u79 79),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1339,(R (R Z5586 u62 62) u126 126),Z1339,Z1339⟩,⟨(R u75 Z2219 75),Z6846,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z2943 121),Z7818,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4727,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1594,(R (R Z5850 u62 62) u126 126),Z1594,Z1594⟩,⟨(R Z2452 u79 79),Z7080,(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R u128 Z3307 128)⟩,⟨⟨(R u4 Z990 4),(R Z4900 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z6334 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z7429,Z2668,Z2668⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1195,(R (R Z5308 u62 62) u126 126),Z1195,Z1195⟩,⟨Z2033,(R Z6727 u46 46),Z2033,Z2033⟩,⟨(R u117 Z2834 117),(R Z7674 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4247 u62 62) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1418 u27 27),Z5722,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2256,Z6889,Z2256,Z2256⟩,⟨(R u57 Z3001 57),(R (R Z7849 u46 46) u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4768 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1672 1),Z5970,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2494 128),Z7113,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3355⟩,⟨⟨(R u117 Z1053 117),(R Z5004 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1881 53),Z6430,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2694,Z7451,Z2694,Z2694⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R (R Z5395 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2076,Z6781,Z2076,Z2076⟩,⟨(R Z2885 u64 64),(R Z7724 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4546 u62 62) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1471 u13 13),(R Z5769 u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2295,(R Z6956 u47 47),Z2295,Z2295⟩,Z3072⟩,⟨⟨Z897,(R Z4844 u78 78),Z897,Z897⟩,⟨Z1744,Z6050,Z1744,Z1744⟩,⟨Z2576,(R Z7134 u47 47),Z2576,Z2576⟩,Z3452⟩,⟨⟨Z1100,(R (R (R Z5054 u62 62) u79 79) u126 126),Z1100,Z1100⟩,⟨Z1937,Z6510,Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z7481,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,Z5189,Z1128,Z1128⟩,⟨Z1976,Z6606,Z1976,Z1976⟩,⟨(R u117 Z2750 117),(R Z7549 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3886,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1313,(R Z5550 u106 106),Z1313,Z1313⟩,⟨(R Z2159 u46 46),(R Z6826 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7784 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u77 (R Z646 u73 73) 77) u78 78) u79 79),(R (R Z4686 u62 62) u126 126),(R (R (R u77 (R Z646 u73 73) 77) u78 78) u79 79),(R (R (R u77 (R Z646 u73 73) 77) u78 78) u79 79)⟩,⟨Z1569,Z5813,Z1569,Z1569⟩,⟨Z2429,(R Z7027 u46 46),Z2429,Z2429⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u91 Z961 91),(R Z4883 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1814 u67 67),(R Z6154 u46 46),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2635,Z7402,Z2635,Z2635⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3761,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1172,(R Z5274 u106 106),Z1172,Z1172⟩,⟨Z2014,(R Z6678 u47 47),Z2014,Z2014⟩,⟨(R Z2805 u126 126),(R Z7630 u47 47),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4114 u62 62) u79 79) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z5678 u62 62) u126 126),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R u75 Z2228 75),Z6854,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u57 Z2948 57),(R Z7824 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z731 u11 11) u13 13) u47 47),(R (R Z4734 u78 78) u79 79),(R (R (R Z731 u11 11) u13 13) u47 47),(R (R (R Z731 u11 11) u13 13) u47 47)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5860 u62 62) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7086,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R u68 Z1008 68),(R Z4918 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z6354,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2673,Z7434,Z2673,Z2673⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1208 u32 32),(R (R Z5312 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2044,Z6735,Z2044,Z2044⟩,⟨(R u117 Z2844 117),(R (R Z7682 u46 46) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4407,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1422 91),(R (R Z5741 u62 62) u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2266,(R Z6898 u47 47),Z2266,Z2266⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z840 65),(R Z4788 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5986,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2499 128),Z7118,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3375⟩,⟨⟨(R u117 Z1062 117),(R Z5021 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6454,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2706,Z7459,Z2706,Z2706⟩,Z3596⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z3854,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u57 Z1254 57),Z5404,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2080,(R Z6789 u46 46),Z2080,Z2080⟩,⟨(R u128 Z2896 128),(R Z7738 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u77 Z1479 77),(R Z5776 u106 106),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R (R Z2320 u13 13) u46 46),Z6971,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3076⟩,⟨⟨Z908,(R Z4848 u78 78),Z908,Z908⟩,⟨(R Z1762 u106 106),Z6062,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2597,(R Z7142 u47 47),Z2597,Z2597⟩,Z3458⟩,⟨⟨Z1107,(R (R Z5071 u62 62) u126 126),Z1107,Z1107⟩,⟨(R Z1949 u46 46),Z6526,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2729 53),Z7501,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R Z5198 u106 106),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z6630,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),(R Z7564 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z301,(R Z4031 u78 78),Z301,Z301⟩,⟨Z1328,(R (R Z5564 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2189,(R Z6835 u46 46),Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R Z7792 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z663,(R (R Z4702 u62 62) u126 126),Z663,Z663⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5826 u62 62) u126 126),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2435,Z7070,Z2435,Z2435⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z976 4),(R Z4890 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z6302,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,Z7412,Z2649,Z2649⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3776,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1178,(R (R Z5283 u62 62) u126 126),Z1178,Z1178⟩,⟨Z2024,(R (R Z6692 u46 46) u47 47),Z2024,Z2024⟩,⟨(R u53 Z2809 53),Z7641,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4181 u62 62) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R (R Z5700 u62 62) u126 126),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R u75 Z2235 75),(R Z6870 u46 46),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u57 Z2955 57),(R Z7834 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z762,(R (R Z4748 u78 78) u79 79),Z762,Z762⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5866 u62 62) u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2481,Z7093,Z2481,Z2481⟩,Z3325⟩,⟨⟨(R u68 Z1016 68),(R Z4933 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z6382,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,(R Z7441 u47 47),Z2681,Z2681⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1216 96),Z5356,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,Z6739,Z2056,Z2056⟩,⟨(R u117 Z2848 117),(R Z7693 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z384,(R Z4474 u106 106),Z384,Z384⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5752 u62 62) u126 126),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2276,Z6936,Z2276,Z2276⟩,(R u121 Z3036 121)⟩,⟨⟨Z859,(R Z4795 u78 78),Z859,Z859⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7124 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5034 u62 62) u79 79) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6470,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2715,(R Z7470 u46 46),Z2715,Z2715⟩,Z3620⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),Z3861,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u121 Z1270 121),Z5409,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z6796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2903 128),(R Z7756 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4641 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1500,Z1500⟩,⟨(R u77 Z2328 77),(R Z6979 u47 47),(R u77 Z2328 77),(R u77 Z2328 77)⟩,(R u128 Z3090 128)⟩,⟨⟨Z915,(R (R (R Z4857 u62 62) u78 78) u126 126),Z915,Z915⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨Z2601,(R Z7155 u47 47),Z2601,Z2601⟩,Z3469⟩,⟨⟨Z1114,(R (R Z5086 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1963,Z6545,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z7510,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1120,(R (R Z5170 u62 62) u126 126),Z1120,Z1120⟩,⟨Z1969,(R Z6554 u46 46),Z1969,Z1969⟩,⟨(R u117 Z2741 117),Z7520,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,Z3875,Z251,Z251⟩,⟨Z1289,(R (R Z5415 u62 62) u126 126),Z1289,Z1289⟩,⟨(R u121 Z2121 121),(R Z6815 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),(R Z7766 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),Z4659,(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨(R u96 Z1527 96),(R Z5787 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2376,Z7004,Z2376,Z2376⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z941 u27 27),(R (R Z4864 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1793,Z6126,Z1793,Z1793⟩,⟨Z2608,(R Z7164 u47 47),Z2608,Z2608⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,(R (R Z5206 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2005,Z6654,Z2005,Z2005⟩,⟨(R u53 Z2763 53),Z7586,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z317,(R Z4047 u78 78),Z317,Z317⟩,⟨Z1336,Z5583,Z1336,Z1336⟩,⟨(R Z2213 u11 11),Z6843,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u121 Z2938 121),(R Z7809 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4721 u62 62) u126 126),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u96 Z1588 96),(R (R Z5841 u62 62) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2449 u79 79),Z7077,(R Z2449 u79 79),(R Z2449 u79 79)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z6326,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z7424,Z2665,Z2665⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨Z2029,Z6719,Z2029,Z2029⟩,⟨(R u53 Z2821 53),(R Z7657 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4237,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1409,(R Z5708 u106 106),Z1409,Z1409⟩,⟨Z2248,(R Z6879 u46 46),Z2248,Z2248⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7843 u46 46) u47 47),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4763 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5914,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2490 128),Z7108,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3351⟩,⟨⟨(R u53 Z1038 53),(R Z4978 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),Z6410,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2691,Z7448,Z2691,Z2691⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z3831,(R u68 (R Z174 u67 67) 68),(R u68 (R Z174 u67 67) 68)⟩,⟨(R u96 Z1226 96),Z5368,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,(R Z6745 u47 47),Z2070,Z2070⟩,⟨(R Z2881 u64 64),(R Z7715 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z462,(R (R Z4506 u62 62) u126 126),Z462,Z462⟩,⟨Z1452,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1452,Z1452⟩,⟨(R Z2292 u106 106),(R Z6943 u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z887,(R Z4838 u78 78),Z887,Z887⟩,⟨Z1734,Z6022,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7131,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3415⟩,⟨⟨Z1090,(R (R (R Z5049 u62 62) u79 79) u126 126),Z1090,Z1090⟩,⟨Z1924,Z6493,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z7477,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1125,Z5184,Z1125,Z1125⟩,⟨Z1973,Z6562,Z1973,Z1973⟩,⟨(R u117 Z2745 117),(R Z7535 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3883,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1302,Z5538,Z1302,Z1302⟩,⟨Z2138,Z6823,Z2138,Z2138⟩,⟨(R u57 Z2922 57),(R Z7779 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4674,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R (R Z5805 u62 62) u126 126),Z1553,Z1553⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z7019 u47 47),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4874 u62 62) u78 78) u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,Z6146,Z1805,Z1805⟩,⟨Z2613,(R Z7170 u47 47),Z2613,Z2613⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3758,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1161,(R (R Z5266 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2010,Z6666,Z2010,Z2010⟩,⟨(R u117 Z2785 117),(R Z7615 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),(R Z4105 u79 79),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1340,Z5660,Z1340,Z1340⟩,⟨Z2220,Z6850,Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R Z7820 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z713,(R (R Z4729 u62 62) u126 126),Z713,Z713⟩,⟨(R u91 Z1597 91),(R (R Z5852 u62 62) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2453 u79 79),Z7083,(R Z2453 u79 79),(R Z2453 u79 79)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4901 u62 62) u78 78) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z6338 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,(R Z7430 u46 46),Z2670,Z2670⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1198,Z5309,Z1198,Z1198⟩,⟨Z2038,(R Z6728 u47 47),Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R Z7675 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4305 u62 62) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5723 u62 62) u126 126),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2258,Z6892,Z2258,Z2258⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4777 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1674 1),Z5974,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,(R Z7114 u46 46),Z2495,Z2495⟩,Z3357⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5010 u62 62) u79 79) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z6442,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2700,Z7455,Z2700,Z2700⟩,Z3593⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3837,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u57 Z1242 57),Z5399,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2077,Z6782,Z2077,Z2077⟩,⟨(R u128 Z2890 128),Z7733,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R Z4579 u106 106),(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨(R Z1472 u13 13),(R (R (R Z5772 u62 62) u106 106) u126 126),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6961,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R Z3073 u64 64)⟩,⟨⟨Z899,(R Z4845 u78 78),Z899,Z899⟩,⟨Z1750,Z6054,Z1750,Z1750⟩,⟨Z2581,Z7135,Z2581,Z2581⟩,Z3454⟩,⟨⟨Z1101,(R Z5055 u79 79),Z1101,Z1101⟩,⟨Z1940,Z6514,Z1940,Z1940⟩,⟨(R u53 Z2726 53),(R (R Z7483 u46 46) u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R Z5190 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1977,(R Z6614 u46 46),Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z7552,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3967 u62 62) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1316,Z5556,Z1316,Z1316⟩,⟨Z2160,Z6829,Z2160,Z2160⟩,⟨(R u57 Z2929 57),(R Z7787 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R u77 (R Z647 u73 73) 77) u78 78) u79 79),(R (R Z4687 u62 62) u126 126),(R (R (R u77 (R Z647 u73 73) 77) u78 78) u79 79),(R (R (R u77 (R Z647 u73 73) 77) u78 78) u79 79)⟩,⟨Z1573,(R (R Z5814 u62 62) u126 126),Z1573,Z1573⟩,⟨Z2430,(R Z7028 u47 47),Z2430,Z2430⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z966 u67 67),(R (R (R Z4887 u62 62) u78 78) u126 126),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1815 u67 67),(R Z6158 u47 47),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2639,(R Z7407 u46 46),Z2639,Z2639⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1174,(R (R (R Z5275 u62 62) u106 106) u126 126),Z1174,Z1174⟩,⟨Z2016,(R Z6680 u47 47),Z2016,Z2016⟩,⟨Z2806,Z7633,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4115 u62 62) u79 79) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 (R u75 Z1377 75) 91),(R (R Z5685 u62 62) u126 126),(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨(R u75 Z2230 75),(R Z6860 u47 47),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u57 Z2949 57),Z7825,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z758,(R (R Z4735 u78 78) u79 79),Z758,Z758⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5862 u62 62) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7087,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3317⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4919 u62 62) u79 79) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z6358,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,Z7438,Z2677,Z2677⟩,Z3557⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1210 96),(R (R Z5338 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2046,Z6736,Z2046,Z2046⟩,⟨(R u117 Z2845 117),(R Z7685 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4413 u62 62) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1424 91),(R (R Z5745 u62 62) u126 126),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2267,Z6933,Z2267,Z2267⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z843 65),(R (R Z4789 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5989,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2500 128),Z7119,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3376⟩,⟨⟨(R u117 Z1064 117),(R Z5026 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6461,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,(R Z7465 u47 47),Z2707,Z2707⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3858,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1256 u27 27),Z5405,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2081,(R Z6790 u47 47),Z2081,Z2081⟩,⟨(R u128 Z2899 128),(R Z7744 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4613 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u77 Z1481 77),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R Z2321 u13 13) u47 47),Z6972,(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,(R Z3078 u64 64)⟩,⟨⟨Z911,(R Z4853 u78 78),Z911,Z911⟩,⟨(R Z1763 u106 106),Z6078,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2598,Z7143,Z2598,Z2598⟩,Z3460⟩,⟨⟨Z1108,Z5072,Z1108,Z1108⟩,⟨Z1954,Z6533,Z1954,Z1954⟩,⟨(R u53 Z2731 53),Z7502,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z5200,Z1137,Z1137⟩,⟨(R Z2001 u47 47),Z6634,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2756 53),Z7567,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z302,(R Z4039 u78 78),Z302,Z302⟩,⟨Z1329,(R (R Z5570 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2191,(R Z6836 u47 47),Z2191,Z2191⟩,⟨(R u121 Z2933 121),(R Z7794 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z664,(R (R Z4703 u62 62) u126 126),Z664,Z664⟩,⟨(R u96 Z1581 96),(R (R Z5830 u62 62) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2438,Z7071,Z2438,Z2438⟩,(R u128 Z3243 128)⟩,⟨⟨(R u4 Z978 4),(R Z4891 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z6306,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2658,Z7413,Z2658,Z2658⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3778,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1179,Z5284,Z1179,Z1179⟩,⟨Z2025,(R Z6694 u46 46),Z2025,Z2025⟩,⟨(R u53 Z2810 53),Z7643,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4182 u62 62) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 (R u75 Z1386 75) 91),(R (R Z5703 u62 62) u126 126),(R u91 (R u75 Z1386 75) 91),(R u91 (R u75 Z1386 75) 91)⟩,⟨Z2236,(R Z6871 u47 47),Z2236,Z2236⟩,⟨(R u57 Z2956 57),Z7835,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z765,(R (R (R (R Z4749 u62 62) u78 78) u79 79) u126 126),Z765,Z765⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5868 u62 62) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2483 128),Z7097,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3331⟩,⟨⟨Z1018,(R (R (R Z4935 u62 62) u79 79) u126 126),Z1018,Z1018⟩,⟨(R u68 Z1862 68),(R Z6386 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2683,Z7442,Z2683,Z2683⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3827,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1217 96),Z5358,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2058,Z6740,Z2058,Z2058⟩,⟨Z2857,(R Z7694 u47 47),Z2857,Z2857⟩⟩,⟨⟨Z440,Z4486,Z440,Z440⟩,⟨(R u91 Z1429 91),(R Z5755 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2278,Z6939,Z2278,Z2278⟩,(R u121 Z3037 121)⟩,⟨⟨Z864,(R (R (R Z4797 u62 62) u78 78) u126 126),Z864,Z864⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7125 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3384⟩,⟨⟨Z1076,(R (R (R Z5040 u62 62) u79 79) u126 126),Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z6471,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2716,(R Z7471 u47 47),Z2716,Z2716⟩,Z3633⟩⟩,⟨⟨⟨Z228,Z3862,Z228,Z228⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5410 u62 62) u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2089 57),Z6797,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2904,(R Z7759 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4642 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,(R Z5783 u106 106),Z1505,Z1505⟩,⟨(R u77 Z2330 77),(R Z6989 u47 47),(R u77 Z2330 77),(R u77 Z2330 77)⟩,(R u128 Z3095 128)⟩,⟨⟨Z916,(R (R Z4859 u78 78) u106 106),Z916,Z916⟩,⟨Z1787,Z6110,Z1787,Z1787⟩,⟨Z2602,(R Z7159 u46 46),Z2602,Z2602⟩,Z3470⟩,⟨⟨Z1115,(R (R Z5113 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1964,Z6546,Z1964,Z1964⟩,⟨(R u117 Z2737 117),Z7513,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1122,(R (R Z5176 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1970,(R Z6557 u47 47),Z1970,Z1970⟩,⟨(R u117 Z2742 117),Z7522,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z254,Z3880,Z254,Z254⟩,⟨Z1291,Z5416,Z1291,Z1291⟩,⟨(R u121 Z2123 121),Z6818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R Z7772 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4665 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1528 96),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z7005 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z943 u27 27),(R (R Z4865 u78 78) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1796,Z6129,Z1796,Z1796⟩,⟨Z2609,Z7165,Z2609,Z2609⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1155,Z5207,Z1155,Z1155⟩,⟨Z2007,(R Z6658 u46 46),Z2007,Z2007⟩,⟨(R u117 Z2780 117),Z7588,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),(R Z4059 u79 79),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1337,(R (R Z5584 u62 62) u126 126),Z1337,Z1337⟩,⟨(R (R Z2214 u11 11) u47 47),(R Z6844 u46 46),(R (R Z2214 u11 11) u47 47),(R (R Z2214 u11 11) u47 47)⟩,⟨(R u121 Z2939 121),Z7810,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4722 u62 62) u126 126),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u91 Z1590 91),(R (R Z5845 u62 62) u126 126),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2450 u79 79),(R Z7078 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u4 Z987 4),(R Z4898 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z6330,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z7425,Z2666,Z2666⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1189,(R (R Z5305 u62 62) u126 126),Z1189,Z1189⟩,⟨Z2030,Z6722,Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z7662,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4245 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1410,(R Z5714 u106 106),Z1410,Z1410⟩,⟨Z2253,(R Z6881 u47 47),Z2253,Z2253⟩,⟨Z2999,(R Z7844 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z780,(R Z4765 u78 78),Z780,Z780⟩,⟨(R u96 Z1653 96),Z5954,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2491,Z7109,Z2491,Z2491⟩,Z3352⟩,⟨⟨(R u53 Z1043 53),(R Z4999 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),Z6422,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2692,(R Z7449 u46 46),Z2692,Z2692⟩,Z3587⟩⟩,⟨⟨⟨Z175,Z3832,Z175,Z175⟩,⟨(R u96 Z1228 96),Z5369,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2072,Z6746,Z2072,Z2072⟩,⟨(R Z2883 u64 64),(R Z7719 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z488 u73 73) u78 78) u106 106),Z4539,(R (R (R Z488 u73 73) u78 78) u106 106),(R (R (R Z488 u73 73) u78 78) u106 106)⟩,⟨Z1469,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1469,Z1469⟩,⟨Z2293,Z6947,Z2293,Z2293⟩,Z3052⟩,⟨⟨Z888,(R Z4842 u78 78),Z888,Z888⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7132,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3417⟩,⟨⟨Z1093,(R (R (R Z5052 u62 62) u79 79) u126 126),Z1093,Z1093⟩,⟨Z1928,Z6494,Z1928,Z1928⟩,⟨(R u53 Z2723 53),(R Z7479 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,(R (R Z5185 u62 62) u126 126),Z1126,Z1126⟩,⟨Z1974,Z6581,Z1974,Z1974⟩,⟨(R u117 Z2747 117),(R Z7536 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3884,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1305,(R (R Z5540 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2151,Z6824,Z2151,Z2151⟩,⟨(R u57 Z2926 57),Z7782,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4683,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1567,(R (R Z5809 u62 62) u126 126),Z1567,Z1567⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7023 u46 46),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z956,(R Z4875 u78 78),Z956,Z956⟩,⟨Z1808,Z6149,Z1808,Z1808⟩,⟨Z2623,Z7399,Z2623,Z2623⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3759,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1162,(R Z5268 u106 106),Z1162,Z1162⟩,⟨Z2011,(R Z6674 u46 46),Z2011,Z2011⟩,⟨(R u117 Z2786 117),(R Z7620 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),(R Z4111 u79 79),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R (R Z5661 u62 62) u126 126),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R u75 Z2222 75),(R Z6852 u46 46),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z2945 121),Z7821,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R (R Z4730 u62 62) u126 126),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R u96 Z1634 96),(R (R Z5855 u62 62) u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2454,Z7084,Z2454,Z2454⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u68 Z1002 68),(R Z4902 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z6342,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,(R Z7431 u47 47),Z2671,Z2671⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3800,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1203 u32 32),(R (R Z5310 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,Z6733,Z2040,Z2040⟩,⟨(R u117 Z2836 117),(R Z7678 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4306 u62 62) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1420 u32 32),(R (R Z5730 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2259,Z6895,Z2259,Z2259⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2496 128),(R Z7115 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3359⟩,⟨⟨(R u117 Z1058 117),(R (R (R (R Z5019 u62 62) u79 79) u106 106) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),Z6450,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2703,(R Z7457 u46 46),Z2703,Z2703⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3839,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1244 57),(R (R Z5401 u62 62) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2078,Z6784,Z2078,Z2078⟩,⟨(R u128 Z2893 128),Z7735,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R (R (R Z4581 u62 62) u106 106) u126 126),(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79)⟩,⟨(R Z1473 u13 13),(R Z5774 u106 106),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6964,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨Z901,(R Z4846 u78 78),Z901,Z901⟩,⟨(R Z1760 u106 106),Z6058,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z7139,Z2582,Z2582⟩,Z3455⟩,⟨⟨Z1103,(R (R (R Z5056 u62 62) u79 79) u126 126),Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R Z6518 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2727 53),(R Z7484 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R (R Z5192 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1978,(R Z6618 u47 47),Z1978,Z1978⟩,⟨(R u117 Z2752 117),(R Z7554 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,(R Z3987 u78 78),Z281,Z281⟩,⟨Z1319,(R (R Z5557 u62 62) u126 126),Z1319,Z1319⟩,⟨(R Z2161 u46 46),Z6830,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7788 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R u77 (R Z648 u73 73) 77) u78 78) u79 79),Z4695,(R (R (R u77 (R Z648 u73 73) 77) u78 78) u79 79),(R (R (R u77 (R Z648 u73 73) 77) u78 78) u79 79)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5816 u62 62) u126 126),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2432,(R Z7032 u46 46),Z2432,Z2432⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z970,(R Z4888 u78 78),Z970,Z970⟩,⟨(R Z1816 u67 67),Z6162,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2645,(R Z7408 u47 47),Z2645,Z2645⟩,Z3519⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,(R Z5276 u106 106),Z1176,Z1176⟩,⟨Z2021,Z6682,Z2021,Z2021⟩,⟨(R u53 Z2807 53),Z7634,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4119 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z5691 u62 62) u126 126),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R u75 Z2233 75),(R Z6865 u46 46),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u57 Z2950 57),(R Z7830 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z759,(R (R Z4737 u78 78) u79 79),Z759,Z759⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5863,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7091 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3319⟩,⟨⟨(R u68 Z1012 68),(R (R Z4927 u79 79) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z6361,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,Z7439,Z2678,Z2678⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1212,Z5339,Z1212,Z1212⟩,⟨Z2052,Z6737,Z2052,Z2052⟩,⟨(R u117 Z2846 117),Z7688,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4414 u62 62) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5748 u62 62) u126 126),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2273,Z6934,Z2273,Z2273⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z845 65),(R Z4793 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5990,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2502,Z7122,Z2502,Z2502⟩,Z3378⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5027 u62 62) u79 79) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z6462,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2713,Z7468,Z2713,Z2713⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3859,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5406 u62 62) u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2082,Z6791,Z2082,Z2082⟩,⟨(R u128 Z2900 128),(R Z7745 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4614 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u77 Z1487 77),(R Z5779 u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2322,Z6976,Z2322,Z2322⟩,(R u128 Z3083 128)⟩,⟨⟨Z913,(R Z4855 u78 78),Z913,Z913⟩,⟨(R Z1764 u106 106),Z6082,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2599,Z7150,Z2599,Z2599⟩,Z3462⟩,⟨⟨Z1110,Z5076,Z1110,Z1110⟩,⟨Z1957,Z6537,Z1957,Z1957⟩,⟨(R u53 Z2732 53),Z7503,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,Z5201,Z1146,Z1146⟩,⟨(R Z2002 u47 47),(R Z6638 u46 46),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2757 53),Z7568,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,(R (R (R Z4041 u62 62) u78 78) u126 126),Z304,Z304⟩,⟨Z1331,(R (R Z5575 u62 62) u126 126),Z1331,Z1331⟩,⟨(R Z2210 u47 47),Z6839,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2934 121),(R Z7800 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z666,(R (R Z4713 u62 62) u126 126),Z666,Z666⟩,⟨(R u96 Z1583 96),(R (R Z5833 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2439,Z7072,Z2439,Z2439⟩,(R u128 Z3245 128)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z6309,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z7420 u47 47),Z2660,Z2660⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,(R (R Z5290 u62 62) u126 126),Z1180,Z1180⟩,⟨Z2026,(R Z6702 u47 47),Z2026,Z2026⟩,⟨(R u53 Z2817 53),(R Z7648 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4206,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 (R u75 Z1387 75) 91),Z5704,(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨Z2242,(R Z6874 u46 46),Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R (R Z7837 u46 46) u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z767,(R (R Z4750 u78 78) u79 79),Z767,Z767⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5869 u62 62) u126 126),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2484,Z7098,Z2484,Z2484⟩,Z3333⟩,⟨⟨Z1023,(R (R (R Z4950 u62 62) u79 79) u126 126),Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R Z6390 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,Z7444,Z2684,Z2684⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3828,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1219 96),Z5359,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2059,Z6742,Z2059,Z2059⟩,⟨Z2859,Z7700,Z2859,Z2859⟩⟩,⟨⟨Z453,Z4487,Z453,Z453⟩,⟨(R u96 Z1433 96),(R Z5756 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2289 u106 106),Z6940,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z869,(R Z4798 u78 78),Z869,Z869⟩,⟨Z1720,Z6010,Z1720,Z1720⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7126,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3385⟩,⟨⟨Z1077,(R Z5042 u79 79),Z1077,Z1077⟩,⟨(R u117 Z1913 117),Z6474,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2717,Z7474,Z2717,Z2717⟩,Z3635⟩⟩,⟨⟨⟨Z248,Z3863,Z248,Z248⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5412,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2091 57),(R Z6803 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z2905 128),(R Z7760 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),(R (R Z4643 u62 62) u126 126),(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨Z1506,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1506,Z1506⟩,⟨(R u77 Z2334 77),Z6992,(R u77 Z2334 77),(R u77 Z2334 77)⟩,(R u128 Z3096 128)⟩,⟨⟨Z917,(R (R Z4861 u78 78) u106 106),Z917,Z917⟩,⟨Z1788,Z6114,Z1788,Z1788⟩,⟨Z2604,(R Z7160 u47 47),Z2604,Z2604⟩,Z3471⟩,⟨⟨Z1116,(R (R Z5136 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1965,Z6549,Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z7517,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1123,(R (R Z5181 u62 62) u126 126),Z1123,Z1123⟩,⟨Z1971,(R Z6558 u47 47),Z1971,Z1971⟩,⟨(R u117 Z2743 117),(R Z7527 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z264,Z3881,Z264,Z264⟩,⟨Z1299,(R (R Z5417 u62 62) u126 126),Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z6819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z7773 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4666 u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1537 96),(R (R Z5794 u62 62) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z7006 u47 47),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u91 Z948 91),(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1802,Z6130,Z1802,Z1802⟩,⟨Z2610,(R (R Z7167 u46 46) u47 47),Z2610,Z2610⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1156,(R (R Z5233 u62 62) u126 126),Z1156,Z1156⟩,⟨Z2008,(R Z6660 u46 46),Z2008,Z2008⟩,⟨(R u117 Z2782 117),(R Z7602 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z4083 u79 79) u106 106),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1338,Z5585,Z1338,Z1338⟩,⟨(R (R Z2215 u11 11) u47 47),(R Z6845 u47 47),(R (R Z2215 u11 11) u47 47),(R (R Z2215 u11 11) u47 47)⟩,⟨(R u121 Z2942 121),(R Z7815 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4723 u62 62) u126 126),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u91 Z1592 91),(R (R Z5848 u62 62) u126 126),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2451 u79 79),(R Z7079 u47 47),(R Z2451 u79 79),(R Z2451 u79 79)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4899 u62 62) u78 78) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z6333 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,Z7428,Z2667,Z2667⟩,Z3542⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1192,Z5307,Z1192,Z1192⟩,⟨Z2032,Z6725,Z2032,Z2032⟩,⟨(R u117 Z2833 117),Z7673,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4246 u62 62) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5715 u62 62) u106 106) u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2254,Z6888,Z2254,Z2254⟩,⟨(R u57 Z3000 57),(R Z7846 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4766 u62 62) u78 78) u126 126),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2492 128),Z7112,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3353⟩,⟨⟨Z1044,(R (R (R Z5000 u62 62) u79 79) u126 126),Z1044,Z1044⟩,⟨(R u53 Z1879 53),Z6426,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2693,(R Z7450 u47 47),Z2693,Z2693⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1231,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1231,Z1231⟩,⟨Z2073,Z6779,Z2073,Z2073⟩,⟨(R Z2884 u64 64),(R Z7720 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u106 106),(R (R Z4545 u62 62) u126 126),(R (R (R Z491 u73 73) u78 78) u106 106),(R (R (R Z491 u73 73) u78 78) u106 106)⟩,⟨(R Z1470 u13 13),(R Z5768 u106 106),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2294 u106 106),Z6953,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3062⟩,⟨⟨Z895,(R Z4843 u78 78),Z895,Z895⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨Z2560,(R Z7133 u46 46),Z2560,Z2560⟩,Z3418⟩,⟨⟨Z1098,(R Z5053 u79 79),Z1098,Z1098⟩,⟨Z1931,Z6506,Z1931,Z1931⟩,⟨(R u53 Z2724 53),(R Z7480 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,(R (R Z5188 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1975,(R Z6586 u46 46),Z1975,Z1975⟩,⟨(R u117 Z2748 117),Z7537,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨Z1311,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1311,Z1311⟩,⟨(R Z2157 u46 46),(R Z6825 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2927 57),(R Z7783 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4685 u62 62) u126 126),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1568,(R (R Z5812 u62 62) u126 126),Z1568,Z1568⟩,⟨Z2428,(R Z7024 u47 47),Z2428,Z2428⟩,Z3211⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4881 u62 62) u78 78) u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1813 u67 67),Z6150,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2634,Z7400,Z2634,Z2634⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3760,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,(R Z5270 u106 106),Z1167,Z1167⟩,⟨Z2012,(R Z6677 u47 47),Z2012,Z2012⟩,⟨(R u117 Z2789 117),(R Z7624 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z334,(R (R (R Z4113 u62 62) u79 79) u126 126),Z334,Z334⟩,⟨(R u91 (R u75 Z1373 75) 91),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R u75 Z2224 75),(R Z6853 u47 47),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2946,(R Z7823 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R (R Z730 u11 11) u47 47),(R (R Z4731 u62 62) u126 126),(R (R Z730 u11 11) u47 47),(R (R Z730 u11 11) u47 47)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5858 u62 62) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2472,Z7085,Z2472,Z2472⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z6350,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2672,Z7432,Z2672,Z2672⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1207 u32 32),Z5311,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2042,Z6734,Z2042,Z2042⟩,⟨(R u117 Z2843 117),(R Z7679 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4311,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5736 u62 62) u126 126),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2264,(R Z6897 u46 46),Z2264,Z2264⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z817 1),(R Z4783 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2497 128),Z7116,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3373⟩,⟨⟨(R u117 Z1059 117),(R (R Z5020 u79 79) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z6453,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2704,(R Z7458 u47 47),Z2704,Z2704⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3840,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1253 57),Z5403,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2079,Z6787,Z2079,Z2079⟩,⟨(R u128 Z2894 128),(R Z7737 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z546,(R (R (R Z4582 u62 62) u106 106) u126 126),Z546,Z546⟩,⟨(R u77 Z1476 77),(R Z5775 u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z6968 u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,(R Z3075 u64 64)⟩,⟨⟨Z903,(R (R (R Z4847 u62 62) u78 78) u126 126),Z903,Z903⟩,⟨Z1761,Z6061,Z1761,Z1761⟩,⟨Z2585,(R Z7141 u46 46),Z2585,Z2585⟩,Z3456⟩,⟨⟨Z1105,Z5070,Z1105,Z1105⟩,⟨(R Z1948 u46 46),(R Z6522 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2728 53),(R Z7486 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,Z5197,Z1134,Z1134⟩,⟨Z1984,Z6622,Z1984,Z1984⟩,⟨Z2753,(R Z7558 u47 47),Z2753,Z2753⟩⟩,⟨⟨Z289,(R Z4023 u78 78),Z289,Z289⟩,⟨Z1325,Z5558,Z1325,Z1325⟩,⟨(R Z2162 u46 46),Z6833,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z7791 u46 46) u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u77 (R Z651 u73 73) 77) u79 79),(R (R Z4701 u62 62) u126 126),(R (R u77 (R Z651 u73 73) 77) u79 79),(R (R u77 (R Z651 u73 73) 77) u79 79)⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5821 u62 62) u126 126),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2433,Z7068,Z2433,Z2433⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z973 4),(R Z4889 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1817 u67 67),Z6294,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2646,Z7411,Z2646,Z2646⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,Z5282,Z1177,Z1177⟩,⟨Z2022,(R (R Z6690 u46 46) u47 47),Z2022,Z2022⟩,⟨(R u53 Z2808 53),(R Z7640 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4142,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R (R Z5696 u62 62) u126 126),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u75 Z2234 75),(R Z6866 u47 47),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u57 Z2954 57),(R Z7833 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z760,(R (R Z4744 u78 78) u79 79),Z760,Z760⟩,⟨(R u96 Z1643 96),(R (R Z5864 u62 62) u126 126),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7092 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3321⟩,⟨⟨(R u68 Z1015 68),(R Z4930 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z6362,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R Z7440 u46 46),Z2680,Z2680⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),Z5352,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2055,Z6738,Z2055,Z2055⟩,⟨(R u117 Z2847 117),Z7691,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4415 u62 62) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5750 u62 62) u126 126),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2274,Z6935,Z2274,Z2274⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z849 65),(R Z4794 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5998,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7123,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3380⟩,⟨⟨(R u117 Z1067 117),(R Z5028 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6469,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,Z7469,Z2714,Z2714⟩,Z3613⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),Z3860,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u121 Z1268 121),Z5408,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6794,Z2083,Z2083⟩,⟨(R u128 Z2902 128),(R Z7755 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4615 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,(R Z5780 u106 106),Z1495,Z1495⟩,⟨(R u77 Z2325 77),(R Z6978 u46 46),(R u77 Z2325 77),(R u77 Z2325 77)⟩,(R u128 Z3089 128)⟩,⟨⟨Z914,(R Z4856 u78 78),Z914,Z914⟩,⟨Z1765,(R Z6086 u46 46),Z1765,Z1765⟩,⟨Z2600,(R Z7154 u46 46),Z2600,Z2600⟩,Z3465⟩,⟨⟨Z1113,Z5081,Z1113,Z1113⟩,⟨Z1961,Z6541,Z1961,Z1961⟩,⟨(R u53 Z2735 53),(R Z7509 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3735,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1151,Z5204,Z1151,Z1151⟩,⟨(R Z2003 u47 47),(R Z6644 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2759 53),(R Z7575 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z306,(R (R (R Z4042 u62 62) u78 78) u126 126),Z306,Z306⟩,⟨Z1332,(R (R Z5579 u62 62) u126 126),Z1332,Z1332⟩,⟨(R (R Z2211 u11 11) u47 47),Z6840,(R (R Z2211 u11 11) u47 47),(R (R Z2211 u11 11) u47 47)⟩,⟨(R u121 Z2936 121),Z7803,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,(R (R Z4714 u62 62) u126 126),Z669,Z669⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5835 u62 62) u126 126),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2441,Z7073,Z2441,Z2441⟩,(R u128 Z3247 128)⟩,⟨⟨(R u4 Z982 4),(R Z4894 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z6310,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z7421,Z2661,Z2661⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3782,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1181,(R (R Z5296 u62 62) u126 126),Z1181,Z1181⟩,⟨Z2027,Z6716,Z2027,Z2027⟩,⟨(R u53 Z2818 53),(R Z7649 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4217,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1389 91),(R (R Z5705 u62 62) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2243,(R Z6875 u47 47),Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R Z7838 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z771,(R Z4751 u78 78),Z771,Z771⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5871 u62 62) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2486 128),(R Z7104 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3337⟩,⟨⟨(R u53 Z1027 53),(R Z4951 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z6394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2689,Z7445,Z2689,Z2689⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3829,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),(R (R Z5361 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2064,Z6743,Z2064,Z2064⟩,⟨Z2878,(R Z7701 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨Z1447,(R Z5757 u106 106),Z1447,Z1447⟩,⟨(R Z2290 u106 106),Z6941,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z882,(R (R (R Z4824 u62 62) u78 78) u126 126),Z882,Z882⟩,⟨Z1726,(R Z6014 u46 46),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7128,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3390⟩,⟨⟨Z1087,(R (R (R Z5045 u62 62) u79 79) u126 126),Z1087,Z1087⟩,⟨(R u117 Z1914 117),(R Z6478 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2718,(R Z7475 u46 46),Z2718,Z2718⟩,Z3639⟩⟩,⟨⟨⟨Z249,Z3866,Z249,Z249⟩,⟨(R u121 Z1279 121),(R (R Z5413 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z6808,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2908,(R (R Z7763 u46 46) u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),Z4657,(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨Z1508,(R Z5785 u106 106),Z1508,Z1508⟩,⟨(R u77 Z2336 77),(R Z6998 u47 47),(R u77 Z2336 77),(R u77 Z2336 77)⟩,(R u128 Z3097 128)⟩,⟨⟨Z924,(R (R Z4862 u78 78) u106 106),Z924,Z924⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨Z2606,Z7161,Z2606,Z2606⟩,Z3472⟩,⟨⟨Z1118,(R (R Z5146 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1966,Z6550,Z1966,Z1966⟩,⟨(R u117 Z2739 117),(R Z7518 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29227 ok29227)
