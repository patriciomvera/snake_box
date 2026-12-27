import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38675 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 7969786164642314584102) (lf 90117)) (node (lf 88253503491431971867082756) (lf 15436333158) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 8559964868217642598414) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646761) (lf 3457381) (lf 1153043564893814872) (lf 1646761)) (node (lf 12550758563) (lf 126455514972206) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 1022413883174158368) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 7231844334202947633172) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 95666572230702) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 981896874993221686) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 140754334220348) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 8191102048734865047574) (lf 2023655) (lf 2023655))) (node (node (lf 10403094669) (lf 927853682484691020) (lf 10403094669) (lf 10403094669)) (node (lf 31339772813353) (lf 126458199326806) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388194831515674) (lf 7231817308207136849932) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 7305658338692754096160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597573) (lf 3359035) (lf 8560118009296671146032) (lf 1597573)) (node (lf 56628003266595) (lf 1035947771666677850) (lf 56628003266595) (lf 56628003266595)) (node (lf 954875284611965060) (lf 1022421578547707918) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62129454227497) (lf 7969732108252646506510) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 102266661453876) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1022418281489170468) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 7010555462912068419604) (lf 7584161841) (lf 7584161841))) (node (node (lf 7822230218758660702340) (lf 442373) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187603) (lf 113262180548666) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587207) (lf 1044959922616074328) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248887001) (lf 8191210135125922136086) (lf 17248887001) (lf 17248887001))) (node (node (lf 846764701211852940) (lf 963886877550231636) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559963) (lf 16912449648) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553096569036) (lf 8560027917512914272268) (lf 138553096569036) (lf 138553096569036)) (node (lf 3260685) (lf 8560118000500578123808) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3260741) (lf 8560262124484747264048) (lf 1155205)) (node (lf 3288670247) (lf 7600896322462261133356) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 1022425976996937748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 7969840194643703595022) (lf 614443) (lf 614443))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8707709976289488437388) (lf 918833287546896436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978770998018190) (lf 1022435873809694758) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007219) (lf 1153025968144105492) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 13691297868) (lf 14563877015) (lf 14563877015)) (node (lf 31339638464533) (lf 8043744288718243676218) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 7010402336126691033100) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 1153009475872096282) (lf 2056411) (lf 2056411))) (node (node (lf 122608365592731) (lf 139646433361927) (lf 122608365592731) (lf 122608365592731)) (node (lf 1423205656064065580) (lf 1135019264605814860) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 122610245034143) (lf 8560117989505461846028) (lf 122610245034143) (lf 122610245034143)) (node (lf 3211543) (lf 8560289137286418513952) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335877) (lf 3490135) (lf 8560262131081817030716) (lf 335877)) (node (lf 12416589993) (lf 8043744281021662281772) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1130525562327777302) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 6789077440436839301140) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 10604118023) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155279) (lf 1135006070466281524) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916739) (lf 1022420481854636088) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 1153006177068728342) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698143899) (lf 819207) (lf 14698143899) (lf 14698143899)) (node (lf 134702322458773) (lf 117661569302606) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 1153002877862707212) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544365527102) (lf 8560262112390119358490) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1335331) (lf 1144013272002838580) (lf 1335331) (lf 1335331)) (node (lf 1432179320012849198) (lf 9298140915524447191126) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 843875) (lf 1153049057351761932) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 8560118002699601379364) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 7305739406784581795878) (lf 286727)) (node (lf 99517413499043) (lf 927853684028194892) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1022421578413490188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 1153006176531857422) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812045835) (lf 3457383) (lf 1812045835) (lf 1812045835)) (node (lf 24741897609229) (lf 7600977388355065577518) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 1022420480244023328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 1153009475469443092) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155862660481064) (lf 113257214492726) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 117112149942421) (lf 1044959920871243838) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 6936768487716607623190) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269901) (lf 112157702848519) (lf 1269901) (lf 1269901)) (node (lf 171527639564328) (lf 14630551642) (lf 171527639564328) (lf 171527639564328)) (node (lf 14698569883) (lf 6125039685380314759180) (lf 14698569883) (lf 14698569883)) (node (lf 3514795) (lf 6789194540624220913696) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3506491) (lf 7305757426680649449520) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 139648580960368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 1022439170734014478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 7305658328797149446158) (lf 15638257865) (lf 15638257865))) (node (node (lf 1207006484530044932) (lf 3506547) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 103915728511117) (lf 113261777895476) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 1022425978070679588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 8560081965106489327636) (lf 958547) (lf 958547))) (node (node (lf 10256777044238822162438) (lf 112159112134710) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148170915) (lf 12483067962) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 140752723886174) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153056760913527000) (lf 8191246163922941165590) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 122606352326811) (lf 117656804687958) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224227824150620029098) (lf 927853680135880780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604059) (lf 6789194529629104635916) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 1153024869437767712) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3227975) (lf 7010609525898806263864) (lf 1105927)) (node (lf 3825541157) (lf 116559775957036) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1130531059751780372) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 1153025967741452302) (lf 2056429) (lf 2056429))) (node (node (lf 96217938911371) (lf 3441023) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 954862083760619572) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583948877) (lf 140754334040102) (lf 7583948877) (lf 7583948877)) (node (lf 2023603) (lf 8560262109091584475156) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 13825064967) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025196665124454420) (lf 102262098395194) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 5682263784414951669772) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020088513050675347516) (lf 1153012774407028762) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122608365592719) (lf 11544018988) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685107373) (lf 963883577471844430) (lf 12685107373) (lf 12685107373)) (node (lf 140202699579551) (lf 7969840193544191967244) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326231) (lf 7231871364596804927524) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3391835) (lf 8191246185913173721150) (lf 1253511)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1022408385213284378) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 8559964871516177481748) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 13690830902) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1022439173552586808) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 8560009908611962896406) (lf 2007253) (lf 2007253))) (node (node (lf 14698111115) (lf 917509) (lf 14698111115) (lf 14698111115)) (node (lf 9002839869819446395028) (lf 13825343566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 6124994649384040972300) (lf 14564384981) (lf 14564384981)) (node (lf 141304358887647) (lf 6493992592248802672672) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476967587) (lf 119857371365430) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 1035947767908565082) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 6936642382528994508814) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 8560136017098110894116) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 1153025969352065062) (lf 548875)) (node (lf 810740302977712260) (lf 981897979068366926) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681079912863791333380) (lf 1022439170599796748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 6789122473134578204686) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476770955) (lf 3391851) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 927837187461464110) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 1022425977802244128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 8560027921910960783380) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981059645083369476) (lf 98965107015732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97318457409704) (lf 1035947767908483126) (lf 97318457409704) (lf 97318457409704)) (node (lf 134704738771141) (lf 1022435875822960708) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577798329) (lf 6936804516513626652694) (lf 16577798329) (lf 16577798329))) (node (node (lf 1319061) (lf 1144026463994478597) (lf 1319061) (lf 1319061)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (node (lf 1794261) (lf 7010483400919983849484) (lf 1794261) (lf 1794261)) (node (lf 3211529) (lf 7305703374689027883040) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3162431) (lf 1153024870511509552) (lf 1335443)) (node (lf 127005338427555) (lf 9371729710346070769708) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007083520195) (lf 1022405086275698708) (lf 127007083520195) (lf 127007083520195)) (node (lf 893027) (lf 6936768483318561112078) (lf 893027) (lf 893027))) (node (node (lf 11611021453) (lf 3187075) (lf 11611021453) (lf 11611021453)) (node (lf 130304812884133) (lf 12080414772) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606491847) (lf 140752723410980) (lf 131406606491847) (lf 131406606491847)) (node (lf 974899) (lf 8560117993903508357140) (lf 974899) (lf 974899))) (node (node (lf 711652314142883974) (lf 138547391594550) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 139650460008506) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103366625961301253300994070) (lf 5460875833932270125068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760108089528) (lf 8560289131788860375062) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 105014166282383) (lf 1135024762768031830) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 981896875664425036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 7305703363693911605260) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 8560145022098342395936) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3440975) (lf 1153025970560024632) (lf 581639)) (node (lf 7046897705) (lf 126455380754476) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1022407285433204758) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 8191327224318187470862) (lf 2056431) (lf 2056431))) (node (node (lf 6420178585566483398790) (lf 8926396423) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 963869283015376948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 925769) (lf 846773495223779376) (lf 925769) (lf 925769)) (node (lf 1859795) (lf 1153049057888632852) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 117661435084876) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 6789068428839538032652) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050813) (lf 7969786158045244817434) (lf 17249050813) (lf 17249050813))) (node (node (lf 8191210140627843104910) (lf 95668115734574) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 113257214672974) (lf 16980091061) (lf 16980091061)) (node (lf 1144036915530088606) (lf 8560172032700990390284) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3277083) (lf 6936768495413189017636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253509) (lf 3539291) (lf 1153043563148984382) (lf 1253509)) (node (lf 3959808043) (lf 95665028251694) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 1022435873004388378) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 8559982885914686996500) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570207763) (lf 1144008871808172039) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 14630469686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 140754334187576) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7231862349700968775702) (lf 2023543) (lf 2023543))) (node (node (lf 102815008776331) (lf 16912449541) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638441930775) (lf 119860995244116) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564368537) (lf 7305586270103599759372) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 7231862355198526914592) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013887651) (lf 981886983952089146) (lf 12013887651) (lf 12013887651)) (node (lf 139650796044462) (lf 1144052852273938544) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 8559955861018387841038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 1153029267752779812) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 1153043561538371622) (lf 77978150488493595035746308)) (node (lf 56627600613411) (lf 116558836662356) (lf 56627600613411) (lf 56627600613411)) (node (lf 7822338331541218279556) (lf 1022401787338113038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 8560009904213916385294) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 963865985285799982) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 140752723378208) (lf 13758931085) (lf 13758931085)) (node (lf 16040911023) (lf 8560036929110215540756) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 1144013269854748677) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 138546787516470) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 1022439174492110918) (lf 16443416725) (lf 16443416725)) (node (lf 17248985273) (lf 8191201127926667378710) (lf 17248985273) (lf 17248985273))) (node (node (lf 12684796045) (lf 113258624057422) (lf 12684796045) (lf 12684796045)) (node (lf 94905178115550791936065562) (lf 17046683748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980287693) (lf 6789140486433576091660) (lf 16980287693) (lf 16980287693)) (node (lf 3326217) (lf 1153018272367902752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3350935) (lf 8560172052492199690288) (lf 106501)) (node (lf 1035923583082487942) (lf 837764092583657516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486173379) (lf 1022418280415428628) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 1153018271159943182) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770998051014) (lf 1022420480646676518) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023669) (lf 7969840197942238478356) (lf 2023669) (lf 2023669))) (node (node (lf 963857191810515078) (lf 12483354682) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661834773) (lf 9371864826031473524794) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748167) (lf 6124958620587021942796) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 6493974574551758274586) (lf 1007707) (lf 1007707))) (node (node (lf 105014032031895) (lf 9060614244) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860077) (lf 112157703045196) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099727) (lf 1153018271025725452) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277077) (lf 1153029267484344352) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3424597) (lf 1153049060304551992) (lf 1630343)) (node (lf 15637749927) (lf 9298077842039919706156) (lf 15637749927) (lf 15637749927)) (node (lf 729161) (lf 1022424877619511318) (lf 729161) (lf 729161)) (node (lf 1859755) (lf 5903633724897170210836) (lf 1859755) (lf 1859755))) (node (node (lf 7600842271574514024582) (lf 1294343) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 9371927873127721943092) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 140749300326448) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 6789095455934860443670) (lf 2007157) (lf 2007157))) (node (node (lf 1270064574753816586) (lf 14630469637) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101716973625493) (lf 13691125836) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 7305577262904345001996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975227999) (lf 1153024869035114522) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2359329) (lf 963869286907691060) (lf 2359329) (lf 2359329)) (node (lf 34638576148527) (lf 1144027563506401358) (lf 34638576148527) (lf 34638576148527)) (node (lf 778273) (lf 8191327223218675843084) (lf 778273) (lf 778273)) (node (lf 3277089) (lf 8560081973902582349860) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384593) (lf 3490145) (lf 1153049061109858372) (lf 1384593)) (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 140754333941786) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 6493974571253223391252) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 11678048302) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 16912449590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623812) (lf 1022435875286089788) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 6494001593950499291158) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797013) (lf 17046683653) (lf 10805797013) (lf 10805797013)) (node (lf 34638307581975) (lf 138552693194836) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 6051225687487578062860) (lf 50033349713947) (lf 50033349713947)) (node (lf 9408965512754617893054) (lf 6494001599448057430048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078370853) (lf 14228373588) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 1022398488668962828) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 6493929531958414721038) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 1153043561404153892) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 8560081975002093977638) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1294448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1022413881831981068) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1153003977508569102) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7379454317793767374980) (lf 3506533) (lf 1153049062854688862) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 11677859886) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 792721503602212896) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 7305631310497920057364) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 98965106638900) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879528) (lf 112156897542198) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 119311307530389) (lf 1022424880303865918) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023639) (lf 8560036930209727168534) (lf 2023639) (lf 2023639))) (node (node (lf 12684845205) (lf 954875280248963148) (lf 12684845205) (lf 12684845205)) (node (lf 1405154423445291048) (lf 14362214486) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14967070923) (lf 8191048000041778364428) (lf 14967070923) (lf 14967070923)) (node (lf 3227907) (lf 8191102054232423186464) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138823) (lf 3391803) (lf 1153022671488221232) (lf 1138823)) (node (lf 56628540203047) (lf 119857371545690) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1022424877082640398) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 8560027918612425900046) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1206988890263601156) (lf 3391859) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915728511141) (lf 7600896326860307644468) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302181903) (lf 1022420480512458788) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488510992432) (lf 7231916391796985692180) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 1089590) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 140752723837016) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248886969) (lf 1153025968278323222) (lf 17248886969) (lf 17248886969))) (node (node (lf 88521357615255) (lf 116554944118791) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399648923) (lf 17046683760) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1153011673955860492) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1153022670414479392) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3342661) (lf 1153040263674527792) (lf 1220741)) (node (lf 3825541159) (lf 9371783753541599313964) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1022435872601735188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1153024868229808142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 9371864822732938641460) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1022439172344627238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 8560172037099036901396) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 13690830855) (lf 10805780629) (lf 10805780629)) (node (lf 33538661720085) (lf 963872582355566650) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 8190993956846249820172) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 6493992588950267789338) (lf 2056379) (lf 2056379))) (node (node (lf 105014031999119) (lf 139647037456496) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399665325) (lf 1144026463994773580) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612319) (lf 1153022669072302092) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 1153043561135718432) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3211609) (lf 1153040264479834172) (lf 598057)) (node (lf 15637815465) (lf 9371909854331165917228) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 1044959918186889238) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 6936651393026784149524) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 10604306544) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 1144013269855240244) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 1022421581366280248) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 6125039690877872898070) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 1106020) (lf 12550627475) (lf 12550627475)) (node (lf 6936804533563976614036) (lf 119860592590926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 5682272791614206427148) (lf 5973401673) (lf 5973401673)) (node (lf 115457101795695841518534718) (lf 1153043560733065242) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 1294390) (lf 2617548835) (lf 2617548835)) (node (lf 1432213954964701230) (lf 9371927891819419615318) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 811043) (lf 5682263785514463297550) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 7010609514903689986084) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 8560118003799113007142) (lf 548871)) (node (lf 99517413531813) (lf 954875281792467020) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1022424876948422668) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 6051252710184853962766) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3539303) (lf 1812062219) (lf 1812062219)) (node (lf 33538393350181) (lf 9371864819434403758126) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1022421579755667488) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 6493992585651732906004) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 918833289090400308) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 116555749425206) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564368581) (lf 140752723623998) (lf 14564368581) (lf 14564368581)) (node (lf 17249001689) (lf 7231916392896497319958) (lf 17249001689) (lf 17249001689))) (node (node (lf 1548443) (lf 112159246647372) (lf 1548443) (lf 1548443)) (node (lf 12416622761) (lf 126458467762266) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 6493974566855176880140) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 6936768493214165762080) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3522875) (lf 7969840213335401267248) (lf 1204363)) (node (lf 96218610196643) (lf 783720896786710572) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 140752723230734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 7969741115451901263886) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731940491) (lf 3539315) (lf 9731940491) (lf 9731940491)) (node (lf 130304812916909) (lf 116560312827956) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439695047) (lf 1022435873675477028) (lf 122609439695047) (lf 122609439695047)) (node (lf 958515) (lf 1153018271562596372) (lf 958515) (lf 958515))) (node (node (lf 1252047979033059334) (lf 117656670355510) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 140754334498910) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153056760913526968) (lf 1153030366324899862) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 88521357582479) (lf 117656670568534) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 9371873843126332932172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376054863) (lf 6936768482219049484300) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 7231979448788838760480) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3260743) (lf 8560136028093227171896) (lf 122887)) (node (lf 7046766629) (lf 117659287601196) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 140752723279892) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 1153029266276384782) (lf 1941707) (lf 1941707))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026184060967) (lf 954862084565925940) (lf 61026184060967) (lf 61026184060967)) (node (lf 925775) (lf 1022418282294476848) (lf 925775) (lf 925775)) (node (lf 2056419) (lf 1153040261795479572) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 13825531982) (lf 14563942553) (lf 14563942553)) (node (lf 103916265447603) (lf 1144016568390123578) (lf 103916265447603) (lf 103916265447603)) (node (lf 118211661586583) (lf 5903624713299868942348) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756220) (lf 6936768489915630878746) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7010483411371519295630) (lf 11678236718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021037) (lf 9371909873022863589454) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699514015) (lf 8191201122429109239820) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162395) (lf 7969741127546529169444) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3440987) (lf 1153030369009254462) (lf 1384583)) (node (lf 3154485291) (lf 7600869301964008489006) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258756) (lf 1022420479841370138) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194605) (lf 1153003977911222292) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 1035922479140667399) (lf 1543675923) (lf 1543675923)) (node (lf 105015105872015) (lf 13825065014) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1044959920468590648) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 1153009475603660822) (lf 2007221) (lf 2007221))) (node (node (lf 14698373275) (lf 1089648) (lf 14698373275) (lf 14698373275)) (node (lf 9002857884217955877012) (lf 138552290541646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 6493929530858903093260) (lf 14564384969) (lf 14564384969)) (node (lf 141304358887615) (lf 6789140497428692369440) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013838499) (lf 139648580960310) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 1144034160576168026) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 7010429358823966933006) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 1153024869706203172) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 1153030367398641702) (lf 286739)) (node (lf 810742502000967812) (lf 113260301680718) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 1044959917515800588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 7010483402019495477262) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3457387) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 8486430111093989425198) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980293) (lf 1022435873407041568) (lf 13758980293) (lf 13758980293)) (node (lf 7449731119) (lf 1153011674492731412) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243039680132456452) (lf 1035926879402246196) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 97318457409680) (lf 119854284357686) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 1044959921273897028) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577667257) (lf 7231952421693516349462) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684894349) (lf 1144026463994478599) (lf 12684894349) (lf 12684894349)) (node (lf 34638710399003) (lf 15435874404) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980336845) (lf 7231844329804901122060) (lf 16980336845) (lf 16980336845)) (node (lf 3227913) (lf 7969786161343779700768) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3211583) (lf 7231979457584931782704) (lf 1597587)) (node (lf 783718705347707014) (lf 98967589650476) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486189767) (lf 1022407285298987028) (lf 127007486189767) (lf 127007486189767)) (node (lf 893003) (lf 7231916388498450808846) (lf 893003) (lf 893003))) (node (node (lf 13758505101) (lf 3219847) (lf 13758505101) (lf 13758505101)) (node (lf 130303739076749) (lf 126455917625396) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439662223) (lf 140754334023716) (lf 122609439662223) (lf 122609439662223)) (node (lf 811091) (lf 1153022669609173012) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 12482723845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 7600977394952135344186) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 5534662810227242549260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153055660596461752) (lf 1153043560464629782) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 122606352326799) (lf 119855828041818) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548349) (lf 8486484170782192386124) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 7969786150348663422988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 1153025968949411872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3211601) (lf 8560172056890246201400) (lf 1171591)) (node (lf 11342766245) (lf 11543642156) (lf 11342766245) (lf 11342766245)) (node (lf 598085) (lf 1022408384944848918) (lf 598085) (lf 598085)) (node (lf 1958091) (lf 1153040261392826382) (lf 1958091) (lf 1958091))) (node (node (lf 7600770206283894702214) (lf 10604306486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943849737030778894) (lf 963869283820683316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271052682756168) (lf 1130506872374657072) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 1859763) (lf 5903651740395191353366) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 119860458373196) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 6936642381429482881036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980484285) (lf 8560081968405024210970) (lf 16980484285) (lf 16980484285))) (node (node (lf 8191210140627843072142) (lf 98966650142772) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091053) (lf 1135020364117344334) (lf 16980091053) (lf 16980091053)) (node (lf 1144036915530023070) (lf 1153029266142167052) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178785) (lf 7010555471708161441828) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3318163) (lf 8560181070686570725444) (lf 1384581)) (node (lf 11745468587) (lf 102266258800686) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 1022439171539320858) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 1153006176934510612) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 1144008872412823596) (lf 1812127763) (lf 1812127763)) (node (lf 8781442908838841073806) (lf 819254) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 1022421581634715708) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 8191093041535610290198) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194820747) (lf 16912523388) (lf 120407194820747) (lf 120407194820747)) (node (lf 65425170178103) (lf 14227898452) (lf 65425170178103) (lf 65425170178103)) (node (lf 977398781112287384) (lf 8191029985643268849676) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099734106302) (lf 8191093047033168429088) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8338730055520019054755) (lf 102265185501242) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044446) (lf 124805308178464) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892455) (lf 1153002877996924942) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 1153030367264423972) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 6936804530807277813808) (lf 1138821)) (node (lf 30239724216359) (lf 981902377114878038) (lf 30239724216359) (lf 30239724216359)) (node (lf 918844288368394372) (lf 1022405085873045518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 1153009475066789902) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511147) (lf 981880383795314734) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906480269) (lf 140754333990944) (lf 15906480269) (lf 15906480269)) (node (lf 17114718415) (lf 1153012774004375572) (lf 17114718415) (lf 17114718415))) (node (node (lf 12147957909) (lf 1144013270325116980) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 139646433361974) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1044959921408114758) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580633) (lf 8560136009401529499670) (lf 16443580633) (lf 16443580633))) (node (node (lf 1220749) (lf 113257214492679) (lf 1220749) (lf 1220749)) (node (lf 94905178124557991190806554) (lf 15435956326) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1745101) (lf 7010501415318493364236) (lf 1745101) (lf 1745101)) (node (lf 3178765) (lf 6936804522011184791584) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3547567) (lf 1153029268558086192) (lf 172037)) (node (lf 1035923583015338118) (lf 11543167020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 1022420479438716948) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 8191183109130111352846) (lf 909355) (lf 909355))) (node (node (lf 1215997189164187654) (lf 3441021) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8707655931444491223180) (lf 7600977391653600460852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999912930287337614) (lf 1022421580158320678) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056437) (lf 8560136008302017871892) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 102262098051079) (lf 10268893333) (lf 10268893333)) (node (lf 29140480991253) (lf 8043708259921224646714) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 6493893502061884063756) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 6789122479731647971354) (lf 1007675) (lf 1007675))) (node (node (lf 122606218076311) (lf 126451354222599) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810925) (lf 1135019264605716556) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 7231952416195958210572) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293461) (lf 8560181050895361425440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 57349) (lf 3490133) (lf 1153025970828460092) (lf 57349)) (node (lf 11879653541) (lf 9298086849239174463532) (lf 11879653541) (lf 11879653541)) (node (lf 860233) (lf 1022425977131155478) (lf 860233) (lf 860233)) (node (lf 2056395) (lf 6051207677487115059220) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 1294471) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155303) (lf 98963563511860) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 140752723509296) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 7231817313704694988822) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579283) (lf 14630821978) (lf 10671579283) (lf 10671579283)) (node (lf 134702591025317) (lf 138552156323916) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 7969660049559096819724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 8560145018799807512602) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805829785) (lf 981883685417205812) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705591) (lf 963886876006727764) (lf 69823216705591) (lf 69823216705591)) (node (lf 729121) (lf 8560262104693537964044) (lf 729121) (lf 729121)) (node (lf 3293473) (lf 1153018272636338212) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1646737) (lf 3514795) (lf 1153040265150922822) (lf 1646737)) (node (lf 11745452195) (lf 117659421818926) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 1022407286104293408) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 6789122476433113088020) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 918829990421299246) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 17046683702) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 1022439173821022268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 6789149499130388987926) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797005) (lf 17046741118) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730989123407855654) (lf 139652204838996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002698) (lf 6125012663782550487052) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067261) (lf 6789149504627947126816) (lf 17249067261) (lf 17249067261))) (node (node (lf 55528357437477) (lf 14362591318) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 1022399588180606988) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 7231799294908138962958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 1153049058962374692) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 1153018272770555942) (lf 90119)) (node (lf 88255274414891845003001860) (lf 16912728188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1022418279878557708) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 5903651735997144842254) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1138699) (lf 3408231) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 138550143057966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 1130500274231050272) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 8191075026037589147668) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126824) (lf 1144026463994478646) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916741) (lf 1022435875420307518) (lf 14295916741) (lf 14295916741)) (node (lf 17114783975) (lf 1153012774138593302) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269909) (lf 963882479503720524) (lf 1269909) (lf 1269909)) (node (lf 1405154423445291048) (lf 138552827412566) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14967070875) (lf 1153006176397639692) (lf 14967070875) (lf 14967070875)) (node (lf 3260675) (lf 8560036935707285307424) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3440955) (lf 7010609521500759752752) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1144034162723766362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 1022425976594284558) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960348811304) (lf 1153011674090078222) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1207006482449645572) (lf 3424627) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318390243469) (lf 837768494254080052) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989263) (lf 1022421580024102948) (lf 6375989263) (lf 6375989263)) (node (lf 974965) (lf 7305703368091958116372) (lf 974965) (lf 974965))) (node (node (lf 1252030384766599174) (lf 442375) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3691405347) (lf 117660227125306) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 1044959923018727518) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248755897) (lf 8191237156723686408214) (lf 17248755897) (lf 17248755897))) (node (node (lf 88521357615247) (lf 116557293158484) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911276699) (lf 139654889193596) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 6494001588452941152268) (lf 6376087639) (lf 6376087639)) (node (lf 3326221) (lf 7010609512704666730528) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3162439) (lf 1153043562209460272) (lf 1351813)) (node (lf 7046766631) (lf 112161729380396) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 1022439171136667668) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 7305766415188206534670) (lf 1958125) (lf 1958125))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189349415) (lf 927840486801653812) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231113) (lf 1044959919260631078) (lf 5302231113) (lf 5302231113)) (node (lf 2023651) (lf 1153029266679037972) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 13691314252) (lf 12416393365) (lf 12416393365)) (node (lf 64325524299797) (lf 981886980865081402) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441649815) (lf 1152999579327774732) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7231862351899992031258) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 1144052852273938439) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107381) (lf 9298113889528636407886) (lf 12685107381) (lf 12685107381)) (node (lf 140202699579599) (lf 7010609501709550452748) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277079) (lf 1153049058693939232) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989886728814596) (lf 3342681) (lf 1153043563014766652) (lf 1188989886728814596)) (node (lf 15637881001) (lf 981879284283686956) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 140754333909014) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 7231799298206673846292) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 810742494416699399) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221903) (lf 12482723894) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 1022424879901212728) (lf 14698602707) (lf 14698602707)) (node (lf 7852433461) (lf 6493974572352735019030) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698111123) (lf 15436128358) (lf 14698111123) (lf 14698111123)) (node (lf 9002857885867424759972) (lf 13825245262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 5903633720499123699724) (lf 5973385289) (lf 5973385289)) (node (lf 141304358953183) (lf 1153049058291286042) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 87650737709102135901454371) (lf 112160789856310) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1432213954964668462) (lf 1135024762163953750) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1892579) (lf 5903624714399380570126) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 7969840206738331500580) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 1153022670817132582) (lf 155659)) (node (lf 6641602578041397330052) (lf 112160790052940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 1022425976460066828) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 6125039686479826386958) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 7822347324439237607470) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 1130507970812559392) (lf 5167996941) (lf 5167996941)) (node (lf 7449927727) (lf 6789140490831622602772) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243022085866012676) (lf 954862082686615559) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 97318524526737) (lf 981902372551442486) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443449557) (lf 140754334236734) (lf 16443449557) (lf 16443449557)) (node (lf 17249001657) (lf 8191147084731138834454) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805747853) (lf 1135019265209892940) (lf 10805747853) (lf 10805747853)) (node (lf 12416622745) (lf 14630649946) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 6789122472035066576908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 7010555469509138186272) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3244349) (lf 8191201142220318539824) (lf 1335435)) (node (lf 127004935774371) (lf 6862972516317008347180) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 140754333843470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541313192) (lf 1153012773601722382) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11610988683) (lf 3252619) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577741) (lf 117659824472116) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 1022439172210409508) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 6936804515414115024916) (lf 974947) (lf 974947))) (node (node (lf 118208171548823) (lf 8926396470) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 12483166266) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 140753059471464) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153056760913395896) (lf 8560262110191096102934) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 105014166282391) (lf 117655261069319) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150619963546) (lf 963882477154910284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604055) (lf 7010555458514021908492) (lf 8523604055) (lf 8523604055)) (node (lf 3260687) (lf 7969849211738563002400) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3342663) (lf 1153024871048380472) (lf 188423)) (node (lf 3825606697) (lf 119858310889516) (lf 3825606697) (lf 3825606697)) (node (lf 598087) (lf 140754333892628) (lf 598087) (lf 598087)) (node (lf 1941675) (lf 7969885230639977381902) (lf 1941675) (lf 1941675))) (node (node (lf 113811198697611) (lf 3506559) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994319) (lf 9371900851529957670964) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583932489) (lf 846773493613166640) (lf 7583932489) (lf 7583932489)) (node (lf 2056403) (lf 8560289130689348747284) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 14227767301) (lf 14564139161) (lf 14564139161)) (node (lf 101716973740197) (lf 113263388508236) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 6051198665889813790732) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065690684) (lf 7010555466210603302938) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8191075032088930599054) (lf 918829992099020846) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980091067) (lf 9371927887421373104206) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088654) (lf 1153024868095590412) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195163) (lf 1153012775078117412) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646727) (lf 3473755) (lf 8191327250706466537534) (lf 1646727)) (node (lf 3959791659) (lf 810743597954924590) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1022424877887946778) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 5903651739295679725588) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 94565516541959) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 14227767350) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 1130531062167699512) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 6789140491931134230550) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 917511) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857885867424645268) (lf 139651802185806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 6789077436038792790028) (lf 14564384921) (lf 14564384921)) (node (lf 141304358756543) (lf 6936714450018637217824) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11476983971) (lf 12483543098) (lf 11476983971) (lf 11476983971)) (node (lf 140200551768223) (lf 9372081016405773746266) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280644) (lf 7231790287708884205582) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 7231979450987862016036) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 8560262118987189125158) (lf 548883)) (node (lf 810742502202318980) (lf 113260301779022) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97926681115943860034904068) (lf 140752723214348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 7231844330904412749838) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3506539) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 927837188266770478) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980237) (lf 1022439171941974048) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 6494001592850987663380) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 98963563118599) (lf 12147925139) (lf 12147925139)) (node (lf 97318457376912) (lf 7517012022) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771093) (lf 140752723673156) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248985321) (lf 8560117995003019984918) (lf 17248985321) (lf 17248985321))) (node (node (lf 1319053) (lf 1144026464598868044) (lf 1319053) (lf 1319053)) (node (lf 33539064487963) (lf 917604) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794253) (lf 8560009903114404757516) (lf 1794253) (lf 1794253)) (node (lf 3260681) (lf 8191147090228696973344) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3244351) (lf 1153025970023153712) (lf 1597603)) (node (lf 8486285992611741450374) (lf 7527082324569524437036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 1022408384810631188) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 7969786151448175050766) (lf 892971) (lf 892971))) (node (node (lf 13758734477) (lf 3375485) (lf 13758734477) (lf 13758734477)) (node (lf 130304812884109) (lf 12080513076) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 1022413883576811558) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 7010609506107596963860) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 12483338298) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638579237) (lf 8043699252721969889338) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 5682236762817187397644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 1153049058022850582) (lf 1024123) (lf 1024123))) (node (node (lf 122608365609119) (lf 1135026961791287386) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 981896876469731404) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 8191147079233580695564) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 7305793446681575456800) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3342673) (lf 1153030368606601272) (lf 1237127)) (node (lf 11879653543) (lf 138550008840236) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 1022420479572934678) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1153043559927758862) (lf 1958059) (lf 1958059))) (node (node (lf 7600842263877932630150) (lf 1294341) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 9371909858729212428340) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 1022424879364341808) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 6051225692985136201750) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707979) (lf 14362386518) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916265447589) (lf 13691027532) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 7010429357724455305228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131196) (lf 1153018271965249562) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140077751713934) (lf 12080889908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135011022429913260) (lf 1035941171509903438) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 778329) (lf 7969885229540465754124) (lf 778329) (lf 778329)) (node (lf 3211553) (lf 7969786163542802956324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3375457) (lf 8560262135479863541828) (lf 1646725)) (node (lf 11611234467) (lf 112161863598126) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 1044959918455324698) (lf 6107521035) (lf 6107521035)) (node (lf 8389500973) (lf 6051252713483388846100) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422773267) (lf 95666437537838) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651726) (lf 15435874358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 1022424880169648188) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 8560027923010472411158) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073901723) (lf 16912449543) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 126458065109076) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 8559964867118130970636) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 8560027928508030550048) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 13691502668) (lf 1351717) (lf 1351717)) (node (lf 1144019321196232862) (lf 124807724097604) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 65427989127239) (lf 5903633721598635327502) (lf 65427989127239) (lf 65427989127239)) (node (lf 3457325) (lf 8560262117887677497380) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 7010591507102250238000) (lf 1204357)) (node (lf 56628540153895) (lf 117658348290134) (lf 56628540153895) (lf 56628540153895)) (node (lf 954873085387358340) (lf 1022408384407977998) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454243881) (lf 6493992582353198022670) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292621) (lf 12080037940) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1022408385884373028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 6789194534027151147028) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295441557) (lf 1144013270459334708) (lf 14295441557) (lf 14295441557)) (node (lf 3959857203) (lf 1144052852273938486) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 140752723689542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443580601) (lf 1153024868766679062) (lf 16443580601) (lf 16443580601))) (node (node (lf 1548437) (lf 113258758275150) (lf 1548437) (lf 1548437)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (node (lf 2072789) (lf 7969732107153134878732) (lf 2072789) (lf 2072789)) (node (lf 3195149) (lf 7231952427191074488352) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3195205) (lf 1153030368069730352) (lf 303109)) (node (lf 1384489) (lf 1144008871808253996) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 1022421578950361108) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 8560117990604973473806) (lf 811083) (lf 811083))) (node (node (lf 1216014781350232070) (lf 3473789) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 8707709976289488486540) (lf 7896125296833490157620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071970524325265550) (lf 1022424878693253158) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007267) (lf 1153024868632461332) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 1144016568994218042) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286629) (lf 927843785336537146) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 6789041407241773760524) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 8191075029336124031002) (lf 2072827) (lf 2072827))) (node (node (lf 105014032031887) (lf 126452897808486) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423171021246464044) (lf 1144026463994675276) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610245099679) (lf 7305739392490930634764) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326229) (lf 8560262115688654241824) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335879) (lf 3408215) (lf 1153029269363392572) (lf 335879)) (node (lf 12416524453) (lf 9371873825534146887724) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1022435872735952918) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 6124994653782087483412) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 113260301967438) (lf 10805715087) (lf 10805715087)) (node (lf 97318524477583) (lf 1144013269855141940) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 140749300523056) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 8191048005539336503318) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579275) (lf 14630838362) (lf 10671579275) (lf 10671579275)) (node (lf 134702591025301) (lf 139651667968076) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 8191020978444014092300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 1153029267081691162) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829777) (lf 98966650519604) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705583) (lf 981902373222563926) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520355442720) (lf 1153040261258608652) (lf 193520355442720) (lf 193520355442720)) (node (lf 3359011) (lf 6936804524210208047140) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1384601) (lf 3375461) (lf 1153043563685855302) (lf 1384601)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 1022408385615937568) (lf 13758980235) (lf 13758980235)) (node (lf 138554371571884) (lf 6936696429023057936404) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14161191059) (lf 918829990555516974) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 927853678659469366) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 1044959920737026108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 7231871356900223533078) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894363) (lf 17046683655) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730988573316399126) (lf 119861129461846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844703002650) (lf 6493947545257412608012) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249059068) (lf 7010510433512864399392) (lf 17249059068) (lf 17249059068))) (node (node (lf 55528894308389) (lf 14631026778) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 1022401787203895308) (lf 13356277955) (lf 13356277955)) (node (lf 108202919607636519910162470) (lf 7305586271203111387150) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3457327) (lf 6789194543922755797030) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3260721) (lf 6936804525309719674918) (lf 155655)) (node (lf 88255274414894044227608580) (lf 17046945918) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 1022420478901846028) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 6493947546356924235790) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1006739467) (lf 3424615) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 139649654702126) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 1022418281220735008) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 8560009907512451268628) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (node (lf 1369155862660497448) (lf 954876376337989686) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295916693) (lf 1022439173955239998) (lf 14295916693) (lf 14295916693)) (node (lf 17114783959) (lf 6789194535126662774806) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684845197) (lf 112159112331340) (lf 12684845197) (lf 12684845197)) (node (lf 171527639580712) (lf 139652339056726) (lf 171527639580712) (lf 171527639580712)) (node (lf 14698569931) (lf 6051252709085342334988) (lf 14698569931) (lf 14698569931)) (node (lf 3416479) (lf 1153012774809681952) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3473723) (lf 7231970450385677025328) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 126454441312358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 1022435872199081998) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960214593576) (lf 6494001589552452780046) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9887797121270128132100) (lf 3473779) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 112162266251316) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 1022424878559035428) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 7969786154746709934100) (lf 958563) (lf 958563))) (node (node (lf 1252047976952643590) (lf 1105974) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 140752387334238) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 8560172038198548529174) (lf 15638143161) (lf 15638143161))) (node (node (lf 105014166282395) (lf 981902375437156438) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911211163) (lf 8043708269816829296716) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 7305658327697637818380) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 8560136014899087638560) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1153049059767681072) (lf 1613957)) (node (lf 3288670245) (lf 113261241024556) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1044959918052671508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 8191210130727875624974) (lf 1941731) (lf 1941731))) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637904994343) (lf 9298086853637220974644) (lf 34637904994343) (lf 34637904994343)) (node (lf 647245) (lf 140752723427366) (lf 647245) (lf 647245)) (node (lf 2023635) (lf 1153030366190682132) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 13825515598) (lf 14563877013) (lf 14563877013)) (node (lf 93091568025198314593337380) (lf 9298140900131284402234) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 5534689831825006821388) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756268) (lf 1153011674895384602) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122608365592727) (lf 1144052852877934716) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100906021045) (lf 8043744299713359953998) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976598687) (lf 7231970430594467725324) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293463) (lf 6936723459416915230756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3359067) (lf 1153049060572987452) (lf 1187975)) (node (lf 8560118009301034123428) (lf 9371927868729675431980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012101) (lf 1022405086678351898) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 8191029990041315360788) (lf 8389533805) (lf 8389533805))) (node (node (lf 792721505079378060) (lf 11543814188) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 96218744414351) (lf 102262098051126) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1022435875017654328) (lf 14430134467) (lf 14430134467)) (node (lf 2072821) (lf 7231844335302459260950) (lf 2072821) (lf 2072821))) (node (node (lf 12550627467) (lf 15436144742) (lf 12550627467) (lf 12550627467)) (node (lf 9002857885867424759956) (lf 126457662455886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205854937160) (lf 6051207673089068548108) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141304358953151) (lf 6125057710773940551712) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11208532131) (lf 113260301500470) (lf 11208532131) (lf 11208532131)) (node (lf 105015911243935) (lf 1144031961552912470) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 6493920524759159963662) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 8191201135623248773156) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 1153024869840420902) (lf 286731)) (node (lf 774711505958748292) (lf 954876381304094798) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926090784102505085681668) (lf 1022435872064864268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 6493974567954688507918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403029131) (lf 3359083) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350157) (lf 8043708253324154880046) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167947789) (lf 1022424878290599968) (lf 5167947789) (lf 5167947789)) (node (lf 8523735119) (lf 7231862348601457147924) (lf 8523735119) (lf 8523735119))) (node (node (lf 1243039678052057092) (lf 98962757812231) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 797232803100295312) (lf 117655261069366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368533) (lf 1022425980218163268) (lf 14564368533) (lf 14564368533)) (node (lf 16577798361) (lf 1153018271696814102) (lf 16577798361) (lf 16577798361))) (node (node (lf 12684894357) (lf 1135019265344110668) (lf 12684894357) (lf 12684894357)) (node (lf 101716906541208) (lf 138553095848026) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980336853) (lf 6936696424625011425292) (lf 16980336853) (lf 16980336853)) (node (lf 3178761) (lf 7231916398394055458848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3309885) (lf 8560136023695180660784) (lf 1597579)) (node (lf 127005338443943) (lf 95669054717996) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 1022401787740766228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 6789194530728616263694) (lf 909421) (lf 909421))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 103915460010125) (lf 119858847760436) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 1044959919126413348) (lf 122609439694991) (lf 122609439694991)) (node (lf 974931) (lf 7231952420594004721684) (lf 974931) (lf 974931))) (node (node (lf 118208171532435) (lf 7516635143) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 138550948364346) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 140754334580840) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019664322756792) (lf 1153040261929697302) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 122606352326807) (lf 117656804786262) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224218816401005428890) (lf 9371909871923351961676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604047) (lf 7231916387398939181068) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 8191210140623480274976) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3457357) (lf 8560145035292481929272) (lf 319495)) (node (lf 7046832169) (lf 11543543852) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1022405086409916438) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 1153030365788028942) (lf 1958115) (lf 1958115))) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 8043744285419708792884) (lf 34637770711055) (lf 34637770711055)) (node (lf 925773) (lf 1022420481317765168) (lf 925773) (lf 925773)) (node (lf 2056371) (lf 1153043560330412052) (lf 2056371) (lf 2056371))) (node (node (lf 7969822190145161576596) (lf 14228168788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 116561923440716) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 6493920523659648335884) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 7231916395095520575514) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627843104918) (lf 981880386882322478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 1035941170838798414) (lf 12685058221) (lf 12685058221)) (node (lf 1004422578034032798) (lf 7231979437793722482700) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244315) (lf 6789194542823244169252) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187973) (lf 3490139) (lf 1153040264614051902) (lf 1187973)) (node (lf 3154468899) (lf 11677384750) (lf 3154468899) (lf 3154468899)) (node (lf 6107537483) (lf 1022425977399590938) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 6493947549655459119124) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422724115) (lf 1144008872278605868) (lf 3422724115) (lf 3422724115)) (node (lf 7010555477762724118670) (lf 14362001462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8043744303020015894674) (lf 140752723574840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 6936714444521079078934) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407194820755) (lf 1106032) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930791) (lf 117661971955796) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 7231799293808627335180) (lf 14564368585) (lf 14564368585)) (node (lf 140203773386943) (lf 7010501426313609642016) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013854883) (lf 927843788423544890) (lf 12013854883) (lf 12013854883)) (node (lf 105015844126878) (lf 139646433362020) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280612) (lf 7969660050658608447502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326247) (lf 8560145024297365651492) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 1153040263003439142) (lf 548899)) (node (lf 1368103) (lf 1144027565653999694) (lf 1368103) (lf 1368103)) (node (lf 117111478853827) (lf 140754333827084) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243941) (lf 7305631307199385174030) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 9298086850338686091310) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480325) (lf 1044959918857977888) (lf 15906480325) (lf 15906480325)) (node (lf 16040911055) (lf 6936723450620822208532) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 98965107114036) (lf 14295408787) (lf 14295408787)) (node (lf 97318323159184) (lf 138546787418166) (lf 97318323159184) (lf 97318323159184)) (node (lf 14295802005) (lf 1022435875957178438) (lf 14295802005) (lf 14295802005)) (node (lf 17248985305) (lf 1153022669743390742) (lf 17248985305) (lf 17248985305))) (node (node (lf 1548449) (lf 963883579015348302) (lf 1548449) (lf 1548449)) (node (lf 94905178124558541550665770) (lf 16912449636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2072795) (lf 1153009474932572172) (lf 2072795) (lf 2072795)) (node (lf 3293449) (lf 8560081971703559094304) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 7969876242132420296752) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 7600869300864496861228) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 1022413882368851988) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 8191147080333092323342) (lf 909411) (lf 909411))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491791) (lf 1022418281623388198) (lf 131406606491791) (lf 131406606491791)) (node (lf 111830139851395718072385586) (lf 7231970434992514236436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963857191877664902) (lf 12482723847) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661834789) (lf 918836586081779770) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610110882003) (lf 5903597691702104670220) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040507) (lf 6125039693076896153626) (lf 1040507) (lf 1040507))) (node (node (lf 87421577519247) (lf 7517011975) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 9371927886321861476428) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 8560081960708442816524) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 8560172043696106668064) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3375445) (lf 1153043562746331192) (lf 1368199)) (node (lf 12416524455) (lf 139649520484396) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1022421579084578838) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1153049057485979662) (lf 1859787) (lf 1859787))) (node (node (lf 7600842271574581174406) (lf 1294469) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 981883682330198068) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 1044959919931719728) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 6493947550754970746902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270046982567772170) (lf 14362402902) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103916265447573) (lf 126457528238156) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 7231790286609372577804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 8560117997202043240474) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 927840489888661556) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 9298194954321929224270) (lf 1564735) (lf 1564735)) (node (lf 6376071201) (lf 1153030365653811212) (lf 6376071201) (lf 6376071201)) (node (lf 3244321) (lf 8191147092427720228900) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3408225) (lf 1153043563551637572) (lf 1253521)) (node (lf 12550774955) (lf 113261375242286) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 140752723329050) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 6125039689778361270292) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 11678031918) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 917558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 1022425979681292348) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 1153011674626949142) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539877081226) (lf 16912539772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 30239992635415) (lf 14227996756) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1153003977374351372) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099197104318) (lf 1153011675298037792) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 55528894275619) (lf 13825720398) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650795946142) (lf 1022395190134030348) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273252903) (lf 6124994650483552600078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 1153040262869221412) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 7231952435987167510576) (lf 1335429)) (node (lf 30239724199971) (lf 1144031963700510806) (lf 30239724199971) (lf 30239724199971)) (node (lf 954875284410613892) (lf 1022420479036063758) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227529) (lf 6789140487533087719438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 98963563135028) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1022413883442593828) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 6936768486617095995412) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295670933) (lf 102263507337270) (lf 14295670933) (lf 14295670933)) (node (lf 3557187619) (lf 112162668904506) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1022439175700070488) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 7231979443291280621590) (lf 16443449529) (lf 16443449529))) (node (node (lf 1548429) (lf 1135020364855738446) (lf 1548429) (lf 1548429)) (node (lf 105016045559979) (lf 139653412798566) (lf 105016045559979) (lf 105016045559979)) (node (lf 2072781) (lf 8191093036038052151308) (lf 2072781) (lf 2072781)) (node (lf 3244301) (lf 8191183119025716002848) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3227973) (lf 8191327243009885143088) (lf 565253)) (node (lf 2751782949) (lf 102266124582956) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 1022424877485293588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 1153022669206519822) (lf 811051) (lf 811051))) (node (node (lf 1216014783430647814) (lf 3506557) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8707709974640019669132) (lf 918833286741590068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770998050958) (lf 1022425978204897318) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007251) (lf 8560145015501272629268) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 13690830853) (lf 12416393367) (lf 12416393367)) (node (lf 33538930286613) (lf 954865383100809274) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 6936615359831718608908) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089211) (lf 8560009910810986151962) (lf 2089211) (lf 2089211))) (node (node (lf 122606218076303) (lf 138547525812336) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658900734477227950124) (lf 9371981929517390020684) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 140202699612367) (lf 8191183108030599725068) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 1153040262600785952) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598023) (lf 3424599) (lf 1153030368875036732) (lf 598023)) (node (lf 15637749925) (lf 954857686519414828) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1022439171270885398) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 6493929535256949604372) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 126454441500774) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221927) (lf 9371981916323250487348) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 140754334122032) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 8559982887014198624278) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550660251) (lf 1089636) (lf 12550660251) (lf 12550660251)) (node (lf 103915996881045) (lf 116562057658446) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 8559955859918876213260) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1153030366593335322) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521290481808) (lf 1135006072748081204) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216672815) (lf 981902374027870294) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 1153043559793541132) (lf 827491) (lf 827491)) (node (lf 3522851) (lf 7231952429390097743908) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1646745) (lf 3424613) (lf 1153049061244076102) (lf 1646745)) (node (lf 11745452171) (lf 11677761582) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 792721501991600160) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 927837189810274350) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 963882476215304246) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564368595) (lf 140752723607612) (lf 14564368595) (lf 14564368595)) (node (lf 2089207) (lf 7305658333195195957270) (lf 2089207) (lf 2089207))) (node (node (lf 1319067) (lf 17046757502) (lf 1319067) (lf 1319067)) (node (lf 1515577) (lf 14362116182) (lf 1515577) (lf 1515577)) (node (lf 12765696389844702937114) (lf 6789095450437302304780) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 7231871362397781671968) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 1294436) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1022405085738827788) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 8191029986742780477454) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 6936768496512700645414) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p38675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c4404cb399be32cc1468c16a2d716a48b551d78e7e1d0c17083f48f2722b43c98064a36301948d88200a3ab21fc45788ba8f4f1e9c45891d38fa607628e8c13f0105473e16d8234a37314f42a281d28f7f22c43df48b9829246e2451c8b911461ada4cbc527132d47368e68a3f076e28ca8e6c3b907762a823cac79500c9470e8e187c28f6b22cc3da51cba3821e423d7c80910e61eba8e4c0eb024d2f2e2d285a70b522f2a5e6cbe30b562f325e3c5ad0b5e2f1a887c14102611e76887879c902722bc40951c78dc6229645788a50d6d471645887a6a38722b43eb51b7a36e2cba8e0c8b30f3946fe24e85a0a37b0dd488e51bb829646e60728082a36f0f6c57c51b58f3a22cc3e051b380ca080c8d8c7e30f211e563ca810f112e1ee23f2c8ad0fc946be0cf82baa35b053404151aba11a1b743198746a353057c848c3c9212145a6197832d22b121c639f869d22d120ae415883b10e1469e39f87050d2a1dca8d2c73b07b621e28d1c0e503bd217e457885ea34320ec415512f902a222644f888891871cec1ed912e8ebb230c41087370eba1ac41cb519f90ee17728ced0af1169466e26d85a50af5466645c8876a32f1bcc344875aa32b119c041519382ae1f4c3e5c8b10f9546463ec9119a23201928c7c7d7103722b440d481f90e6207a8c6c4db0a65462e341878ca3131a0c3ad48939126190a8c3c7070ee1456e3a186d5065a0cbc8ad858c8f0f1e1c45b51478e7211bc3399146a30b09f433051838e8609f41f4869d0ef21b241d85155819e12fa3c6c73910d21e348aa51818e8609f41f4869d07521b243bc48678cf6219a8bfc2770792219e05a82bc8f1b219c3ad878d0d4a22d43a3517d918a219a8aac7390afe15f431c91548ec31cdc3b048798dee1d7a434c7351186231c3c68787116a21a48be47898f1221e288dc06522360e228bec57f0afa18cc3548746a2f703fc09c51798ac214ca8b5c67522d61d6a8bbc4e109c600da189c74307d61de2188c31300f20c422adc74302ea4542115c22b05f115562ad86c70aa945d634887370dee0f7c3ae5173890611fc01b51718e6e1bcc344875c8bff17842ff516f8bca1a5c21e87090c2545b623b914aa2d71ffc3a6516987d21dca8b3c5e50bd208d2447c78d111e190a8b2c643116a2314447486f8f1221ba8b1c5b50e6e45843a388b50f1a219c46190a2a2c316d4238868f0e6e1a94354875b215a15ea8afc8b910d14576243915b890a00da8acc47d08f200da856d0ad10d1455e30b85faa27744ec46451558d5e1d6a8a9c5e70bd200da8a8c4e50b7a16322dbc6f50b6e1d6a427c89f109d453e351914d916e22e444c514b8cf643a28a4c46f0e6e451e463878710d2230c3c688b50e8e1aa42bd51458d06450e39b875ca2531d0c894514183de08ea89fc0cf04fa0f9c17a513d84fa0bd23ffd12511851e2e3c587fe8ff71fec89dc8af110d44e613882d0a26f09ac17e82d091232244321513581c60c52899c64310da227c4495131816a0afa897c323072d44b61388323073544ae26b852e8eb71cdc3ad512982be0ec2893c867224b231445a47fd913e1ff2891c2330d3208da890c0f70241447e02b82330d32431a88ec38700ca446e40e9119912e1e5288bc3fd08810b7e02b860305be08d288ac04504a6079c108436d807e13d4089436386c61b041b6511380ae095416d8232a2231ed4887c8b30fa9443607e80fb0dad018603080890145442e002800702ad442619383a8a20f1b2436a8552a20b14dc29f86d6a207440c7c482511f2d440e126824f1f41162e08385010b1613ba880c45908b63ef287fc043028a020a87ec60908c6436287dc5e50c16198287cc1e7041d43de3758366a1eb0d9c377841ca1e7015c1398275046943c62f3841aa1df095412982b8a1db116c2298fb69f6b3ed47dd844b1f6d3ed622884571f6912ae2558403087d43ae2559086a1d31d0c13b8660a1cf1a5c23b8660a1af09cc86b40018022000427a840e9ecf3d9c7c2823f1ee93d9e122824b1ecd4396120824f1f09436602b90d8a1c7093c1258f68a1c3015c12b8082a1bf0fbc34e83f2a1bb09341c150db84e619ec23d8660a1b308dc01a8442a1af1a6417950d580b2118c0414fc58d423f12869cf730eda3dda868cf950eda3e62867c5e50e7e1c1436b50cd871e432e375836a8fc722cc3f150bf80ae42fa863c253218d43260a481dea18f015c0f38236a18b03840728da8a1870b6c85e50c180ae095c85fc237003e020a85ec05704aa08e2422c8b1108942ee3c6874f916a1d3a31fd0bb0e9e22d43c6882111420e5c31f86b6a17718c431a86b7072e42e645288af104942de03b8572a16b135c2b0852ea1671a7c26150b182de05cc01b508f89ca1d04847858d090a1102857c8c5104142b63c388c689db13b42c650ab886e00da84ac5df0dc619c484a50a9864e0daa853c1cf05c20732852c7c3115a1eaa851c7370d1e11c43ad86af0af542862328728a13f422443a509d8e8213942dc84810b19426e36f867507761d2284cc8c7104722e44115097863a0e5a84ac1ff0be1424e39b886710d21e343c388b5118e1d1c317875aa12309dc1d6508f890213942c6489191722242846c73909b215ea845c3fd08be1ba420e5089918a230a276c4eb09da00da843c403088d421603b807d062d) (ReplayFast.packedGroup 6 0x217c435525184fa0ea2927c09501b149363c88809060d44de3379136a35746ac4da524b918e457c4da52499e46149c8375247a24e1d22922c6750e9122be8af8787115d490e01780d0a48310342b084d70dc213e23c0c7810f5148fe07581290f7e1e1291ec09501a548ee34e92398dfe1dc291bc46f112d220e27c885b110548d63398746a45b19cc9169233a24e1d1a918c6770ea948be34d9186a45b136c915c46f0af54896373872aa39f098c31651c988e215ea8d5c4f910b221aa8cdc0ff026145ae3c88809061145262aa855309d204c289bc40d0bd944c6138839aa25b1bfc87ac69b0ee1428e42f852e8977194c25d509787fa110a847c891110926d6237908c918b00e44da48b9808e43d2108c25d042118fe39a863e9167014c91248b18e6a45aa457c735235513b63a084ec915b199c8a448ab80b2423a454c5b52145229e39d9096914301348e4489f80ae473a44ec2611171225e39c919a912b04fc1c748938d0e44da43dc67b226108ae13d822a90f30f64896484b8e6e21e2000c4550001162e29b858a8bfb17842fe45ed8bbe17b2086c03b021917e62f085f8840700f41014205807a0812100c03d0401104601f8410881f00fc2074413807e104a053c039014d028e01c80a2814b00e405240a9807202a2094c04d0251049e0268126825701340954125809a049205dc04b017502f602580bc8183012c06040bf809602fa113c04f044d08960278224822700ec0894415807e1052103c03d040d08a60278228822300ec088410f8076043a215c051085510b6028842c88530144214442f80a210ba3afc7370ebd1e6646287988f2f23143cb4019912e0062420c89710811f9e44b87e68f43225c3d04807912e201a3d6c8970f59212644b884a8f0722b43c1483f915a20fa3f6c8ad0fd91f0e45687c28f6f22b43db483b915a21220f2c83b03c9205e41d88168fef20ec3fb486190f6218242dc87b10b5223644f889290ff227c44e480d915e203242cc8af10b1210e457887e907320e442148659072219242ac83910a9213641c884c90e721cc446483790e620da417c873105d202643988088fd321cc3f4478191661e0241ec8b310791f3645987cc8eff22c43bf4831916220c23f5c8b10fd51ade45586b68fbf22a435b47dd914e1ada3ccc8a10d6d190e44a864283cb1f7c0f247978fba0792032c79900c91e463cb80648f1f1e4403247858f1e019200cc78500311e0e3c180188f031e0400c40a1881a19bc370849101420afc0fa85f0a2af1a042f09156872f1cec1cb439b8e760e6a1ccc73b07311d1e39a87468e9b1cd43a647638e6e1d8a2bfc7390afd15ee39c857a8afb1ce42be45818e7216022f7c5df0bdd17c62ef85f0a41b0164906520b80a6482a887c055221d45fe33d917ea1231d0c84851a98e8646a28c3c73f230d450602b914085bf095416f511f84a6447a891c057224544860219120a22f016488b513f8d3e44fa8bdc05522f516de34785b6a2a31d048a851098e864422875c05921d512ae02c84aaa1f3094c87c50fd84b243f2119c057046508d602b8234846f015c11b423b80ae08ea221c0590885111e02c844688830164220443f80b210fa222c0590889421e02c90868eeb1cfc3ba47738e7e1dca3bbc73f0eed1dc639f87708ef31cfc3bc423980ae08e2107c045041d0ec63a183b08b1b1d042c641f38bd207ca204c5e70811035602980d481b3014c06c46138bca184a099c055026504d602a81348273015409c413780aa04da06bc05301ad034602980d081a7014c06940b7808202da090c043024104c602a81308c231794308460f8bca183a106c045041908560228214a45301141084213808a084a20dc047083510660238418883f011c20f441d808e1072210c04708410ea63a183a887571d0c1d543ad8e860eb21d7c743075d426e39a909a8eab1cf43aa4b478e6a2d1a5f6c73517d941a60229068a2cf015c8b350f1808e43c2845c0472115489e147828b1b451dfe3bf8018a44b034404b922381321982910c065021a1ed43c8521fa00a408c1ba8f0ea43b2e8454282fd14a9486e22185e7080a1b5a90cc6d70212484290bc65905060a0436b921589ce13a401b52139f52176c83152118cb2195c04f9152a41f3ffc80d83751e1148362018440a4170264069520980a6015c1794b478e721cec5a352078ce207fc14a4bed8e721cdc5f652058bd2196410882baa4071ba42b8872c9c9339241649010a4031c0c37485690e591cce26e851c8e631cc435c8732a3ff120c065809ea3fb050409f872ca3f71ca439591f9829a0e3a8fbc6e90a0a1b5a8fac477097d41a603580270421391e72384a320d14666374856f0e51208639a88208bf7178434686fb0bf522de8cc88b68bf7088c2fd475d8e6a1d723fdc7fb05a11d3e36d866d0e6a1d3a8f9c6db0cda1d2639a8748a3e31bfc4384fc79fba3bbc1ba8fc6901f203c3fac89f0fe947be7f58ebd068241328f6c471211947ae1e291e9808601148f3c6eb215147963e581568e971cd43a5509784e2425a892c29b0cc11d763a491250eb942ee2d9875a904342ec41051e386621b5a8f0c73b04e20f641cb51df8ffa209a85cd0b90d6d47762f58d2ca3b708fc66251cba39601924dac065239602a2443c5911369214644388af10a147662b485529103)) (q (ReplayFast.packedGroup 6 0x1cbaa0fc6df076e1d2297bc74325ed507636e8746a83717ec11194199116205c1be52818c564a0430954178202040ca0ac71b0e1e1b5aa09c3410401504609f871f0e26503e09a940d8206040436b540b88ee1a7c9ee540988521ec642687b0a80f4fdc3c2540589ea500e0758110a8031914329849ca5c34b8431644958936125433053ff865a0a041d753fd821a4fee1c193f9903e1eea3f7c03902261ee43d09119000a0292113c5f7044e10bc42687eea7ef1efc09253f580721e129f9c6050a86110a9f8c039009a03ac3ca53ef829203748ca53ed86b204820fec1fd0825130627a83fb081d12ee25d84c09e5301440268f2890131a543bc43058f22202418247e18bb6420230dc04f007a078c30d82270fd61f843c2861f04054fae20793e990721e929f3d03d094e38e2999c07d26654f96092801304494f8e1308314a7c3118c22251f58d3647d29efc69d07da1dda9eec67b26094f6e0c88eaaa7b303b49c353d78d42420a30dc03d0c36185c8d953d58c2e10428a7c667229d4f4e2ec9044a7a311443c953cf81020c529e6c64b0cbe0ae2934c13b24d14f2e124803d009a44629e4c5730dd21c0436b45118a02144436b53c78a1610629e2c49908314f0e44487dca6db036c9b653b58f6e1eaa9c7d38f27694f0608286d6a77f03ac08753a381d64e8a9dec1eb24510d8612f8031221a0d8491453bb84a608ca9dcc06304021fa43dd87a32753043400680a2801f003c00993a8a76f151409a53b588b63ec29d9c0790c594ec6304862ca75f147c2b953ad8fd21e8a9d5c79f01454e3e22c938f1f594ea60519335021d4e9e0f4820ea74b03b408753a391424e863e0939f8f6a043a9cec00d01494e6e3f487baa713021c9c45399a3821ea29cbc10d268e049a9cac3fd08394e4e04380c0a723018c1478302a71302f49c487a8a71f1c847d9538d81e6056409387c30f9d4e2e288841ca713470405253878112028c0ac87cb0f354e1604680db01a54e0e8a19381a1320e5a9bfc4810b821632855d21526ba154c09790aaa6fb096c914514fa29e1d1a9a2d17326894dee377811f06ce0dac9bcc25d041d4dde0da937581ca43229b9d36101e61eac3e18126a32b011c8ca5371a39a2adc9b7ca55076a2cba9b6c08d016d4dae1f880cf07e54da627786d6a6cf1bbc8bb851ca17342e44535365a3aa17b29b1c0f302494d8604580bca06f11642299036a6bf00ec01f803d1d1d475e06f82e123ae22ca313c79110e6189a9aed2150aad4d6e0848036a12f117c84b535983c608029abc2a5041d4d561a18cab0bb631ea9a9cc47068632ba9a8c27707594c5626b9314a69f135c27d534d827a04da9a5c0dd01ad4d2608693478f6a1f029a2c6970cc14d0e37683c7064e1d5432683aea683165c5c6533f86364b7a99ec3411b194bee13e92faa677092c88c52458dba491299cc3ab075a1b2432a8772a5fb19bc97e533781464cd63d087b8a66701dc18a533184fa0ec2997c6e70e514cb633c83cb0ea94cae07f8132a6531abc31c857aa5df09f49779250a64f09dc1e483a8a64b233445f87610ebe18bc3528746a6472cf42638b36a6430fbc3b9531f8cf21d5294bc55f252d4c7637786d6a6371bdc57b53198d2e1c2421e860ea62f07fc37185eea62b0c6c4525313876e229a988c6910ec14c3e36e874aa61b1bb43aa530b8b3a2dda984c27305794c1e13982f4a60b09cc330530383fe0d1a980c4d90af94bfe34e83e90ef14bf620685f0a5f70f148844ac59582131c56252f9878a4b7297bc327242e4422961c11f25854bd612d8314a5e71aa491a52f18d2a184a977c18b07614bb63a387ff0ebd4a9623b869725494bae31e857aa5d30ec40c583a8a5cf1bfc3ba52e5811a00da971c6750e8d4b86380861295971b7c36e8acaa25f44bc1bd52df8bc21bec45252dd864e0eaa434c8690ebd4b6e377811f0a394b6630a8610a5af125c33052d5905a4b4e3db810ca2f704e48bd810107554b463cc88b4a32346440ec52cf8f261eaa8bcc4d722f14b3632f82bca597050409b52c981c21272963c4770b9d4b1612b8238a5871bbc1b352c1864e0d9a92dd25b0ef149861e4926085630ac433052bf827a04c295ec7b50f1d4aee36e9235224e26d295cc69f0cc14ade26b84f8a13f1bd42b0875f213e177295ac27707514ace19386d6916f1b742b0874b116e1772958c8c70f0e1d1a957c66d0db61d1a956c27722114aae14092a9850645da953c20905714a6626c9298a54b10f425c529f8dba1bd42b0929f0bb94a8e38286950ee1424e849857b0c6618e43a387ff0eb54a8637288a4a5331b7445790930af6231c94c529f90ee21d43c39089253b1d1c317875aa53742242bd92998c721d6a94bc6150e514a56437857ca5271ffc3a452918d32183a947c1eb04194a3642d88bea5170ff421f528990c21f7a943c6950e0a1184234860ea50b09641195283828a0e3a940c1ef046549fe27a8ecea4fb457c2bd527b8dba48d293cc40f1072019293bc8b3097949d645188c6866f0cdc2f7527384fa0be2938c86f0fbd49be20691aaa4db0254068526b8dce4894234872ca4d303dc098526781fe499609f8130a4c70994316526184ee0eba92fc561233f22bc8cf525d878a0eba92dc65507594966842925784c20e3a92ac2f505ee09ec11b52538a5e) (q (ReplayFast.packedGroup 6 0xdb63e591c501da055c1c9836d1a0a06c405d8c2686db53ac1b65507a98631b461f8d131a2232f4076845d2a0b013c1229220aa0719640ca94cd857e535c15e43bf87a6322433c86bd0eaa19642f285e90bce0a1c3a2859f0b3a107c647803f2a061e7c3d191c1105e53340c2819b18ce0afc15e825b29ae0ccc1ac83bf190e0e4c645889f18fa013c12195050e42325c22b878eaa0b00fc64984550f255336a81879f0f6e179c20f86590da61af461894cd03120afc15e94d706660d9c39290f10225540e2f3841f191e0a1ca829507299b30c42f3841f191e322436986bd18ce068407694cd18f60dac1a19509190e1c8c3928c9721e2540aa84cc89068619642f285e9050e092408687b90fce53bca738c7ca99b30c42f3841f191e322415294e9190231f402782412a125214a668c86aa1330c463380ed0bce107c64786d30d7a0ccc1b38723192e115ca5d5505850e066ca82550783125416a7b8bfeaa0717ac56455019a26311c1b68d20a9ff06240ca8c66a9fb0cfc08654fb81d60492a7cc36f070553de24780a8a9eb534435e86d306d6537c074890922a553ce65c8c6901da537aa78c10922a5532622d84531a25476ea6491db195d53be1a19358a9db530c67e8ca319ea32e4a64845b236717ac02781e3236520b63c9882d078153ae3dd882f078153a632c85e50bd2539e8778236a9cb530c2f285e919fa333c6708c6b187633d4127825d290a03b422b8333021a1ee488c804f046e32e2a71c0db011a0342a70c04500820afaa6fd4d129bb4b541e054db903a0e22a6cc0890145535e2f4937ca9ab1a848b554d383660be2a68d4d118760cf461954d1867e0d0465154cf99720cfc61a54cd867e52a2a65c5db19f153261258245193946c60f191b0a98f531c3c753a98f6a4ea2a63c7b50225531628b8499083d530e01d803f187d530606f94bf85c20c52a5ec5e519fa333c67d8cf70d422f52a58c03b0f721eec88c882f08b652c2a55c64f0cae12e4a558c44a97700ec91054b986b25212a5bc5db1a413076027804b183952d604680d4a9231a84a4854b3a966335c1208cc4a967093c1228cb4a9630f0467e549388c2524a64acd1f1926175464a4d1f8bb6176468f54af8bb6310aa56c7c5024d52ae2f28c47186e30d43508c4117ab12842fb8bd4a9532aac558840d154d529e8e280baa94b4fdc3e954858bd25212405d0af1015528e028804d18b5528606284bea93f17942f48236a93b19042c0549b8bd2526612f9228a1e3323c27a8c928afb169426d857c8b33179c20e859921e1525e2f3850b083952564398790a92717942f3853d088552461648304a91f4704051548d9a46176c64c548180865202a45ccaf188e0d0467554898bca01b4035862ca90f32842f58ce482e74454178416f82e605bc8a9548584ba48a218fc24527e109be6438c7b068230c2110cd191a3e149c62f41e584de08840fb831f03c9520e132838ea90303e40479152a8fb1794a08c07f00fa18b20b2c16902ca00da5a0c5ad1681268e02689a31c054366322864d05e9268e6168c2b00a2013c7278e2d21b2182430689a30e521cac2a29410a8f307bc19850d9809e38b40288e4f185a30aca3e8237006207bc4d1947921b204d24d1c6e913454ede0a093b6a8fb0144727808100fa51f47298545088600cc09a547d809e38b412b82590abe1cc2a3bc4dd09c604d24d1c0511c9e268c2a2947d1ca5268ea3b804f1c5a014472790fd1cae5204729948300fe020409a803101ee268c11b5483a902394c0288e4f009e38b487e8e57290604d409f8730a90751dc0288e4f006600c407b8443134737cc0288e4f009e38b430586b90dd6422ca368e4b1c4a13d42f589a2a9030144727804f1c5a43f472b9477028204d407b86eb21161c7c6f98e4b1c7e445471283410bd6243aa3bc04f1c5a01447278c2d185651dc0a0854508c204d4019940d0c1a110aa3bc04f1c5a51dc12b947f84b21cc2a3ec54d0baa3952a3dc481097d51dea3b8e1b027a013c71680511c9e30b4615947b046e00c40f79479026951ee0278e2d00a251c472754798a96154436b54778bb6394a86cc07f00fa4362a3ac257046d51ce07b813b026951c6304860d0e51448609d9120a8df079c106546da452445412f8610a8d70cb414083a8a8d3184c942860e9513133c2658a889fcf19ec15f4dcb9b963f9c146902ca8cf1c3438c86d6a8cb015402981d4a8c305d48ad9460a8c70a0c1d7546182ea0a0c1d8515b8daa456a141c65f05020a0c276545f8dee450aa2ec03124514cb6373932ca8b71794384931ca8b3126428e530d878e4c3298ec4dd2639515e37a84db21255156949875aa8a7136ca28c747289f449c8e4544d8d36172c189544b887a4c64a22855d0c26443c12c9449806208ca30dc24b0c35511e2dd8778a2b71634243915aa88b10f43848552a1771bd485d54438ab605d432f83b0a1cf1794873527fa0ee49fc8405441a342233c8a1543f88f64542a1ec25b061d200e18180a32382200aa1dc7090c1d50e644687dca86f220443650a18842119c850543584be0852a19c467084150c6233841aa85f4724a16c86f117e1d32a15c26d072d4aa636a93ff25520ebaa14c6c906c9509e34185a9115a1d6aa12c32b022a0d9aa11c2c1057a082413c80368bdb185c2f654218d8e) (ReplayFast.packedGroup 6 0x55feabc8103199e334c12582511fa2406cabec70106b555e611e80312af240bc1229574aaf3333c66995790dd65032abdc5db1f1555e607b81010d721c441b35577820600c41ad9228aaeb08dc7ff557389e213d420c9026aae30ff422f8418aadf43042b9556d88ca15caab5c69d234e51d41785569891e0292ab3c0890149557638385c52a19556e2268428aa9b052c06e81dea1834304aad8f4b2aba3c24079954d2ace03740708e311b56022cab480a527121e6c24f84a50f9640b40ac85750b9d55a6247850b204d559e860954d2ac7052c0ef438784a204941c39553903e1f1a860d55d1e12556c7a5954d03ba558c81681b3036a38c404595530ade40941b8901b06f23ffc12b80f3029613c437490c102ae1c9c389872521c21f3c02191fb0f6e3a7cab2c3330221554eaad8f4b2aba3c2407984f12aa64e869d094faa18340941b8837907b6406c7ff872521c243048d3897aaac75534aad8f4b2aba3c2407984f10322065474f8dab0112043c3d987bf0f9622842d28158aabb5534aae9561832a36aaaafc257071d5576aa6850b204e55740d781ab205a38c424784a5271155760a58136aab705fcaa6532b83464caaaacc4650105555e0d481deaaab021c05e55538a1e3a7aaa8d40d026555367c5850f1d3e13c4aa6954f1e12552e075954aaa9f050409a554d9f16143c74f84f101d2552e08795498f6a551e3ea81d8aa8b118421f55438a5610a2aa0c25f21a954fe34d8776aa7b090c11f901b06b23f429e8c05127a154ee00e80250105008e0f583308037006c011808286b70d6c1a686d6aa4f06eca9353a9a3824ea2a9cc04d232154de1ff841aaa6b12649e355338e061c04221553180a20fec93c552f869a48a2a96c121069e0d7436b552b87fa425c21f95298d2e1842048c09101261982a93c5412a21549625280bcaa47119c20e5521859e02eaa37c25328dd547e3eb81d8aa3b128c05e479580761e52a8dc03b08b21e52a8cc3fb0bee10aaa8bc1bd24d954561558310aa27021c24780a6aa230504995550f80820384041550d8d361de2a85c3ed046554262e292fea45f171491744b58802107a256c4ad096a1982a83c2d905ca1982a82c1bb2655540e2938126a75b029c9d69358aa0303b41a0810ca9f30a3405354f5806a10e411a54f3848653e2a78c4630c124832a76c1410a8204caa75c791103e0e0aa74c07b00f21074a72c0352451537e01e804d08ba4cea2a4c549020604caa6ec4af2415533e07f910ea99b1114223807b005e0352a5ec4b3087d42de03d90b6a97708d4a58c02d01a14d56259923ca37b13742b486e90a3946ce4249119000610a2682c09705b20352681c45f09664a2a674c2dd046a30e601680d4983b00fc22a91189387022c05d49958bb6303a4c0c5db1a0920b604a9152877f149c9b9436d8bb631c218fc6592999081e1b686790d7a0f4c3aa877b0cb2538436985e70e8a167c2cb859d083e0efc10382bf29ae0c7c0c2835902360454930825b0cae19642f290c7105a26048a98c39140d26064ca84cf138520b632b8659105a1c8460e8c3922a6193c32b805300b212f44c0899d098e262a4c0c64f0cae014c02c84bd099e132c4c04c39813e037c0648314983b20b4327865902620fcc48b921101be020c2248461294630746848c0919c632ec62b8251007246f248bc05300ce0be418a482d8d8a179435e872f239e522403d921122a60c5406480cd0ba6347a18fc1d70da6179435e81a106ce1c8c392838d218e20b448b8c3922a6059c0ae831e9873058c0ad831f87e60c7c61aca07183b27b41ed89e2863f30f46848c091a06341465d8c5708ae13d418f49178d8a193c32b86d100a6016425e85590b9a347a416c05501fe454c0ae8130840f179c20f83bf0cb2538436886d30d7a0a1c0c480ad03360a941b5882d29d2245c8a98109040e098444a4917922e133c48542078d7a1b4c1b58c1d0bce107c02a915301d204343dc87e7186a476c10394df29e64d646514207840e328261ac6bd0da60dac60e8721299653d4617c5db19cd30762f3841f295230fa103cceb290e092c103482d854a17942f48bfd04c21c8c11b882c97fb53446508ce1068630e2416d4c9054a530c14391db105a311c61f8c35236630ca416d4d103ae53b41a18ca10e4a4d521dfc65929c21b1432786570da21b4c2f486bd050e0af415c8189015a066ca7483bf290a526c91490690e5e52cc040807d22a615cc0748109025e15142a094ab09724e1460e882d17ee533c19f94bc97ef1764674482da96204321dfd4c30da61af4199836706fe1c8c39294e52966532441683bf18da32f4076804f29750efea61882d077e31c463484f5009e531a416cc35009e20b21dfc0ed29b90db633c83d30cb20efc0ca82bd077e039433c83d30d7a1d54a8183330cb2538436985e50bce0a1c3a2859f0b3a05fc0ca8191083e0afca61836704161c8c39290c7062a0db467e8c6b187633d465c845701da54121b6c0e52192179c20f950706da304c63a8c471a420224a8080ed08aa13d43d987bd0f9621940ac81570ace0e4c2d28d0926ee34921b6c36d185e2ff463884f502261ee43d094f686db115c16185e7083e530c5fb836d17f230d402782452396028a1b6c0ed06da1ecc0864bf78da21b4c042808b01122fdc02981ab29e1)))) (q (q (ReplayFast.packedGroup 6 0x56166669586ab0306bc0ef557f896606cc9c2550f9e120b048178ccd2056117474f950f009a07f407485610f2955f64268064aa1f0b048178f09199a40aca878e9eaaeb40941b8901aaa1f013422e803b03fa4d9e3c287bf11414b3e2f985f72ae94a2624580a499a30bac9364ccd858240bc22d93671f16543c81484610abe3a7c01d81fd006655f421f849f199a3c2407f8f4b2afe38c402592cf26c1333601d81fd01d23344666804d0f0a44643ca87bf0f72043437285d9024e049426b86fd0a5e0c6c944557d8a7a55f2abfcf8b096655f62ec902caaef40c4a92c7170e165032a87c05103fa0b0481784511d3e00ec9b391911f154e7e27893aea6cf0b048178e9f03fa009400e814b08b64e7c784804d26ce40a4a92950f010636ac06e93f51c6247142519554aa4b1194813803b03fa4f443cf819502fe36ac7a593c7811255a29b3d39f1e120134160902f08b6052c2af8e9f007607f40748025003a00cc6678cd308c2543c0418dab01ba4fd488c878f1c6247143df87cb0f72470404393c71e96041c08293672a4a40b29b3c461029614f49b353c7810e4d849d2810d014a55a409381590b621b9426b91aaa73f052c0198ccf19a6040c08093c7205211849cf53c781fe3d2c160902f08b6052c74f803b03fa03a4012803300a24f1c81384652a1e36ac04493d12a7b1e543cf84f1014a516e2458418a78f014407f8f4b08b600ec0fe81951b564f1604491cb2ad143066678cd30e2655fa1b0c4f127890b0616083611fa23a7c01993c709e2430481593c589ea409c23393c4a78f0d84acb80e91d3e043c3dd881f1fa207f480d871586820e22160c2c10e2a40c2160d53d01d23a7ca2d81fd2a363a7c6d5953d0582122ca2d80e903fa1e5422480332056114c9e390268583516c07481fd0f2a112408787b90f4200cc6678cd3014a02247a58107020a1b5cabb902b27e60b02abbc0e903fa546aa9ece9f006613c4a9e902b09ea562aa9ec3611fa23a7c860c1fd01d21c9c80d8341021a10b63dd881f07110b062269028856f0adc32682c086c33a7c1b08f09085a00cc6678cd309e2548c81384f5282e40aa216ce9f28b610b4860545b8062014402790292b2a3ffa432cf09199e334ca0b442d86c23c2408081030066333c6698449085a40a4432902708aa40ac0a0939f8a8a4d9e9e4844286c3333c669836120522194813845306c240a474f804d007607f49b387850f7e1c9c0748123024e049428f90fd241d4d9e6698ccf06c240a443290271d3e01340fe80e9205613d43ca50c183fa03a43ca48b98056009400e803126cd2196231802b004a007401880332a4645dc914832b0dde22e4423c7110dad0d8674f804d007607f40748031006610b4423902b06c2409ca9184f124520ccc431d2bd02210d86018836101d21ecc3df9502908f00c4914832b0e4e43da216c44f089640ac8138469006200cc914832b0e4e22e21b0d405066648a20fec1fd2036094481782491fa2090c7ff823d0062333c669842d108e0d823ded0a5024910b60fe901b04923f44018823d085a48a22b3c14b2a1d10b60fe832b21ed07f6216902f04963f44018823d245208f4018842d205e09147ff823704963f44012801d005607f48bb84f101d2333c6698333065604641ad945b1d3e183408890290f66159c860902a8acf1efcabb8f0901d2540a216c025003a00c401581fd22ee08f46678cd3022e3a7c21690292b2a3ffc11f8fd124521c441ad442daaee3c24393902b0a4e1c9c81581fd09e2018c1aec0e90423159c9cf886283fb55dc7848033042240a40fe8333085a0d7474f9523204e1ef4393902a86bb10b40fe832b047a00c46678cd301fa0d74a9e86d71ffe211e30382368f7b149ca0284f50f661ee442288412b1d10b601882110f7a08f481782451ffe1c0411b41fd847a00c4abe8865042240a4393902b2aee3c2411e80310066333c66992291fa208fc7ff82370be6181c8868e9f2b160fec0318527085a211c3da883d03f9219610880310d721c743dec23d205e09147ff8605846e448c3074211847a00c4108902f04963f4430286eb2451181611e8031042240bc1228fff046e1c041258fd1199e334c88692291d3e08f40188211205e09147ff82370e0208cc1258fd12b26333c669833306b613a40838f4b0c0a56148154605858655dc784860500f6117c81394050f6647142ed85d51f1640b40ef81b3138638c2302c23d01d200cca9d843f093e031c718958126c10846abb8f0900c608f400e80310066333c669871108c61c743939595221a40ac7ff8e9f047e3f44a91902709ea0844a978333280a1ecc3de91c510ca18142b35593ab26565e3919030ab2b182411b5593871a08f4018957c8c0b55dc7848033199e334c28f85252b1210fc8168605093e52f436b8e31020e4d847a555918bb640aaac7c06307f610a4263840e83fb018ca0284f503f9563624c95671b55562ea919026ab13118c22155858e4a40c2a52d4a503b155de11e9585203604fcabb838eab0f55ec815558584923f44128902f199e334c11e803104863ffc11b8607281a560e3759114aaff1c7ca06557da05e48a41258fd0aaf355240865577aaf2040c6678cd32aee3ffc11f957d1fa155de09f957f205e55e407b8101047a333c66986072aee4332ac0d2d30f55) (q (ReplayFast.packedGroup 6 0x55ee1288792aaef00fc41f87930016103aab9c6550cbe130a9dcc79d03b1003e00793b8aadf0d040895543a3823332a9ac2c9138554ce1748660a80b201c3ec53bb8e0615729d0c09d013619829c5c329006d4ace29e85cea36700d410750e983ce4eea860c743256540b634e83ed0ee540a6194832b22e5409e93090e91fff059c0b191529e971afc363872c8f7b4d8407987bc85ef47143df80bd001a0492177c2f70caa0bba467c8cf0ec136ae45e88810be1334e2f3841c8bdb19942f64ad181ba48f2432c667283d10be13c809e86c3170c3ba42278f961eca0fec0eb2741041622983fb0942550a081c54d0265000e6678cd3020a3c2400195772055000e11381030ac2041478480f71d3e07f40748003205201443ca4003820a3c2407b8e9f03fa03a40018e3100961e52001c03300060204113851f297a17548164227820a3c2407b8e9f0076000c0fe80e90206089c817825904be09947ff8fd12036013c1a088630006089c81782591ffe013c217902b0206041478480f71d3e00ec07f8f4b010207f401983612ae61e3c6d5848b06bb4704ab342278206041478480f71d3e00ec07f8f4b000602040fe80e90066089c8158865204e0d741298fff009e0844ab9878f09164704ac6435d90ca409c113902b0206041478480f71d3e00ec07f8f4b000602040fe80331fa20d74ab9848b093236acab3879f0f6e1e4ca80804f2036095c7ff435d844e40ac08181051e1203dc1ae8e9e90cb04147848227205603dc74f84f502060d72113c615044e40a40828f0901ee3a7c00180810066333c66990c10a8a406c21f84432a661a5ca06861121161bac12990271fa217ac1a08ad0820700cc0828f09020604049c5442f820a2192113c1051e1204040818ccf19a6089c2278451205650548174227820a3c2407b8e9f0006089c7ff82572036094c7e88051007603fc7a581fd257a5402113c051020a3c2407b8e9f0076000c03c81fd00565014718953501a6127c1138fd104be40bc2fb957d085d089ea028e3100a254d400180790056034c113901b093e041478480f71d3e07f4074834123660432aacc2870425089ea028e310056000c03c80512a6a034416180d3093e07f412e82651fa240bc0f18226a36746cc3dc5535820a3c2407b8e9f000601f404081fd01d2071409781ab205a3e2c3ca84f10bae15cc8155405820a3c2407f8f4b00a203dc74f803b03fa1e4c3d59560a78301f403c81dea6e70e14160d3f710310416160851f0006020403e81052ade40aa9b3c43f2a52110a083c10727810416160851f0006020401985270a4a40a4816843f0962110c082825704ca54cc3084ccd810e0292082d01b0582149c81480330006020428f845903fa01346668f4b01f23a7c01d91190f8a1ee408281070886048c0748ccf19a6049490782530c1a3f4436b8341280a422c8134ccd858214948168527205200cc00180810a3e10fc22c94bd1c62127c026812303fa03a49b087ab0f861e4c092803d1fa20974129920e8583333474f82c103223e2a967c2a10cc1080e00b8202a1ff0fecaad4ccd8076013400181fd01d200cc66688a101fa44643e0902708b61ed4817825f04ca3f4480d8341022213c4a9142c1809a07f401982c11e96041c08280f91d3e00ec9c59366999b1f1445042c1809a03a409387c50f824704001808103fa00cc2ed902b01fa409ca9a850b1b56561c20c40fd807e114c88c401d81164dcc2d3938c800733347c582c101ee3c2407e80fb03fa00cc9c593f31b5655ec01f90270006036cac88025003a051caac4003aaf6000c87f902f00660b0407d80fd271603e47a580311c625614814956109461eac41d92cf08555616abd803f204e0b04019845f2b0a045c20c5585aaf600fc81381fd058203dc7848ccd1f1600cc07d80fd27164fcc24c8daaaaf700cc16080fb01fa4e2c6668f8b01ee3c2407c8f4b009a07f40748785238a1efc093851f2b0a40a4abd8e3126c2127c21f84612b2155ee16080f71e1233347c5804d006603ec07e938b03fa1e14ac2902927e636ac012801d01b655ec81581472b171184041557b999a55eaac2c2c101ee3c240748ccd1f1603e47a587bf024e04948e2884521fe40bc0fe803301f603f49c593f31b56009400e80310846540c967852b205640b40a395611c62036c0418465204e0fec215849f270a0724812837106f2406c7ff9123046e1c4c30755618116547287fc033058203ec07e938b01ee3c2402681fd01d2333c66995610f0a1efc87f90292a0650548155561858200c4019803f007a409c7e89523023248a287fc46301d207f416080f91e9603dc7848ccd1f1600cc07d80fd27164fcc6d58025006247143df8125024e147caca843f241e127c87f936101b638c29c5c44908b61134817938b20514fce01c9538a717333c669845308b2409c815938b27e61b5aa87c7130e3e4432666c1910583543cac2813d199a40ac74f956109ea409c1608051009640a4718845f01ba54eaac3c48b2acd0b0674f80e92a1e03fc7a59585199a40ac160902f08ba07f401d91190f720434199878f238200c40ca8dab0112028c143820d1fa20d0444a901aaac3543cac2813d058240bc666902b08ba3a7c0fe80e9004a00743ca810f00a2012c00287b9205238c43d080dd0106117c81395692ac1) (ReplayFast.packedGroup 6 0x4fc09a56ab8d064ac2a21c4e50b7242740b09442a93b52741cd569984da0ee4b4c919d072d4c361e391090c9a4c32a22d1a51192229431b9672a8871c2421e9445299e157297bc1750b7a456ca2146ed8dda0f1c97b46438ce2190ab39c7390eb62324b3988c690170c7413681ff0732202c1a456a9914a21ac2bd56a78cbe0bd2b52d0af10f95a8e37683d10ea9586e238961aa3871dcc3ba869b0b9d04ae8e1812aa147428c46456a18caa0af2b4fc6890bfd5a7691991ecad370c741388398ad330ee492255a3876e568ab4bc31d25a2507ab4ad12726015a4e332888c99d30954674569181ba034ab47c1eb0dad5986b30965b07425a363299684ad171c1c36b568986a21b5ab43c18b0b195a1627285bb0b195a0e0b5909ca88f1c1ca2355c582765712b40c43d0e121a5ca34567f8d921de2b3ec17d03a559ee06782eeacf321bc4da567782ea5722b3ac5b523d959ce452915f25d559c62d99298acdf074c0e7809501a9568ead188a6acdb418c82e84f51d7959ae0c4849cacd3021c05356678aae15542738440accb095418751858e7e1a748c2566382d64be2b30c7070b761dd29e7c07b279d436e39f869d21b5597e2e48774acbb057c2e7565b8b76461aaf6c5c307d605d4af656598eda0ec2b2bc7070b920c4a928c327078a4942b2ac4770939569e1e7832704ee409c43d82092b4d594e0e5876d03994d260759348aca30fb4b27c5cb2a195936aef9468ac9709cc43d525187d24942b24c6950c1d4c1633c82072609591e2328420ac731c1c34e9638ac8b17243bc56398b9258e2b21c3eb2c6959063838552ac7f0fac8d4563d8b4e47b2b1dc69d2c730fb43bc526f89b249bab1bc15f07ed58d60af92f8ac674574b18c6570dad485e38186eb064e485c92e515d86524572b17d38b0dad58b636e873509ae5812208c5eb0821508635f9420a4bb0c9c92e562b88b61e4ab14c69f097d589e13e962587ce0eb2b11c3272b915886380860eac3f1b04364872eac3b16c48f6561b8d262232b0cc05700b2184ab0bc65f057558560408234ac27088c449561183ce08d29a4d3490249583e076810c89fb00ec01f84fcac0b1784b0251e3806600d48f1560d8e1a54b2b05c0c301cd216e27c885b0fbd582627286d6ac0f1a7c24086608f8f20dc3e356058df22292b01c7fd10fe0b4435192d9842e4b62adec3292b79580634a87050c2110662328418ab7b09d4ade55ff8c96197c15f55fd84f608c40f955fb842e18425ddc40108ce1062334c6690cca2eeaafcc03302ed57de0838176abeb0f9c97d55f384120afaaf8c3ff09114ab61e192acabdf0fa413e83ac85070a0c8ad83aeabdb0ec432a865f0ef21b1c2c6533187d24cc2af4c6e1081a57a426c95ec8143220442780a0abdb11bc2c055eb8f3221f2af4d4370be1579e232841cabcb1a1c35155e38e021842af0c1470241577e02c843b006d5776329858cabb743e417882f904b6573293bc6550cb2197c93b55d9828204caaebc263062d575626c8580880f101c27755d3a20e443c2ae55d182be0eb2ae7c73909b2228aae6c0df062d572e141915b0761455634f9154ab9309f41f383b0a4fb42ec26d85b324fa231aae3c2710646088c40ac37b05a21ff440a54298d7250a2953c275254d518e06284baa49f05d4a3140d9a49e036404b83aeab8b03dc09955c38cda1b6c2f7515d8daa0cac8ae858cab8300dc02c952aab7f00d4202952aab7b08240f955bb87ee0fc4adcc15f2b6f0c9c93047fb84461fecad455b584d6481aad9c463087d4df633d8fe726fa0af2ad6c1610b191fde1dd826b05fa426c90387f711814a4e9499142a25f1bec111912f2b5156aea0f919d262556a630b85faa8570c741da942aa79317949e453458bca4d12855c5c72155196e32d95a8a563199c95855a58cce5692a98c44b2a614eb611f93acaa5b0514a96491780d6245aa17c5a7285d4a063649280a13f16b484f52178e86485a90dc0592435510637b94408a37114c28d557b88ba55ea95bc6dd256d2d062d48b40a8371beca0d525f8b4a497a8d5c4d9235549be370926ea40b191c90255a1864656b2a95c6952b55517e341945eaa33115ca8c54ef88be54aaa09c23f29dd07962ef81e499d3037c67453ef84ca4fba260c44f09814e5612494128f2f119c9ca45e38bc61e5aacfc7052b4154be071959e9173046445c550984ba54baa53c7072a114d6611f9358863f191c18f5355837e4d529f6c14527d94d5e12d9356913f095444f48798e7621e22c5c4010b150c1e18394a71001567606d959c9347012c4d155b188be4e52a5ac0db2969525e232949690131c14404528b88be4a2a88fc1e7223d445e22f9116a1f3011487c55af8d3e033c17c544187b6510446155ad84da0f6c1cb55ab8e0a51a2ad4c107013a05da958d2b128bd4e2e195938aab4f45648b48163075d5696949945eab474684460874a83b707740ed8082a70718bc31a9382ab43172440451ad84c246b2acfc25b054a0c5a9f4c8a310220dea28dc48f082a4fa405445098a12146c36b559d811a4e1434f80d0ab371a7c9365599810201fc1199597806204d2acac04d0f25341606f80d51a0a488a031c06301524fa4208559389461e7c3cd883b238a10a400880c0ab2309fc1769222ab1f06fc91e558d8c9612faac2c69f0979))) (q (ReplayFast.packedGroup 6 0xecc5e44a5f82ea427452f89ab135e0ecc1414bdb8b5a16bc5ed91751532427454a4bdb961e42745844bc982ea2f2252fc17526fe137c52f4bc9a3e616b42d7930f2f222f245ed84df26fd5e4684e8bd0959716bc4cc4a5f8e961d3456586dd0cea56dc52f5781abda2d2c2d685af168627ccba08b3cabdb57b450183eb165957b6af68b2d2f0205ac4615781af0216ac50e5781942a168ca8684810d8e5e02af6c5a3165a254e0ba95ed0d921b54bc8494f929e254c041558b80b2562aa23c6e110b5230eb428653288d0a5646388231192203446587f5110219c4136831d076a1b8c0ff931711860a541a385f108ae093c88e5419a83217fab14c4772c515ea63558748ac5f1bac3a08657090e58bab18c7412c621632b19c6eb0e8213942dd87072c665a12950c4d925415e9e2f28709087a1a5cb6186d70c265034a3c57a58906032c26156938bbe5a4a8b2c5df0cda45948f946a78af2223231fc6b30d4e1ab435a863ea70322f444093168ebb1d74bd286ab27015e968a186a50eb95e8e1ed945eaf430f441b2579f8cce1d22321c5df0e7609b432155b38c26184420195b2af3b199cad5579b8dd643a4119825706c9582612f820e85030cb414083b0a5b31bd4a2a50e78cf6439a047c08f006d21463a0960889535a7c42884a8a29f1bac022804306d12f360af925c91272f2c5e647478d0e199c3a388bd0ffa0bf444992d9229d5e662658b6aa1df43bc11c5797848e0c0c40287e50f265e560048200af27013c8d857718cda09c4bb85791abba1de28ced19d23e55e3e1dc8a56af1b191425c578b8cda4d949575789833e1272bc2d785226d5e1e81d85eb1fb5525606f82dd2cc92b460d28ad0a7ef0f74a4a52b7881a49ec94692b6a1bb4fdc40c90dcaf0b475493d549587be2b9294dd17d253542b6b1e90ad29295e0e336941ca69f15849a7463b877218ea144c64105115e060b5858cac37170cb1d52bb84e2586a27cd2af1176216426c840d2576175427c577f80fe077a344c4d70ac213e2312c46f0cde1cdc2ef9761136a21b4440888d226e1a24125845b0c495df63f3881c842f085ca9454458dee5112b38c6f52ce15dee3418760aef316542e75777a666468abbac32325bd5a56b4a941caee7158482157718e6a177cb0d88bd255d514626c9450a1eb172c87a54518b4e5142bb7c0ed2af15db621c9468aed71bdc31d576989021632bb3c6672839512e34b944aaecb10dc2ae5763a3ca1ecaa4ac68f0b6a1d6a248c6e90e590a2614484908c4b52543125761936a50dc97e575f8d3612e2baec4b92eb7118422157598e061cbababc2fb056d5d560c8851ca46719cc35786a5246648aa992d147264a1d7c43786af2d9957de9d095f6aea7039418b5751a66a4efaba7c09502ed5d3637f877b21e95d2e2e5912cae9316b437a9188ae8f05849bf574583e20cc2ba1c5a92531228e18d86e511455d060b0909cae7f1d8445788c6ae7b052c041846109755cee26e85690aad5ce625c84bd019e1742b9bc25503da0b5411953e58dfe1de28d8c23f23611fb63e187ed27c95cd604380baae67037c18a5731826e04c4381940cae5f410c75584f520755cb61e4962490c703b4431572b8f720442b94c0e3062d423e0af95c88bf7423c2fd572784462e7a938c739246e136c9385725a136295ab12c27d02be5892b60d09b077607fcb6088baac6f4c9cb1b9260ae472e7c98c8b868ddf0f1408f86ef25815c862cd8b7aa57309f495c571f89b616c48e4571dab864754957571ba3965362b8cc0eb0f295c5e237888cae2b295c0ff8ab8ae270edc55c5711899e2d72b87c4570821581e3a09606ab271134ac954578b52515a97ec6e125f95a7e379969eacbf1c1cb2f51378dc244da334c6670cd14c5e3389316a7df014c9f7550983d65422b86d0d50106014c25d570b809e501ab84c0992be159261ec89caa83f1c14b2446318c62507ab83c77121be1dd2b82c1ed04755c0e34a870521d21842b80cb83170a133c2cf8b50adff457c44b4be389b2135c5f149d187b22742859c0cf21655bf68ce91e0adf7022c9c656f98e7e1c1c36b855d220e5bde0a096f5a81a04c2b79c59f16a55bc62658b62addf133c5a956ed94ea0bf452251e1864647829cbc0eb272d5bae1388396ad871c24b6156e98b522dc2b73c5a916c55b2e32f96caadcb16a45c656e385e60fc2b70d2af16e55b7e13a8232adbb0ff420d56db8f6e4efaa69c1b529a52f0626384cb17815016a0281d8adb316a497656d783ce5262b6ac73b0d2209c4446544586461cec2d484d928895b4e26584cf17512aee2678abaa60b1cf4982524ba4961d8ab65c69f2d955b4655b83cf14a95b3e32f82f2ad9b16a491556cb819e0bcab63c59d15555b0e21e855ca70709b4b63463b86460f6c9c187490c765b0ab64c27305e55b1e3419440ad8b1c2421a8552ad1b0a641538660a78717849e185fa90b7177c206885aacb75a34b2d56c3a7064a4a31dc8b50c7642bc461482184e22082982c69f260950ee34c943aad6f0094b5b482190420e5aad2c6832b4957ee34a87052bf55b064068346ad7f0ff4ac256bd86465a62b5dc3ad0caa595ab5cc6670e8d5ade0348120ad6b177c96892aead6710dc20456b180aa014c0e5557daafa556a975c8bb116a22948be92eaad5f48d43ff85b6ad5b) (q (ReplayFast.packedGroup 6 0x666327865905e224646844187866619643278c552412271c01285990c8e17941ea935319c62e7c4bd8cf30576061c0cc948b187a24641f981c305e533ce32786590bca17a42f390c7293648a417982f1198a02049b583f306ea11040e18cb499c7196432792090b32191c6718ceb07e6526c48c82bb05e601040e1818698ab0fdc54349c7804a0f444e34adfaf86575a4e3c025079a00943a882070b321b1455c8b311732295cb528615244924662f285e9060f096411b402587ee5f04012830719e5216e55c97d117310c1e2cc8ce110b61b4c35e891918aa0c1c8a7836724d203dc0d681c322a6322460f8085123b1e9c05d4307860e2ae248cc3070b32338436985e50bd21af40268375197208dc86190c7047a0964667836519fa246456e8adf0c33186492643078b32338442d85e50bd20e0448e8cb9046e08ec17590c3218e096460f8ccf19462ff467e830718d65204603828d127b021c401430781165edc183491d8b32338419985e906ea315449e891d00fa04ec91494d0927b0ccc2cc8ce10d8a17a435e80f729a2526c9148cfd010217dc67b97e90e5d247609881b9035a070c6358c89183e23be3d389c290b7015402b9828804b166442d95c3004a01a4834891d17fa04842ce89c707760edc477893cab87216c813820712f62ae452b83b52fbe2cc2813d0271749216ebe086fb0b32196436986470bd21af41b2836703ea25fc5cc885b0c2a58241038ba50cda6004ae182bd10860bec5d1889b19771a04351485b9732166436986bd06ce453c362872b0e5e157cbef811f16622dec39d83230dc21df42cf859716ba2e4426c885a996b314c63185f718b5315e6718cbb06ea315a1fbc5e50bd20b0c11d83f707e2605465d43f78586196436983f7196a0ebcbd885e50bd208ec5cc9727193a0f14930971487ef17942f482c3047625fc4bd972702e20fdc65d4cb585861794c0a85e50bd20b0c11d8cb5159a1b4cb1b582998aa0dd465c57cf8712463e8c781d8ab8f1bec34683d92b8d4b4626d86fd25a15eee03f8081071d2b36bdd8ba28b335f3c566859900fe02041c782070da617a42f383d10b3e4dec20f4599959a1664be75821b0423242c13c45f1b5656c2c12c45b08b23482c11c5e70b22165420f582198fa17dc64b581f83820be268ecd1d1a5960766698dab8b36106a1abc66d0db636ac9574145828a0d5ac01c5e50bd251d2654cd0f0bd632a268eccc70bee3472566c5e9159a097410782072f9f5f3cbd9d3530efa34b29a9d7b717452b365d197b7303a5f3c67e8d13195e5eccc0c86590c8e1c946908acd0336600a566ccfd0da61af41b59353188e13d4566581daf66606e3a8877cb03316743be50f1a1e230c2c0bcd2d1a2a17ac65857b3af9e34b468a97b3196105c60b6817122a56056b938a8691df19643698647075e060447757df8cb21b4cbef5727ae4e2beac09c1b12191604659883d915f55f3e39197cf1745603e2f29262ad4b4c5cb52942aaf5f17a4bd7580d89e207f2c05c75119456026600848f194d601e640828b191160168e080a8b007304c15f829114ad60064bf80430cb21b4c2f485e729020ebc59883b914ae04540568036a8b3516420d57ff980e123c67a48f397fe32041468c7a91df0afc47988ef1ffd5ff6107835505795fee12c8234830f1b4432c86d30c8e17a42f382bb033202b40c3935aaff34c5c42188bb21355fde05682bea04f2ae44bd864f0cae1b4c323971307762cc48138a56afeb31ec643833d19115fce8e68ba4afe30ec41ea57ef999632841468c04afdb09241268c9e994b102c28e4c3d994a338c1a08c3cafd7327c2f58cd4afd317942f3854508855f9e64e85eb19795f967ff83b0afc7144cbde57e1a5de0f52befcfff075d5f76a658c8895bf179456f53fd86824ff2bedc25f17925f6623492e0a9db0714a7657d7868232aa56fcadd0c2e2b7abeac31d076e0d1abe9c07500da1b1436886d30d961af40c8817f24315f460ff8a56af9f195c32385e524c61c9c233948d099e2d740ca849caf9b32c466d828d18295f2e0d681deaf9332c4677834118955f1e0ce8364af8b1b1436886d30d961af40d681a724315f0e2f293b380f64ecabe0c5e5173d5df61c2977d26b15efe0bf83aeaf7b119466957b78bca5edc5cc57bb950e0bf452b57b98b4a2e42bdbc617173d5ed63508cdaaf6717ac5cc57b18bd20a8cbd7c25b041d5eb664b86a11901481e18e86e304da07fc903880f068d5eae006810eaf231cb423491ce905b03fc41657818e5a5a7e234862cad0711bc2388b4ca277465c89d969eabdb3ddc6cb828d1f31574e893930eab1b29f417e8a4caa831914ac654658ad21ca21abc357071d4dfe83e84a31ca94bce38384e517b548ae8af878725e648aa5f8c6950e0a58625f2c46109712f7e57c83d915092f260229540959711849db8545135700cc21f49998b5a16a45ef455babda5e044cc855b159626ac2d68be493570f340b585a30b5a26ac4d782828ab7156c565c59717e1156e56584810ab6280a565c5af16d12666bc095ed13322f245654bdb80aa01642ae4bc9974616bcb418a14959757b44cc8ba30b5a287252fc6c92ba52666af68ba32f0205d42d1899928ca51842d689ab213a2b2a4ccd78107ce05d45ed88c70f0e05d42d185ad0b5e297c4ce89990506) (ReplayFast.packedGroup 6 0xd5c45d824b2a36019400a80f101de213421596052ab52a8e2f38a5b88ce36aca914a41811e195c211864f017212f4226804b008e196436986470bd2179c0ca949702fe065c0c8809f075e2b1c20f841b0b3a01b403f808108ce5f4c01b80e9146e0a1c15e91a3035e302c04380a32732547251bc4f10da617942f4820f26f628dc5208cab2a3608dc8ed4a41954633e467e824b2a3528de5fc8c3b18660a4451b8a5b076e2902563c0b902fe065c0c894970bce122c2cd859f19a6548c03f80812fa630fc563938917f130fe245865910ce468c0d7938918152b1e01d804b0bd2083c5638c6b180e33f4651808b014a092c8e54ac78d7a1b4c1b58659075e28dc1a1938918012a8e1a18a3795462b1c1dc8a36987b092c3ca4c23af6a34b2605cc0f0baa30425fac0250d8a1b442f291170aba2f2c5e34b198946346258ac6db2f15148e69485d51a4508861108b150a46149462d4b159a2e14ac62e49c7827a4caa48cc6d10bce1af423394592a4511ae9cc80a286cf1184bf441298d8a1b4402a80590ab1023e0478c3f030a06446368129191d0c1602992e485971efc8e94129811e30fc0ce819b19ea302c09493b929b10b16223846a855f03dca76420180a630f2094c28705220a3c65397af19a9023e04789c719ca042c126824919aa3274653408f811e3164075820118160abc094810c855f271c67285e906660d0419f8ca719ea0abc1094201811e3164075804d138e3394085803b17ea17a4094810d06660d0419f8ca7193a4454a4d821319aa32f468994c9050e081c1ba86a1118a2c541828b19091a0b2c1629164825303ac02689c719ca00ec2f285e70f661ee43df9119089253242268d0f0886147c0948375123232f2047c9c719ca00ec02a8cbb1a221ee468a8c2300961e3c3f18367194e0d04a80810d18da03a40098201011e302c1489026811f17a42f38041011d0d9e65d89c71a2a308c68887b902161b4c35e922106660d9c08680ed031631b2910c9c70216327466a804b007617a488a949b042632f468982872921345668887b9197601544e38ce5007617a468a8ca7008a20b463680ed021a0ccc19f91152936084c67a8cbd1a260a1c1578cf718164704a6c4d159a221ee468a8cd5197601544e38ce500760d04a80810d18da001c009882d0f1e01043f18c0b051a080268ac055138e33940858c9d194e0d04a80810d18da03a468a882ca35f09548a7c2dd22cd344601d8cbb2232013c65e89c719ca344488a8ca70682241a688c10b0da6179435e90c706d132ee2248459089a32ec68851298fae206c38ac2490e29409e0c58cf49a2b01c40db813099e70b84a8b49c7938e323c2ed8d110e4a34524e3d02719aa33cc8e089c7229e5364894514f8bd20a1c1469379194d409e01d9803197a46bc653823f204e013c8a79191191d46be1308cf30bd25214107935706660a1c9d48c0aa29f33cc3f19803197a329c0ca8c0b032e33d4148941299e7600c679512982fe31b2679c03b197a013c67990270f1d430e28f88a0a04f1164a6487271a2134260d581de99e709146798d1299ef013c122878e99e71c8c68a4ce3832e1d5265dd7e91a1d32e60728caf827a5f2a64ec6d30d7a5ec41b394d698ab03ac91049c7832a302a4c0c29126b1246e12183750449186617c819905e916660ae915287ef501418141718cb2191cbfb4025940e05c41fb802507ae193c32c8a870c32166442dc05300ae0be230cc64f0cb2179486394d705e1166648d83f7204e2bec01286590c8e17942f4859906de18646518cb929ce216a30cc3f713022cc448d86590c8e0f548d7891b174a2e6433683f70c322ae22ccc91b174a2e6433683f7204e2ae44c08b3102e200941eb8a870b3233841ea89c70c330bec5d18865229a18624e3c64f0cb2191c2f285e90bce0bc415d8237123202d40408ceb0836521a4c0c02507ae1964369912882e32bec01283d70cb21b4c1ec8a07166225fc4bd817087ef2bec01283d70b321964369914f07ee0f645038b3112fe05c60b883b087ef2a1c48d802507ae193c32c85e51302431c178877d07ed26062cc86d30d7a5f1c1b4491b95f600941eb85990d8a193c32c86bd040e246c4c08b3107b22a1c395891915be0bc24c0c5e9040e00941eb891b261a084c35e8afb0b321b1442d872b0c2a260248dc91b138e0f3459849c7804a0f5c32c86d307522cc248dc91b004a2bec1ec820707ae166432786590da61af454395db2f4126066508caf06de246464e491b840e17a41098a571572216c1da980a804b009457d41879302322a012c187138e00945cc8ba50cda0bec1d991f3117a21fc5d186198bca2e7cbdb8cba87ef16641afc6c50bca1af4bc8872a833317942f48255046d061e62a89c70c9e19640c382f312325eca0c3c02518aa0fdc3698599030e246c55c8ce306be06641f986590c9e48242f485e70192045401b435f86be0fde0c38025078a2ae21afc6d30b32061c48d8c55004a0fdc55c835f19c6186430a85990d8a1af45cc97eb2fc61cba48dd14f1235338e2cc86d30d7a0d7c1b44619849e17945cf8b9912f225f4bdb861886bf196432792090da21b4c2f285e90bce431c1af82f305e20fcc06481c3037a4d6a0c3c9c7174a4d4c01283b3030e0f245cc8a57270247ca61ec0430bd2179c04a80f9006d))))) (q (q (q (ReplayFast.packedGroup 6 0x577c49789c102960f6c0e7816d127531460278f01009637fc16e82552e65182e14c82a705ba12b4674860b1a09313e01c804b2231310e9ca939b2a013106350845b249930fe1a08eba98671bec9e14305808217a42f38304985333141ba8cea9843023c20585eb2fce521c1ba8c50983f023c2058ca90bee5f9a60cc011081d03be8e087b52f560292047c08f292e03ba607d3a5181b4cd4ab34ac7889a446251bc451223103be0478aa3146e03bc5638d21048a600c6604c0b8bd252cc9ab91da97eb196432385e9193e5ff4a424b3ba14a53ea479c0df19e503be563808f304a03bc2f28d1f1676303c47990972b621534278851718ba4fc4a5748f3946e0dfc59d88f3158e303c04798251482345c5fa848b181a334c605835d18e1303604780ef09e2145ca57878f238202940068794981760945638b3b181e28dc1bf88f31482345c5fa848b01de17a4040878f238202a4143820f19560a440c594ca97eb03bc0478d1f0bce107c20d84f10a2e01fca57878f00ca4fc45f991c1109a1e5462e836d001a0054a8280a50a3e131caad4b3b81de023c51b98250bce531424c94af083e106c278845f14822fcc0c4836c86bb0d743c74b1981be563a479c03b007a00e44798bf89483600c2914a37811e2cec28b84f1163228dc07798251482176c6218c0f03121e540768c709483023c2f38b3b0b36106c22f80ef00a229025f9c0ed0f292cee0478a3701de179c20f849913292c6632c86470bca17a411e8b19049e094412582451996328465b820f2f62539a58cc23d0bca17a46758243046e331251bc0ef011e60942f28d1f296e28dca578ac719ce094458c8d17212e56c42a684f127e2317258cc2510072023c2f4805127a21e3c3cf87b5163213c408781132ade00341998cab2ab2028a58cc0390f1e1ed42f485e719a6107c040848b014a23140068287021a083cbeb4ac78bb603ba51bc0ef0072023c2f38517083e56c4245818506da0224052879f146e4f44520c5db1a2d28de1288c2e923309948ca48f3980252e4602452380a2013c65f4201847a459c8ed40ef8402023ca4b80ef0a4605fc0ca8191304628dc03f808108be609406e8053008e1b1432786590bd2179c56381df006e06c40d581b3019247fca5187790442459c5fa8cc31816317c6928d07188a09141bc8039247d03be10080ef011e011c362864f0cae1964369817f032a065cc118a371482306404f8c1f075e01b403d807f2fa6309425e915303be06b40d7812f184230a43bc83931796128459d45239546023a100c52301de023c60d820108ce0d5c391808f01de306c479820108ce1794316825904be31f463d826f187e013c618803b0abe116448c8b19236123ce2f382010a2e548a100cc9717e631ec125803d00a6011c2f285e908b630ccbf18c931882320460682010fca565462780f722a60234479947518fa4d641998517224108061008c670f3e179c28b94c5083e2ffc245808929f131065f98c7b235e31f406f8c330402325c22d824b007a014c02385e90bce31045ff808d006e03a407b8c4f2e160de41ba8c8b190e0b849f14c4198fa013c6338c9708b631ec125803d0bce02243c791c12512145c20f4c33992e116c6188c3317fe31045f98c7b235e31f40278c97049600f402385e70f1e47043da8c5b18ce559c62c93a498b746bc63e80df00a617a42f38095105a00dc62780e92e160de46798c8a988330cc5ff8c31192e116c5f98c7b049600f402980470cb2191cbd688f3057623b4620882d189e179cb8c88c518b313c4245841e988323b45ff971b18cd30fea4b8c92986730cc02985e70bd2011c046803701d230c464b845b17e631ec1258499083e13c43ca4c338da2179c35e8051009a3244627845f2b625fa4a2c4c0d8d8a1af42af872e97e72fcc36286bd292e1cba5f9cc9708b617a42f3825d290a52e4107833306aa30c401d8bf309324d5c20f841b190213c422f94ff049e3244028886297e700ec143845b0cb2191c5ff82bd275233dc8a78c7c8a4703bc2918c98963317a4143960911e5148e04794970a452b1e02986d10da6077c56381ab0211148e0478c2b0a4606cc06e977f146f179cc0e40ef811e03bc51b808f17e6334c2f2849f222e129458c807f00f601b405c8191011e011c36286d10da61b2c35e81df158e06bc0ca921897e7023c2f2849f222e129458c80b90bce166c0ca841b2fa601ec03f9580979f0dd40fe4ac78b32077a51bc5e5093e445c2518c9081df023c0778a371922179c22f841b2b62179484b91170172193c32b84bf0a9a313c24c848b09e22ffc66685170f3e5b6c618459982b6166251bc08f154606440ca80b91482310468d86570c9e12f402580470bce30340438ac7083601b4040846502fe065c9088c6f2fbe03a420f84f10b3a4e9451b87b9050e1e840514ac788b6195c32780b9097a2b1a520c5e7304d2156295938c86af17948e740f1889e1e4a077c08f089a290455180ef0bce334c20f848b09322ffc04380a50f361e948e288550182134c16193cf2f5903be520808f0cae108c32780b9097a2a8c2f285e90bce166c20d808101de03c45e740ef8bce023c32b84230c9e02e425e8a410b36106c04085171862167427894971546325c6498bf3009617942f480ef17ae03c611b982081df00ec22686db255e) (ReplayFast.packedGroup 6 0xa3ca6c48498b5e169c51246b788a20daa1cdc4d90dee1a0c1ed95cf0d6e50e446391a10ec615dc1cd435d80720d72214c7ad109202f40088428934f19943338b1692f70fec225841292e700e43c8496b84ba0d64a2e93ec92cb114c01f878e8f8f144c0a384650ae61c4ca87952d09ce10721f0c1250f8e0f824afc0510ac255f24adc4dd0e0647624aac0cf0d3e0f9c9394947803e1a7c384843d0c2642ccbd2823122e64854097855c9283114c22d9072926b00ec01c8d4a9247280c26489f4920b1c0c374946491ef115420748e7803e1b2436a8bdb2d6600da46bc13f0fef2254254c6eb2e610f1e0dc926686d700f499d40cd8dd60cac1b5407584fe033404f4073878e42a2038c27d05e101be00f8083235a098c3954047803e01548e8404586e253ea021c6dd248e5752020c03f091e114c93c40218c8a195415f401f92be011c03884a9003e01cc119806f12d625ec47b89230dfe0c8c1ec804106fe44bc4b296010d2a1c8c3b983ef21ea0082020c06f095223dc020892312b6257c021804506c60ecc8ce91e080df011c49a40218952007c01080752a56269c9514047a3d601064aa897311ae250402088e7095223dc482896b0fee257a020c4a900de01cc18a8041008a011c33d8c610575235e46b84c7128d318632f849c98bf0bf4ada48f58dbe5ae246bc07112f6235c4aa89730952172c4b5869b120a199c62f93e507ae1bfc47a88f70cce247c49a4c5f8dfe0c4a62ec667123f0f64ad548f58d3612a42e5831311ea56ac48f4c5b86823da261fc53d0ae526c68188db905223f6a4d3c5c9087d261e371930291e323c482583431d61253e23891332c7901c64aa807112e524c61a08eaa91e30cf461f407191e2269c03848fb8f0e5ae2038c8fb00e201bc0398075129e25ac34186dd2562248a494c6dd2d5523ee2548931130e22d4844859b11f645d4494498792624abc2cd8986931b1bd44c649a787be248a3aec3b90eb926362d6875a92570ecc98748f1895223da476c31b138123ae8c4863b8ffe5ae22c7c64d093912a6254892b0c7623ac139858f11e2248c4b5893512e65e8c3ff88ec895312a431d48ed931a0104022979f24f60ecc7f389408c7724ac2c788f111ce248c4c6895512e623b437b863a931b1b844af492d8d061a8a495c9051256257c496895b92e625562cf89411263133c4b5492d91ce07fc2ef858f11e20eec8f988bd117622d4440880d212a248c37287370dee0c6c3cc84f3069124ae48288f112d6257c49589410cf624b43328041008e127423b847b128e458c4ad492b92d624ac496c4a912e524ae2ef858f0dca23c439b84c924f65e144a388bb0c2a185c4b293191246255437b93148b1f163c4af48eda3d624d2443c04d2e31163e49588ed0b1e4abc2ce89308b1f163c46392af0b3a221c0238043237a26c48af92370b3626322c7c8f1008e010c8de89a70b5a24b42c792af1361269e47886f70eb61a0c4b5492b91da23c449586f7008e010c8de88b5211225ac341875b0b2224b62d685a9134d24ae0238043237a22d484488f112565d244964c5988de49f2628c5af0d1e51524e0c5df238d26ee1478fd6936f136c4cdc667285d2626333874c92db123c666493b9ed60d0c7cd48f191e225ea497c18b213923c646b86ff2ca2251c265896a91db01d4038807300de253a475c3c323d12346043846b2e692006220855c8d1709cc18b44ad881a4252254c3d304e619e4a7042ed80ae014c32f865305f10ad61fd80652a62213427893af0851080e2f582032e1d016e027804b1e523c046ff805b095235cc15a90f910023bcc79882ed095a3c32176c0df2cc90ad62548d7305da013c7808f290cf62004798868b056a24bc4c4468b85da19ec79496dd1e4a3ca40278f0105da2004798867b095235cc497848f131112a6176804f1e023ca4254867b05663bcc4008f31125e1a2c4db480184b2118c9d844a9809637fc176864d0c8a318462f849526d90ad622f848f1e49016e0258dff009e3c041758f2105ba3c34161805b000e001402f805d0952431c77988d1050e0ad478c82b706065e5c40083430f96399c0c08edd11c30e4c0ab42b591a20bb415a8d73050e012c6ff804f1e020b7478682c3000a017440148d1809e3c0425490c71de6012c6ff82dd1e1a2344146828b1ae6067c78c48d18952012c6ff804f1e020bac176864511d623449f288f091a3013c028913a8d1717ac792860d88be5b72254cf29009e3c043048f31009637fc16e88d085db012c6ff804f1e023ca46308c5f0952183417382ed0186031c33094f11e6224bc470460d809637fc25480db1ae6037c7868079009e3c047948233047243a40f686091de60aec79884ad851a24bc47644a9809637fc0278f011e52318462f84a90c1a12b40f6868b046524be62886a11e191a2e794804f1e021a2c3048f3104aa234678686a112d91a2e794804f1e0212a4630804b1bfe183462f97050959183606a802f005a025c04c90fb2c2a1102254c04b1bfe013c7808f2918c2317c17382dd05d60bb4ac884ad1e1a3c8433080d329e23cc43508f29080611b402488d113361834254908704622024497803713820f6c49d816d82da0cbcae444a98096013c02884352c7226ec4e0868b0951183646884030092483421f860d045e08c4404808326ba)) (q (ReplayFast.packedGroup 6 0x1a9419083350dea2af49e18ace866b0c843528591155e13745f086a5064216a419d9427066a2b4a19dc4d5253622d42cd890b1582199c3a683b310d24aa219acbe10b521a9419086d518b2509c8a386910ebe0f5c53692ef154a469454f432197c216442ce8bed09ba13542cd8321066a1bd45ee85a924662eb219ac6df1a220cd42d68337176a48d445d88b521121d6c31b88a506362c4a19bc63b2e910cd636f833686432f8436f84dd09aa164495788b521120c84ba48335066f34445be43358b22166c26e93d117c10c865f085910b3a2fb426e85070d8e13542cd93d1255e22d484488bb10be19b436f8d111a320c6c18e8321066a2df42d692ed232e1d6c33f86911622183c21183e10a690cd668c831d255e22f444088bb0cda1b7c30a971d262e0cdc19d833513822d141e48a6493833af43918eac866f0cdc4e046a597c2137426a859b0b224ba435286f70dea2bfc91a88b522fa5b3458653d18dea2df45a893c38b5248ca974cbe10b224ba45c684d51a221b6c2d4859b27862d648a3896315e60f0c8d28b2ca78713542d4929b116a1b1c5ac8673228e1d343ad9197076619fc9e18b2d10d258644b353c3a34a0ee451d52e997c213542cd92e9284e344436d8b54a5d3166c2c896ee97c316442ce84dd0b362f849748b5aa7770c744e04be18b5a16a45f052e98b22167426a92e910de5b345c752e989ba16744668b850dea1d7c3ad91970cfe16745ce83d70d8e1b542ce9619236e476497453b185160cf451953af81e60e4c8c9d19303b14ea614694d8a737119c9cac40108394e360448156a71709ccb6f538184c2097415b537b81da4ff285ec255008e42f421a9598a6bb0d941948232a6b703aca7e535381ba4d529a2c77b245d4cee2658a76a66b18e431b96a8a6574fdc53783db14e5005e004801700ca20e42095329aad2123c9f5532581e60562927c16b249d4c565ac82fd14e94a5697b85a925294a5e97b85a92cf132fe2d492f70ebe1d844379328988332fc94b926e9147093c6204513828e144cab64763835e571231ec6f725ee21bc2d4873709b215ec31c863d0ec6228c463530d8a7a1732981c7010ad210ec2ac81bb12b54bde2d488cd0ebe233437b85a92ef62bda979c3cd0b4112d630684b52c8e154a975c2532c2111aeaaa808708d54b9604880b6a3ff09e4056815d23fd181e30390c69d1f0bf4af249698e725c5a4acc3752151253638592b0927f00e401e803f0076353424c8e8e901f25a440792eb12e1203e40789690b2a133c49f480f92b225a4407894d099e4b92975c4cf0b3e24fa972c59b127d203e36e880f251a5ae2960c25d071d4aee37085eca5735b3cac252b1a21a5782955c03d007e1b8c2f8480f89b213f21a4c349101e0a5a8eac66d23e6475401e803f0db617c286ec37121b94aa658f83b7154d4a860798156a53f0dd49a4528984ba1fde09f81ad0fed1666a0983430fce1ee4020401f803e1662416c01f10593ffe00f8ffea4f7007cbe25279803e5f7a93bc01f2c6549ce00f962e83b7007c0ed5267803e562a927c01f2b95493600f973ca48f007cb86523f803e5932910c01f28c10a0e00f8282a163007c8585219803e4bda376c01f0dd9485e00f9216a42b007cad35211803e577a8aec01f22b9481e00f95c0a40b007c9275029803e40a28f5c01f271546b600f91ac82cb007c0b2416f803e05ba8f4c01f2845476600f92aaa2b7007c8ad51d3803e4d12855c01f2155474600f9214a397007c90251c7803e48628ddc01f242146c600f91ba913b007c44e5169803e45a28b9c01f22e5456600f9158a2ef007c8bb5153803e454a276c01f09d9438600f90e0a1ab007c86a4037803e00da041c01f010546761468634a2cf37341468fea813b02742445165803e5f7c6d5514f8e7e5a2a89dc15f07d65aea89bc239258a51fa434c01f25561b5495483a902a20f5c434512f8b4a514a27cc6e109f143d60288ac6a1831ce4950460ba35e182a854c0f32949080e125820281e3014407850a58e6a459252fc6d514bd18d601e9792851318d414450938b524c92839c7392575409e36f96c09fcf1b74b4e4d218dba514268cc6db1a41197632e8d188d6f014435b47c7afc61f1a4a3c5c7128d3f5e3a192b89e63012c07e4f29876a481a792c6df2fa93c8606e98129e33194cad94f0d88ee5282405c3b510153c0633795e89de716b494f4edd81da53f203ac48300e901ce375807292a70fac4a94e6789ce5aca6ffc6eb258136ae37590c09ae71baca1243658dd60d9266ac4dd19a9016e026805a9a4716ec9794d218e6a5ad268fc73925d5346632692768ff71a043fd4d178e12512a405c6e31015345636f95a28cb7195c32d4d13807e54c248bc057122d34462d490929a1f007c234826323750106075810c8023123cabb879f014a001400880409a0f03ac2958429295933e65028cf593da0ee44e443c3803e56dc1e186eb023e059c854820922ed33ce00f86592fc93396322864b0979335602c80550ad21c0c2ac4cc380b2015427293ba998301a403381de997f26d4a1b9136997b5d9c3ff974899770ee45024ca986de29ba653c1e31885326625b84af0cc10da63758368991f150496545198dd614648904c8b81ba432263ec13f026204dc2a7940c98e3113422c8dd498db023c2478c08962f) (q (ReplayFast.packedGroup 6 0x1fac163891b00264372676c6ef023e33b47588e69027a047c74c8c49188e0bec6848df10592529475f81ad026e04c4a6283f2a94b0f5c1b782ef14dd33b6a5286ef05f60ccc27894e11e2a402c67682c707ae342471e82ef14e659240d18f5701da270c9dad3b50221342609e80dd1a11539e9958a86a9c30bec7fe94d1866613c4a65c42d02255316383832b2639529617d8ffd0dde0ccc27894a527f633b63758ceb19da413c78a94ad827a06b41f9813702621c1ca0654a585f63ff419984f107ae4fec78a900b058e04f46768ceb14de0bbc0d584a8a7f74fec08954a19d0e221c774440fa74a2fcc3dc800b1082103a56ad44b0f3d2b3e5678ad4a187013401d88870f0a13c43df90c30ae552460a5956ca91730b44688c16a6e70dc49b94c598b4e16bc5c8484998b2212450b53c588a64f12a43c45307f64ca2a40c6470cae12723d8c4a32ac21ec487f547f8f0a1e4c8e2879f2aaa131c05254718dd651961a986d6a8c3013c0258e0c9f0301440278f80a00706b43fb87430e7e0fca7fed0031ffa093c120900a9ffb400c7fe82452041400e1218251049a400a806d00d0482408aa2ec24504a23deaa2ccf8504863e82a29c453010e4ca2a28c14124cd512e128962aa883583c1c987bb105e0ef24f2c371008a554c1c149cd93ca0f7c4e6529589b24a52531ca631ec550e626589f6a76336246a58d651b1a361c1ba824306825df2702c089010e38127bfce771f063e049d88f7e9c3b0a4470e4d07889a341aa1bd0c903be052c396542f899e2912a16c241049a3beaa13d75101454ec62258d06a0ab19149a14bbb8dae47dc5dd4d07894e341a671c77b0dfe1b9c82a8ce326871dc40da8772a0ab4ec482a814902fe1dec37f86e70e7a077c9ba859d032206540cb807b00f2019c06e87550c8a191c325864d0ee21dcc04f94270e52498c37387550cf21934325864529064d0c1f782f321f251c486686d5081247aaa13c06700f242dc88285370a7a10248f5838ea76316743bd86ff2761509671c84a320794dfe9bf84a50942393a82ac17f0ef61bfc373872d20aa142c9d8c6e70b3e428282ac77b0dce1bfc82a8ce30ee5489e124824d1fb5459e2298010a0ab1dec37386ff0e5a052c395926b0e7a50940ef91a3032e16740c8819500f2019c06e875525da1914323864b0c9a19e4316851f230e027c88285370a7a102497091eb28de07bca3482c31362459c91390551b9a370c9d88da2a44f389471f93b11c85415604380a30f3e564c3db905f20aa3b1c76e8f5ea2cf36e471c903d1eaa564ca6c49b19362489c8b354258ef61b9c0da923919c71914671475f84e21d7a99ad3352ce5494e26d92532e3d508e1dc826d0cea5ea41cb5413a546469c0e083eea80b2cbc43c8af8a7fb45648a553f7a602449c922475d84da1d729f5c68327d54fc63759688a7d709b41dc9440a7ab0fec41d883f27aa10aa9f1c2a103d208329e8c6570c9e12f2283c5070b4213bc203819b080212729e1c4a32ac21ec4215535d812a026c17a51b3a36650c2991c05703de3a5c119830d0c52020a97ed5090dae13749cd47a588960fec2519513085621343d242df83ce0b7c02b846721f25a348ac9536a5df10fc94584e10a39084629380eb04214bb60a58572a48f1cd4b4b5235a1d209649ae51d98d3e5ce27fbc69f23b128b60169234945728ac5164e9783de08da533d21b1d2e110a531c5d91e81298653185a90b5a2982531ca670b4a298a7a5cf4b0a39290e0e581cf019e1732516ca2d14853fcea3192469e8f037c0414ef79dee38947a38ff3077e3fda974ceb31d1239cc74d89591cd549ce2b89417026549c623b8697097948de3ab849f0b5e174c723523580560cc243ac8750bb948c618d86f72ce5488602b825901054766067925487370c8c1cd51a58dc251120f5c1eb04251a0634386850d022a4a6e5d1bd15b318344ad4acf8b5216b45674ad595b2169456a4add8dc21b9456e49bb9b9626ec14582911b6926ee4dd8d9ea28f17340d98ce48bdf1b842f74dc98dfa49c25e5c2910bd6293a599c7032e7528e69918a31899e132c5994a259eaa1a847b24a1f851a372214ac2952e91286e50d8a250b4a287a50dc5ad0b52286a42dc64d0c8a216a516ca2d07be28e2515ca2b1461224e5e588929d6b3ec42f58faa9d5b142cb234e97806600d41984c598b5e16a45084bed89de50525f0c08100fa15ca449cbc7112528f675f8341209d189e2f584570c4d28c651e83d9146128ae1ee83db14552f7631986a90af52ed636f83b72ed52eb6194820e962312149394b0da22e590257fc40b011d2af62e09220954b1b9c3bd9230953f1bfcb0d4a6d80ee0e3a532c617262d270658d84cf1609242e75a8ead06de3a5a441d4690c221834393851c8d4b1a941194869882e15bc28e475f8d0e223a352c25704b21caa31dc4d92ec21754206888325f912d625a88e68c6f1bfc8d397810e550f862478d608677097c1328368866b1b6c916432187c20cec19a832109aa2bec59883231a322e6219dc3210b3a0cec5d245358ce650b491b433b864225fc19d83210daa166c2c891d917222d7491b886f117e281c0af8bcd24c25c9455c43e18b3a0c845d24335866a0cee26e8321170d0cd6190859d174a0c842cd8591172216949198b5c864313742cd859117c2) (ReplayFast.packedGroup 6 0x4396007811f06c6166c2ce906183ea1854a3b4ffb8342053c0bb81bb2c750a860078723054139c61049176989302ac8f54b17a85e0bf498a84c914ed004e39080128543067c0078721001e004e08f836325861b542cd859d0d9e097c36992db08ce46cca9b862d05420acc33086950ef9003e17d811f09e2004c830800f144a439435083331bc23b4407681110f721e84a6c8b17051a3fec1aa9066801f1a84007801320c2047c19984f121ca16742cd81970e4a1df49d48e7102261ee43d094411892221c1239477899e3afe5ad971d16a92bfe37592db15fe1b5a624cc491e360a3c6ba4e719abe3aec7388ec9162e0a3c3d1882f077a17541c98ebea75316743be873f0dfe0e2c392814927522c3496d8131026a07740d7931d12b5510622c84cd1bb6559c7b053a9829251da98ec05908be020a872c195001d41860bf800e9d9b13444438301285d3afe766876d1d7d003e0079061023e1a847688fc505f62894199976ea0c3003c08f84f103121a841998de103163b4408987b90f42133ca6290669feb3a5c86390ca886b1cfc09a87672819003e00787250025003e00982fb023e0ccc2788435001e3fd41aa818b288228927fac6a11bc23b4408987b924261e841478fbd899e02a2007d31d086a004c08f833309e23ef40d083551fea1a840078e869feb0ccc27886a129a2044c3dc87a10bb6376c7b093a91fe93ef6009859d0efa4c7421a811f0316418488086a10dd60ccc2788e871f7a52840078053012a43941a690c703ce45dc8675061866613c435094d102261ee43d084cf0bb641846ed94c5851e02a2a20c6a11bc23b44b0787b90f424ea47fd531d8d42004c21a859d078e3f1408f833309e2380476843c7827e047c3be873f078e06841a586ff161a04d498e8aff23792c3637588b915fe50321e3c13f1d320f1c07f84dd2aba04c496d81bb2b3e2c3221ac2fb023e0ccc0c484351f8a2894350976f1da110d635081890026047c37584f10b3a166c0cf877d0e7e10d409f94c509ba1c1c96d840b011e503409885c90c1a590221ac33329c2044c3d991c51c023e9c8808f3f2942091c87283011eea510487484351f61538674394d18bb63b22a62c59d027e04d419588b90816023c8ce54ad837e5d3a9fdc05727f546763be870d0e7e47da6fec04b1bf939766a38e5b233a3972007cf751dd23654123828d001e221aa52d63b01a950ee52782fd14fd3f0622b90c29f7b3ba47d38e191b2a0a3c04394268a4b3f047de8ee90a4a4e5a9fdd1eb006e079c86551658f4e02f2765c17728d645dc8b24ec793460efc4438bf31dc10efe7398e6b1d963b1c1df8df2a72356f4056917680271a84009518f8bd21b4c1078368a1bb1cfc82cd5250269413e2f5828d149d28de0288a36a0171cbc2788bff1b263c0ea92893c9b2735946c98457110d3a6607f81349be30bac87442c98dd635cc96186c91279004e00982c91f4213c408f8eb1085b0ccc70042c985920934009811f066613c46f8842d1d0d37c612697ce886b0b0c17589c31c310b26126833309e2532c00984350dde047c1998e691d0e3c0c6f88e99031639c47ab8ebf023e0b2462386eb07e6402c76484ff229e4b2a805c5d71d9a1db47684f57a31e53ca781c11f049a0ccc1a88e91031639c40cf8d5f27521e7c40d83889be3047c21a8369079e43e2164c1c3059237c221ac013023e0ccc27884351f423ac4700d549022510d6009811f066613c412684351c023c0c7ab8e991d0e25647384f03849a047c19984f103123c0c7abd3fb277e0dd43da95471f093c0e026824d1d32357c1ba803909a253aa700c435049a4b0c3648d73023e1bac19984f10e5e15c42858569026a3c0c7348f27009e044c676c7b512c92b460ec8ee8927b1cbc2b8856902690b2616488ee900f1dc40e0817707de025404dc09b05e510d6009824d023e0d8c19984f121d210d421682c3023e0ccc7438807031233b473882eb11de37c2403cebb058609346af828f07ed10d6961811f06c609346b9833309e2532c88f86c9218e183c36a811f1cd24edc96d83838b361832009c0130706065c08f8eb100ae13c4961836320961b2488f90c7086a06543078f151b820a3ca138085010e02248f58e3d1eae10e45684383832e201c009811f06c63804278811f21d20b0c0ca82eb127a4efc3dd881f049a0e0a49ec24d1d76357c6f8828f12793806126811f066613c40bf8ced085b10b49df4ced9d7e39c407990dc900f004c6768197100d31266ba94d91dbd201e27886eb023e1bbc624833302261ee4403803b049a0d8c21a90e91e360b0c1758e01009644649c881951ae931266238c49295a39a2676c24d0026534408f8e691d7e34246f882cd086a0f3c0c98d5f11a20a3487c8e90886b04f402b8d7306c604c409a8253218e43a40ee943b086a020a009cced0026402c278811f1d624efc3d991c506660bec7fe94c5209e529482c86ef07de0b0c1f984f1023e3ac49df87b9100e1d9c0cb86eb209653840ef814b0e5d53860708303051e3702a52c1a703623d5ca9a8e3c90330224a13401389e233b400993bf0f76207c17d8ffd07070ccc1c44013823e3a6467682fb1ffa0ccca528ebf06ea0ccc1c188190fd61efc377811f024a004c07982251ce20b0c0d383eea94b0dd4a528382a98b0de49a454a59032)))) (q (q (ReplayFast.packedGroup 6 0x3c393871104ca0a8417d811f0dd6201c28e86d50642432c34e87731e424392403c0c302fe06540cb859b19e2003c39385910e220e3413282a105f6047c2788aa308ce14149f791b31b56432c06686cf100e33540ed88d70c1a1562403c3290dd604d4403902d247650dc2e7806700ea45cc9b2480788ce201ca18860d1b7a1942403d097100e174425d8650900f425c0ee90bf0ca25b2c97240c399e2003c2c887110542167408f80c30daa13842718a2b0b36201c1e790cb041232cc76381a12012059c1e1920700da498a804c4dd1d9a53148bb815d0b9e5c1a763ccf101861b5408f8807079e432c00782a10b3a28ac2cd8cb321d21c440c493912b6e3b34a624cb383ea1c448168b158c2a2c545024bbb9b2e3a24a138eea962b5c744ff48078b3628ac0078cf10e220a844038b15078a49ca58ac59d100e487406186d5001e185408f8a59a19607d4b8e943a900f030c2cd8a2b19e2138c1c684dd026a1b5400785910e220994150859d05f6047c816923b0b9e201c1aa819f0316484427084dd2b1201d424f86d10d9a1c9c27892630cfa01b4224917704f6326477b82471d8d201e34e877323e2432c87c880703424db48724a2b8642030a328c5cd11264022061ccf1001e1c9c388838d0dd6166c96d8aa301861cfc5dd832b0ca21834b2085590b9204c2328c00f19e21c44375872725b62a8c08f859b01861cfc5dd83291b56119c13282a105f619447668883a5de1e36a95862c8ca31c44375872725b62a8c08f859b0e7e2eec1a5835b1b5616441c6859d205a1a7491d85cf0ca2068415b867d2bed1946551865104e602c490489188ca319f49b6809107fa0ffc25e40c3801e33c4388872725b62a8c6d58467023e166c2c882650542167417d8cb3018633543288883034205443c682b724c6372ca18820926065a042e9478d87e20bec8d9921d159a26c4333868314563ecc83785d70f1a2932441ccf1071a003c132872725b6119c041840b0b3a1854058921d162a50ea328ccf1071a003c132872725b6119c0618cd501060a843888aa319660bec375865104e602c415b82bd0c924bf2328c0c3054233c400787110e4e4b6c551859d1966102c08f859b04ca185417d91b321964e9c678838d001e099439392db08ce3354041859d0e222a8c6d5840b0b3618549b680ab23d60ff41ff958514b25e6458a8b9915e64fac59440c3854233c400787110e4e4b6c5518cb31b56119c375811f0b360e3417d80c307e24c548fb82b706b6082487492630ca2220a8fbd2db08ce1644132811f09e20624058804712324354b5885d11436402683e8ecf1e664204226821099670bec08f833306aa0d2c0cf818b23ee313460b8cb318f2583c044933681871c4439392db154636ac233811f0b3616441c6826505f64dac9319431201200cc0618082a6d7102c2ce861505f646cc9b593a79362295458a8a4ea6d7047c233833309e24db431684670d321834a9b84bd0b9a224c7e18e011d9d48469518bf109be137436386d52bfa40b48bb80750b9d34c6908840899e334c427f8cf0a1cb1a7487c93a705e533c6872819719e14d96b5f91eaa64347cc36d93649cbb19449704cf1a1ca0f3c69886ef0542003c08f833309e233c43878e5d0b3649ce58b8ecd8d365d2c9904e5d959a0fc4995905127423b02678d0e5001e34c423482a105f6047c19984f11cba15c49008cf129da1b4c939936b247616442cd819f0316173c83b9221079e0ccc766536b823e0a8490084f1066639742c89440a0ef031c0734ecd93920c0497484d11d9a133c3f78d769cbb43941e7800f1a6211a437782a1023e0ccc27885910b36067c0c5857124021c3ca7094ed205a0cac09a8a431cba0964a16936b134641dc9744e5d85f618b48048e5ca9db11a419d93c90c5953866268e0119354b96b3d936b2b090246972809100ce47aaa68d0090c5933c662693a119e123a647c82fd11d151062e88a1b20ae4e84767542d8b9a224c7998ecd1d9d41864499060a7430934a65507780761344766942d23223baa061c0b10342039c04a80c302ed418683b907d1caa377c1fd9452a0131a64b0c4f4b8996291a72ed60b010536f636486992c3210e481497389ae3291c2638a449a630a84007811f0dd61cb47a586c90b360da4961833b079e46ca150c00f0e46003c39082a092e74e848bb42a1a1ca0a8400783d10b364182150d0e507a20f3c0078615023e0ccc1b486d525b6102c6de811f06d21b4c36a859b21ca0f3c1e8800f0766164496d93151a6219f4a20873f0d3a119ca9b86610c1a096411e807d032e0cac36482a10c2a0bec19984f1101e534417487791ae204c4268897302261ee43dd9119103e01440278389201125ce72e94e1009a25cc146881f07123a326b8c1c528ee134414694e11d9a044c6b894eba1ea1ee2a70ce5d2a72352aa68c6d50da61bac177876d07da5be429a5315a85e133c98a4d31a1ca047c1b486d5001e4b6c233840b0316166c36986c928821cfc1e783d105420ccc278869d0c1a106ca9b862d0cfa184c1fc86610be60b9c6984dbd949e2c54b68453593ea28144fd853513f934c630a8d3114b3293c58a84cf14b134c6180947709a200f41468d3102261ee43dd9119103e01441c48dbc9a6335246ac93c31a6153164a284c71295510687283d10ef9) (q (ReplayFast.packedGroup 6 0xf861e78e2f029a32cc1f0833302261ee43d087130e4a0a1c4b6861b982e30541ad43e186660f3c717814d19661c9c08987b90f421ed401d8725050e0f846f094f720f10f8622d89a30f1e0dac3108da30a363fc21e0c11f05920f3c717850b00ba1c9c392814d050e1bac19984f1031202c4152913524ce432c9af82c30d924a4474b856f00de32cc02483c11da23a4c30d8e9a878341fc08987b30f721ed48e283c11cae270c7b243c186d633dc7e6405d8a160b241e782870b361674007811f066613c437792c306c61b24105805d0c2a11a4390862d24060f041f08eab02261ee43d08fbd1b710f863908469079e062405888832442020c86b893917e256ec8188f55072640d21e0c1f5050e0a9465983c11d8a0f8475f43c182261ee43d083c112db53dc05180871c950f0608987bb105e4b946e6971d0781201e70d8d97010e2eea216d00b2825017602e82c9079e047c1b1820b25861b246b9850b001e1bac19984f10ade15c449e842d031202c4441808312da012402b8ffd100e3aa47518d851cbd354601f9538900f044ca6587b901fa407a02ec2c9079e047c1b192c30d921b3c6b9850b050e166c2ce86eb066613c4152880721ba044c3dc87a11f7a044c3da8f5d1b860174a654807927a07d427888071c0235448fb8eb11d5e116c28d8621002147de01c8f4708a6123c00882511d7d3d1e7618e6508b60944a9c4cb380a63d1a403c4f121da3cac0898cb30f721e84a7b8fb71dce47dc7ce42c985921c9c1648725100e142c2cd800f023e0ccc27892fd26073aac08987b910821e846dc8c19a08e40ec22d848f183255a297eceab03124db451280ed02221ecc8e28a251c72132c9b042c9900e0b243908cc8a10f3d546dc93c720753326007811f066613c47558e011f310b26403850b001e047c164842d89e233242168f319d52353c74e90871d4534be02b808299933e3c87691030022362a164c8070a16166c007811f0666067c0c4936d12da0b24755976f14490b2608f800f0a16201c0cf81890b364db44b686ef0b3a0ccc278877d0592594c7008cf91d3d25b67c78f891cf23e2c8818f391c1e3b7479887b8900f4bf439392fd0e4a201cb94811f12da57346648d610e26047c3928c4d0a1613fc3759337069a3af47688ec517963a4a664c725023e0ccc278803b02261ee43da930319921c4c28584ff023e4daa664c6cf219643e46978cc926e7116c67b536b8dd64cdc3d991c50e4a0c44161834d2e6a4d967258e431cae2f2c71253038e261c9460b850b09fe047c3759303266f432cbd786d6a6070d344d18dd31bc2368c12580fca5fb201c08f896d25862eb65d68362a5cb044c3dc88411ba6114c2678414a4e7365c6bf8e1aa01740b434e95f69ebb370c6e98de104a2259279bc4cb099e4e226a8cd511aae351c6af8e5d84a2361601f84572a7135fe0898d7b8f661ee48e287a11cba4e4a659cd951b1a0944805496d900e5734b9483110b3616442ce811f031632cc392818b0586142c08f8d7f0e4a062c285896c99675734b9483110586142c65987211af635fe7398d611be63b144e19399278d35ee39082c312db0ccc27881130f661ee48e287a112d935e66bd8d631afe35e40f1891a92db25b44e18e4b278e35124b6cd851c1225b47ae4cb3ab9a5ca4842850b09e2463c79b8cb321bb3acc7688ec51ac2421e1288fb588ae0042659c3b319653cae8768e7b1a963a1c7958e809e6f5734b94831105860ccc2788f3702261ecc3dc91c50f42132c05f8e4b1a8a4f1c7044f37a31e0eccae6908519671df42b490dd24e512ae255941e900f047c375826304c2201c3648cb30e5539fe26787ee996716742cd850b04c619f408f880706561b4c36486cf1c5e062c1d9819f04aa098411e806b0622164419984f10efa32cc2b4960124e60b84a839029210e3cdc73f97cf1aa23abc26880109e6f380479b4f3b86f207f273fce7f1cda39ec72c80f326e53cde7da8f8117e63b4e7698f37253e3cea939c77d0a6b594c29a42998296039418a91b123460a6434e805729a658ea7a9c77d0dfe593a6d8d4cb2042296478342119a9e36cc6b582111b613d0e7a18f531dae537c7a852118f42482626780a4a1bf437ca9983ee870b0dd41c2507f88b6113483f4da59a9e36e46b58da50e4a4a7c6d451f784a2221a82acec7022540266be8d3b1a9e36c4076808b276a5472795c25100213b3671c93891b7138be12d826106c5389e0898ec71c4e37e494f8e2e9d8f1ecc3dc91c50f42555472ec4c9199936f6375838b0e5d34f66db8a591ad534ce69c8d3d253e34ca678c4cf0996282266acee11c0655847954cb38dd624f261ecf971dca296622d8886924703ac22d8c3c9107014c06d8082900f096c130836881873a5474e8ea1018632a2388c92313ed1926b838ecd0b9d0a861b8934881873a541678de6801f047c37582fb001e0a8467882650e221c9c0618807079e166c0ca817f056e56dc1a682090c9243a451584e109c613741908ecd110601b403d91e920aa50da515d2db15fe119c3068e5c8c9305fc0ca8273057a191432386490c96482436b91770642027c790956a900f030c678800f0e4e167430a811f0dd6065c403921d1456147436a8a5894570a8467880c3032a065c2cd800f04ca0bec8d989b1285d201e061819719e2) (ReplayFast.packedGroup 6 0x149402995cd012a39c2292c11f1ab6384c05f893d06aa06842ce877d0e7e1c3402e8aff0a0a1c8c130859b0b2213c42928d371a960c4418a820900ce45dc4b9815d0d361c426a5c11f0342137427184e10da21df439f86eb24a21a746ea8d4b05f2245c3bc93fb12e605742e78cf9093e3adc6f48d53091e4e226a5c69d0e7e0fb432d968d0bb638ba69bd1011a9637947438e81010e20fe247956900221e7c310883f0829149608f8d5b1c2602fc49e8355034216743be873f0e1a017457f82610b36149418883150412019c8bb897302ba1a6c6784525823e356c70980bf127a0d540d0859d0efa1cfc386805d15fe138c1c684dd026a1414270872304c2166c375833309e20b0c928869d0a4a044c3d991c51a6e01644b9831700f6486c9b392ef0462444c9fd849f1ea6021406085db19f2390269bcdd50d3a507c7fa82f90eda0fb425d8cf08a4b375434e82c309ba138c270873f066613c488081130f661ee48e287a10a4a01644b9831700f634da4b9c6d1054e08244b94d378dd64d9c97793fb093e02140608d372ad23852292c69d0666507c7fa946105f20f843b685249bab09ec139820e8a4b14941228e0d1efe3b8a49ec11f1ab6384c2ce877d0e7e02fc386805d15fe138c1c684dd026a1414270872304c2166c375833309e2432c9af83cf03160c4418b95cd0cfa0b0c03d80671c1637546f7893d1d020fec7414dd59bea044c6ea87b90f42176c70c824b20ea3d849e38dda9bab37540894e0ba4364d9c97782312e6e474a6fad1010226382c44383e1009637d2709c19f2a5e432a6adc0bf0b3a1c343be826100ba166c2c8811f0daa0cac1a58327069a4b6c6ad81a11c26573447994ad00421de2709c59d017e01742cd82610efa1c8c36a92db1ab60f1c1a5811f069a384c6f78e209c5f33e475c4e21926a440473a8d4b1cfa37947438e590522021c12595952755384e05f82610e4601741a68329066613c471082331c02384a710c59b017e09842ce877d0e46017436a92db1ab60d341a5811f066613c4161860d283e3fd470981131c42176c7178e19047e4052710c113007637563dc85db21ea39346bd8dd49c3336746bd8e209c17382c1258d951af63862705cd871af6382a717c24b048a3f2a709d1011ece51841f04d5b8da61cfcb949135015a0a74156869d0cc20ffca9b806d23d502fe375811f017e166c0cb92c30daa017496d86d30d921b3c1b18d731c5e03942ce83150c1a356c3964ddd8da61b3c029950720525c226adc77d0e5e1a7423382df25c134ce34d964f2bed0f8601d94c6817f017437583e1017e4b0c3f7c6c90e5902fe02e83e1023e384c19984f1079e062c18880bf2b9a5254170823d04c61fbc7448eb31d363d5c76047ef9a66133c26885db0fde3772699c03b1f0e3d04880804f10c502fe05f8e891ab637ca05fc31105860ccc278927302261ecc8e284cb0bb602fc72943e180ba166c2ce811f0dd61df439f86ff0e5e0f849618d7306c61b4c36a92db08ce0b7c8e7860d25e10f8602e86eb0b3a1df437f872f04c60f3c18895cd0316047c70983e11a6512a639f83ed095134ce1618d331bdf37bc6adcf370bb6356a6f7c5db1bdd34ce6f28e6d1a96022cb9a87a9238248221f0c05d0dd616743be86ff0e5e098c1e783110d3a0b0c56f90852b9a1cfc08f8e1309e234cc9f283e1161a389e39f84a90b9204d21f0c333022638043d987bf07c235ec6b28d8d008a3642699c05d0dd616743be86ff0e5e098c1e7831105862b7c84295cd03161cfc08f8e13066613c416d876d07da12a408987b30f7247143d08d330bb617642658dd92aaa3942699ced3099e270cab38d329c27067ca9783629c2310e4a954db18dd6033408381f517e936a66408e791f2e0d6c8718c3c9b4b39e47bc8f97048a30f26d1c095037a05da6c2c245110d336e7448eeb1f0e3cec7d94c199c0235846f98ec11d360b3c4684c0d854e19f25ddd0ed28c2186c3c7493d9a963a04a298de48c375174a2c43e19c2637d40228e108593337c66d86d6853336a46a78db71b5e35ac1288fc080bb0a6439382c905321c9402e817f032a142c007811f066613c47558db9144a03b408887b90f42210460c42c9853201740ca81970a1613fc2c8811f05910f061c98a388593052c39280e51c5e0c5c18a82c3050e468c93384f10ad215bc3898cb3205a0b2430d88d1185630b41ad42c984e657fc15f9585228e418214cc05d02fe06540cb850b001e047c14c82c92062408c81d8eab1b723d5476e848f18190b2614c805d032e4b0c19486c91ae605fc0ca850b001e047c375833309e21c842b7893d05922eec1438f3102260f043dc87a107c25364a7b8f4e87c30f848624bbb841e0d8a1f0cdb704a234f21e0c14b0106014c02b8e271b490b263908363066608f41298da505923aa47da8ea285930ccc6d8429980ba065c96186c9023e03947178315053211a4a688d0e8533167402e8197023e0d8c96186c91c5e0a64375872a8533039418b877d0ade0a6202ec50b001e047c19984f100ba1c9439383c1260613c408f800f05920174393872507823aac19981130f6a00ec05883e1208e146e9b9900487c305342b790e087830b2408f83c10a1601743938725050e13fc278856f0e260f846b08c4d0a36312c1ad451b9da23b1474985eb0a35))) (q (ReplayFast.packedGroup 6 0x39c205808f0a0a01742c8859d023e1bac3be86ff0e7e1b5c6d5832b065202fc0d08139055a1c8c2338259060e182491a92211ff6053c066860326b903363b6950b01990ab637f961f1b7a0e3498e941f1fe904e605f840b011e1414375859d0efa1cfc37f86d70652024400a805d0b36003c08f82ad05de04e4391846706c650c412f83fd0f1904e600a800f0b3a16442cd805d0a0a024405f82ad05de047c0d0840b011e1bac3be873f0dfe1b5c1948dab01ce587c6de838d078e0d6c98e82b70ab204e47a9966f02ba57c43b482850cfa198209cc73f0816023c33e8d330b9e04e2156c11f0efa1db43b582ad0e460d8c12f8d36855b047c205808f0dd61cfc37f86d709e2587c1e381f31b51026e1f7809b02ed02fe205808f0a0a1bac2ce877d0e7e1bfc36b8329002a0244007805d023e0ccc278818b0696587c05f83070c1240240888f370bb638d214ecd8b1af6383a05fc11f001e005405f840b011e14142ce877d0dd61cfc37f86d706960bbc06184f10666166c048818b0c1a044c3da87d5201207640884139aa1a33c205fc40b011e1414375859d0efa1cfc37f86d700ba0d2cb0f846706520cac00a809101ce047c3b680bf04b20c1c91086092a16053c066ca5f027102fe2ce877d0ed61db42cd840b011e1414375873f0dfe1b5c02e834b2c3e062c1958dab002a047c05f80cd00fa34da0f9c5db0bb240fa088ce7920aa383a066cdcb026902fe3b5876d2ca60fbc179865f097e33c2048c189033e102c047850500ba167408f86eb0efa1cfc37f86d71b56004c1c5838d0e460334048941f02223fd405f40918b3a01740cf877d0dfe004c1c6840b011e1414375873f0dae0cac0c480910396389c0e840918816023c28286eb0b3a1df439f86ff0dae017400a819f00260e2c1c680cd06b6166c04840cd80b20332048c40b011e1bac39f86d70e221cfc205808f0d3612f467283ff279a0242088c38d07160cac3b683ef039a0154b56895b019b4c741fe8c48817f102c047859d0efa1bfc02e8015033e004c391838d0b360bbc34e876d09520fb4179973b0cbe53bcac28cf080271bac009872e813b17643f04015817e098402e811f013a05fc072814926ea5d4c18a801500a632cc0d580c905ba56f48bb92db082e00dc8f58108802b02fc130809d2ea6039418a827305860a1c9ba817f2b6e06540cb805d0b36167408f86eb066613c40f9851d11721b3436a86c709c2137419090cb205a1a74b2883ed054e08249d480cd0e46245c8bb8e0b010a112414e82ad11a2028c3cf87b714724ca400a81111bc637a41c98dea855b28e415680bb0f561edc0898d491aa60e4c6aa42ad9a6a34fc1c98d40853b28e414e88d11bf6509c6f6429d9b02371c1c98dce83e702fc130809d2ea6039418a827305860a1c9ba8149032a065c02e859b0b22167408f840b0a0a4c7404780cd053a07cc8ca8029286107ce375897303e50a76130975301ca0c5413982c3050e1c0c37f87011fea0a7444985cd1caa23446ef429da6ea56bc9bb84ba83e7522c36b40cd823e1df4391869d283e0fb47fa82f8813b02fc130805d0b36164408f852503e6014c06f95cd062a0f3c16e82e12b7a4bec14e81a1012a45dc96d826101be0c5417282dd1a6e1834205808f2b9a56f402982e105b21bac27880cd054e1ca4361968d07fe0274a9b91731932033c22480ff0eee155450d8ecf1e6640646c29082819b56f4029809522ee13c486580cd2bfe1b2456c94ad0ee6156425c88930fc2336a14ec2dd00a6166c2c8811f1c260ab49c88ddd25b507ce14e8525017e098402e859b0b22167408f86eb077e106c0f98311062a4f3c1e780672f86432c0d09263181a082438086a514561b3419083c3085907ce20d83bf053a149405f826100ba166c2c8859d023e1bac19984f10586235c328851d0d8e1b4426e832110e240b4b8391c30b9e0b6c16b81f306aa303480581a083e7047c86581f3079e062c18b807500ce45da328c6eb0a0a2a8c423441b8a4a017408f86eb127a19449e7859b0d9e0c4420d8033050e0a7408f80bf0a4a0174375833309e22b648748729100e1bfcadd8c188ca30a7408f80bf0d9e0d540d085250ca203fc56cc13f120a04d2328c29d023e02fc367835503421494130805d0b221bac27889050e521bfc3808ff5212e1944ac2869f0976197cc0f85d08d9f0efc29280bf00ba166c2c8811f0dd6432c1e786cf127b147436387288d9f098418b807b210a1b3c48281350066106a367c261062e01ec18886eb0d9d235e6268c171afe30b2367c4f1120a1ca437f8701212e1944a9b9584877f0a7429280bf04c201742cd8591023e13c436786c90da61b541a58329069a4b6c0d0893d071a352c1df88d71d3206ec56c4d4b862208cc0108d36877f0d341a58261071a0efc01093231a6d0efe364832b064e0efc18b80670c1a1b5436485590ca240a4ac24d3788ce183497043bfa05a05dc0179430853b149405f826100ba166c2c8811f066613c40c4952f01c65ca489a8e13050e02b414e82ad0d9e1b2436986d525b625cc2338047071a4c749108559077e127caf886510d3a19821dfcef7077e044c3d987b9238a1efc3f38cd526b203ac80b9503202525ce364893d8dd61ca2292c0bf04c201742ce811f0efa1c3439f8d5b15fe384c49e83550342) (q (ReplayFast.packedGroup 6 0x3662102ce3d1d8e37020a7d05304963f7a048c24904a202446d090551c45005e9af84f1029e005c2298205002235b2102c453002208120a7d35f001e13c40a78453002208146a38d671aea0d042f5890f07c1081602688870f2201946af8d4d10e620e42f58623082625ec2f983f9088635620a7c4d109e2053c7328d6f1de20d0473f414f910e4fcc6ab4015801e1cfc27f850b06b6143c2cd84f1033e0624071833b002a08f460591352a760cc200ac0e306764d7c00a801708a654e47308efb1db2013c5f940179d5e414c52c8f12802b038c19d960126be1cfc00a8453002e32cc046936d06160344a5a944d14ce54e48c8811380a2013c77f401788a654e409c91190fb22b4400b8e5b17e63b5200bc5eb002e044a09cc04f009637da089d1190f221ee43f4956f029e081200ac0e30676134400a936d050e044c7328efd1de2329c76d4113a1860f0c75b833d027100569af8f47110e00546fd804b07c1004e27890ed0026044c1df8fa104963daa089d0ed29423cac6c988870781004e0cf818901c6004c19d81131cb239d473e8e6d1cee39ec0798375067a0b041c2433181061b5caf7802706610f0e7e489591e890f060088ee6877f09241288f7486b7535c12d968f24510d2e75a8f6e8677015c12a808285cb4cf46c342ad9aca36341c28d8882270844089429da1da116c22694ef1f75084649d833f06823db2089c03b09e2044c3da8887294233dc77141f383e63ac41258e8c83e709241288e90829f0cf47314139a796536a066cf1504963bb2048c24904a20e040fe8ef480373f8419f8fe8802b0cfc1a08eee802708f4697861a801f024400d8d0900ba004c00a800f0199004e048801b0b3a34243be80910036005402e859d001e047c19984f100260f1c09c859103160cea009c05d01221cfc37f8b0d0036014c06d808d00260e341c58083026a13740a7401380ba1bfc0cf8012812313c4199800f002a047c04881f302fe06547558db91eaa044c3dc87a105c907ce048801519910246c0c801b002a01742cd859d001e047c37f8091032e06540bf81f31d4e353c74f8e6f08b202241088c8b1e42590c7a983c11d41084606e8053023e1bac96183630e5e1b5412f92db08ce46548d9943103b65044143802f07f20ff42f980a301a63a943cf849f107610aa0f9c59d023e024400d80dd032a1bfc00a805d001e0ccc27881130f7207cc6458f2103663d4cb9d963b10120354a668085242208420f9c4f10666003c00a805d022606540cb86ff0b36047c37592c306c61cbc36a825f25b646cca18828707fa08443dc87a11f79024600a800f00ba006c39f86ff0122164408f833309e20ab408987b50faa0a740c5833b07161c8c6d881f3037e06f44048ff503b236920f9c053012a047c27886ff02ee3b2c8f392510eda43a40f98da48677047c04a86ff0e7e014c37586ef258635cc1b1872f0daa0ca48f594ad02ee097c96d814f07fa58ec3c6429d89e20ccc007801500ba047c00d809102730ab408987b90f4204e414e82e5899e559a156cea70bb639e214ecf510bb63ce209cc1391b150246029859b023e067c06d808d26da02441c6838b0106053c27084e327f64e420a7c11f0dd62bfc43491ea8123047c37592c306c6053c39786d50416465496d401b8122006c0ca8015001e047c19984f11d5638e482a8db88123006c0cb805d023e1bacc0c809100aa04f49d492c31ae60d8c36486d502621cbc96d81dd04be4652108cc710421024637f873f003605fc0ca8197002a01742cd800f023e13c414e8723012230dc7538d4f1bce3aa422c8039010e012c41f8ea30a0a0d6c745824b28fd0246278800f002a006c0ca859d0b3601740cb817f053a1c8c1c5833302261ecc3dc91c50f420ab424f809103ea0d345fa919d067655549b08d7c81231e847a193611a760244a6c42ad89e20ccc007801502261ee43d0801b0dfe1cfc0bf8195055a1414172833b9a76381c9e38e3285cb14142788333001e005402e81130f7221043d991c5003606540bf8ec71b6634f46db8d7d1b5e1164310936109921052156c4f1001e005400d819502fe065c02e8aff055a0d3469d8df91c0e024440c42ad87160e3400d811f02fe065400a805d0b36003c19984f125b633c40ee931d20aa402214ec11f0dfe1bac19984f10e5e4b0c1b186d50652097c96d8467286246cc1fe82870c5a4024a95869505864c1c468876d1c6a175471b41118f4e5552048ce1d1c61006e02e800f002a0334375805d023e024428e832109ba138436a88b9001e00542cd8591066613c4088872307160e3409a82ad2196006c0d082e527f643a488f935d05861db40f98e79053a044a172cda5206e0b946a78ea31d2a3aa4122801085cb044c3dc85db1c6a41048008db3048a313a00dd0cb026a0ccc0c4965305ca4fec86380ab0036507c2198cf085cb36940f985cf093e0b942ed8ea685cb044c3d985db238a38d49b08f50855b1674088805d012222e4375811f0a3a13741c681350642166c2c883b3031614d209cc5db099e3a9c7a88c0f1b650446375805d023e024428e83210daa005400792c306d20f3c0cf90f90dd6147436a86c70e5e0cec1b4833309e2439409c80c31c02044209cc76d03e604460888d8a8123003c00a805d0122033682180bf8bb63e62048c0150122) (ReplayFast.packedGroup 6 0x42fc11e8bd32bde0bd4115827f22ee036c01b8117193230648e6979897a713c411d85e903de0a0436b850317ae32646248c5b17a634eeaba8f0897af32646248c5b03fa2f4e8e684cb17a6185c5eb4c498d42134462441fd9e1207f474f401580222b64116876d0ed2172c0a587211546338c605856f03ba1ba43b281b30352003c19d8311062e0be4af7806b04b608ac32686590cbe09fc8bb8015022e003c2788d2f193234d669a8d37a39a4dba69acfc71216005c788904906f2401a697c4cb15d5339626584cf15f9302e2b781b3035207740a5800f07aa0a04672827d18160bd2672c23b0622003c1098cd784ce076c664c4cb12952a8e008814b045a170c2e587690eda0774b1f856f1992065c0ca8aa285670acc9674cc983664c1c1398c0b8676534a551c00f0b3a2a8c60582b69547167400782fb0b362a8a116c0110e4215a42b7870b19c658ec66b8cc92a1a51340d8852517e258040ed822d19ca003c5f8869b097e47d48b983d519e64c540014cf3a39a2f3a672c0110ad215bc385950d0362149439096012c7643a434d8ce503264f3425f4ce58022065c15b4cdb8c96585a664c0110e16338c3748ad9193e58ec0078cdb07d6332266dc7790caa57443bc864f2c76077439f800f09fe05fc36b81d5145a035266bc70b2c760044671856f0ad21c840ee814b06760c44b008cd72a1a06c42924cd7ac7e58ec0078cc98b361f8264fc197002132662658aa89917199c3328b9698e32cac30b8b2898bb29dc17e8a4698b73f64817833d204131264788e91110e3bd261ec08100da49340d8950c9833000c586c6a116192b6656c80110ad24d3256cc721002206bc0d6873f0dd21c2c9f2864f1e0500463928010858300ec8c8401180222b64647800f00222b642a08c190dd2050439095270eca1db488a95970ef60b04b0081c50b96170c0078213212244541778c0b83ea166c340897314722f3c1db8c0a98331c84287801115b21d943b4876d0ef6323c37485410282015439f800f038a172c2e18acb026a507c080940d0c8e1964679859b1576067c1ea82bb05f6066417c8aa2981b2c5c551ca3912e61a0455183b7179d302e55186a128ed08461088e751cf60cf473e4c0383b244449d24bf59cf2316c7c44b0d91e23fa256cc0110e162b645864aa38cd225cc5448a3104e22f3c55188bd10fe1a8cb6990a50c2e5a0c5c54bcf899e2d6a586d3e5028215a4374873f15ff193ca074ad98ef615a437480110282003c3b584350cae0d9c2cd84b9026e0fb4568c3eb0fc31f845444abb97fa25ca551c6df2f3d297e028804f009638a2151c2a30621296601d803f0072355a209d229277a104a515cfa51ede36445e58faa92f701446fe497389962aea4a0c23d04723ff249ecf9d1f363e847b58bcb1b1924ee221975e87830f0c1e0446788ce36ba491c04f009a3b8a487c5d900b6464246bc03b007a00e46a648b9805e57e2439c9cb05fa2722438d60128f2433a434c4bb08c2149241fc08f056e300c6678cd71796327a40cca7516b62ba458f891f154d1f863f084c915d62dac5548c5d1641201e3508fb08fd3440c61e83c68fc329d45ad8ae9163e317455347a788ee12f23c6c44d12811dde1b883791ef51bbe1b890a88d9f538c2e594b48d87022c8b24651849a09047bd46238212454a06dc5e723c5023606d808d294a4e12271c4e3203d12a62548ee48c0703f49e58f708bd73e247728f79179e39e209cc04d027115560f780368a4b1a6c25f84bb08fe110a089c04d0225138634e9254885b473490e441b8596049a095c12b03b10cc639f8767073a1b5a14cc2fb0d420f1c1c28ee91eea3cfc7d8837126f5004e350841a8023003c39087250026142c14c83c30662004421643c3849e091c12683c280231c84008845309c11416914803503ce4d9a270c50509e2552c27040118a4a354400885358d4235d2292c46727e614163508f2689c3143c27044e38d42414a270c6a11d85119e3508dd0885b142c39090ed0e421c94198850b0532004c2158467085912a63508ee888cf440c008c4f1002110b63508d9488571a847db42998a1e142c00987250e42003c27882991d3a407c7839021277e115c02687b9110e0dac2018fce8533004c198850b001e1c8439283c10ade15c427883ff053210ac79843c188060f02215c88700223c2a20dd4a1089a3eea198c19b0661105e0f58213082717a436b4403a22a3ff21ffc45308b640e21e0c24904a23f62198c50b00261c2c39287210dd2003c2788331077e0f043508f1520a6013407584530f2a091c1e1cffd222a3f821e0c73f09e23c1c80f83c119960134075845309fe1e5436b823d27790cc61e1833107fe09343508ec31cd200fc229953887ff3aa472f8e5d1d450cc6278819f066213441ff824d2996221c19f8f1a87ff40bc19f8e00878713c488190ed07860f1e73c86a11d0d0f0ea5086a118790f067838fcf2042013449143bf9d3a1a8475843859f121a847d043318d42116c128888706623c221adc24d06630cfca6540178492005a160c73f09fe0d6a102c403087d0336516817681232acc30b8ab0802f0d04a6540158e7e1b5c8c297450cc1004e2b8870b0e4a15bc2b487210dd21cfc00784f10a1e13fc285835b0026005400b823d03e632cc04880cd277e08141258e1f1d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6842d081610b12544458c8bbb28f652fca8b82b705860bac20983331ffa296440184d106062f4a401c04f009a001477c88031ad10c0e3c9879f100a176426780a9060636d25e9c3c70952013462a4bbb8006053c03a87250e161dec2c581a10b4205843884b198006591a2c5d0b717c205a49f292ed0296077c0d38c3d07da0c4c18a85a10562163436a90f70fc1141e16d8314895712ecbaf94bf056105a634e8315053d01d60a780030eda1da485b8be10e4a1dec25586470cb2195cbde8503063e245c18a849d1ae6454c2d0816900ea170c38844ab80061dec38b8765029e1cfc255894d0a264434586867b0b2a127428394652bfd12ae001877b0e2e1c943908be1216e1da43b2876d029e2a8c2d0867b17a606842c5849d0cbe0ac4aff84ab08ee0c5458c8bba8b1716845e995270cf61cfc5f090b70926162c9ee914b0cc21b5c18a8d33056e4a2ca0f90f3277a3ff4089833317be2fe6268820497bf24d41e384a9053a31525e9c67b17c242dca4892ed0296127494381df0cbe0ac4aff81b3062a2eee86382f8954716142e19563034125ee0a59556829f1c840cf814f12f6081c00197bd0cae1b443239687237d25ee0ce8003029e081cbde86570c8e25ec24e85a10b86323a4bdc00317c21db40a786c50c9e1b4432c86bd050e1cfca4f83cf2396104c48b91db0bca179cbad94a30e4a5ef4a64818b011e00fc36886d30212454c042879322321e7c3e280a317f23024602804517f51f8e34a941f2c022024aa28cd1097d186e026897a88cf3ff40898792885700fc01c8466880f1a7439f867b21b657da1ffc23326cd053e0c5814e85cb4a1ca0f9601087e00d4119414f833e053a14dc477090216820a7c73f0c36053c3b5865500062f8414d8645216e1a7418a82bb0d3650043b482e50747073c38842e58296077c1e781d5187248a214dc0030d3a1da43b5877b292211942b98141039e0f3c1e489ed13c6272c4ea8a052c923452102c80f2321080e0e7943883df27b44e589d52b5628120a7c0030e2e1c2c0a7877903fa1c841d18be10e4a42dc143873f040a122c33d849d08f611dc23c9545079e065c0ce840703de296466d920b062a0b0c16d83ff053607643e987d5238a1fac8e087e3107a02a46bc82031386090c69c429b8f1a044c3c98785118a1eac3f58d79138617646a1420580061c5c385814f0ef207f41d18be10ef642dc39f83cf129a08140cb85a105ca0aac14d8315214e581c67843ff94b24ec45dd8e05291d0b96001877b032e16842ba872514b20f3c390828707820b941ff86a109a2464402680071aea4e1c76f43ff87fe10ac02680071ad64e1c76b442b899e17644628db485cb0f1c8768a59070a12a402680eb0c061e4c3dc879f021a2fd417294f70855161e9dc80a2840b0f3c5f0873f040a2a8c2c38406829f0e8c58680030cf61dec5e9819d032e0f3c24585a30e422f8438b870b0e4a0a1c39f849d08ee12ac2e790eb080e336c0a7861b828241620a7d65319d2044c30d8bdf029e269e4d38c0a829f32640ec83810faa053c8e087e3107a53dc1014c0b95da2bac5788fe715f12f7e0898a5917af1e348c842039b7636641018dc08c3743b49d8861b1189101e55192290062101a5e9c47b09392c36001877b0b422b662e185bf0e210f0e155912487830f041e18fcf04964082255d28709552a8e9f884128747000c385871708ca1cfcb23857300d2107401a840100664ff41e780da87430e8c369864f2c620e849f243a38e7e1b5c19883a32bba4f9249dc5e7127528f62f385e51277195c49d490b84b632ca478d49327a1221e30b8af490e34b7c37e8b808f4b133c5ab42afaa4e0abc8dd45258c8e196415f45038c8e196415e44358d423e2a158c64b25990a7e32296a0845b3ec43bb8ee8845711842224205853e0ac20fec141086907be3b5873f2ca60fb406a82792445045e0479821183632443d28bfe802b1cfcb00941f040a43ea008c2632b99000e3928569193e005456c801102961cfc00784f10e4208b4374856f19c6077c8d18079022e58042cd850f09fe05fc9e481ef03fa33cc438800307861a84268822b1d7507f6af78232822f00440a5801503be038406e806700f2468c671870b0ade1ba41168721193e2b6439f800f09e2166c28784ff0a1605fc8e3928f022e14943b6928f022e1a6c44395ef03fa133c28141fda62a34ec0fe488799e6495439f823914ce1e3444381ea822f25cc20b95ef162e045c19d4503954e2f3c280c3bb1489105e4b98a31082e2c3419d4417a39a0ed452a433b9fa2406c1a08e9e803723c400d8e90845b00440a58c9f002a1cfc007850d09fe065418f870b03be468c36b8079277a0ada0f5c4cf15d1077651e8fee802b2b64008814b0e7e003c0ee822d0eda1d942e585c90e4200549438bf12c02507c0ed833b087e1ba4671822f080a036cb1f81970b3625cc6728b171a76045e5e783bb285d00560088ad9045a06a40d9876d0eca1da42e585c90e422a8c374856f19c6302c00a84450e7e003c08b946f05de34bc0f5946f09e2105c28185010f1a221c8e6921d150a2e5c5978bdf173a09c43fd48879ffa483c48586a10457221c78d41eb83d60eaa08bc01115b208b40d481b30eda1d943b485cb02961c8455186e90ade338c605801503ba1cfc0078cd700ae) (ReplayFast.packedGroup 6 0x7f4006870b0ef21a7403a822d082e59bc392880904562f8432986450e420c5c24e84650b2a053c45c841c83e73ff40f9414f8ef2062c404869d0472044c7fe865522120ea49478bf9029d105e329864502f60b9ea48849c837306e4a88422d8e22000c0fe877b042305842d04203834e558a0fec075000642dc5f083170ef61c5c38587250e42003410882030ed608b417381fd28a217a42f297bd29865324bd68237041e52047fe8523033e2fdc88c8bfd29b50b9e03a8003001a1c84392870b0ef6080c3b5822d05ce0234b29943885cf01d4001800d0e421c94385877b0422080c3b5822d05ce50e21d1c64d18c10c4e1e283ee85cf42dc5f083170e7e0734189963b05ce0b9423e8097045608e40d083d506660e8c52c81131ffa2f5c0f943a3af7a4b5a173d4a5039908b685b8be1062e558c1898197086a006a101c21100061c2c00693e5045a080c04681d12871080e0018211001a4f94116940108ca15cc0a08202845b52440ca9400842301d400190b70ef61c2c3928721001a08443b5822d05ce06849b680b70056141438842e780061c9403a800d0e421c2c38b877b04221dac11685a10b160e8c1ea915d2c621b440fe8333216e2f8420b8cf1062e58ec1734417aca633c21d1c21107d61c42116d0b717c20c5cab18197062608b2108c0030e4200343bd85a10b16493c03a90b717c20c5c392873f045a065c1ea8211074508b621a8215082d00360068185001a000c3928be100ea08b40c58434845b003403a80030e421c943bd822d216e2f8418b801b842a32641ea833b0d42006a061c669018518662c285a0845b05acb2e400d80061dec38b87250e421d943b680750e7e186400681470a2615cc94381dd129a443409a90b70a2607740a3857308922f8493383170b46066c0c8819d0b2a200c1b28e9702263ff421589a7232212a411687771455200e8868353041e138e36b803509dd0eb617895db103107760cd9480801b01d40018be10e7e00340ee821182821c948c7905883bb01d400190b717c20c5c3b687690e421c943bd8619075a00340a0857308ca112410a935f078207740cf8c9904224644265894883bb050439f948120b1003630c85950b9e01d4001876d0eca1da439087250ef60eb45f0965303ba00341dfc19f086907ce49a8802801b42dc5f083170666122c1738b1903b21f548e087b5175a0da419488052516001c0f995790082583c00680a51ac5001e0ec87d710361f641c483bf09c655e400380fc900b507c11b8804975b2f846ea95da96330f1c881893509520e145e989e5271d0b9e06a82e5157600b411b880f2206200a0eec3ad216e2f842c583170e7e07740d080af09321b3c14e8495042a0b9c9af83c12c0208ac3c681130533464414c41dd862e0f541c88281041a1d5c64c829903b21f4c4188abb05860f8c0ee86a11d4240748948fd295770b9411c822b02260a867fe8bf88533440c14c82a0900b044c7fe880485430f1c254838517ea0a847c643ada16e2f8418b858b0b46157c0eb949125da558c0d781b3250e16540ca8197075a2aec17a90d918c12aee21a821504722aea586c47d013d2aee6458c0b193234d419d921d233e563219dcd370675299e2658b4c8c471c5c97c9279129918660018a668b1f132c4f34505aa9e0732255d22105d6039a117d41f2c0208bc17580e724cd10d65d690f6880f10d47d343ad875645a42c783ac8127196430c407580ea02d4049429d8da61b443114181a3d643da0a7cffd078e0a74108803b17a5024e03a814f00061cfc3858717216e2f842c58505028e06040c68b0d15761dac203814724ce1c5c38584b90976192c32b809308fe52fc4a6910d254e00da203c08d080e03dc2554abb83021cfc9f2950d0c9e0234886840694cf1dec38885c30b41206674b83648cd30cec1a1833f1f9d1416001858b216e2f843bd87170e161c943908075029e1cfc0568a670bca4a1c34a941f2c022c344048507157610e4334810727f600dc2828231279a545c25f46698cd21cfc2d0828328f612041758303099e206255dc00317c21c845339601161a2024a0f9545006a542c3884a6780ea062458680750006162c3bd87170e161c940a7873f032a16841418b190ed62aec240830317ca299cbaf4abb800601d438b8b0d029e1c94385819516322f840468abb039a1c4255dc141026a07f40188d7324522aea58cc70b00ea543404681d10e211e965fe94a88b1701b403485728957594c38844078e2204d40e64303a1ee0d8c36982b280eb053c001873f0e161c5c18181470a2615cc03680750cf6127432b95ff08fa11e44a6910d041200da03ac303028e000c85b80750e162f8420383152c76053c0b493e524ce12ac3884407829e01d400190b717c205a49f28303028e499c2558721283e1dec15b81f52da651dc30b87a48607000c03a814f216e2f840b493e50e2e1c2c39283030b16068458c83152302592cb1d8c9d080d2c660a7800300ea42dc5f0816927ca0c0c2c581a10b2a19ec38b870b0e4a1c8439f88670a060ac48bf827904ea07f4083849d2bee542c23294ef1ffa15cc03480370802036c1998113100b203c5fc8803853a2f4a2c5c67b17c242dca48814b03be12741f6831505610c0e0018075029e42dc5f0816927ca1dec38b870b0e4a1c84143873f0b16)) (q (ReplayFast.packedGroup 6 0x338c2d043bf81be01ba1d6cfa31e8257b47c390d3194e3a220f9c1f304050ea675586a11da10ab632386591846526c15d429981ce12ac870872a8407133c4fa41f380ba080c0f983eb0b3a0f52102ca89146225cc3438b17114e477c89c41f38406000cba586ff205a15c42b786e90e7e1dcc32782050532014c0d981c5010601bc11e84ff0a161b5c00191a7045613c48a0811303e61c9c58b8bf90bd507ce512878d162e07ca14cc0030dfe1dcc32785710dd21cfc0cb809a840b1bfc00191a700ba01e437493b323f5080e37f8003205a5d2cb1f83d303fb01743f041f397e63aaa0c1c4cf14cd034e31580828137503c0e540759f8a3e62009d2810135003626f97688007000c0698013028e003403a81f301f2060c09081fd028e1a6c2b98be5090208120fec6eb216e1a6c2df876d0eca15cc2c58be1250e118418b81fd295a196c25e41fd8dd61a6c88482030cb907ce001877b0026051c006869b03fa07ca102c1470d361cfc38587170ae6162c5f2865708fe120c88692b123d64da20fec003216e1dec06980132b8a051c006869b00ea1cfc2df876d0eca144c39081df0ae6162c5f0872508924a1c23083170e2e16840cd819d03ba10ac1d1862325620eb411c8ffd0226464467c84068027034c1028013001a1a6c03a873f00061dec85b81f30e4201fc385871727ca0f5c0fe82ad012a49b417596011276041c0bb858907520a620fed2ff03fa49b48fa42ada8f6196c25f42998e7e1b5c867893a840b000c85b877b0026034c006869b00ea1cfc390870b0e2e4f941eb81f300fe081414c847723ea12e415682eb2c02486c1d4c31901850ab6009800d0d3601d406980030ef61c8485b870b27ca07cc03f820507dd0a661eb869b0e7e1684a3d84812ed25d7c36a840524364d9c17589f9140a27244e586dd0e8d08165f0869b230607f423b91f509720344017802d07fd07f634d873f0b4228f4a3d867d1165030e4fc8a0513925a644f64013801a000c38b8075216e2f8418b877b0e42162c06980130eca1db42df869b0e7e18640c480c309660254936941f040605dc08397bd2901030e00680030ef6004c30c847703161c5c03a90b717c20c5c06987250e42162c3b2876d0b7e1a6c39f88f1097a041c23080c3117205dc9b3802d26ba08ca0a7ccf9029d030e39f810702ce44f46ff946b041a00dc11984050dae0c640fe88730185080e39f8fff02c609f417882371d2e138a0fec9dd13b6277c4ec89d301eb177c36d92af0e724b42009c0d3259601d400680d30b7e1db4001877b0e421c9485b956317c20c5c2d08013077e08541014013801a034c00190b72ac606841d9807517c20c5c3bd87210e7e1a6c2df876d0e4a07f425985a30abe004ca0f831711aa076407a84d10fae52ec2334013a2060814009422d9f2e3ce46c5944b0f3e559a102c9fb116e28120fec5a108ee2f842d1855f11e212f421181fd034212541df93e3040724fc1e088d909a20a620fec3b3029d03d61d989f9139227ec50289fd14021b7426c93f70cd6507445b86f91176347c42c831901ea13ec998957906660f520a7c9f9139227ec50289fd09b24fdc45b88af10ba14bc29886fd2151004e00987e881a7000c3bd80d3001a172c7a981bd02c247d42d040d380ea00340a780030b961a6c101936d08ee2f9406981470ae5034e00685cb00ea053c00180d30e7e1a6c101936d08ee12e40fe81cf07d61d9c5f280cf0196014c14e84950e420a140f6803526cd07f60a081fd0269080e06985cb0e7e073428284bb03fb0d9ca92414f801a172c34d80030ef6053c0a381f38ae60a6c5f241b988ee16820a7c0030ef600347a983ed07d61c5c3858075216e2f8418b87250e42162c0a785cb0d3606841ea81b908ee12e45f281fd28a207ca0fec73f06d25c0c90d41f3839a032c23b84b907aa0ccc8f594f507fa07cc7fe80068373162c2d09747090213ac8ae84b917ca0da48749366829f003400180d38b964bb485b870b1879026e8748368801b026ca39809b030a026c0cd814f00062f842c590b70136051c04192870892499c28987170ef61c94385872100ea0c5c006873f037207f40ef80d701a60bac015808502420ccc101871083fb0c5c04184490e7e58ec0d880d5047200ac0428ffd0226048419981fd0407122c0ee8595100606740898ffd08562fe40898ffd127a12a43018467103a1e7c05282ac83fb16842ba8b17040a12a479c8f9110aa3e520dcc14f0ed6000c5f0858b216e026c0a38083250e144c38b87250e1601d418b800d0e7e06e438881dd0b2a0e8c958880324ba06741b283ef1d2e0bca0dcc1910399053e00190b70136144c385800d0ef21a740a7819b2801053e0a780d7032259ba0a7c1d50e21026e0fe814f0372062400190b703fa053c3b5822d0e2e1c2c390807517c20c5c006873f082e48f42ca82030cb622e43f1809b1d2e527c36b810709dd026e1f782f301361964083420380ea000c5f090b7062e1c8438587250ef607f40a78203082e062c1d483e915750ea62038cf907d20b9411c83a8882f000c39290b703fa053c101807517c20c5c3858721001a58ec172823904563ff4089818b17f20ea61e3840703e60cfc1c2414f845a07f4001870b216e2f842c5800d0ef21914329814f0282020c232966a829f07f40c48003216e) (q (ReplayFast.packedGroup 6 0x4c00182e88747199c36f912e8543004c0c483a30026549c0df85cb000607048d3822b0c361bfc3b9902d07025004232850b0ae62f840a6933300ea08e415043a38026062437f8003002607043b986450b860e8c1ffc5a1075b1b9c0c587548747004c37f800303821dcc32785cb205a1cfc374872b09fe1b5ca84815f0316017401083fe8703004c1c0801300061bfc374805d12f601e48fd4381a16e25ea174c58523850b967d18eeb06ea3e1a142d1a709c108168028f0f253e408a0a7c1ed046504e63e987d5238a47049b095671a8902de4e589ed140a34544ea409b88f64b1a00dc1d90f3a559a009c0b70b2a000c3828be1216e02dc04d80b5062e081437f801b0d3a1dcc00991f10b461cfc2af85cf02720ba424a4139816a167c0a7409b800602dc382859f0dfe006c34e8773002647c485b8be109161cfc2ca85cf01361c9c0a6857324ce0e3c23281fb0666520417082eb281628942988cf92ace02243cf87b72c1e0ea40a2896b1fd6403c4d893ac8137004c05b8705216e16542e780030b3e1bfc00d869d0ee64b2c8f88be10916168c39f855f02720814a05814f09660bac08997d90135053e0fd8423029d07ee23b958482731cfc1af83172816436c2e7401b80261c1485b8be1016e122c001831500361c9c0a68a250ae6499c224846502721b3c05a8873207a5094823903b1c7255849ea87aa8273289424585310b2a559c2e7879f093e11dc24e867b10e640f482393d52075006e38290b717c2004c05b800300361b3c05a97792ac60c5424f88731f323d543618e38803702dc2ca8003016e1c142cf8be1216e0c5410280132ac61bfc245873f0b9e470c34d801b09660344459802f005a00ac33d84ef2bb204e40a395e10ae61bac234872a8273081439f81a106260f541ce8233282a044c04dc531144a41fc385401b88ee127c85b8be1062a122c25e8ecd10e619ec24e879721161caa009c7050dfe000c81680130d9e42dc5f080b70e7e0c5410281950036053438f809b0ede0fac0cd813883e319a48234139816a02bc0cf8495050a07c40f490cc81371bfc39f809a8037000c05b87050b3e004c05a86ff205a1b3c0ca85c30b96168c00d876f038e0fac05a80af216e2f8418a8003040a1cfc09c8495050a00d401881f117d904e685b8be1062a1bfc001872b05ca1bac115823907aa186c7fe842c80371bfc001902d216e2f8418a87730396191432981410ae611a4232926b0e565e2437585192672006a009c003016e1c1437f902d0b86172c85b8be10916168c18a83a3070207240098727029a1c7c8fd8a250a6215cc199956708ca1e7c3db960f075206744b5853126ca132c9c440138b4602dc38285cb0b860e040e481c70dfe000c81690b717c20c542458013028e15cc9338449250e11a430d8239144a3ff41ae85308027170c05b87050b96167c2d183a307020fac0e481c70ede1bfc001902d216e2f8418a87e30b161cfc0d083d50dd61cac30a846908f2124c009843f21fa00d409c960914b20eb420b921d2876132c268971d148e07ec8c840138026184a249d28b27364a048e3447980061bfc375872b08d210765f0862c8703167c0018be10dfe40b485b83150fc6469c3b9822b2802144c23285730282053411c811325d2269c315863701d60e047c343a3816e1c142e5800317c21bfc81690b7062a1f8c20e876f038e072423c81a107460f3c8fc44798cf6144c0ce82b109390e8e33d8287216e2f8418a86ff0916000c0d0849307465e2415d847921d2551478c81132d3e1fa220bc417200919467dc8d971f323d0432893c4892719ec143800317c242dc18a82050dfe122c39f846509264a2c330861b04ea4e2ca34862d0fd10e064d3957917f20e0480647e99ffa14c483f88c4883b1f8c37f902d216e1dcca0084650ae605040e580d5005e10723f1c6ff292250049a147778d7a1b4c36891c68ecf1a6c8f8916d06211d9633d82bc8e173ff41ae47058b3602da216cbf91f5210b486846a59e6a1a847874669a00a17dc81e44078ca61914203463786f20dd4828462b9e463c141b78f16880f142c96441fd8dce4c7a0f9c7cd02b102de10186ff03fa07cc001873f2e96170c8168be1216e0c5410280b7028e144c2b984690b421b9c935931f221a4fb420340b783fa170c001974b17c242dc37f902d062a0ff40f981a10b421b9c7568755263e191405b802f005a5514352820f2fb2101eb698b17080d07f6101850f03e607f40d085710dfe143402e80030b3a5d2c81686cf000640b456880030e7e072c57f877283fb080c37f81f300061674ba581b5205a4ce40fe462394622a244b98d15179d180e07191350bd701ac03745319b721a846f04505a34e1c148678613073a0baca24947883e706740f944e3954e2d5458f96a51489137e126919088cf283c2648a0a88571cfc25790de83e707cc1014407af0e411a102c5e52d3e308a0f9c1f30dfe000c8168be1216e0c540f98be100065d2c2e186ff205a08140e485a125e60f4437383d30c6e0ffe1bf8a3112e65b4c58b8f29285d08161ff81f317c2000cba585c30dfe40b41d9840707d616840cf83d10dce0f4c8fd872721422c5c1eb8205082f013c52c8db92076408c7aa82432789101e5f080030dfe072c0a0857308d216841e886e723f50ffe0f985c307fb) (ReplayFast.packedGroup 6 0x4f9c766440383b20fdc3e9824d238a370cb9a8e3e880340d4787837120450ffe78793971d550ff688a82ba8783195c32784be86a3100c1e0426784ce0d4401143a998b20ea21d6d66905fa5cd21d4d6e716d90e9e0459324827304e40ec43819c364e246cb433ba7ae4112156c2ad19b65e32185ce552712377a174c69f2d4e5612173cf3d1f3e3a147b98ca71f050ab666d82bb0caa12e214cc5e70bca195c327975c8423191432682f082ef3ce43508f3e81b30c341858082819b0a2c1478d86816f43a411d832906c90256241842e805b00ec88e401380b254a421c85548007000c009912d0026000c0168147012a02dc91d80cd24760842066c6ff028e145406c40b78006004c0668095005a48e4327873f033a143c32a864524760c4415f80b72a1e4fb205bd23924764f3c37f819d030a195495180b7239e1caa066c013000648e432a8645247600b40a39473012a0c449e78185033a066c0c882bf1216073204ac02d0006004c91c81470a1e033404a84690ae503360cd85132801025601681850006004c91c864f0e7e1bfc287819d03360a7c32281070ca60254a8793ed136235c204ac1770e5501766c58f691f1e3e2c5e58f96805b000c00992a3012a00b4a9f92cb038621a2016c003002600b404a86ff2472193c06686e90dce0ab4951822b0abe017418880b5296a0a6202ec00300260254156802d296a4a8c115814100ba04d4018823b14be1bfc91c864f019a1c7c374873f282e0ea403a8ffd007615cc2249190855b4f7c9654299a6fe0a645a641699f0e3e8c6538f7681b315bc30140958006004c896802d0dfe0234951822b012a0362083c6e70ea90366896937f13ed02de36083af2e0d02560018013005a1bfc896808d00ba06240e6405d832a00b600980030e7e1bfc91c86550c9e00b402e86eb016e0254b838dab064e0ebc08380d9280210040b584ee81b3004c00192390dfe193c016805d016e0254b838655064e0ebc0a8923b225a03648f381f51b564a8c115858902d10a665b58b6516be4adc5b04169a6fe119c5048a111e02284a04ac095029a004c0019239005a05a4ab6940082d3000c04a872700ba004c91d816906220ccc14c807507525dbc51292390c8a00b40b083fe8533004c001802d00ba025491d816906221c9c9738333034e14c41d48a25053215d41fe429981da022410ac15925a61f3a0b4c013000648e402e80b7012a0e2c01690b702d10816234825f0c59033639f8141281d02de02e8197079e000c009923b06220ccc04a8727031601d4512976f0751025600186ff00ba1bac3958469005a004c951841c80bb01740168003002648e4a008465012a48ec10240958026000c91c86550c8a02dc15e805d154a44b4016940108ca48ec0668be10ae6053410a8094819b017400980032472195432280b7057a4b9c01694010532119491d92a307d62f842b98239029a21cc06640b78006004c91c802d00ba500405b90b7225a48ec06a802f2bcd02de0168299031602da14cc141026a00ccaf340b78006004c951912d00ba48e4232802d05324b9c1eb923b039a167c5f08573029a02dc1e4858f047221cc90f42998ca619141734211a79e15ca102d3330ae503368188eab20460cfc102405d80ba004c00192390c8a0eb402e802d0422000c00980cc80bb000c009802d00ba1b9c91c865302ef1afc2c685a080bb00b45f091f90006004c0168be125461bfcb4f872a805b166c02e8013000600b4066d12d19e100b62ce801300064b9c1f5912d24761f82009c013030a00b204acc99067648748e691ee805b004c0c480130b0a1bfc04a871b00261cfc23480cd0ae651f40838be1053205442d180030b9e470c34d82e903162a9415695f702ee198c33d802d210a083c23c42ad88d20ab431642e985321bfc00191c307ae025438d801308d203342b9947d17c21c9c30a818b0b424c7ca08843507020ab637f871b0e7e041c8f883a5282a0a86adf84ee819b166c39f8013012a0a84174805d07ae1c6c30a86ff0006161406688f31b46041c1568380819b1cfc00986ff012a0a6415082e90b0a13fc38d85cf00ba23c408380cd28290e0626784e285d30e9427f941529123ffa150c41705331bfc04a8013000607043b991a708d20a64a00850b08390a6600180130382469c04a8469083a025400980030382469c23491cf0006004c37f81c10ee619140af86550b96469c81685c300ba16740c582bd18190256009818905421bfc009952702a2168c001873f085a122c04d82e90ede0a642c58be1216e062c55285850b9e0e9c45c83810d7a1bac38f847b012a23cc9aa80d105d610ac298940b092e08547fe81130f1a26c4462447b8dd642dc5f084bd08c2422c9b3849d0a0e4454331867b08f10e9e55281510e7e47c47ff83a722da1d9c9368661097a198c933814d086a085423cc9b114922954b4a8a4c885b0a6485b8479154611e414c90b717c210b43b782a10dfe004c001873f0b9e16843738755244a0e04325814d23e2499c93684bc87031cac32d814d24ce12f44798da31846041a14cc0130b0a000c21682a10702004c2e784ff053223c44798c2285331ba437f873f020e1b5c1d2829888f3062c00942998dfe1ba42b891990ede173c6d1865b117205dc25e802d26ce5d6c8898299282510b615084178dfe)))) (q (q (ReplayFast.packedGroup 6 0x62c0ce819f085a0f5c09c87170efa1c94390873f0ed61db4b2b96392ca65494151831100aa14ec2a28287079e0f0c8a7941f22b251e40f0840305ce0ffc5b58989116a42bc64c8b21262629da201ca5f0d02235c2658b6b0cce26242ec88bd10fe1a8c201938901522b5471d44039b7e35746c18c431b3d04e60028197033e062c216819d0916147c09c85410a7a016c3d9879b05ca017c143831107ce0f542658333080635849c48df288074e5cb078ee080bf02a422684cb1ac235dc02f8d448273065c0c5819f091607342a2937f070204e453143ff894a128470b43fd89ca5a1a1d6c66723150e76383877485af0b5c171866083ab59f40ea43018d7601ba002c0050c8e1b4432b949706021d443be8569066216ecb434331af121682180c0051846062c002947d08d25f0c910864f2fb61c9c0ce819f19de331c6588c7718965f346534005832e0012166c3411fb508460978210855b392416382cd1c59039e8118f0f1d56279481a40c3889a4f0a03ac59b0405016e8e287bf19aa049c45080f31ce5008e6018eaa800b067c0024007a6566044a7340058316001c02d812f033a14ec002871b0e4e1c842b4870300ea030c6cb8023091e50cc7dc40c380ea001c02d85450a8200142b684690186039c156825f1fe6060a156c183019e0ab498a40e7800a1c8402d854127a5030e03a805b0a8a06742a08055000a1c9c390856d0ad211a407392210106297c11e825f2866235c266841701860c0417f8402818729644d181d923221f548e082e50896392c0618dd2862711348c840758916001c02d812f033a14ec002871b0e4e1c84381807500473d047cc8e891f46365c64d808901da0934ab386d70f3e1e6c40d87cb07121c540ab83331eee0e440114075800a016c2a0807485cb3d7cab38dd684234fc4011407589161c842ec807480b7062c02d40c38fa61f548e291c10759016e00380050e4215a402d80c30b8e060a061c183039a073c917909d019e4bcc1f8405b891600140cf819d0e42147c17281d90fa61f543df91c100b639ac0618d6080b7228477095671aed001e101848b000a1c6c3908469033e062c2ca80070c5a016c2a0862b254a0ff202dc005000e11a4316819f0b2a062c0ce848b0e4215b42b487030a3e0b9402d82110a7a039c938808317e2174a172ce891b2e3d041988eea842311a42b68053010618b42ca859f033e067438d87270e4215a4381861500b614dc29e82110ba6469c34a92e10a0a12ac18942118766147c8b7847720ee044c1ff88730cf6127420589ff0c062812089d0f9079e445202dc48b086a500452c92a500b5001e0028569033e01e400385410a8a044c390871b0c5616540c5848b07f9044e25d84770972500434f92432a45001e0028721033e09640c5872704be067428f8211000e044a108ce891f463bac7bb82e506824d22089c00504b2084429e8113047a2fe2108c0050e42067c12c818b0e4e067412f893f0ad21c0c21a821112461942108c0050e42067c2b48703086a50048c3851f033a1c9c12f83ff04b224fc2ca848b0e36016c23b84b92f1214e433d86d710e608441ce83f287fb21241c2cfc300eb377c00d8f6280b7461c02d88492089016e26885d900b60e146ef4007982e31e4626800718c900160cb800480bf228421487c4800b001402f8074870b07648c887d506026012133c92f0b41017e002805f0a82176419d405f8316001402f422d83b2030e3e987d50f7e47049ce812680bf01d428f8a250d4a03cc20d40079142133c2154005832e1c5c39287510ada15a42b5819d033e062cc0d80c32c72001c097853b0a8a453ca0f91411282099c46185a10916001449a83851f0208b435088071f0a0b1c6544005901e2fe402f800484cf01541f581c301ce099c0414007833a1c942b6856b000e440c1e384a909a2430a003c7250186606c2e49639000e507c4a0880f17f2017c4874007833a067c0c580c3303617242b487510ad6073c11785a109160fac2e4851f03b21f4c3ea87bf2382001c1ea828701520ff42ec8db487fb1a8429a88a11abd001e38b8539229e172439285690e060ccc1948435000e08f4a858ffc845f172438184e5045e1572198c42b114108be1f585c922a222ac2aa864b0cbe58041fe83d483df03cc09340c3b0361cfc38b856d0e065bd4c0d87510ad20ecc06185bb0b8a124a061d81b0ea215a438183b30186157427285a1092611dcbaf40c3b0360ecc3a88717033e062c32d8539229e0cc418c83d70ada15a42b583b313da28144fc80c30c7e199c3a683cf03de22ec4ea822f140222ac4f186fb218227f232dc56911865574249400583b246443ea8051009e00148e080a51b4d19361d984928c6f279c2d789ea899b13348c8462b8e0e1cfcb7b461b836249ea05bd2c5016d180e33693208b1f19ac747458b80964fd21e0c8f10781024e32780928b13097c8d945559a4649da298c053105914662e1895288ff11fc73345158d0e580a283c5c72f4d138e01d886289c31c2491f44958cf648521ffcfdb07fe24c4811449393f227dc50289fd09b2266a23dc53f0a8e073223cc5c9230d119e2e384bb0a8a073221cc7072c8910ae8da9566883b1c0c20e872b273610aa21ad5e72b62139c2ae442d839615040e8442bab62157220ec7030d7e422c2ae4417a08a) (q (ReplayFast.packedGroup 6 0x11f639d93ba88f70a347b6446794920ee459142d9871a0b6222bc24b0c4d10d613a8036883b093c88c4417955e0eec52643ff87ce48621fec341051a28d21fac5a909b24cd21dfd07d210617dc80c42a9811e115c2258d1a845f023c6088c4518e605a62478c0e80b705a42cb805a84232ddc5ca840d16b1016e11781690ea2016c32784790b3e0aa20b4c1690722016c00283bf0ab60ffc3be82111a510efe02d856b0ad2334c32b864706610c2e2c28cc282d3016c0b480050cae0ff4108c5b9037316540ea4169800a280c2b4805b000a0ecc18580250efa2e840b485c72dca34a209cd1a1119d017e02980590975016e02d83cd045e016c0dc805f07920fd202fc05b079206e43be805b04220f9c2b687030ad6057cae486c100be04e2108c311037104e609c842c80b708441df86e7268a1dec39f81b90e060f4c2cf831107ea016c91d43bf845e06e410883f5000a0f3c1df83b3061715a41858b7687eb58e418842118ad200145bb83f50b2e105c10883f5000a0f445c68ab50dca106ea228af6882f0014596440387b62bda1fac569000a2ddc1d9800517421b741088b2d2ed62bda108c005174506e610883cd042206e42b4800507fe0fd45bb43ff8e0613942dd96610e2e0e821fac21103721c0c0028a03289a0ffc5d08b8d07ea2da21ffcb8d0b4e2da21fad1ed224e24aa1c0ca230b4e2852108c2110ad200145bb42118422165c0dc8211000a280c9a283b32c722cb45c68b6915062bdcb1e882b23c10846108822f800a280a108c569000a2ddc0dc8381042205842aa421189ca06e42e4873f0e0615ac1ea816107fa067cb2d88c319b61c5c390822f042221421dfd63915062e845968ab50b2a2d64339891f15ed0e060dc800507660c2e5a38b2d17422e3436e84d92ba658f45b4922f0e422bdc9879319064622ec96f8b9a86031d345ee874a85cf1cdc3799275232d0b965d9840d17d10b868f9866d20e622f216cc38b01050b5e3368d20855745843a588b522fa422445442679786131c5ec41b9b03606e42b4800504ce165c154c569000a2ddc0028ba30dce1c0c0028b8d2dca2d646208b9484cf099c0eacb69098e2d620dcc569000a0ecc2cf81b90b2a280c5d08b7717464c3c45a917d2112075489f82a3162645d454d42a38dba07ee26c931b1a2107565c686dd09b23444b1e86f7161106e62ca80051406167c2b4800507662e840b4847716ee00145c683b3000a15a40b485c7174606e41eb82032166033c2a281d4837316a40fd416996ee2e3426c816903722da2101cb2d07ba2a0a0fdc8af118e32fa0dcd44f261d05a62d485a717b101be2d48a22800b05a43a880048013023c20594c9192e304c9f98c62800b001400486570c8e023c20597892f6201ba0b4c00500125ec432b8647011e102cbc481690ad2062cb4285a082d31df4037c08f08161b142f286bd0ad615b409c91cf0782605cb69400980121d44002800907a61c0c373856b210a167c02f813900de080c0c584668273014c1df405b8a6e016c882406f8012167c0c1405fa10a03942f5975280b70f441e6873d0ea6165c2e9869d0ee6036c16b8a2d091100262b4818b000a016c004813900be55743be81690a7e12dc25780df03720b64029806f07920f0c61a8d0c80df0014842856b083601ba0dcc0df00a64ccc9e7831106020f0a02dc05f02d216e429e81b90316016a0dcc1fb0b41016e02f81690b7204e4aae877d0a82001429e851f06220a1c154819d0b42122c02d41698ad2062c02f8009027255743be816903720a8c34f8005213a037c02985a108ee12e42a184028547427400280df00a64f3c18880d1235a0aac241841d066106e602f909d02d20014004854505461a7c0dc84b88547037c18880d1055600bc24195e7066105a602f81692c52099a0b4c05f02725574002800905ca1df424f83110552099c245830b0bb20e0209cc0050012017c09c853d0b8a16e417382e103f615a42d041398ad2002402f800502721df43b5816923ae0b84a8a416980be002409c877d0ed647d4a3d85a08273001491782e70d3e0b84a3d96290b4100260c5805f000a0fd406780df062a095418882a9050e098c130823d0546171c1ff8f53032e073c2a2907f033a133c531800902d23a22004c1390012105a1ffc00500be0fd406783110b8e070c2b4909d05561c0c21a85a108ee5e221fac18b00be065c23340d588fa035202fc1830b36017a04cc6111001017e02f809919e10b9e18883c907e90b960a591a280bf165404c864c80b7016c3cd805f05c904e646285d91bbd026609c800505ce014c06f809905c20ffa215c4cf09962eaa1ffd6390efa00140cb818b0b4216f485385470805026600280df06220354155802f02ba026420c915106610b9e09c82e7000a065c0c585a1085a11ec27285bd07fa0f9c5ed90a7162205041ea856b01b10b9e09c800506220f241e78197031610b41eb86228273001409c83ff2c721df4173441b8d821bacbf842e7800a04e41ff80df00a60b9c20d853f080715b4201441b82720b9c002818b032e037c02981cf0a8e050420183fe882f1764767905718863fe2201c56b00de036436086eb2fc10ffe06f831101aa0aac017847d2bce5e22173c00501be070c0e482e129820354a8a826108fa1074bc441398916001417d83b3032e) (ReplayFast.packedGroup 6 0x17aa0c3c36d05e602241488586802f066c00b410d833a005e0c383050126180c56f80930c061b4c87b949b17fa0a1c0868c31125e321c00b8c7a821b24c4047803f295e0db417980ed021a1ee43da87e706aa09246174355af2a1e3a182c9310126180c36990f729362ff448f83550c7e30c4633892f06090d56a57976f06d90c1648684e284df196436983d52cb21df20c3c6bd0d8a024c39687510c7e180c047840b0cae1b443698647066215d4b18819f093a24d41b4818715be1df414385bf04060c14137880e860b52bc9ec836c830f024c047891f0406061c4979166830f023c247891f1262023ca57836d05e6103c27a8ce72a024fe438a4093830e024ca5c808f291a1c8c101819d2fba149418294b717960bca182c5251246023a179c5db1955061e0cd809282e31b1436886cb0d7a09741aa84128213023c6038ca3209e33f2049c0930c7e023c20586570c8e3254a4685850e460424bee817104c2062424e82030c32081c3bd97af0622573418b82c312d6019c043801f0ba6127c06087a92382028c6668291301105c631f948d192a161408497dd011e102c32b86590c8e062424e82bd0406253441f828f09110426047840b0cae191c4954093821209842f4809303424d5c0c386d321965f7432c83af26e205c4179813f21990bce36990cb0cb20ebc484829c8127523464a810904c21d440cf820305e60c1404941378a9a04da182c3cf11290bcebd887233006476c1308931011e00fc487878f23820b1414380938efa0c44ae6876d01250b16a7b808e840726545ff4187840e5ca2084d48d0e4618fc047840b0cb21b4c2f285e7192a254c1d781a10212061c12e894d040e02c4433877d0b42011c2dd85bf0589061e391980329665f7464a8931011e00fc32786590c8e0ae449e85970b3e1dec9b6802511aa0bcc18281c7030e080c8c897ac860b1b2c35e85d11166174a084c63f291a254c0d086590da60ebc64a864f0da217942f48109060a0fcc4a69475040e5b243be876d2ca622e40c343f38da21b4c084863f291a254c0d083052fba19641d78c950bca17a449e877b07e6072ca3a88ce92d7306c2ed8c2687e7009432786590bca17a4a3a83f305e24cac0c34953992a023c205864f0cae196436986470bca17a43a8877d06621db42e18187076251d417888b8929b17a49bc45b98b72342a4a4c08f130a268420689a89283062424e94a8927b1b4c86586590c8e0ae49b84909927224241db8976923f247cbf68247194124ee028804b184924d62f4949b079e5822498c453011d24be047840b21e11e46047803f0f22207c1c48ccb2fde45aa495c7510661248e63d8c8917fe2f2c64b491fafda332a487c04f009a314a485c69f25710a96152943c91e7605cbe68a4e919f193c32c81c92dc508ee57b85e50bd208ec4678c5691e32bac2658af691af4d1ca0148d5809e012ca3085db1c55233e57b89d113e522e64f1964913d912f691482b68137026c25e48b7a89204c2002c005000505ce0b9946e916715349e88c7c915b091451b409581960252455c05b0e590ab61569035200a0b3c71c42cda07a38e481d87b11ea9039e07382cd1d5522a6128824b1fb90e1e30497fa86e30dc41c3455989ba1562453c03b0f2521d601b91d12ec921ce252936090d304b41c7486388b2218a06ad11701aa127403d920c81ab595406a849c90c7114c22d907481a7034caf1456d8ada15ac04140d38c52034a23dcd8f08f63e2a42ac6f7215920ae103882a9093095c891484784ea474206dc0db0e5e5eec220482da37a445c4ad482b84ee19e414f82b10cc1206656b85a515a5203e4b98ac4900f01e45364805827a503a401c14d0ae520062e58f532a7d1fa60ff8671052d1f8e8cb8b9a87bb4a6c43a413987ba04e4b75470b8e162e923f0cb9b04462a0a3cecbf10d36172c39f84810cc209e413a84ed1c2242c23cbc4db0b4a347a3c6d58d17191dd6456923323110b361669022897f06bc25f476f8b821c123b5c4db09b22dba3b3ca3b07be28ba3a9c2fd14f116d65e385b50b662d8238dd4830e5112fe0d584be888700d422147178dfa23b2385ca8507be2be2382c17522b64812255c6992c410b9e2f082e684f709ec25544338d2e10cc31496208dcf04fca0746bb89ae1aea367c3db15e11aee39d831d0dca42e2170c5df05c11a9634b95e2890f11c4899971e890b121c24282ed006d1a0636f92468ce71bf419188a487970f2c9a84669a34223044c4416f8da21b14369816f2c61197e37590f70cb71b2439545eb8072093414785ea8ca3060c0ea464d93124c3c50c463f8d7a1b44652808e8c57023c20594808c4f0934127904a8c47097410646118da65ebc865446788ce2de22a1c5430c2105ce13981728bd717ac267916a8a8702742a14611813a3efa301c6bd0d8a1cba2fbd0e126cd17ae12688c484ff09fc58645b9a656281a2aec4b92b3612ea2aac71d108d150e2ea8fc2842b03b410a40fbac1a03eca33412586e2049229fc9d5140a0edc4f6441f8842107c04094e48a6b0cfcabc44b7896e3f9450f902a8a0b0cfcbb7442b9bb24ee405442678856099a266caf707b627ca25bc4b71b660a447ea44b7851e0a2c6ce44af8dba1b6c36f8ac8895708c417944a98bbe1cec18e95eb2129124e2d697b889132924527840d1489))) (q (ReplayFast.packedGroup 6 0x24c0cc890f29ae005c06b872123b6018c18f86590da60ebc047803f081653243c9879f26e204360478c07278e31aa055c10d0b3e043400f809300c6005c06b8721011e102c32b8647093a327436983690cb249e443d80ab03124dc41b38c6b187633846518cfd11520bcc164410d803e018c0b2801701ae023c205801f0126018c08691bd0b2232745fe86d306d21df40018ad715c22b6c5698819066a2b02086c0930da6018c047801f193a05c206bc093003e0d7a055c0af03120a7200fc01f002e018c39287272972066c29281dc803f024c2f480630da6035c86593570c8e023c2058657093a005c2f480d700c6024c30886c50e4a1af432387550da6432c9ab80ab021a08041868067011e102c8de8591034249e400f83ef0c9216e2100c0170e4e1c942f285e928ea024c130814d24ce0b640078d1d1379043603186470d7a005c3928755012617a436980d721964d5c055810d100502ae031801700da15bc05540d78126035c00b41dd811e33fc6968c15179632c206bc14d24ad024e0498063011e102c36980d70402077487b420181ae024c3158201016a2532100c063011e102c36981dd2195035e049862b0bd2035c05a821281af035c32380630126196415c820317fa167c1004203811e102c0ee4201802e08043908063012618ac32c86d303120ebc2f28ab526e2024467e420180c6035c049862b011e102c36286bd0e56526c0ee8bfd120e062418240d78cb2191c03194850572005c39286bd0eaa024c31586d303120ebc9b88cfe8127005c04980630e4a1c84047803f081617a4a6480d7040e059428782110336080410990f9066652cc1aa911b12a22584206894284031b4c1b2891f107e44843508008830f12240474165840e023c36985e921ee084c5fe859d2951035e00b80930e42023c20594c900c61c9401f86c50cae1b4432c86d30c8e17a435e81650a1e06140cd85a1057a58c4a498187042643e41078333022a52cc291806b00f22f8415791bb213a454400480d722320b0c40e83891146332a0c3c6d30cb2191c15e83af06ca20fc9b8810882cb005c0498721011e102ca6480630e4a00fc36985e50bd2179c87b835102ca13c48de975b030e084c914906904a60a1c2818523015a00dc0748795186e53546234187811e102c00b80930e421c9403186d321ee0d44a6486470cb22ff415c818726da068441f853129460f843c886a1188d061e1e0880e82cb018c369801701261c9487b86c50da217a42f386bd0b42061c109922920d2140c0568be102ca0a742a09630830f005c04980630e4a023c3698171a1ee1e92086c5a100c602ac18581a08127024c36286bd021a1caca5c819b02e1043604980630c8e1af43aa80170e4e023c32c86d30c8e17a42878185075e066c15e960906ca4dc46518ccf180e0a3424440ab8bd2179c2d081650341024e0c386c50d7a1cac32380630cb2024c15e894d02e1024e00b86c50d7a061c395814d1846191c03187550da21b4c2f285e90bce024c2b4856b040216840b2909d2c6211042a08b9b053a347405590e08127005c36286bd030e1cac047840b299217942f3975b1482080c278810d218e52cc0c48092821b005c0c38c230c8e018c32c82b926da0f040868bd1098e2ee2101c18718460aea0c3c063002e023c369872721ee08145fe81872951080604789a5131610344dc411380060842031c19d00c6005c047840b0d8a193c32b86d10c8e17942f485e70d7a080c395875100b65d6c0898c9d05e60d5c001818b033e08042c682990ef20cc444f84f123b608bc11d8381050e58ec1884201811e102c32b86470406005c36286bd00c61cac3a88113193a1b4c1b4835700b6000cbc4819f031617942f3975b05e6193c32c876d04de245c14382bb0ade15c406c820104750aee108808e8477023c20594c9007e1e3c8e082c51802115c60941138bca179c00b86c50d7a018c101872b00b65d6c3a8808f081653241d986570da2191c0c5819f06ae000c15d81132966148c11d858d053252ac19884f1045e2fcc6348c6f17aa31d211dc0170006193c32c86d30eda0ec4178823b0b8620045b48a83172a2e845c682e1165908ee965823a85771b1435e806304061cac1ab801700b6000c047840b0cae191c0cf818b0ea21b4432c86d306d20aec1ea826f07620fac1d0829907020cc4278822e86af080c36286bd00c6606c395435599961a846754203802e08140c58202840b1794102420380c6005c39082030bca179c02d975b05e60c160478cb1189631dc6778249059333b4a80420380c6005c390846928fa016c2b9818789e21b1436886d30d7a0b246258cef2f924e82031c18b00c505c632c86470576023c20588f2821b023c8ee8cb08127312c5f98c7680c7005c39381710e4a17942f3805b2eb629040cf980323b6023c01f8c77278a305200bc063030a005a031c09300c6180c36990f729362ff431f8017011e102c32b86471281018e0c58017821a024c3018615030e0d5c231801715be0bcc101808f0816195c323849d12620a1c103852503ea0c146498c671922123ca7b808907f623143cf8063265220ecb8e85611782556a182c28704064ee416242f3927646bc291418792621964369810d0126180c32385e92fba005c15e82032c120d940c38c872fea31ecc038c8111ca) (q (ReplayFast.packedGroup 6 0x22c25293610f52065c3e688e1206104a60948b90856b337cb078edd0686408c15a8fda8a6f3d5407690311b7217943db960f1dba0ccc1a190230a7e3f6c12e93ff0a6d17963cf87cf29b232ec9c645d3830a3d522ddc1951b7116e60cb90308b1b38e424f93608b0f05e4755456f8fa61f543df87b511424e7c9df455589e215ca29cc4e31fb514de8188333068612f43118fda8a63092c1228fdb1be24012294c459089a114c821903d207612cc29e928a8a4706247aa434181d64f2c1a0972a862b099486a42d78b360f2429193ff02be165418a827b0b3e0b5a292c33f26910b5e4ff8a0513ee27f416b89f8862b0f24291917f28d609dc43d825b016a50042cd94e905c60c520b1c32f02c64982291c0b5079209dc9be452184d60bf428a44c9954e132455a42a58dee5b62071c0e30549144602d9758860f0c1ca3a872e8a131a743b945038a72139429b805b0ad212e432584770eaa1682276c08b01d61f4c3ea91c50f7e1f2c3da89c31142055c02093bf0dfa1aea271d0c703ce448cb1044bf87264a82254c69f0d32445a244c3791676548222bc89b108617ba220ce2d06ea380a21ac203221d10a60a9957885c347f4170441391ae2282207c5290a423cba14ec70305390f461ed83230bbe1b8445288c922890dde5a8840f09ae2ba45ac86f50e6e16b48c488cb1192222442f89f522f242d42118413154e0f445aa85df0dc2229418c832306ee2c7c8ab815f2c4a2f345ab93ff0caa1c04bcd861288272ba44768b54881f16745a743f38ac20fca1eec5a907b90ff63bd932c87ef1c0c37484dd02dd0cc6104833087e721bc3c488610afa1774854918c87df169426d91790ac24d2427d43e18dfe1dec8e143dfa34e071c95143c58dea42ec2d984db21450f0e13c84348783128c21443a1af1e2cc21b6c3bb14ad0da6213801e863f1bdc348831e86cf1b3c593435f89b24cfa1abc72324690d56b558af086a30f146ff43358dee2ba2198c70323a2084a18fc3df24950c362f082710bf50026004880486170024373430580121e7217cc0090aa90bce004947085e30024a3340fb801203ea170c0092aa10b7e00483c285930024a0742b380120aca162c00920050af600482de857700243fb42b580124a22157c00918f90aa60048fd6853b0024428429980125cc213dc00922d909be004918484770024a05422f80121422110c0091a09084e0048daa84230024a834207801254b2102c0092a1d080e004940c840300249ee41dd8012505a0ccc0090a21061e004910c82e30024330416f80121b5a09fc0090e861ba49008b33027e5cc20b2cb792cea2daa09cc7ff2ef504a653e83df15e1045e36f86db157d044e4f889cf13d2571c510409589020254276410d8d821fba084c0090e3a31f206dc6910271035e37184a881571a6413d4099807e0ad202ec2b700b9024e226895e811f00ec9e24063807a115a024c6e10c75009612683f680271b24009401f8b62494a00bc6750eb90026012801f00b2015c02a80090da617940c880170e4a1c840cb90f720d22ff448889131206307c6148cb4802f005c01286590da600240bf83af00c6065400f806700a601ac18a8317182a30ac161828711a1009600f80252912180a012c01f00b2015400486d10d7a023c2059755025206543158949044219640cb86d302fe0ebc0c8806900ae01ac0eb864f198206d4a6990cd129a081c2d085c3004a4cac84f8c6d1305007e00b9279001201240a586c50c9e1b4432c86d30bce1af40bf8191032a18ac0318d0f012643dc64e831f17fa468c30d801f02de1de4055859d2ea60c44040825517c20be4ad781ab013102ae9b885a119f615a456740938012005c32386bd0e4a22749ba87550ade007c0b785a080c700240ca862b0322196436986470bd20af404990f70426018c0b293708127196432382bd0e4a1c9c4a681dc8093005c36980490012064487b81950c561b4435e808f08165d54301949b0f49018e36990f7063e18ac047840b199e30ec6518c072ffe0ff4670404980120524047840b0da21af40bf81912eaa0654315804904c2468c00f816f0b42081cba94049801201240ca801724f21b4435e819102fe1c8c362864f0cae196436986cb0c8e179415e894d107e432c084937119c6165c0128093003e018c05585570aa612fc06d40ab959e29841da8b4080c7018c0474093900e4322031cd2518222f2c65640498d8a1af43948009301e01ec00b86470eaa023c20586d10da605fc0c89755032a18ac2d096312192007e36286cb036606bc3bb4017832e0026049801f0da6018c05583652f5e0a1c2f49357002e035c390800900ae044c02c82a90092014c08b808f007e4642055c0630126007c00b80d70e42002402b811300b20aa4047803f00921e3c3da80ab0a1e5ada055c05900ae015436985e5193a0da45fe89031222244c6108cb519d633f49ad8c468013005c055801f0126018c369850f030a066c00483651ae6096cbd791bb01be15b40864113822609441228cb6822733ac1218cc4821b18ac00b80d7040e023c089877c801302ac00b80630126066c32c86d3030a0ebc28780d70e42023c01f840b0bca535c890831f0332476c48781710b3e532400487930f3e04341008211030e0ed46384201a952023a0b8c0ab002e143c890819b030a) (ReplayFast.packedGroup 6 0xec0a880e70116012c05c8cd90246072c1eb81110fa61f543ec91c50f7e1f2c3da80bd03de4d8c0ab86930dfa13b4191801904e23b7440a40198a3e127c10d821f22320064224842507f210fc81e4111815607647cc40e7815623bc7cc40ab81823c3c0739045035206cc0da8f551c7240d404580ab200a0de408887ab0f521f0c3e694fb1d5612fc0c790308223039c82281b303523d540da90350156401471c82cf1385030e0be8461207902ae095851f01823c3c073904503523d5407981b5036638e4026809900ae030c088803503c202ac0f681e705ea3fdc7ed8447007a40f42939043029605f404192ed080e1942088c0570132076c06182c30256030478780e7208a06a47aa81b31c7206d40268099089204448218527207a118c22f9047207600fc4e187ab2af65654811824b10923f6c6ea82f48223039c82281b50366026406182850256147c0d48f551c72022c0608f0f01e6118481e82e92ac217343d4857503e5030e02b80e7208a06cc71c81a91eaa0264098904302f208d42f9811108ca1184061417981ce41140d481b5050205e20bec08b08ca40ecab083fb0f0105e60739045036a40d404c81790471030e81e903b07f6030a098c0e7208a06a47aa80c11e1e03cc0da9035013204c43e28125204608cc962828102f104c6095851f01823c3c293903d0262411ca6f90e91fb505e68d380068263118c1c38609088504ae073904503523d540608f0f01e6049c3e081b31c721f143d6808b017a131c09541118132076a082c7c72045039e0608f0f01321754821814b01ce38e402980dd24ce020c81e84650a5640ec082884d0f9204c2073c5d520860304787809901ce14ac81e805908c2076a073c0b901ce1754821811108ca118416641118132076c07380c11e1e3d5402c903d02221f14098c8a127b504463d6956081cf161c0d28e39094a069c81a85d52086052c0608f0f013203ac683903d00b2118493385671b7255543d587b70f86049c092851f204642dc40384f12ac9026604c80c1026102660be903502f23aac0888f55035a0dfc11e8099208a06ec78780e701d6097c1b89046813302640dbcf990327175c821417d8132410c0888f55034e07047cc85d7208905e608885d282b70ccc20941319e1e04447aa81ad06fe069c0bc817d08023aac2929030813304447aa807d01020264787817f030a3e64755856f03b102660888f5502b64edc04c412ba3821f340ca8db9199a38e40d88130822304ac7cc93d3032604446dc812b1f3208f40e28f0f0a524fca0c9c12b1f3204446dc8039047a268c8c88e391f32076436187d523821314ab3418d8a0a40c2088c1ad025604447cc412b835a03040708f0f025638e40d89035024a1f043da87cd026236e40c9818d20623b747554131a06a03047878089041904ae0d680c11e1e03841bf823d032a36e40959045036a40d420081250f7a1f043e291c1189e1314666412b81823c3c0c88eab0b72022c76e833f0f664e5c10a91c5026102660958f990b7602647aa8039035a40f40958f9901823c3c07981b703c61f12106c4bf0b71078e028823d158d06de0608f0f024a049c81a852b036a4112095d03d00a208f40958db900720c4a095c0991eaa06b4088c19f033640c42828eaa8133044404c903d031236e40958f99041a113c22590431d5a40ea095cdb91e1e06b41bf81b7208a0704200812b0a3e149c821818517c2603475541b79e1e14ac09581bd1c72129caaa87ab0f8622840c28eaa825706b4787837f080204aa088d03d018206dc0dd8f991c7241142538189022236e204cd03d00a206b411e80991b7200e40f18f9901823c3c22691190f0a08343e291c51eaa55840798e39024a06c481a420d835a0304787837f047a06940d381a91c721004822858b094e0bda0f1c0991b72122c11e903d00a211341ae93f51eaa47140f195550bb2083471c41e3a07a5094250820c8133122c81e8051035a0dfc11e84992076114c01f81e301321e147ed849f284a12843f5825f04a652d4822900503e20b0c0e481c5080208a20f1d03d07f600fc2298051047a01f403c808112ca1e1441e87eb2e1e411c910900503c6026424f9425296a0b0c112409980a2114c01f823d0f0a2114689807d010243fc04c9772844b06b411e891b044a3c3c1b781c320690ad622d9046835b408c0d68f9904ba3f6c01e8079010201f48708265208e08f422d9005009e4642106c1bf208906b60cb80c11e1e09747ed8079010201f48709005206206447558599032a26c2098c5b12aa903860608f0f01e603ac2c38f54818303040bf8f54818304f468480c1035a32bc03d813103223aac66f93c10576408c71c80e11b72021c01d80ed056a4e4c161820d0f3e559cab494d9091640ec1438197206226c4a7e85890f6a411c45b851a841b0644755820d01810ad60c88eab01821eac106c7b7056a16e2098ce39093e1294a129045020615344d540c19a1238e40c88eab027a40d409881a3035e3d5482280ed0116065c818839302ae1f3c3e887b70f5a3b7481184a501160304167960f200a0cccaaf41319a1238e481a89a303223aac01d813d19be466c09893c103be4d347aa803101d203840458db90bca411464781370a9e410c81e942504061164a8e846b0dd61eac143838f041a1e4c91390228bcb))))) (q (q (q (ReplayFast.packedGroup 6 0x16472780571c5a00f411f8029033600746f940298052392c02b8e2d004e01547018d45052216646f985172d6d00a602b8e2d047e00f402a8e0300b2393c4d1844b00523514148878f0b3247046f994d9030a3822014c029033637ca014c0571c5a08fc01e80551c060164727801da9d60072013c33300aa380c04c8df300821ee43d087b50076018c71f80591c9e015c7168029134622b472b80a31c4a0d34054878f14b6015c71682410032009c035820f26ae0a1c4b68d44815301647278029185a112c2278e4b1ca6548c387819881470ccc02a8e03013237cc02087b90076016472780571c5a08fc87a40998666018c71f80591c9e015c716802900da0d6408f8e250336351414889810c6a1f94225879f1c96516c054406380ae01542208926804706d4660401d8686010200dc3fb007e0144125806510725c3c26780628033006c7cc80c11e1e007482180a30a4e40f404c904502fe3d5400c80bd01561ea200cc01b1f3206546dc817f1eaa02240608f0f003a410c0518527207a147c04c904500463aac07080190b9e4a2c2ba972f02b2089c08740bd89661632055c01b1f32028c0118eab003a410c0608f0f0f6a15849df40a380463aac00d8f9901c2030478788a1272e1f040bf91c10f9a065c0ca8f55206236e49c683b529b1026600e85d52085008e00d81911f31007600d8f99032a36e40bf8f55011206447558197206200748118edd0f721e840608f0f067e4a7c80287bb103e55a4ab394d92076122c1c489b10a1655c4a19823d09c5007600d8f99032a065c0bf801903223aac864954d0a6e16742cf8107216e3ab438895410a3e14f4166401b80363d5400e858527a500762ec9045003a008c05e8f0f00363d540c28eab0032174428f812a803b008c05e8f0f0bb6410c00e8db90132133c001851f0459026601180a30bb6410c8228727208e02f4787801b1eaa061475580992062006466e8cd91432288c26c930110d602ac28f853d272e40f4a0f83450672289c2fa88a48157411c01180bd1e1e01342ed9043029a00642b98be10b9e119423084332076289c031853903e1028e2ed904300363d540c28eab003a36e400c84f10a1640ec229848f01de176442990450b0a02ac2e785d1093e000c2694023a046006c7aa81851d56008c78780eb013214d4818409980360262011c01900363d542ed94cf20850076291801b803613c405f80bd1e1e03cc02685db208605340118727208e0ad406188030a3e049c3e287ad06d63f6c12e88831c72022cb7d801d0aea028c82240c381ce40c401180bf0bb6410c39382b5208e006c00c846508c240ec81e819b1d5613dc27980c31c725674a719385093e547c01f80bd1e1e013441d87b70f265464b07824b0a62401419981731fb5030e2ed904308ca40ec01f8461207a02f478780f3009a0dfc66e8cd90116030c3d8956109464ebc29687ab0f7a20ec192951927d1039e0cf8022817b176c821801919be02f205fc02303363aac0cf818d2045008e01181512772421a05ec1410e3e0a62011cdb90bb6410c9dc956709163ab200dc0230336176c82180230a1e36e400d8019099e2862055c5db2086147c2a093a31e1d028e2ed90430032558405e903d093e4aca04cc18b1ea9021ea0493608097180425893e08033006482180ab017d00660558f992a8e021c0cd80872382006471c80ab1f32176482281c9206a06fc7aa804b1e1e337c84386ef0209021e3e687b52382012c78780191c7202ac7cc85d9208a06fc7aa80f30abe3aac9d2960f0dca0ccc0438db90112559c9e391ab02b1021e0558f99003238e42ec9045037e3d540258f0f039240d43779023029a0264bdd88828097006471c80ab1f3207149e9401981563e6400c8f55009607049e9404b80323d540258f0f0376411481a816102221f4c3ea91c52382062c0c48db9010e5cd4aaa80a32a420b0c24f89b1200a0ea41ef92ea809702ac7cc81d90fa61efc091804b00323d5404c81851d5603acabc94fb066647e4200404b80323d540558f99009641140dd8f0f01ce147c0c28eab02570b2c45040e780323d540558f99031236e4043804b208a070481a81bb1e1e16140c2818b1d5640c40758489123a4594abc90050586127c1a185cd1fb6469c975404b815606da00cc0ab1f32052c0558f9903b2039c09d8f0f01e6022c0ab8271029e0ccc09883d70256012c3e987d70fb247143df881b017a07bc9b1832302f21bf43499023102a0d6400c803d1fb505e60558f990586256480290e9244e0e220a7c0ab1f32052c04c812b026204ec78792832046039c0bc869301e60f5c04583a702ae11c413882c301563e6404c8cdd19b242a44ac90052272053c87487f91fb6208c44891e10cc60a4c1d9833d057228ca0bcc0ab0d863e620a5c7cd2a8d04ee095814b033636e40ce91210262071c82280f7027602ac7cc8cdf03b21b0c3ea84a7238240f409a94d90a96154417989b0829704c409581c7208a02ac7cc850f032504c6055812b02a202e40e881cb01ce40d4167900505860264a3985c904660a04003412b81563e64aa480ab1f321b0c0558f9903b2127c75580ab274a05440958f0f01da022c05c87d30f9605642ba813107ae0744a12854d0b9a4a2c1ef822b2e5d04c6055812b1e1e3e6481a81c727a504ae75580ed0156) (ReplayFast.packedGroup 6 0x9c42e5852b097602e40de82d3001a1fe45c6922b0263166c5ac412b8df61a341ec8271064617fc442888b10461e1c3c5881710f2508c169913906f6093418487af26c1048e3468b3312b6048c211812a823b172c9ef83ed1ea503be21e895a81630f3c05882d921ee40a418140958dd647ac0b7409181222e5c04885cb0d364f941eb86ff2c7644b409880ff093e1cfc04a85910b2a5d040b080ef1709025609d86650bbe2a141388af9064625dc39d8b8f012a2e1437e84db114a1f746e4888916b656a47868b9d0a42145452a82fb023a20941d996ea823b02d42198867056e09d4a36976d05b2047209dc6e10dc62de40078ab6812b2e3c3328a8504e21a1c57c83230e76025441394052dd603145ce8617061a506c2bc812318662ccc3708b78818b0eccb40916f087a4c6487481ed12b61c8c91a937110f6168204ac6650bbe1a1c44489692b522d6c9528b9c8123199c2e5869b27ca0f5c37f963b02621cec39f80910d561ad418c86b1063a0c8c5378a9d0d0e09c4375816f2d7222f44468af308da5ae445d885f10b222f443f8a9d001e2bb42e5963b14de249c34d873f012a165457883ef15de02dc51d8747110e163a05bc67b02e209e4423409595d20574237974115e1024609886670b961a6c9f283d70dfe58ec39d80ff0e7e025404886db02ae29a443283b7117622d442c90af28560e5c5178269016e29f42c885952e8229e453a924114f502de36d814f14f202dc27c90e714e9024633385cb0d364f941eb86ff2c7603fc09d86df14d2024433480c482af56ac0488820829f166c2678a748277172c37f963b0d364f941eb866701fe5ae445a90af14fe0316ad580912dd502de5378a7914d20d7c54040958262172c34d93e507ae1bfcb1d873b01fe1cfc007814f017a04ec45e88bb016e1654ba09747000650bc27586d502c2165442c86eb0b961a6c9f283d7225a1bfcb1d873f079e0254a108dbd06fe0e3418581570db634640ae86fd10e2255c219941f03b617dc06281cc82bb2ba4577924115d9055e4098b7f15e62dcc37e962d06f657ec5c9409589021854391923506ca56f40fa82b32e3a258c04a413b801e5d9cb7040bd84da0ee43348396816f1cfc37f85cb2c7644b434d93e507ae053c00786eb0cce1cec0ab96b9117622d485780bd006a00c4194816f09de02dc51d8a2f25be208452883b3027502de19483cf2b7a08241b280b70e464c620abc00f0dba032e36d8b72817b1cfc37f85cb2c761a6c9f283d7001e1cec05e80cb124e29bc5768af114761a1c138913115e613e4b498ae908da15dc33d80b502e209e48e8800315de1584215925e8197172cb5c88b522fa22ec39f86ff2c76053c007873b25be032c37e8d190f2e2e22065c6d50b961a6c9f283d70dfe58ec89680cb2d02292c15083cf1ae65e6c391960081972e2c4b38a51170252748e881510196120c056842e817b172cb5c88bb0e7e1bfcb1d869b27ca053c00786eb0e7605bc0ab92df02f2346437e80bd02fa2dd205ec73f0dd605bc19585cb2c761a6c5f880bd2eda40a452592070786057406580ad013d05f61958b8b12ce29445c084f920522d5c33d817104f20f0c43a8437038655ca0bccb89172602f45bf81738dfa1e5a0abc881147607ac4939029001e2bb4195867b02e22bcc13c83c32eda2bd4b1692bb15de102c473414f801e1bac33384d50d5205bcba396b9065222f445a90af029e2bb426c8af0829f2224359873b029e29e45b8868704e21a9c43c414f8d5e135c26c8a7d16fa5a045c5822322ae2e2209dd16f06ae4c62098c80107da0f5c07f86ff14e604c451f813b1651051645e87fd2c2504ee17e826b01fe2b94597869b0db61fec3a38b2a826303fc40083ed14e61a1c59786670e6a2b9449c8933126e1bfc1eb869b0e7e133c58f84770cf605c4134827904ea04c418296812a565db45948b27164a108c01b85df0b4a136c37e80e9255e346445e88bb064a1454446885f05fe11cc23a852f0efe158c3c2413181fe29cc5978ae516562ca436d95a911f6221208ec6eb04f204741e1412b8df6088ca0c411d830e0602088c55b0b4a2d12082c15f039d03fe1f5880081df03bc28c8b2f16f22d6c39d856115f20c8c37e9447172d03be26a84d72ed22f12073c0e70b2a2f3c5d040e781220edc59684cf0b2a4aa2048c0c1155e164455a8c99156e2ad455580c1155e16549548667283a22ec42c8ab12f0a490430a809126322ab2060c0e715522adc2d38ab50992199c7f380c081cf039c55b8aa1095e2aac0779713288a2a72077caab156e12bc5508ab52d7222ec45a885922fa03bc9178aad24be15f4214934e81df2adc55580ef255213e455840ef8dfe2adc2578aab156a5ae445d88bd0cce1a6c39f84d90e6a2a849b883b30cf602d423b823b02e229a413482750a7e3d4c1eb8a9d06464b7c559851528da5d5a073cab7156a166c26792a881c31ba4287811d0e361242061c22b27c21ca2060c59b155502fe12682510d4502f6283916f26320ca494240af886a151c96540ab8d3a0fa49f240a9815e09fa051c5a3027e286a04cc0ff257d018e2308c3e80530d4c179822f2735007600e8e43032e007472180631c7e0154701806900d6386c0ec87d5071e05143da8333008237ca013d21d00310076013801d20d2389200ec0551c06)) (q (ReplayFast.packedGroup 6 0xf4c0068363041235cc050859f038601cc582809b0df62efc0208266813706f42cf859d03862d3c2cb80a100e62edc26c873907a600341b18bbd0dc200f433285df21ee0c6410481f51ae61e643ef887d10de17bcb1e8617175601045df4073837a167c2ce81c3169e165c1e9803d001a35cc1a890f706c60824039831903ea2ba437086650e6e1bdc1fa8b352f46232c44085ef0be2185430b82e509964c645d34073969e1b245818bb10dee42b45d48a0d0136171c8ff84b480830724b40400d838600f40de86792d4601cc00681a72a1208241e980790b2e167c2ce873d00820bc426a806709ce13a40568083071a0cd439b8b4f02762c0459a83d1176104ee05685a92312231c8af81cb0af6054423681a1085e468c09d8211279d069e13b925d02ce069a020c59f01422d72006c1eb0cf200f40de859f2d4602841e9807303c21c94a84820900f21bac199873d099e13441bb87230e1a0e344e0899113262ef4164800d1fea2efc30b8f2d202a3b24020821d2579003635284330d2e5e6c00680d9261107ae2ce803d0b3e02840f1c4cf169e0ddc2b08bae83c302842cf803d03bf099c0edc4cf06ed01ce0de80730142165c2cf803d0b3a133c5a784cf03d62d7458f8b55234a2d4a03cc1bd07a6082c03c838b06c501e603c81bd0b3e19e4040820b07a601f405085970dd616740cd8191022a0afcaff82b7270209cc0d4826306ca50a4add872f0daa10842b9840908fe4c34565966f0e21072e980857f08de2d3a0e4c057260906f605081bd007a167cb8841c7899e2d3a0e1c4cf007907062638b5e837b165c0de803d099e167c01e86830b3a2d3c26c8aa70b521b949188ae8837b167cb77803c835b133c0d6404784ca011a0dac597172106b62cf8b4e818f0ddc5ae403d807a02861e980c6807b16745bb9341037a167c01e89b516b100f601e8b95268206f42cf81ad07a62d64436867908de49bc26380a10abe09e413a870300d22da201ecb95268206f42cf83d30cf206d423789b524de5d844368561007a02845f389ad04d218920dec5972dca2e8a0dbc99917d616945f341b586ee2f0a0d6d341035a4c2c1e980c70b3e2d645d184cd252d06b698583d30cf21cf413b83fd0b3e06b40c4882b057e096c5ac8ba3252e0f5c99392ad277906b62cf83fd261656dc1e583d715ee06b45e1863d158106b694b8a28818f1dec0fe40b1887a031a006c00d016102560068094816f003405b41a9801a0f0a0d3c00d0661034e00680d2834b00342b64193801a1c120c7c00d0edd063600683fe81b3003406c4181801a06020c3c00d157905f6006924e82f3003448c415d801a251a0abc00d0acd053e0068d0e827700340ed412b801a0a0a091c00d2431047600686ec81ff003490b40ef801a125204dc00d2051020e00691e880db00348ad406b801a474a034c00d2155019e00691d080bf00348d84059801a227202bc00d22e50156006915880a700348bb4037801a00da011c00d0105007e2ec85db20d9007678290130a4e405a006c00d12fe007c4b789630cca00744bb86db004625742ca84cf1289008e02b85a922c6515c475894b12ae1bcc8b78966803b00741e981fc803b019c02c805700a601ac18b801911d2242c664400d803e0074006802301de2672011c11d00aa008c02f40558b8a172446e402380d2019c0ef85c9000601a403381df00b2015401185cb1e4641ac4cb906e80bf000c2a188db0b96252a00ec4cb12dd00364b7805f001a0f5c37f877300da1a6c5f888df11ba234c111801c80db01b48d480ff11d2006202fc3d7001a01b4480805f099623fa02fc05f0d3616fc2e285cb0136133c47e406d85da216c137400d92de04ac47c88db00da24e413886870cce1d1400683d72cbe1bfc1b0895712ba048c2f0894b0e6a121a077c05f0b96238a036c96f12ee0f5c5f8806b00da1bfc3b98645020e001431680ee82570f5c39f806700ae014c03582ef05da216c34e868b02e103fe033806b23520c3a00ec053003a016402b84a32025007e09587450efa03fc00f85c311b5007e00f88da81370164029809b0b9d007e07f812b0b92249c3a2800d17e2007c4a5411186361e5a00fc1110276007c26589ae8277132c4d94111899626f200fc4270dfa132c263801f0222262a095c12b12de133c2cf8944825703fc4df877d0ed2016402984cb099e267c3d3898e82472fc44b341118b36044208ec05300b212ec4a54111935e15844d240ff80a6016425d8cc912dd03d62d391c881df1bfc3bd932e818f4c64234916f04b21c2434b961901de5b0c0a080830976518c0638d1681df4c6434b87210d7e140a062c311159a006205cc00d0b965d32006c09115ee02e4b1c800d01222ddc54180ef01fe024405c96390b961a6c8c39741171a044436d8b4709b24abc45d8b2d064603d496f80c5173504460488b9481eb5bf43a540ef81222e8205cc091174200342e5809101fe02e45738b43167e2d2437e81110ac25e0c95b88bb166e217c23b912b08465d7a05cc00d01222ddc5c1809115ee135c19186fd1a322e52006c09101fe2cb457b8ba106462e542c88b8d001a03d45c1400d801a172c077400d81222bdc5cd86fb023a1f8407f8b2d15060f641918ba10b9620040918b83001a0df44088787255e2e52006c49f15ee04ac211868d07b2) (q (ReplayFast.packedGroup 6 0x107a027d063089e00e402880bb22321ee408c8f5901e64e9402740bb82323d64044803101e606bc93480e1022500c6079813d035e3404018900f021202ec82d4109835e4f041624031855e1b0435c854904ae499409b82f90062181205dc1151c8604647ac808b01e606bc4d18d01055e1b0409e8549059e042405d87ab191e49a417c90631d7a419c22e88a6821303cc0d78d01048a0424833411982fe03ca08acd0901e5044e82e966d290d03ce90980f3038a323a079c0f320be549c7ac81131c8503ce0a080f308c215cc27895271eb23ea4601850f1d79044e7d484a30d850386826824901c23faa079c54124250116079804d280d0096085904d066647bc012905b05960112012c2c3004a403c1ba82430fda547a012c2c328de0b6c1438025003103868268d0104860934128900f2062419c15e803301c1039602889a31a06417a030c14d0ae614f4393905f08a2419a000cdcd02920394420800120ce0c540bc814f20be4174831848f0982013e0c88ebc80033734000804f1fd500066e6805904c2018407c800080c3018482f40f986b24a0a030cdcd007228dc456900f01f21e843d68dcd00c2558414394951c8503e60bf8f58800321043d08ebd08c2117c831905d2cda123c00088f7014e002c1438c1d21f20914807404f9082016422480e5049603e483194df189e0dac35b8f1d1c86013c82f900f05ba42f207cc44908c2119482f905d07f6123c20840e1adae548c15e832b023243da06cc2a72c1102b6ac1840b04b63404072814f20c6036475e966d015a41340a4831520be181c1018f1d0a4e056c1c740d9829e418c072825b028603dc07c8bc91e3a3d64a24905f05ba149c3d88e42815b0dfc015803304b606040f3922880bf096c02f40a188ca053ca4c943504be00d40f481570eca50c204cc1a30131021e25380868137003c5a7407986225d4c12a94d280db05d403640738d3609ea021c04300e601e416b8b308087010c050809e81071ce44a74043814201cc598807905ae2e94336808315722dec05681510086026c52e404382a219b41dd804308e22db2056c08316da2ae45bd8083174a02b456e866d06da1d2445a917d2c3a281cbfc86152b92589c3608319204e0dfc2888b86815b2b74336836d0e9222d48be963d14b9026e238836d0085020e5d2873916f62b7426c8ab900f2020c84d88bb117a220404d97f90c2a2bec38b97228137299499f8b1a81071d0c11d8a5680e72ae45d1809b07222dec56e807909160284bf98a57063a13642ef8739010642bc3cc942b00e61fcc3fa880d117a261c9228373163901ce04190af285613642ef831d0e721e6413687e918be01cc3d1883707ca0dcc8138ba48107199443e874f25564c5c4e2861f0c42020a050c59f00f1027e3be80c48137001c5d28ab917462dec336831d076e2b743a488b50bbe22ec86086f1117a230403c8a07013e42bc1db91d5063a19b405a8007050e122c2ef873912fa2a1c13890732b565a6c3af8b6d07ae054c0aa8f530142026c0fb81e52e3a178c5cf8615042d02863e9879b014e37340cb81d91b2d027e5bd8add0cda0edc3a488b522fa01e450380b5000e0a1cb1e877d16da08ec0678c1708d630b203ccb7b00f2027c0038ba4813f13e45ae409b88e611d43bf408384da0ed418e81ff0ce2136437187930f3e020c03982970fe61fc4406847d215e0d1ca158373005901ce03980a4810709b41da831d03fe19c4371880b069205540524073876a022423a807280f32d745bd807914ae07fc02440799586133c571407389b209b418e8399105221bc2c0406b8b3a01060d68b76807b0c4400c87531491003608f80e0800f19e41e981bd001a066c0348115023602842cb859f0dd600f42ce800704e6072498482bf01b207d41ac84cf169e01045818bb1177a21545d44041969e0bec332826703be15ac381872f0c2a115c49640078cf20f4c0de800d033601a40c295b7022a046c03c80a10b3e00f403581a9006e020c03986830136070c3818007279e0104659809f08da2d542ef8665151228c4b6a88cb2f461d842d78afc80d701ac039c1bd0cf20f4c006819b00d20614adb80a10b2e167c01e859d00e6010413340738e061c04056406b801a06f403583530dd61cf404d84e70e0605ba035c0790cf20f4c0de800d033601a411981852b6e04540c880a10b2e5a8c2cf803d0b3a1cf415f82b7004209e40d482fb00d6010411080730daa019c202836528e61734309837f039a02b408980072b7648dc507929706ed01ce2ce81bd001a045439e83d30cf25a8c08d819b056e01ac10381910b3e00f403480410042088415f81a904f257fc0c295b70142165c00395bb279e04ec27084210dd601cc204413b912617342b981e320d901ce22291cf2eb210b4388406b8d921b1c178942880d309d4af94041837a19e400681852b6e045405085970b3e00f42ce873d00d601cc017804100d2026c0564069805e11fc21b84212c8e01ec034865c815b133c5a78be3169e2c145de8bb716722efc54586e106461ce430b8c32808306f433c800d033602842cf803d07a61cf415f82f300ce010204dc59f03b600f2039c679037a003408a8057030a066c03c83d3006e020cb99842e80d701cc0d4806a80e71a5cbb6400d801a00f4050859f0083133c063400d837a) (ReplayFast.packedGroup 6 0x5ac095403180b2017c02980310efa09dc3b28031056e16840af95b90ae24ffc1d792c1097a097c022405980c209dc15b80310eca014c02f8391050e1df400080190b42058c278813f0ae2143c0998ecf1e660d6c075905700b20ccc960406184ee00c43b280530efa028c2d0405f84ee0adc0309509075e014c3b28031053e1df4a84815f02d61684031911503ce51d4190805e80c705ac3a186e901460614190851d05f21834af1833b077e2e6a030c06100a600c43be854280c3014c13b80310efa0434bdf405f8e02084a029c6ff04ee0adc14f82b100621d9402f8061075e05ac031918121d21dc439195e30e320fac3a180530b4208241fb88072f76486c2ae871080c70a7c13b82b700621d9402f806107d607d458a8277075e1d0c0b585a10dd205bc27f872e80a71d0c0b581670b42014c374816e80c30fac1d2832f064e4ef4a84807d04be4f04b0f81a10a1e048202fd67f2569007e00f8fad0baa3eba02cd2d50779014637a84db253622d43a6862f0c6649f2027c5610dea16a485a83c510ba18e4b7f40278622009a026c3d526e20002025cb2d08062e8a022c6c10cb500fe39d867280731cec3af40338d9a02da018c743105500be07782d680574c648b78259087a02c434b84c305d608cc384914900ee52c2012c7390735008ea5a80d480371ce41fa40098e0622aa000c01b20c6002478e80311d7a03ac0118e43242600042b0817f032a3d646e681270f821f148e087ad2ace131caaa400180123c740188ebd01d6043c00d906300123c74012852720be147c2ea906508b200c475e803b009a34043dc9119000241341a08243049a09447f5900f2062419c0f38609070e012c06c90eb05aa05c2000c0091e3a01340188ebd0076006c83184590f724464012852720be147c90980010032093c120803920cd008e00d90630056006c83180311d7a002478e80230ac615949d14023803600fc82f9213036605fc06e8f59005e127c0ca8dcd008a00cc00d906300623af40048f1d004603ac01d804d01121e5402783f9012500be06e801b00123c740188ebd2d224e1401780851b9a044c022804f004708f407081490045013e075803b009a5654a9e404581ba5dfa01fc01b242612cc06e957f03664d4cb4894dd1b9a4d2c7ac80971a0200cc2548171092e1832019c01b00623af482e966d02d100960048f1d00624e8c75e401b80123c740188ebd01d6006c087804520ca002478e80250bb23ea402780311d7a1ecc3dc87bf114214ac2d585ad20be118401f803313ae44b44f0402580123c740229065004a3d6400d80311d7a03ac2ec8fa9021e4e8c3d987b90a5647143df905f08c200fc826812520b606c44398e42809f002478e804520ca006c0188ebd0666500c20987b30f72147c29587bf20be53ec230803f209a197c1ba8038808b0114012c17f0049011600d80311d7a3d640228c031f51011600d855f1eb2168c0048f1d00623af4075810f0f661f2c9d181d7032a17746e68877181e02248af848d112e0562012c01b00123c740188ebd2a963ea200dc0091e3a00c475e804d004a0204224846508c211a482e9067003605fc7ac81951b9a023c12582451fd6138c807401b9f52419c82f905d00123c740188ebd008a403c271801b1fd5011601d804d048a4642000c1950001009627880091e3a00c475e80eb004a4bb428f81270f8a00fc0199396807f002478e80311d7a00ec02680590e4e0064833845b083900ce19980091e3a00c475e803b009a41348f7805f0032093488c80fd08b641740509066804b13c47d48033004a002478e80311d7a03ac01d804d029a200c393806100c6147c833905f024e1f1488c83c1047a093c7218cb32061009682680091e3a00c475e80eb2af207648f780250fa61efca7d837521d2403a01cd0fd201d00c60c880310a1e484a018d2131f52051c01c80091e3a0134680818500c63d6482f804f0ae6144c224846920ba419c01f801b1fd600c4826825109be1bbc02293f32062416c1ba8dcd01c60b6c807404f80123c740c28f590a3e07bc3e0819b23823734ab3848b1d5a4f1c82e403980663ea2018c20527d900260048fa9006200ce2ec906480130024831803100571754832400981323d64004854520be147c0189065089a00ac0d58e432ac21ec404387a920ba0fe48e081950a163734ac38418805700c483280090a8a417c250844d013201442a3851f1a02443c0579269006600ac0808ebd007232e400c804f20ba43fc426803b1a02077438f862700c9013e0cc95e68073419482f84a120b60e741d5850d009e12ec06e8038809f18dc50b83db13dd00e625d80d10d3e12e432581070535002609e81352596271c7ac80f71d7a04f468081ab1346390c02793610f5600e4826871f0e260022027c03120ca127c2538acb20bd00e63db803b01d20dfc01c879308921554087403181e606bc647803080734134121824d04a20924070900f2062419c7f580ad20b900c60188dcd032a03ca018c03120c604647ac80f3027a06bc027905f0a9a1164081876301d23af401c8c0f091e417407280e10f2900e601c84f12cda039468180e12ae2390c3c7848b2a85013e08c8f59011200e4018904d20c603cc0d78051089e02ec07891190f3e1ee4052848b009e13c49348ebd2cda5404b078feb0666)))) (q (q (ReplayFast.packedGroup 6 0x22245478a8d0bf2170c37482e1081d027e09c813b0dfe1dcc34d867f0caa4b9c2d18509234e027c8e184cb01b62a3c5498667027a046c44c86a32c7e317208dc0db0f0e046c47a83b3221229aa09ec6171521027e04f92e682771bfc2848a8282734b9c2e48064826f2024aae87072ccd04ce30590f88257052c885412789b21bd42b083dc824b199c1d9805b00121cc436c86152f3e4534496411f8b6e2c22037c06f1451029e5ac80f1197a2d7202ec1851b163e2c1ac8f6905220adc1998f390112047c02e80d30916029c9d687a3105e0dfc6418c7f01e6292452683bd0dba13641c88395072633d451d93e90dee1bf452b8a4b0b9202e47ca85a7148d01767c58359056e362c7b48291023e0d3c6428a49024a292c2b0805d1f250496375829c80bb1f1c393805c81f3097407c4115801e009a045c327255a0454b1b404181160102018d7770061047609c976680531bac014872e806713a402a80328183030455740518b660142030c6dd00c213ea088d09b0dbe1bf4088411ba2be1e1c180402180420a7a08cc1d9106e1f6a08ac02f05c645fa089c4cb01b9027e2ca8ad8800f001c04f4091800e0242073c00701cd030600380c0821b001c0b24109800e1c2a083c007179d040e003921c8203001c8db40fd800e2e5a07bc00712e103ce0038a5481e3001c5ad40ef800e25d2074c00715f103960038a8481c3001c59740dd800e2daa06dc007152d03660038ba481af001c5d040d5800e2ada069c0070b410346003867c818f001c5bc40bb9b9e3c7c7f68fab2066091c9f940ad89962a0a04bc0070ef9023e0038b8e80d70c7439a88c9118e22943c38630809b001c2334049800e0e845d24027800e0132012c025004e36b41458d9a804f0a441478fd2804b3f8c812828d1b89006e003877d004d001e072801b2616006c003859f001e071a003c0072d8d006e2cf80d5004a0124035808f00921bac278802500361dec37f96a30c8a48e42d18c4116fe1decb51864508f200aa047c4cf174501ae00d84cf09b25b3443788cd0b524a5c3f1870117060f5c3ab811d00950126003806b004a2ac426c96cd10d62164436884f0b521b84267840d009213f414489150c4901ae278806b017600aa012c09716ba023c58f826d16b219ac5ac8b550bbe1b840128ae8812f023c00d8b51268a2c7c5a696830b4e47b45ac886f16aa1a14321408f89e2006c5a88007154e03fc0af802a808303b4bb1810e8037167402080d50b4a167c28f85610036031c93784cf172901b6036967681072c8403bca7707b22baa02fc05f1c8d010e1b38b90800f001c00dc59f00ca02e4328400780ca010c0da8043000e02b400d80d300871674021801b000e01dc5248b77076a4e0c57640778036010c03b809701060ed42d484d90dca0c7406882e7011e2e6a04bc083076a16a426c86e5063a4e0c1738af5011f0c742d483b501b62bcc06c815d14dd020e372800701ad01de021801b000e01dc52486e501ad01de021801b00ee2dcc1368b9516ca19ac341809680ef09b42ef867100ee167c5a78b59169a1a0c0414077811e0702021c59d0666010a00dc333003601ae2cb8b9100ee010a00dc01b01aa16a406e401b81aa16a407281ff0dc60384035831b0dee006a072c0070b3e29142678a5281c7171c59240d581aa165c2678b8c81c3167c035976115d103765948597079a057cb13859f17122bcc0358a7f063e2d5206cc92115ee249414a8aee81af511451d40d58b2e5bca069c3b52682165c9c18af08027004c30740d187b6568484c884a817702e42cf8650816f4cec54140af947e0bf453940ad8b2e2932021c043173102a6188878d0031028e06480a880cf1be41b440218d3a4bd40104037806e019c69840a1801e2a8204cc69d227901fe16594fa80f718a403f807b0d3212ac0698431046200da04bd0ad0d5a020a049cf5b0d423d32047c5df081a11bc337826d09b21cec25681ff01ae21f4bb08759111d021eadc82d6810b2a1c8b88085150229bc37b91430d1e29dc2d685a914f6510c53e4085aef62a0a03ec15f00c901de278806a80eb0fac032407389262df42d48b8680cb280c03a802b805627d42678a028057165403289f900ee01f404289f708ee17149a2955d00e6529c50283d7005627244e58a0313c61b74500814525c502164fc89fd2c7a21bc45f859f140a5d9c501407d93fa281c2cf8a052e861bdc4f1407793f2019450189fd13f6169403b8a070dea4a6403e4077899627dc23b89fd13f616942b084d907221a6c03989c90cd601dc50286dd2ece497cb4a88bb116a21648be84fb211a03b423a919280ef1d0c33b8aa507c20e7c0b84065940601944fc8a0713da01dc4fe89e32f46231c3c397670b26281203bca0700ee01f62cf8a0480ef27b436e944513c501964fc80650b3e16544fe8a052ece22d48be88bb0dba27b439d84d901ea27dc23b85c52aba00ac500977513c501962cf89fb0ac227b446c8a050dba199cbb388bd117622d443f8859101a45f49a78065139216544fe85a50afa467c44b976f0c72134416080bf03f23c92032ca050dba5d9c45d88590d12102c26589f708ee19ec05a849c80c722ec464929c80c3215c42c908911764a7202fc4a50942391202ccbeb00862fba029d46b097900c60ca8030808b015c15440318062) (q (ReplayFast.packedGroup 6 0xbf47a58041008e58fc1e4801d22f50106023801f00ca002417e82c3017214642e481bb00820eccb1f80090206293452589b7148d0106004935125ba0102023c047020a0192023c009003e0bf41618065017214642e496432c7e01060818a4d1496291c1d18a32803f010403283eb0a3202e400486670d0e590cb1f815f008e44ec2e49657003e567c1d980050c8a195432983b10d820c648839117095e1d2445e887f0d461854bc497591ae225ccb69837f204d011e2658b6115d6291c5b1811115510106004803f80ca02e4089400380ea000a01ad63f00c900c605c80648057022c16b40138d92004a014d2ad00a5009607380c080470fa404c400d8b4a0fca004c0650012003200fc5c92cae1a54416819d2275003600f8025001a2e8c26e87030426008c06b804b0b36424c5ac400d804a15a437480290e061ccc04b800c805300940148097240100a601280650ad21c0c04b890504ca21a41c18558804b01940128009817200245bb859b03a900965c180230aea06dc06b8025245a1b6c5ca4025801204c45bb4023971a164400fcb77001313c4015801f171a008c00480d70dba106c5d140238172007c06b8b8d16d258f443788bf2f062e5200fc01f09ca5d1c0dc401f9706007c5d180b90371007e2b084d70012035c36e87570b5a3bcc37a8061012e018c42f8533003e2da42e08d27007e01fa00fc5610b5a135c37a80610dba018c42f853301d63bcc2db806b2af1002606b86dd09e200241d9802b165a007c5d18023171a064c0c785bd16d22e0cb5780248047035c00f82a31745007e06b8b2d09e200ac05c851916d22e342d38fe70cea58fc529400980ca007c0188008803f002401180d70dba1d2c45a917d017200d2004c01f02a2035c36e80970e96000445d88b500522cb400480970082035c36e83c903f602a2004c0570b4601bc0db96232b921b0436486d52dca025c06b86dd0e6a2fac58d8ae309b24cfc02d80091736155c39496c5100e011a02bd08922fa13c4011962300b25724196816d07ce1d0c8cb8b9b0d3200d489f895502ba015c12a82df210a5d4c09a8a42806b2e34b1e8b688053007c0a8855b165a1d0406b86dd0e9622d48448097000200a413e80232b9201b41f3816d031a0cb42e08485006a1654133403581ae1b743a588b52112465c5cd869902e2198c01a86f718a22da201ac11f161d00a6278802b0052010402e818707ae4c444258a70805350fc84e8650803f035c36e801f0ab600a40118035012e1d2c00088b521122cb40ba8f630b82160c8a8805d80820174348898d1705017654c85b7152901061e48006806b008c00f80318a3202e42ca8a388053019400f80d70dba1d2c45a9089165a2a7c036818d0b822e8c5c185b716d1007e5c6802901ae13c401889f30c9a22d48be857d2602287400f94a700dd00c606b84d90dba00c43a588b522fa4c0407a95d50b4616a423680ab22aa2f62018c0d70dba1d2c45a917d0afa4c045a185a92c722d2a014c4f100562e3426c80d70dba00a43a588b522fa4c0407a85a9167a02e45a5402989e2034c04384d901ae1b743a588b522fa4c0407a85a9000e02e45b440258b2a029a011c4f1005500861e48030803f156c1c0401d8e0e55743bc80210caa1a740118809003a007c32281510056074c8dc853b21de0094383955d0ef2008402f869d015a057c47884cb07b22cb2012c7070ef21a74329955d10122da45758b6714ee2d7c06e91a92b5a199c111808316c65a542ec8f7c80471c1caae87791012007400f869d03120a7c99993cf026e008c88b93950aa5008e0c4940101a605848cd4021811a008200fc1851059007600f8065003a10e432280b903a258e4404895b0046194200fc01d1186019405c81d12c7252d40e7803501a604bc09681210e0e10e400f873f004a008601080df053d0096a5a8311008200a402e82f315ee2a0c59683d900490176a5a831100520bcc01284cb010500a636a853b00ba03e4014940080bb0d9425b89bb0bae0174066847a808328fc0798a4f145e2934bb88a46806b019400e80b903a258e4a5a81a0803b019405c81d1039e1bfc046801c803f1bfc92d401da8e60682005c4f5021e1ee442084550816157c01d88f7082a0fe400587b90f6a323488c801d08c63ec41a58cf7049e3df40998f8c803b52f400f4003800604e437f87730d362d84001813909962e0a001c0030186027c09c86ff0a124b9c8d39137003a00d411190172022158429383d91e0a0194a3981bb038a3a6c7a480411c5900d6061801d084e1bfc3b9869b15d5007600186ff0a12469c89b80670186027c3b9869b099600d4809907b0446158400e8b06806b1bfc284809f02721dcc34d803480cf000c37f8509234e44dc061809f02721dcc34d8035003a2da4213907b202615841118b0a806b469ca668447088a00d404093cf046e0ab2001c6ff00ca0d8409c87730d36000c2af80c316d2019c5c6401d8dfe1244374809f027214248d3873f226e0c2c08d80db00320b1c00e40db8dd21ca49e791ce81871bfc3b9869b234e2e6c2658b66813f027c265813a813f1bfc284809f14e604e409d80030ee61a6c33f92e7234e1cfc54980db14d61bac061872d01060c2c08dd24920d5036e001813d0df2178406d86670dfe1cfc18e88650dbe1a0445e879709ae) (ReplayFast.packedGroup 6 0x166c047800b2e0200fc06c9749118e457c46587fd119a1bd434180f701de031c027800d112e049c08684d10846190423691d90212464407282ff04360b42005c00b007e03642d4801c8017002c01f80d900360194016808f012e4bdc074886f0076007c00b90710b8e043201dc03f01b2007c06392950c7a054407f80d48037006c00ec08f005a019200dc03f01b21a0c00d875b0dee03a200dc8c907ae002c01f80d90e6e007c00d80c709b203a408086f725f6007406a400b807e0364032800b07ae46a4080400b80ca00b4047803f01b216a497b809710de007c0639297021a002c2e380871a5641c411d83f0805b16540b0909d0305007e267801e8003122c04b8041007a00b401d80011ec605fc2a14001812e3b3c000848b01da02747e181951bbe02246079567023a1e6c1c991e4805b025c245802d0077066c0c28191070900b62af803d012e16542cd802d1d9e00ec5b78b71004a0eb405880ed16ea1bcc47586a90dbe55e41ee403b812e3b3c2af803d008200042ca802d0cce1b74a0e811d11d6132c45f86f30f121774268803b075a2df45b180b1171500ee0eb803b02a203b41c981a102564644abc80b5016608f41dd81a5149500f604b8041000216542cd866717222dec01284d90dba5d9c457969508ee22ec43b815110b200f42af85dd09f6075c08581a1016a126c06282a9009100f62ca8b910b362decbb388b522fa423423a84730c7222bc44286672d2a00f4012802d012e01140c8809d1f85011604b90810aca2e1c4be897909163b3c93f80ed09324a946ef8b9f014a1e7c41d87830f26556c10c861d0bf9010604b848b033e065c0c58384805b010428f802c808316542cd8b91197a2dc2016c041012e122c01690810a8615840ca819102fe377c7678c0f1ec500b6020859b005a2dec0658336805b134402080970b361dac01284770cce1b74b389767115e00444be88bb116a217444c885922fa1a242bd840b0c7200b434f9401016a001a016c55f17ca12e4401842320ae14bc05f86fd005901062cd8b6f170e5d0c37b8aee804b132c0208575075200945b640418aea0ea401e8b5f16da5d0c37b8aea807b199c8b18fe716f500c68f08aea805311b400cc89716c100160148003012e00ac1888007007a00642d4811d00ca001417e87668057000c0154029800600a4015c02b005f133c00540298006001c2d480258eea007e2cd800b8012002c032809114cd002e5ae8009001603c4341866700a601940af801f00620f5c848817d2cc6048c2d1802525b22d4200fc02f01e21a0c0058757012e00a4023801f16a65cfc02540298eae025c017806501e2014c333868300165894b9695f50766515401486f505f6421492b812516a100be005806502be1d5c017809700820f5c848828101a2011c0b6804480830194020804a808f0c4402340538dba026c08b40318062012e5a7800f01e2199c2c88b53154e2ba436f82a480531d5c04b800b00325bb489f8028808f5bb400c403180620194020c5a301e21b7400585a916a6064c1d995a515d100c608e80f0805f16a42d78ba6805303c45a982ab1699002e5748b1f01e2002c5da8aa680172ba458f83db01e2002c5a786dd2d560022012caa70a0203c2011c73f0d3a0802010c3b70049007e1eb91a91399007647680fc802f009c00ac065002a005c00e801f0046025c0104023812e0014188866707ae031400c82fd1476517c4638787283a003c01e4021862202bc00c401f803a005c00a83d700ca0f9c04b811516622b944948b22803b005c032801d07ce038200ec0150035005e00b81070722005404b8017022a165406c80c701d2023ca2286e101f9005e00a801714ae005400b83d7017a0c8c57d40178d060f5c00b800f0cce0f5c51d945f118e1e1ca0e8a48802b0194048811307ae01940018091001e132c5908aeb148e5af45af40118dba5d9c946934e8017003c0044005800a58d4002800b14fa061c05b400b80062a1c00480e514d2057c0029091145e0eec3418a6f0dee22c2002c00300120f5c0728085118e1e1c00288f514d100160728667001e507453c40038006007401483c923e209f4055869d0006421403280792c7205b4002815f026a594a002c06504fa02ac0018009005200140df801124ba4cc492c961e80070194001800b002a02e4010401580120fac005801f000a58fc0af82812c8602e437f869d04fa008c038963902da4cc406486c1060e01ec06880150c2a0102005c04700621a74017827d07d24944032815f26621b0414095db001200a4002859b0daa58e405c91f10156122c00186ff0eae1d0c1c880410c2a587c92c830b01f6008c038893f03660c1ca0f95b110c6012c87183c7033e03b402983e31f5a002c05d4053906a20cc3c987cd2215012e0ec87d30fb21f2c418910b07c646441b5824f1fa5011e018869d00ca057c998800907d200a40029251017200bc05580030eae0e4402086152c3e496401181b3012605dc08c83e28083044c2658aa9148e5fe45b240318062000c05b403585ba43f4ac24029800601f4af78065017202da010ca890011007e0018009006201f4af78a8880070b0c001801d806a0c42001c01d00060b0c00f963f278200841e4876d005205ec848401f8012007c17e806501723d2a00ec0750dfe0104a868009003e))) (q (ReplayFast.packedGroup 4 0x199c3a688b5215e45f4032800d2f3a0e5c53b86412c720062007c01d000e006c00b800f0016132c5238b5f00ca003437f83332c7658e42d18b6127ee0044bb7925e803b001c00b800b1312132c45a90af14ee4784697401b801a001c0058017005e262403288b522fa132c00d8a77002e002c4c484cb000e22d485780308037008cb1c8028802f0e440058021001e005c00384cb16bd005e005866709b2507445a917d01ea22d48be800d000e002c37f866716ca177c00b846d0072423453b85a32c76019200bc00700160ee452383b307220084017867b016a01a436e8007005e00340118a7716ca19ec45e88890dfe1cfc575832302e656a45b08b670d2a54ac0b88033087609e404a400d800e0094005400780ca02441c8800b012e0034013833300365d9c00b88b5000e45f400e8b870022497cbb7857c803b033c01785c72c51006e2ba8091012e0454017800b009a2decb7480510002171c5b7400d80ca007c00680170aea024400d80730b46002cbb388bd11021b74017867b016a11dc24e92a508162e7c2f68b988037002cbb388bb10b21b74017867b016a024400085c7170e1a242059654802f002c36e8065012200bcb3885a9288a00042e38aee801b0244017800b001a16a400085c716de032ca2b400dae4200ba005c1070b2a) (q (ReplayFast.packedGroup 3 0x2abc36f909b28aa4a4c45e83d70252220414080a3211e05b402a8b8914ca425498b8b8b0816185434c8037002616d2006c0152c69001e0158005805e16540028001008600040028b910016007c5b886dd06a90016000800500ca0244b7840058b2a00ba000c02f001601940008003010e057c0028025014644fc4aa80cf0d3e423c0b683e708ee0954ba981d11d2e004c2e38034800301942658007005e002c590800d01222cc42d4945701c60002006c00b0dba1b7c0508b22800f132c00b800b0cce1d34032800f001a001c554831d00320044003807680331b7cb1c8b6102e62baa008c00f000e2aa418e80170016) (ReplayFast.packedGroup 1 0x4802f0b2a00140038065001a057c0018001005e002c3338b91149a1a0c57886f7082e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38675 : (runProg 6 (evenMask 217) (s38675,get4 s38675 0) p38675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h32 h40 h48 h64 h78 h91 h96 h110 h112 h114 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38675 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7573,(R u1 Z4 1)⟩,⟨Z885,(R (R (R Z4986 u15 15) u32 32) u96 96),Z885,Z885⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6915,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z173 68),Z3780,(R Z7847 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),Z6302,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2807 53),Z7074,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4240 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R Z5446 u91 91),Z1195,Z1195⟩,⟨Z2164,(R Z6568 u64 64),Z2164,Z2164⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7224,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4472,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1396,(R (R Z5620 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2320 u46 46),Z6771,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,Z7641,(R u65 Z23 65)⟩,⟨Z930,(R Z5031 u15 15),Z930,Z930⟩,⟨(R Z1764 u114 114),Z6066,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2679,Z6954,Z2679,Z2679⟩⟩,⟨⟨Z228,Z3833,Z228,Z228⟩,⟨Z1108,(R (R Z5327 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u40 Z1982 40),Z6358,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u40 Z2878 40),Z7109,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z490,(R (R (R Z4317 u32 32) u91 91) u96 96),Z490,Z490⟩,⟨(R u57 Z1245 57),(R (R Z5510 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2191,Z6682,Z2191,Z2191⟩,⟨(R u124 Z3095 124),Z7262,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4556,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1476,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1476,Z1476⟩,⟨(R (R u110 Z2395 110) u112 112),Z6804,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,⟨Z3376,Z7442,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3637,Z7680,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z5104,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,Z6142,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6996,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3879,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1128,(R Z5359 u120 120),Z1128,Z1128⟩,⟨(R Z2028 u104 104),Z6430,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u121 Z2934 121),(R Z7144 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4422 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1302,Z5551,Z1302,Z1302⟩,⟨Z2222,Z6722,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7306 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z747,(R Z4719 u120 120),Z747,Z747⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5703 u120 120),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2442,Z6837,Z2442,Z2442⟩,⟨Z3424,Z7486,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3722,Z7761,(R u4 Z150 4)⟩,⟨(R u68 Z1013 68),Z5157,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6224,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z7042,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4107 u15 15) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1163,(R Z5413 u120 120),Z1163,Z1163⟩,⟨(R u121 Z2117 121),Z6494,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),(R Z7187 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1334,(R (R Z5599 u32 32) u96 96),Z1334,Z1334⟩,⟨(R u48 Z2243 48),(R Z6747 u64 64),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3235 u64 64),Z7390,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z811,(R Z4951 u15 15),Z811,Z811⟩,⟨(R (R Z1574 u15 15) u32 32),Z5794,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,Z7520,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7581,(R u1 Z10 1)⟩,⟨Z895,(R Z4991 u15 15),Z895,Z895⟩,⟨Z1706,Z5994,Z1706,Z1706⟩,⟨Z2649,(R Z6931 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z180 1),Z3789,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨Z1919,Z6310,Z1919,Z1919⟩,⟨(R u53 Z2817 53),(R Z7081 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,(R (R Z4264 u32 32) u96 96),Z436,Z436⟩,⟨(R (R Z1208 u8 8) u32 32),(R (R Z5460 u91 91) u120 120),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨Z2171,Z6594,Z2171,Z2171⟩,⟨(R u121 Z3039 121),Z7228,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4499 u120 120),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z5626 u32 32) u96 96) u114 114),(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,⟨(R u110 Z2328 110),Z6780,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3337,Z7423,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7645,(R u65 Z27 65)⟩,⟨Z942,(R (R Z5053 u15 15) u120 120),Z942,Z942⟩,⟨Z1787,Z6090,Z1787,Z1787⟩,⟨(R u124 Z2700 124),Z6964,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),Z3840,(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨Z1116,(R (R Z5341 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2003,Z6374,Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z7116,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4322 u91 91),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1270 121),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,(R Z6706 u64 64),Z2204,Z2204⟩,⟨(R u124 Z3099 124),Z7275,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z735,(R Z4600 u114 114),Z735,Z735⟩,⟨Z1495,(R Z5657 u114 114),Z1495,Z1495⟩,⟨(R u48 Z2404 48),Z6818,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,(R Z7452 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7688,Z88⟩,⟨(R u4 Z984 4),(R (R Z5117 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z6164,Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z7008 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z321,Z3883,Z321,Z321⟩,⟨Z1135,(R Z5376 u114 114),Z1135,Z1135⟩,⟨(R u40 Z2033 40),(R Z6448 u64 64),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z2938 121),Z7165,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4427 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1313,(R (R Z5573 u114 114) u120 120),Z1313,Z1313⟩,⟨Z2228,Z6732,Z2228,Z2228⟩,⟨(R Z3180 u64 64),(R Z7331 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z751,(R (R (R Z4908 u15 15) u32 32) u96 96),Z751,Z751⟩,⟨(R u78 Z1534 78),(R Z5721 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2446,Z6843,Z2446,Z2446⟩,⟨Z3430,Z7493,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3735,Z7779,(R u68 Z161 68)⟩,⟨Z1023,(R (R Z5195 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z6242,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z7051,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,(R (R Z4140 u32 32) u96 96),Z387,Z387⟩,⟨Z1169,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6522,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7200,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1338,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1338,Z1338⟩,⟨(R u124 Z2271 124),Z6751,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3245,Z7399,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4958 u15 15) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R Z5823 u114 114),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6891,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z7529,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨(R Z914 u114 114),(R Z5004 u15 15),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1735,Z6018,Z1735,Z1735⟩,⟨Z2661,Z6935,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z207 65),Z3803,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1093,(R Z5262 u114 114),Z1093,Z1093⟩,⟨(R Z1949 u46 46),Z6322,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),Z7093,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4292 u114 114),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5483 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2176,Z6610,Z2176,Z2176⟩,⟨(R u124 Z3087 124),Z7238,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4509,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1447,(R (R Z5631 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6784,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3352,Z7427,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,(R Z7651 u64 64),(R u65 Z31 65)⟩,⟨Z956,Z5072,Z956,Z956⟩,⟨Z1794,Z6110,Z1794,Z1794⟩,⟨(R u53 Z2722 53),Z6972,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3866,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1120,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1120,Z1120⟩,⟨Z2020,(R Z6398 u64 64),Z2020,Z2020⟩,⟨(R u57 Z2922 57),Z7126,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4362 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1282 u91 91),(R (R Z5520 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2211,Z6713,Z2211,Z2211⟩,⟨(R u124 Z3103 124),Z7290,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z739,Z4614,Z739,Z739⟩,⟨Z1499,(R Z5681 u114 114),Z1499,Z1499⟩,⟨Z2412,Z6822,Z2412,Z2412⟩,⟨Z3390,Z7459,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,(R Z7704 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5122 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z6178,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z7028,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z328,(R Z3959 u120 120),Z328,Z328⟩,⟨Z1151,(R Z5384 u114 114),Z1151,Z1151⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6455,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u121 Z2942 121),(R Z7172 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R (R Z4431 u32 32) u96 96),Z599,Z599⟩,⟨Z1319,(R (R Z5589 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2235,Z6737,Z2235,Z2235⟩,⟨(R u110 Z3200 110),Z7338,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z755,(R (R Z4933 u15 15) u120 120),Z755,Z755⟩,⟨(R u78 Z1545 78),(R (R Z5739 u114 114) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2450 u112 112),Z6861,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3446,Z7502,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3741,(R Z7795 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R (R Z5218 u91 91) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),Z6274,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z7066,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4187,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1177,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1177,Z1177⟩,⟨Z2136,(R Z6532 u64 64),Z2136,Z2136⟩,⟨Z2999,Z7207,Z2999,Z2999⟩⟩,⟨⟨Z639,(R (R Z4461 u32 32) u96 96),Z639,Z639⟩,⟨Z1347,(R (R Z5609 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u124 Z2284 124),Z6757,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3258,Z7403,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z854 65),(R Z4971 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5871 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2585,Z6899,Z2585,Z2585⟩,⟨Z3527,(R Z7545 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z7631 u64 64),(R u1 Z18 1)⟩,⟨Z921,(R (R Z5017 u15 15) u120 120),Z921,Z921⟩,⟨Z1760,Z6038,Z1760,Z1760⟩,⟨Z2669,Z6944,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z214 65),Z3827,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1103,(R Z5281 u120 120),Z1103,Z1103⟩,⟨(R u110 Z1968 110),(R Z6346 u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2845 117),Z7105,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z476,Z4309,Z476,Z476⟩,⟨Z1235,(R (R Z5504 u91 91) u120 120),Z1235,Z1235⟩,⟨(R u110 Z2181 110),Z6642,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u124 Z3091 124),Z7254,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4538 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1472,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1472,Z1472⟩,⟨(R u110 Z2391 110),Z6795,(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3359,(R Z7433 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,Z7665,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),(R Z5088 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1803,Z6126,Z1803,Z1803⟩,⟨(R u53 Z2728 53),(R Z6981 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1124,(R (R Z5351 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2024 u104 104),Z6410,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2930 121),Z7132,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4372 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1294,Z5531,Z1294,Z1294⟩,⟨Z2217,Z6718,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7295,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z743,(R (R Z4680 u114 114) u120 120),Z743,Z743⟩,⟨Z1509,(R (R Z5694 u114 114) u120 120),Z1509,Z1509⟩,⟨Z2438,(R Z6828 u64 64),Z2438,Z2438⟩,⟨Z3417,(R Z7467 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,(R Z7732 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z5136,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z6202,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2748 117),Z7038,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z333,(R (R (R Z4071 u15 15) u32 32) u96 96),Z333,Z333⟩,⟨Z1158,Z5396,Z1158,Z1158⟩,⟨(R u57 Z2089 57),(R Z6489 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,Z7177,Z2946,Z2946⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4437 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1328,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1328,Z1328⟩,⟨Z2239,Z6741,Z2239,Z2239⟩,⟨Z3228,(R Z7361 u64 64),Z3228,Z3228⟩⟩,⟨⟨(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32),(R Z4943 u15 15),(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32),(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32)⟩,⟨Z1564,(R Z5749 u120 120),Z1564,Z1564⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6875,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3472,Z7510,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,(R Z7817 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R (R Z5237 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R Z6292 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z7070,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4204 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1181,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨(R Z2157 u46 46),Z6550,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3013 57),Z7215,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4465 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1358,(R (R Z5615 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2313,Z6765,Z2313,Z2313⟩,⟨Z3263,Z7411,Z3263,Z3263⟩⟩,⟨⟨Z875,(R (R (R Z4981 u15 15) u32 32) u96 96),Z875,Z875⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2634,Z6905,Z2634,Z2634⟩,⟨Z3538,(R Z7565 u64 64),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7576,(R u1 Z7 1)⟩,⟨Z887,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z887,Z887⟩,⟨(R u65 Z1698 65),Z5982,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z6916 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z174 68),Z3782,(R Z7852 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z6303,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),Z7075,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4256 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1203 u8 8) u32 32),(R (R Z5448 u91 91) u114 114),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z2166,Z6570,Z2166,Z2166⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7225,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4476,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u110 Z2323 110),Z6776,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3321,Z7420,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7642 u64 64),(R u65 Z24 65)⟩,⟨Z935,(R (R Z5032 u15 15) u120 120),Z935,Z935⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R Z2690 u60 60),Z6957,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),Z3835,(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1113,Z5329,Z1113,Z1113⟩,⟨(R u40 Z1984 40),Z6362,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2881 u64 64),Z7110,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z4318 u32 32) u91 91) u96 96),Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R Z5511 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z6686 u64 64),Z2194,Z2194⟩,⟨(R u124 Z3096 124),(R Z7264 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z732,(R Z4567 u114 114),Z732,Z732⟩,⟨Z1479,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1479,Z1479⟩,⟨Z2401,(R Z6805 u64 64),Z2401,Z2401⟩,⟨Z3378,(R Z7443 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R Z7681 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z5114,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z7000 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,⟨Z1129,Z5362,Z1129,Z1129⟩,⟨Z2029,Z6438,Z2029,Z2029⟩,⟨(R u121 Z2935 121),Z7150,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4423 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1305,(R Z5555 u120 120),Z1305,Z1305⟩,⟨Z2223,Z6728,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7308,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z748,(R Z4720 u120 120),Z748,Z748⟩,⟨Z1531,(R Z5704 u120 120),Z1531,Z1531⟩,⟨Z2443,(R Z6838 u64 64),Z2443,Z2443⟩,⟨Z3425,(R Z7487 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,(R Z7762 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),Z5164,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6226,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z7043,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4108 u15 15) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,(R Z5414 u120 120),Z1164,Z1164⟩,⟨(R u121 Z2119 121),Z6498,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2955 57),Z7189,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1335,(R (R Z5600 u32 32) u96 96),Z1335,Z1335⟩,⟨(R u48 Z2247 48),Z6748,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3237,(R Z7396 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5795,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6885,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z7522,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z7586,(R u1 Z11 1)⟩,⟨Z901,(R Z4992 u15 15),Z901,Z901⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨Z2658,Z6932,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3792,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1087,Z5257,Z1087,Z1087⟩,⟨Z1924,Z6314,Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z7083,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z4268,Z440,Z440⟩,⟨Z1209,(R (R Z5469 u91 91) u120 120),Z1209,Z1209⟩,⟨(R u110 Z2173 110),(R Z6598 u64 64),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u124 Z3084 124),Z7230,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4500 u120 120),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u124 Z1435 124),(R (R Z5627 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2334,Z6781,Z2334,Z2334⟩,⟨Z3339,Z7424,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7647,(R u65 Z28 65)⟩,⟨Z944,(R Z5058 u91 91),Z944,Z944⟩,⟨Z1788,(R Z6098 u64 64),Z1788,Z1788⟩,⟨(R u124 Z2701 124),Z6966,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z256 78),Z3841,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1117,(R (R Z5342 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2014,Z6382,Z2014,Z2014⟩,⟨(R u57 Z2918 57),(R Z7117 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4334 u91 91),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6708 u64 64),Z2207,Z2207⟩,⟨(R u124 Z3100 124),(R Z7277 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z736,(R Z4606 u120 120),Z736,Z736⟩,⟨Z1496,Z5662,Z1496,Z1496⟩,⟨(R u48 Z2406 48),Z6819,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,Z7453,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,Z7695,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5118 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),(R Z6166 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z7015 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z322,Z3884,Z322,Z322⟩,⟨Z1136,(R Z5378 u120 120),Z1136,Z1136⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6450,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u121 Z2939 121),(R Z7166 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4428 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1315,(R Z5583 u120 120),Z1315,Z1315⟩,⟨Z2230,Z6733,Z2230,Z2230⟩,⟨(R (R Z3181 u46 46) u64 64),Z7333,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z752,(R (R (R Z4924 u15 15) u32 32) u96 96),Z752,Z752⟩,⟨Z1535,Z5724,Z1535,Z1535⟩,⟨Z2447,Z6845,Z2447,Z2447⟩,⟨Z3441,Z7496,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3737,(R Z7781 u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z5197,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1865 u104 104),Z6254,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2757 53),(R Z7052 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4171,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1172,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6526,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7201 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1339,(R (R Z5606 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u124 Z2276 124),Z6752,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3246,Z7400,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4965 u15 15) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,(R Z5834 u120 120),Z1595,Z1595⟩,⟨Z2576,Z6892,Z2576,Z2576⟩,⟨Z3498,(R Z7530 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z7617 u64 64),(R u1 Z15 1)⟩,⟨(R Z915 u114 114),(R (R Z5006 u15 15) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1736,Z6022,Z1736,Z1736⟩,⟨Z2665,Z6937,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3806,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1094,Z5263,Z1094,Z1094⟩,⟨(R u110 Z1955 110),Z6330,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2822 53),(R Z7094 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z4296,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5484 u91 91) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2177,Z6622,Z2177,Z2177⟩,⟨(R u124 Z3088 124),Z7240,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4511,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1450,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1450,Z1450⟩,⟨(R u110 Z2382 110),Z6785,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3353,Z7429,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3608,Z7652,(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R (R Z5075 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1797,Z6114,Z1797,Z1797⟩,⟨(R u53 Z2724 53),Z6974,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3868,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1121,(R (R Z5347 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2021,(R Z6400 u64 64),Z2021,Z2021⟩,⟨(R u57 Z2926 57),(R Z7127 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z541,(R (R Z4369 u32 32) u96 96),Z541,Z541⟩,⟨Z1288,Z5521,Z1288,Z1288⟩,⟨Z2212,Z6714,Z2212,Z2212⟩,⟨(R u124 Z3104 124),(R Z7291 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z740,(R Z4636 u120 120),Z740,Z740⟩,⟨Z1500,Z5682,Z1500,Z1500⟩,⟨Z2413,Z6824,Z2413,Z2413⟩,⟨Z3412,(R Z7460 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,Z7710,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z6182,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2744 117),(R Z7030 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z329,(R (R Z4064 u15 15) u91 91),Z329,Z329⟩,⟨Z1155,(R Z5386 u120 120),Z1155,Z1155⟩,⟨(R u40 (R Z2053 u8 8) 40),Z6456,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u121 Z2943 121),Z7173,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R (R Z4432 u32 32) u96 96),Z618,Z618⟩,⟨Z1322,(R (R Z5590 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2236,Z6738,Z2236,Z2236⟩,⟨(R u110 Z3204 110),Z7341,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z756,(R (R Z4937 u15 15) u91 91),Z756,Z756⟩,⟨(R u78 Z1546 78),(R Z5741 u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2451 u112 112),(R Z6862 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3469,Z7503,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,Z7801,(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),Z6282,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),(R Z7067 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4188,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1178,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),Z1178,Z1178⟩,⟨Z2145,Z6534,Z2145,Z2145⟩,⟨(R u57 Z3010 57),Z7212,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z640,(R (R Z4462 u32 32) u96 96),Z640,Z640⟩,⟨Z1348,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1348,Z1348⟩,⟨(R Z2290 u112 112),Z6761,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3259,Z7408,Z3259,Z3259⟩⟩,⟨⟨Z859,(R (R Z4975 u15 15) u120 120),Z859,Z859⟩,⟨(R (R Z1602 u91 91) u96 96),Z5895,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2613,(R Z6900 u64 64),Z2613,Z2613⟩,⟨Z3530,(R Z7551 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,Z7633,(R u65 Z20 65)⟩,⟨Z922,(R Z5021 u15 15),Z922,Z922⟩,⟨(R Z1761 u114 114),Z6042,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2672,(R Z6945 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3828,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1104,(R Z5288 u120 120),Z1104,Z1104⟩,⟨(R u110 Z1970 110),(R Z6348 u64 64),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2846 117),(R Z7106 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4310,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1239 57),(R (R Z5505 u91 91) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2182,Z6646,Z2182,Z2182⟩,⟨(R u124 Z3092 124),Z7255,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4539 u120 120),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1473,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1473,Z1473⟩,⟨(R u110 (R u78 Z2392 78) 110),Z6797,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,⟨Z3372,Z7434,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R Z7666 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,Z6130,Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z6989,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z3876,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1125,Z5352,Z1125,Z1125⟩,⟨(R Z2025 u104 104),Z6414,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u121 Z2931 121),Z7135,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4407 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1296,Z5534,Z1296,Z1296⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7296,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z744,(R Z4695 u120 120),Z744,Z744⟩,⟨Z1518,(R Z5696 u114 114),Z1518,Z1518⟩,⟨Z2439,Z6831,Z2439,Z2439⟩,⟨Z3418,Z7472,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3713,(R Z7740 u64 64),(R u4 Z143 4)⟩,⟨(R u68 Z1008 68),Z5146,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z6206,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2749 117),Z7039,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1160,(R (R Z5404 u114 114) u120 120),Z1160,Z1160⟩,⟨(R u57 Z2095 57),(R Z6490 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),Z7180,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4438 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1329,(R (R Z5596 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2240,Z6743,Z2240,Z2240⟩,⟨(R Z3232 u64 64),Z7368,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4944 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1566,(R Z5757 u120 120),Z1566,Z1566⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6876,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3473,(R Z7511 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R Z7826 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),Z6294,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z7071,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z6558,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3014 57),Z7216,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4466 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1363,(R (R Z5616 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2316 u46 46),Z6766,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3291 124),Z7412,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z877,(R (R (R Z4982 u15 15) u32 32) u96 96),Z877,Z877⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6909,Z2635,Z2635⟩,⟨Z3539,(R Z7566 u64 64),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨Z888,(R (R (R Z4989 u15 15) u32 32) u96 96),Z888,Z888⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z6917,Z2647,Z2647⟩⟩,⟨⟨Z175,Z3786,Z175,Z175⟩,⟨Z1070,(R (R Z5245 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z6304,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),Z7079,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4262 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u8 8),(R Z5453 u91 91),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u110 Z2167 110),Z6582,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 Z3036 121),(R Z7226 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4480,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1418 u12 12) u60 60),(R (R Z5623 u32 32) u96 96),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u110 Z2325 110),(R Z6778 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3323,Z7421,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7643,(R u65 Z25 65)⟩,⟨Z938,(R Z5035 u15 15),Z938,Z938⟩,⟨Z1770,Z6074,Z1770,Z1770⟩,⟨(R Z2691 u60 60),(R Z6958 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z3837,(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1114,(R Z5336 u120 120),Z1114,Z1114⟩,⟨(R u40 Z1986 40),Z6366,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u57 Z2914 57),Z7111,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u57 Z1250 57),(R (R Z5512 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z6702,Z2196,Z2196⟩,⟨(R u124 Z3097 124),Z7269,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z733,(R Z4576 u120 120),Z733,Z733⟩,⟨Z1485,(R (R Z5652 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u48 Z2402 48),Z6806,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3380,Z7444,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R Z7686 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5115 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,Z6158,Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z7002,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z316,Z3881,Z316,Z316⟩,⟨Z1130,(R Z5369 u120 120),Z1130,Z1130⟩,⟨(R u40 Z2031 40),Z6442,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z2936 121),(R Z7151 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4424 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1307,(R Z5562 u120 120),Z1307,Z1307⟩,⟨Z2224,(R Z6730 u64 64),Z2224,Z2224⟩,⟨Z3158,Z7312,Z3158,Z3158⟩⟩,⟨⟨Z749,Z4731,Z749,Z749⟩,⟨(R u78 Z1532 78),Z5715,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2444,Z6839,Z2444,Z2444⟩,⟨Z3427,(R Z7488 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3732,(R Z7767 u64 64),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u68 Z1016 68),(R Z5168 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z6232 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z7045,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4127,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1165,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1165,Z1165⟩,⟨(R u121 Z2121 121),Z6502,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2956 57),Z7190,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4450 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1336,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1336,Z1336⟩,⟨(R u48 Z2253 48),Z6749,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3243,(R Z7397 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z833,(R (R Z4954 u15 15) u91 91),Z833,Z833⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5812 u120 120),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6886,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,Z7526,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z7587 u64 64),(R u1 Z12 1)⟩,⟨Z911,(R (R Z4996 u15 15) u114 114),Z911,Z911⟩,⟨Z1729,Z6002,Z1729,Z1729⟩,⟨Z2659,Z6933,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,Z5258,Z1088,Z1088⟩,⟨(R u40 Z1928 40),Z6316,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u53 Z2819 53),Z7084,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4275,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1211,(R Z5473 u91 91),Z1211,Z1211⟩,⟨(R u110 Z2174 110),(R Z6600 u64 64),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u124 Z3085 124),Z7235,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4506,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u124 Z1436 124),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2347,Z6782,Z2347,Z2347⟩,⟨Z3341,Z7425,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3601,Z7649,(R u65 Z29 65)⟩,⟨Z947,Z5059,Z947,Z947⟩,⟨Z1789,(R Z6100 u64 64),Z1789,Z1789⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6970 u64 64),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u78 Z262 78),Z3854,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1118,(R (R Z5343 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2016,Z6390,Z2016,Z2016⟩,⟨(R u57 Z2920 57),Z7118,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z526,(R (R Z4354 u91 91) u120 120),Z526,Z526⟩,⟨(R u121 Z1279 121),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,(R Z6710 u64 64),Z2209,Z2209⟩,⟨(R u124 Z3101 124),Z7285,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z737,(R Z4607 u120 120),Z737,Z737⟩,⟨Z1497,(R Z5674 u114 114),Z1497,Z1497⟩,⟨(R u48 Z2407 48),Z6820,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3386,Z7456,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R Z7696 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5119 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z6168 u64 64),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2741 117),Z7017,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z323,Z3885,Z323,Z323⟩,⟨Z1137,Z5381,Z1137,Z1137⟩,⟨(R u40 Z2042 40),Z6453,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2940 121),Z7170,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4429 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1316,(R (R Z5587 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2233,Z6734,Z2233,Z2233⟩,⟨(R (R Z3182 u46 46) u64 64),Z7334,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z753,(R Z4925 u15 15),Z753,Z753⟩,⟨(R u78 Z1536 78),Z5731,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2448 u112 112),(R Z6847 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3443,(R Z7500 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3738,Z7788,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z5204 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6262,Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z7053,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4175 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1174,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨(R u121 Z2128 121),Z6528,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),Z7204,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z637,(R (R (R Z4455 u32 32) u96 96) u120 120),Z637,Z637⟩,⟨Z1340,(R (R Z5607 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u124 Z2278 124),Z6753,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3247,Z7401,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1599,Z5837,Z1599,Z1599⟩,⟨Z2581,Z6893,Z2581,Z2581⟩,⟨Z3501,Z7531,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,Z7625,(R u1 Z16 1)⟩,⟨(R Z916 u114 114),(R (R Z5008 u15 15) u120 120),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1738,(R Z6026 u64 64),Z1738,Z1738⟩,⟨Z2666,Z6938,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3808,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1098,(R Z5264 u120 120),Z1098,Z1098⟩,⟨(R u110 Z1959 110),Z6338,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2843 117),Z7095,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4299 u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5495 u91 91) u114 114) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2178,(R Z6626 u64 64),Z2178,Z2178⟩,⟨(R u124 Z3089 124),Z7246,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4512,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1453,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),Z1453,Z1453⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6791,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3355,Z7431,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,(R Z7659 u64 64),(R u65 Z33 65)⟩,⟨Z966,Z5076,Z966,Z966⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z6977,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3873,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1122,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1122,Z1122⟩,⟨Z2022,Z6402,Z2022,Z2022⟩,⟨(R u57 Z2927 57),Z7128,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4370 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1290,Z5524,Z1290,Z1290⟩,⟨Z2215,Z6715,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z741,Z4642,Z741,Z741⟩,⟨Z1505,(R Z5683 u120 120),Z1505,Z1505⟩,⟨Z2415,Z6826,Z2415,Z2415⟩,⟨Z3413,Z7461,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R Z7717 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z6194,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z7035 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z330,(R (R (R Z4069 u15 15) u32 32) u96 96),Z330,Z330⟩,⟨Z1156,Z5389,Z1156,Z1156⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨(R u121 Z2944 121),Z7174,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z619,(R (R Z4434 u32 32) u96 96),Z619,Z619⟩,⟨Z1325,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1325,Z1325⟩,⟨Z2237,Z6739,Z2237,Z2237⟩,⟨Z3206,(R Z7342 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z757,(R (R (R Z4939 u15 15) u32 32) u96 96),Z757,Z757⟩,⟨(R Z1548 u96 96),(R Z5743 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6864,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3470,Z7507,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3758,Z7810,(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),Z6286,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2762 53),Z7068,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4194 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1179,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1179,Z1179⟩,⟨Z2151,Z6538,Z2151,Z2151⟩,⟨(R u57 Z3011 57),Z7213,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z641,(R (R Z4463 u32 32) u96 96),Z641,Z641⟩,⟨Z1349,(R (R Z5612 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2295,Z6762,Z2295,Z2295⟩,⟨Z3260,Z7409,Z3260,Z3260⟩⟩,⟨⟨Z864,(R (R (R Z4979 u15 15) u32 32) u96 96),Z864,Z864⟩,⟨(R Z1603 u96 96),Z5923,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2621,Z6902,Z2621,Z2621⟩,⟨Z3531,Z7559,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7634,(R u65 Z21 65)⟩,⟨Z926,(R (R Z5025 u15 15) u120 120),Z926,Z926⟩,⟨(R Z1762 u114 114),Z6050,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2673,Z6947,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z219 65),Z3829,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1105,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨(R Z1973 u104 104),Z6350,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2847 117),Z7107,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z479 78),Z4312,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1242 57),(R Z5508 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R Z6650 u64 64),Z2186,Z2186⟩,⟨(R u124 Z3093 124),(R Z7256 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4540 u120 120),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1474,(R (R Z5645 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6801,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3373,Z7436,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R Z7672 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z5101 u91 91),Z970,Z970⟩,⟨Z1808,Z6134,Z1808,Z1808⟩,⟨(R u53 Z2731 53),Z6990,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z3877,(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1126,Z5354,Z1126,Z1126⟩,⟨(R Z2026 u104 104),Z6418,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2932 121),(R Z7136 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4420,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1299,(R Z5538 u120 120),Z1299,Z1299⟩,⟨Z2220,Z6720,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7304,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z745,(R Z4696 u120 120),Z745,Z745⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5697 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2440,Z6832,Z2440,Z2440⟩,⟨Z3420,Z7481,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,(R Z7747 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),Z5147,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6214,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z7040,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4080 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1161,(R Z5407 u114 114),Z1161,Z1161⟩,⟨(R u121 Z2112 121),(R Z6491 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2952 57),Z7185,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4440 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1330,(R (R Z5597 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2241,Z6745,Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R Z7376 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4946 u15 15) u114 114),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1568,(R Z5790 u114 114),Z1568,Z1568⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6877 u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3477,Z7512,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3775,(R Z7831 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),Z6298,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2805 u114 114) u120 120),Z7072,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4208,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1186,(R Z5443 u91 91),Z1186,Z1186⟩,⟨(R Z2161 u46 46),Z6562,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3015 57),Z7219,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4467 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1367,(R (R Z5617 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2318 u46 46),Z6767,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7414,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z879,(R (R (R Z4983 u15 15) u32 32) u96 96),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2636,Z6910,Z2636,Z2636⟩,⟨Z3540,Z7567,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3548,Z7578,(R u1 Z9 1)⟩,⟨Z890,(R (R (R Z4990 u15 15) u32 32) u96 96),Z890,Z890⟩,⟨(R u65 Z1703 65),Z5990,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z6920,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z176 1),Z3787,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1076,(R (R Z5246 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1917 117),Z6306,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),Z7080,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4263 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1207 u8 8) u32 32),(R Z5454 u91 91),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u110 Z2169 110),Z6590,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u121 Z3037 121),Z7227,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4490 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R Z5624 u32 32) u96 96),(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨(R u110 Z2326 110),Z6779,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3331,(R Z7422 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7644,(R u65 Z26 65)⟩,⟨Z940,(R (R Z5047 u15 15) u120 120),Z940,Z940⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨(R Z2692 u60 60),Z6959,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z253 u14 14),Z3839,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1115,(R (R Z5340 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1995,Z6370,Z1995,Z1995⟩,⟨(R u57 Z2916 57),Z7113,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6705 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3098 124),Z7270,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z734,Z4590,Z734,Z734⟩,⟨Z1487,Z5655,Z1487,Z1487⟩,⟨(R u48 Z2403 48),Z6811,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3382,Z7451,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R Z7687 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5116 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z7006,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z317,Z3882,Z317,Z317⟩,⟨Z1134,Z5371,Z1134,Z1134⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6446 u64 64),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u121 Z2937 121),(R Z7157 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4426 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1310,Z5564,Z1310,Z1310⟩,⟨Z2225,Z6731,Z2225,Z2225⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7319 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z750,Z4732,Z750,Z750⟩,⟨Z1533,Z5717,Z1533,Z1533⟩,⟨Z2445,Z6840,Z2445,Z2445⟩,⟨Z3428,Z7491,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3733,(R Z7768 u64 64),(R u68 Z160 68)⟩,⟨Z1018,Z5171,Z1018,Z1018⟩,⟨(R u68 Z1860 68),Z6234,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z7050,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4138 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1167,(R (R Z5427 u91 91) u120 120),Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z6514,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7194,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4452 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1337,(R (R Z5603 u32 32) u96 96),Z1337,Z1337⟩,⟨(R (R Z2266 u12 12) u60 60),Z6750,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3244,Z7398,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4955 u15 15) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1593,(R Z5813 u120 120),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6889,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,Z7528,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R Z7596 u64 64),(R u1 Z13 1)⟩,⟨(R Z913 u114 114),(R Z5002 u15 15),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1734,Z6010,Z1734,Z1734⟩,⟨Z2660,Z6934,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z206 65),Z3801,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1090,Z5260,Z1090,Z1090⟩,⟨(R u40 Z1937 40),Z6318,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u53 Z2820 53),Z7087,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4291 u114 114),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1229 u96 96),(R (R Z5477 u91 91) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u110 Z2175 110),Z6602,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u124 Z3086 124),(R Z7237 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4508,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u110 Z2380 110),Z6783,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3351,Z7426,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3603,Z7650,(R u65 Z30 65)⟩,⟨Z950,(R (R Z5060 u32 32) u96 96),Z950,Z950⟩,⟨Z1790,Z6106,Z1790,Z1790⟩,⟨(R u53 Z2721 53),Z6971,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3861,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1119,(R (R Z5344 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2018,Z6394,Z2018,Z2018⟩,⟨(R u57 Z2921 57),Z7120,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z532,(R (R Z4355 u91 91) u120 120),Z532,Z532⟩,⟨(R u121 Z1280 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R Z6712 u64 64),Z2210,Z2210⟩,⟨(R u124 Z3102 124),(R Z7286 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z738,(R Z4608 u120 120),Z738,Z738⟩,⟨Z1498,Z5679,Z1498,Z1498⟩,⟨(R u48 Z2409 48),Z6821,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,Z7458,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z7703,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z6174,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z7021 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z327,Z3886,Z327,Z327⟩,⟨Z1146,Z5382,Z1146,Z1146⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6454,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u121 Z2941 121),(R Z7171 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,(R (R Z4430 u32 32) u96 96),Z595,Z595⟩,⟨Z1317,(R (R Z5588 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2234,Z6736,Z2234,Z2234⟩,⟨(R Z3183 u46 46),Z7335,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z754,(R Z4929 u15 15),Z754,Z754⟩,⟨(R u78 Z1543 78),(R Z5738 u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2449 u112 112),Z6848,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3445,Z7501,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3739,(R Z7790 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1879 53),Z6266,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z7056,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4186,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1176,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1176,Z1176⟩,⟨Z2131,(R Z6530 u64 64),Z2131,Z2131⟩,⟨(R u121 Z2982 121),Z7205,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z638,(R (R (R Z4456 u32 32) u96 96) u120 120),Z638,Z638⟩,⟨Z1346,(R (R Z5608 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u124 Z2282 124),Z6756,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3257,Z7402,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z851 65),(R Z4968 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5859 u114 114) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2582,Z6896,Z2582,Z2582⟩,⟨Z3506,Z7537,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R Z7626 u64 64),(R u1 Z17 1)⟩,⟨Z917,(R Z5011 u15 15),Z917,Z917⟩,⟨Z1740,(R Z6028 u64 64),Z1740,Z1740⟩,⟨Z2667,Z6939,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z213 65),Z3823,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1101,Z5266,Z1101,Z1101⟩,⟨(R u110 Z1967 110),Z6342,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2844 117),Z7097,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4300 u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5497 u91 91) u114 114),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u110 Z2180 110),Z6634,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u124 Z3090 124),(R Z7247 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4520,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1469,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1469,Z1469⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6792 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3357,Z7432,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,Z7662,(R u65 Z34 65)⟩,⟨(R Z967 u91 91),Z5077,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,Z6122,Z1802,Z1802⟩,⟨(R u53 Z2726 53),Z6979,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨Z1123,(R (R Z5350 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2023,Z6406,Z2023,Z2023⟩,⟨(R u57 Z2929 57),Z7129,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4371 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1293,(R Z5528 u120 120),Z1293,Z1293⟩,⟨Z2216,Z6716,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7294,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z742,(R (R Z4679 u114 114) u120 120),Z742,Z742⟩,⟨Z1507,Z5686,Z1507,Z1507⟩,⟨Z2418,Z6827,Z2418,Z2418⟩,⟨Z3415,Z7466,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R Z7731 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z6198,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z7036 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z332,(R (R (R Z4070 u15 15) u32 32) u96 96),Z332,Z332⟩,⟨Z1157,(R Z5393 u120 120),Z1157,Z1157⟩,⟨(R u57 Z2086 57),Z6486,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),Z7176,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4436 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1326,(R (R Z5593 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2238,Z6740,Z2238,Z2238⟩,⟨Z3211,Z7351,Z3211,Z3211⟩⟩,⟨⟨Z758,(R Z4941 u15 15),Z758,Z758⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u48 Z2461 48),(R Z6868 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3471,Z7509,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3759,(R Z7816 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R Z6290 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z7069,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4202 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1180,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1180,Z1180⟩,⟨Z2156,Z6542,Z2156,Z2156⟩,⟨(R u57 Z3012 57),(R Z7214 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z651,(R (R Z4464 u32 32) u96 96),Z651,Z651⟩,⟨Z1355,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1355,Z1355⟩,⟨Z2310,(R Z6763 u64 64),Z2310,Z2310⟩,⟨Z3261,(R Z7410 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z873,(R (R (R Z4980 u15 15) u32 32) u96 96),Z873,Z873⟩,⟨(R (R Z1604 u91 91) u96 96),Z5954,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2623,Z6904,Z2623,Z2623⟩,⟨Z3534,(R Z7560 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,Z7635,(R u65 Z22 65)⟩,⟨Z928,(R Z5028 u15 15),Z928,Z928⟩,⟨(R Z1763 u114 114),Z6062,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2678,Z6948,Z2678,Z2678⟩⟩,⟨⟨Z225,Z3830,Z225,Z225⟩,⟨Z1107,(R (R Z5323 u91 91) u120 120),Z1107,Z1107⟩,⟨Z1977,Z6354,Z1977,Z1977⟩,⟨(R u117 Z2848 117),Z7108,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4314 u91 91),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1244 57),(R (R Z5509 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z6678,Z2189,Z2189⟩,⟨(R u124 Z3094 124),Z7257,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4548,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1475,(R (R Z5646 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6803,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3375,Z7441,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3635,Z7679,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5102 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z6138,Z1813,Z1813⟩,⟨(R u53 Z2732 53),(R Z6991 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z3878,(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1127,(R Z5357 u114 114),Z1127,Z1127⟩,⟨(R Z2027 u104 104),Z6422,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u121 Z2933 121),Z7143,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4421 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1300,(R Z5547 u120 120),Z1300,Z1300⟩,⟨Z2221,Z6721,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7305,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z746,(R Z4716 u120 120),Z746,Z746⟩,⟨(R Z1525 u14 14),Z5701,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2441,Z6836,Z2441,Z2441⟩,⟨Z3422,(R Z7482 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,(R Z7753 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R Z5153 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6222,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7041,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4104 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1162,Z5411,Z1162,Z1162⟩,⟨(R u121 Z2115 121),(R Z6492 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2953 57),Z7186,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1331,(R (R Z5598 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7382 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4950 u15 15),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1571,(R Z5792 u120 120),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6882 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3486,Z7514,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3778,(R Z7832 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z6301,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z7073,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),Z4212,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1189,(R Z5445 u91 91),Z1189,Z1189⟩,⟨(R u110 Z2163 110),(R Z6566 u64 64),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7220,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4468 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1394,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1394,Z1394⟩,⟨(R Z2319 u46 46),Z6768,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,Z7415,Z3317,Z3317⟩⟩,⟨⟨Z882,(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6914,Z2639,Z2639⟩,⟨Z3543,Z7568,Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38675 ok38675)
