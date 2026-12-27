import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s36154 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 81373390077966) (lf 90117)) (node (lf 3288670245) (lf 8926396470) (lf 999902483180912688) (lf 3288670245)) (node (lf 121510062301381) (lf 136353133035596) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 1022395190134030348) (lf 909387) (lf 909387))) (node (node (lf 1646725) (lf 3441009) (lf 7674593213570546450452) (lf 1646725)) (node (lf 11879702697) (lf 1135030260326170720) (lf 127557845188696) (lf 11879702697)) (node (lf 1008921229322158224) (lf 1117004865827602476) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312604388730732592) (lf 16845553686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940557) (lf 7516422149) (lf 127553416003606) (lf 14026940557)) (node (lf 1414163272303001642) (lf 918833285130780700) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 66526963769417) (lf 8412634130898297126964) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528305946681) (lf 846777891659677752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12483518610) (lf 117656670355500) (lf 7969876233336327274528) (lf 12483518610)) (node (lf 15369609413) (lf 442412) (lf 15369609413) (lf 15369609413)) (node (lf 1876195) (lf 9371954898024021098554) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 6051207673089068548108) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3457357) (lf 7969732108252646506510) (lf 1138823)) (node (lf 8560118009301034123428) (lf 102263507779642) (lf 7305757431078695960632) (lf 8560118009301034123428)) (node (lf 44535523139655) (lf 125359358771296) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859755) (lf 124809469067276) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3473785) (lf 107762072190996) (lf 11476770955)) (node (lf 31339638464533) (lf 1117019159478976517) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161584277) (lf 1144039658134208556) (lf 14161584277) (lf 14161584277)) (node (lf 2007219) (lf 1022413883174158368) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 12080685108) (lf 990888685379911706) (lf 12013723795)) (node (lf 68723570860085) (lf 1026922976333217820) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272217) (lf 9371981916323250487348) (lf 15101272217) (lf 15101272217)) (node (lf 9187586568371679461560) (lf 15235252284) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 837765192095219717) (lf 91270471270436) (lf 1318945)) (node (lf 8486466154191170060422) (lf 113261375242286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 9150548943038434689100) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277083) (lf 990879888347234316) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1220741) (lf 3342681) (lf 118756785979406) (lf 1220741)) (node (lf 33538124849165) (lf 1117004865827602437) (lf 108864268189756) (lf 33538124849165)) (node (lf 131406606491847) (lf 16912449648) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484325) (lf 1044959917650018318) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174300680324) (lf 3539327) (lf 8559982887014198624278) (lf 79174300680324)) (node (lf 103916265447573) (lf 12482723868) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854576788) (lf 1008901980485500974) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566565) (lf 1022418281489170468) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256777027746147745798) (lf 15033171975) (lf 1044957169676255258) (lf 10256777027746147745798)) (node (lf 17114292399) (lf 1026933971449659420) (lf 17114292399) (lf 17114292399)) (node (lf 140202833862863) (lf 1035945568885194806) (lf 140202833862863) (lf 140202833862863)) (node (lf 1139548161054572732) (lf 13959454800) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11476983971) (lf 1144009971790233646) (lf 999913477492047908) (lf 11476983971)) (node (lf 14564270279) (lf 126455917625396) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 9371954913417183887446) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 91268860657676) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335877) (lf 3506533) (lf 84672327663636) (lf 335877)) (node (lf 97318524477583) (lf 1008923973201428566) (lf 14765555780) (lf 97318524477583)) (node (lf 62127843418129) (lf 1135006070465789996) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 138003608666132) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 102258473926661) (lf 6936804516513626652694) (lf 1140973581)) (node (lf 66524279136309) (lf 113254932512796) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 9298194936729743179822) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 936839988602601510) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 17046683653) (lf 990888685782564896) (lf 5973155865)) (node (lf 13356277955) (lf 1144037459110920220) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7600977394952135344186) (lf 123710025212065) (lf 123710025212065)) (node (lf 3482023) (lf 5903597691702104670220) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682362613892) (lf 1116991672560844852) (lf 990906278371524646) (lf 1026919682362613892)) (node (lf 13893198019) (lf 112162668904506) (lf 13893198019) (lf 13893198019)) (node (lf 108807751456828358694338600) (lf 9298194966416557129828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375413) (lf 103363488743436) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 6936669404126758780942) (lf 155655)) (node (lf 7046832169) (lf 138547391594550) (lf 990899681972748336) (lf 7046832169)) (node (lf 121510062301325) (lf 123159127523406) (lf 121510062301325) (lf 121510062301325)) (node (lf 614443) (lf 1022405085738827788) (lf 614443) (lf 614443))) (node (node (lf 1384601) (lf 3539313) (lf 999895884231999508) (lf 1384601)) (node (lf 3691421747) (lf 125351842578437) (lf 3691421747) (lf 3691421747)) (node (lf 680003) (lf 113257214492716) (lf 680003) (lf 680003)) (node (lf 958515) (lf 1022418280818081818) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 136347495137287) (lf 6936696432321592819738) (lf 7674638256168252850316)) (node (lf 1414162721943142426) (lf 98963563118620) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449987498008) (lf 927840486801653812) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 13872496543863466033208) (lf 1022431476971077688) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888236565) (lf 125353251864620) (lf 108862389141536) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 14362001452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1116994970223247418) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 6051225687487578062860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3408207) (lf 91268994875406) (lf 1335435)) (node (lf 3959808043) (lf 1144016568389681157) (lf 108863999754296) (lf 3959808043)) (node (lf 100949364581849158054887438) (lf 138553498501216) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9224444023323630321834) (lf 16845471756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 3391869) (lf 118757188632596) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 138546787516421) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 136347495825452) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 1022424878290599968) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 1105974) (lf 999900282681229338) (lf 7748434236364146507923)) (node (lf 33538661785629) (lf 1144016568389681180) (lf 33538661785629) (lf 33538661785629)) (node (lf 5570650139) (lf 9372062981116543303732) (lf 5570650139) (lf 5570650139)) (node (lf 2089211) (lf 15235317828) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 927837185984806917) (lf 7969786163542802956324) (lf 1297089471455625232)) (node (lf 4899528773) (lf 126455514972206) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 9150611993433217990732) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 6493992581253686394892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3473755) (lf 5682272796012252938260) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1144026464464650316) (lf 122060556173372) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 139654889193596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 1022401787740766228) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 136348368306183) (lf 7674566193072293806102) (lf 1171471)) (node (lf 6936804533563976614036) (lf 15033171996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 8264979110216524578862) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 1022431475628900388) (lf 16712114405) (lf 16712114405))) (node (node (lf 117657945956486) (lf 15436144742) (lf 6936714450018637217824) (lf 117657945956486)) (node (lf 1548449) (lf 1008923970718318620) (lf 1548449) (lf 1548449)) (node (lf 139653010940118) (lf 1026943867054456886) (lf 139653010940118) (lf 139653010940118)) (node (lf 210015244697710) (lf 124809469689944) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1351717) (lf 918833285130780677) (lf 127554355527716) (lf 1351717)) (node (lf 15638012101) (lf 139650057355316) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1035945569556414550) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 990888684440387596) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598033) (lf 3424615) (lf 7231844334202947633172) (lf 598033)) (node (lf 96218744414351) (lf 117655261069317) (lf 122060556255302) (lf 96218744414351)) (node (lf 101553901350691461298454544) (lf 123151745204268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040714415) (lf 1022401787874983958) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214731789) (lf 112155286536199) (lf 103364159832086) (lf 2214731789)) (node (lf 94300641405253634983526424) (lf 126450682658844) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068487) (lf 9372062977818008420398) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800631) (lf 15235072038) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 95666437472300) (lf 7674674284960909033504) (lf 14563877015)) (node (lf 14161600707) (lf 1144039658134208540) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 918836586081779770) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 5682263784414951669772) (lf 3178761) (lf 3178761))) (node (node (lf 56628540203047) (lf 1144013270325116980) (lf 118758396592166) (lf 56628540203047)) (node (lf 42336231399437) (lf 125356808634426) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 9298276031209849946212) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408183) (lf 999913475881435148) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 6493974567954688507918) (lf 548875)) (node (lf 12416524455) (lf 139647037456438) (lf 999913478297354288) (lf 12416524455)) (node (lf 130306960629901) (lf 138552290541646) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 1022418279878557708) (lf 2056429) (lf 2056429))) (node (node (lf 1138699) (lf 3473779) (lf 101165002326036) (lf 1138699)) (node (lf 12148170915) (lf 1117018060839911524) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 117655261069356) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 1022431474957811738) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 139646903238684) (lf 6936714446720102334490) (lf 5570207763)) (node (lf 103916399648923) (lf 112155286749212) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 1008905280094470196) (lf 14564384969) (lf 14564384969)) (node (lf 136905775325369) (lf 1022424880169648188) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537051025429) (lf 136347495268357) (lf 999917875270189088) (lf 33537051025429)) (node (lf 118211393167559) (lf 917548) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598382910851810972958756) (lf 9372062984415078187066) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293461) (lf 990876589812301836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3244369) (lf 7674674275065304383502) (lf 1597603)) (node (lf 12550758563) (lf 963882476215304197) (lf 118759604551736) (lf 12550758563)) (node (lf 114912858300559) (lf 136354743648356) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 1022408384407977998) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3506557) (lf 14899380244) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 1135043454465704056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832672917) (lf 1144050653250650156) (lf 14832672917) (lf 14832672917)) (node (lf 1859795) (lf 124809335013408) (lf 1859795) (lf 1859795))) (node (node (lf 10182728842672787832836) (lf 12483354682) (lf 990895282449776666) (lf 10182728842672787832836)) (node (lf 12685107381) (lf 1026932871938015260) (lf 12685107381) (lf 12685107381)) (node (lf 190221015138330) (lf 927853678659469366) (lf 190221015138330) (lf 190221015138330)) (node (lf 1711436585663037500) (lf 124809469542470) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 123156108083344) (lf 1008901982968873006) (lf 6936804524210208047140) (lf 123156108083344)) (node (lf 5436416069) (lf 139649654702126) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 1117004865827897420) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 7305649320498383061004) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3375457) (lf 82473304375316) (lf 1237127)) (node (lf 26941189316623) (lf 1026933973664432206) (lf 14899707964) (lf 26941189316623)) (node (lf 1712209) (lf 1144009971319816236) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1022413882368851988) (lf 7584210991) (lf 7584210991))) (node (node (lf 113809185431691) (lf 8925839388) (lf 6789140491931134230550) (lf 113809185431691)) (node (lf 9002857884217955877012) (lf 16643981340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 8412634127599762243630) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072821) (lf 1044959919126413348) (lf 2072821) (lf 2072821))) (node (node (lf 2214797335) (lf 1106032) (lf 7674593220167616217120) (lf 2214797335)) (node (lf 12685090993) (lf 1117010363385823260) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 1144039658134208566) (lf 1843297) (lf 1843297)) (node (lf 210015244697710) (lf 15235530972) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 88253503491431971867082756) (lf 963869285229969460) (lf 96768163708966) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 14362001462) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 1144031961552912470) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440943) (lf 7231952416195958210572) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 999887088138846228) (lf 79791760605869320014184452)) (node (lf 16040452239) (lf 1117010364392734806) (lf 8560262142076933308496) (lf 16040452239)) (node (lf 123709085573321) (lf 927843783054671916) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 1022418280549646358) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436088337) (lf 117656804573212) (lf 108861718052886) (lf 5436088337)) (node (lf 12416622745) (lf 139646432804892) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 98963563135028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 936845486160740400) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416458905) (lf 8925921324) (lf 7674692299359418548256) (lf 12416458905)) (node (lf 11953832472922519257092) (lf 136347495825436) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764496) (lf 8265069188806141919290) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 6936642381429482881036) (lf 3293449) (lf 3293449))) (node (node (lf 1035920284480454790) (lf 113254932594693) (lf 14899527718) (lf 1035920284480454790)) (node (lf 12248998395249496195084) (lf 138550948364346) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1049465172316979368) (lf 1144040757645934694) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211577) (lf 118756651761676) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 7969714093854136991758) (lf 1138821)) (node (lf 15637749925) (lf 963872583764852794) (lf 1044956071641022512) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 14362214486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 1022431474018287628) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 3375481) (lf 999902481301864468) (lf 1812062219)) (node (lf 837768498751226002) (lf 1144039658604183652) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564352197) (lf 123152819290156) (lf 14564352197) (lf 14564352197)) (node (lf 2023669) (lf 15234973722) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 11677319173) (lf 90170288537626) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 139646432886812) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043081) (lf 9150611980239078457396) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 1130522266342981692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477261) (lf 139646432804869) (lf 14899478560) (lf 33537319477261)) (node (lf 127008023044291) (lf 98967723868206) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 927853680941187148) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227927) (lf 6493974566855176880140) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3211609) (lf 107761669537806) (lf 172037)) (node (lf 24741897609229) (lf 1026932874152804428) (lf 127555697705016) (lf 24741897609229)) (node (lf 131406606508239) (lf 136354877866086) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693613) (lf 936826794463068174) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 7231817313704694988822) (lf 80999653353768227677749252)) (node (lf 103915996995749) (lf 360476) (lf 103915996995749) (lf 103915996995749)) (node (lf 990910679371776148) (lf 8264952088618760306734) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007157) (lf 15235022880) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 13825531982) (lf 999917874867535898) (lf 12147957909)) (node (lf 138551150198964) (lf 1135019264605519900) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 1035940071326974006) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 1022435876628267088) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2886000675) (lf 1116988374025961518) (lf 999900283352317988) (lf 2886000675)) (node (lf 7047094345) (lf 113261777895476) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 9371954909019137376334) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326245) (lf 999889286625263628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 335879) (lf 3375461) (lf 7674539170375017906196) (lf 335879)) (node (lf 97318524510375) (lf 1117005966212005966) (lf 8560226106682844512324) (lf 97318524510375)) (node (lf 62128917192783) (lf 963869282075574316) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 1022431474555158548) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 98964972404764) (lf 7305658333195195957270) (lf 927820697673220230)) (node (lf 31339772698647) (lf 98959536521244) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 8412724199592309817390) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007221) (lf 1022420480646676518) (lf 2007221) (lf 2007221))) (node (node (lf 3825410069) (lf 16912449541) (lf 6789194540624220913696) (lf 3825410069)) (node (lf 103366442483872) (lf 1035951066443415580) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556703776) (lf 136347495825462) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195139) (lf 127558584352872) (lf 3195139) (lf 3195139))) (node (node (lf 810740302977712260) (lf 1026919677798285319) (lf 101166210285606) (lf 810740302977712260)) (node (lf 614467) (lf 917558) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 9371981940512506298464) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 101164465455116) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3539307) (lf 7231862348601457147924) (lf 1646727)) (node (lf 62125695672361) (lf 1026943867054456837) (lf 14899871824) (lf 62125695672361)) (node (lf 1008921229322191048) (lf 1116994970222805036) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992432) (lf 124809334931478) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 125353251864604) (lf 122060555862038) (lf 11879456911)) (node (lf 16711622825) (lf 1008901980485435420) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 837768494254080052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 1044959919931719728) (lf 17114783959) (lf 17114783959))) (node (node (lf 3959660571) (lf 112155286667269) (lf 8560136014899087638560) (lf 3959660571)) (node (lf 13758931139) (lf 1144050653250650140) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976446263456) (lf 9298122885732774887482) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 999880490532110348) (lf 3244301) (lf 3244301))) (node (node (lf 2751782949) (lf 123154362794038) (lf 990893084902883376) (lf 2751782949)) (node (lf 121510062301387) (lf 123158993305676) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 1135043453861691504) (lf 909421) (lf 909421)) (node (lf 3391803) (lf 14899314700) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 5682272792713718054926) (lf 155653)) (node (lf 3825541157) (lf 9060614198) (lf 8560136023695180660784) (lf 3825541157)) (node (lf 130306155323589) (lf 138552156323916) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 1022398488668962828) (lf 909355) (lf 909355))) (node (node (lf 1253521) (lf 3457393) (lf 91269397528596) (lf 1253521)) (node (lf 11879702673) (lf 1144037459580928096) (lf 1818844) (lf 11879702673)) (node (lf 1008921229187940496) (lf 1135019264605519916) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974965) (lf 1022405086678351898) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 8926396444) (lf 6125039693076896153626) (lf 11879587985)) (node (lf 1414163272303001626) (lf 963869282075574300) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 66526963769369) (lf 918833287546896436) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 1022420481854636088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12483518602) (lf 123151745122309) (lf 999906880153747488) (lf 12483518602)) (node (lf 8412634141899923931268) (lf 12482723884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 1026922977138868282) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 990874390789013516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3490125) (lf 90169483231246) (lf 1204359)) (node (lf 3154485291) (lf 1116994970222804997) (lf 990895284463042616) (lf 3154485291)) (node (lf 44535523106831) (lf 126458870415456) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 138003608600588) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3187075) (lf 990906277163565076) (lf 13624254603)) (node (lf 33538661720085) (lf 1117019160351539302) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836805) (lf 126451354222636) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 1022418281220735008) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 12080701492) (lf 96767358402586) (lf 14161207443)) (node (lf 33539064438813) (lf 102262098051100) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711885001) (lf 1116991671688364084) (lf 16711885001) (lf 16711885001)) (node (lf 1121531562716496056) (lf 16845865020) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 53328528777241) (lf 837765197128482862) (lf 6789194542823244169252) (lf 53328528777241)) (node (lf 8486466157489772093574) (lf 117659421818926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 9371909871923351961676) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375389) (lf 999887087601975308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1351813) (lf 3359067) (lf 14765113358) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 1117004866700378188) (lf 114361826410556) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 17046683760) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 15234875406) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 1105925) (lf 84672461881366) (lf 918813498284261508)) (node (lf 101716973625493) (lf 13690830876) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1026916379263418414) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1022420480512458788) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 15301640197) (lf 14899429402) (lf 84023517546404981246148614)) (node (lf 17047175342) (lf 1035941170838618140) (lf 17047175342) (lf 17047175342)) (node (lf 140202699579599) (lf 1117010363385823286) (lf 140202699579599) (lf 140202699579599)) (node (lf 1139548160517701820) (lf 15235416144) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 114360215797796) (lf 12013854883)) (node (lf 15638012103) (lf 12080513076) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 8486529212276024311894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391789) (lf 6789194529629104635916) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598021) (lf 3539301) (lf 6125039689778361270292) (lf 598021)) (node (lf 11879702671) (lf 1026938371710943318) (lf 14899773508) (lf 11879702671)) (node (lf 62128917192777) (lf 1144013269854748716) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1044959918052671508) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 102263507337244) (lf 999900282412793878) (lf 2214731791)) (node (lf 66524279136297) (lf 117653515894812) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976631495) (lf 9371981913024715604014) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 1022431475763118118) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 17046741118) (lf 999895885037305888) (lf 10268893333)) (node (lf 13624713411) (lf 1035953265466703900) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 7896125300132025040954) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 6493893502061884063756) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1116991671687872519) (lf 999913477626265638) (lf 1368103)) (node (lf 13893197963) (lf 113262180548666) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 9371981942711529554020) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 999906878811570188) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 7674539167076483022862) (lf 548871)) (node (lf 7046897705) (lf 139646432886789) (lf 107763951239216) (lf 7046897705)) (node (lf 130306155323533) (lf 126457662455886) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164704931299370) (lf 1022407284762116108) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1646745) (lf 3359091) (lf 96766955749396) (lf 1646745)) (node (lf 3959857203) (lf 125353251962980) (lf 3959857203) (lf 3959857203)) (node (lf 679955) (lf 1135020364117164076) (lf 679955) (lf 679955)) (node (lf 974947) (lf 1022420479841370138) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 136348502523932) (lf 7674566195271317061658) (lf 1204243)) (node (lf 12685107379) (lf 1116991671687872540) (lf 12685107379) (lf 12685107379)) (node (lf 12691900403601495359512) (lf 963869283820683316) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 113643491687329514818043960) (lf 1022435875017654328) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888236557) (lf 126452763508780) (lf 7969930276531855818784) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 15033172012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1135009369001164858) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 6493947545257412608012) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3440975) (lf 7674638246268285353998) (lf 1597579)) (node (lf 3959775243) (lf 1144016568860000314) (lf 990906279579484216) (lf 3959775243)) (node (lf 12322920481182758551566) (lf 139653010145376) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941613) (lf 1022398488803180558) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3416479) (lf 1044956069761974292) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 138547391594608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 138546787516460) (lf 14564237461) (lf 14564237461)) (node (lf 2056419) (lf 1022425977802244128) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 12482723845) (lf 101165404979226) (lf 1220629)) (node (lf 68723570810925) (lf 927853678659469340) (lf 68723570810925) (lf 68723570810925)) (node (lf 23220338762) (lf 9372080995515052818484) (lf 23220338762) (lf 23220338762)) (node (lf 2056379) (lf 16845930564) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164750401552) (lf 963865983540641797) (lf 990888686051000356) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 11677859886) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 9371972922318135263308) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 6789140486433576091660) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3490139) (lf 5903633724897170210836) (lf 319495)) (node (lf 1433647) (lf 963883578881130574) (lf 1044956072446328892) (lf 1433647)) (node (lf 8781650092566125297806) (lf 95661135872044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 1022405086275698708) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 1089564) (lf 7969714098252183502870) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 15301640220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 9297996778346138517550) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 1022435873675477028) (lf 2040053) (lf 2040053))) (node (node (lf 117657878806662) (lf 917509) (lf 999889287967440928) (lf 117657878806662)) (node (lf 1515697) (lf 1026938369496236060) (lf 1515697) (lf 1515697)) (node (lf 139653010940110) (lf 1135030259721961526) (lf 139653010940110) (lf 139653010940110)) (node (lf 210015244697710) (lf 1044959922616074328) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 55528357437477) (lf 918833288956182580) (lf 6789194543922755797030) (lf 55528357437477)) (node (lf 14564335817) (lf 12482723894) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 9150621006130030886998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 999895883695128588) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3457383) (lf 7674566191972782178324) (lf 335897)) (node (lf 11745452175) (lf 117656670568534) (lf 14765572166) (lf 11745452175)) (node (lf 101553901350691461164236816) (lf 138546787041324) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144045712428351662) (lf 1022405086409916438) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 113254932381701) (lf 999906879482658838) (lf 3288473613)) (node (lf 11511308765289750265880) (lf 7516553244) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976533143) (lf 9372080992216517935150) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 1022418282294476848) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 98959536521221) (lf 7969822190140798730272) (lf 10805780629)) (node (lf 8338874188302428700867) (lf 126451354222620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 9150503897146556252218) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 5903624713299868942348) (lf 3211529) (lf 3211529))) (node (node (lf 88858040197222780681601030) (lf 102263507337270) (lf 122060555993126) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 126456320278586) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 9372063007504822370404) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 114358605185036) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 6789122473134578204686) (lf 286739)) (node (lf 15637749927) (lf 918836583665713157) (lf 114361021104176) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 139651802185806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 1022420478901846028) (lf 1941707) (lf 1941707))) (node (node (lf 1006739467) (lf 3506547) (lf 7674692292762348781588) (lf 1006739467)) (node (lf 12148170899) (lf 1117018059967332359) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1117010363385823276) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1022435873004388378) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 360453) (lf 7969732114849716273178) (lf 1812127763)) (node (lf 12550824107) (lf 117653515976732) (lf 12550824107) (lf 12550824107)) (node (lf 16711885015) (lf 9371954894725486215220) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 1130511271226540092) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025421) (lf 136348368306220) (lf 118757993938976) (lf 33537051025421)) (node (lf 127008023060679) (lf 16643981356) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 9372080998813587701818) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 8559982881516640485388) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 101164599672846) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 963882479369502796) (lf 122060556140600) (lf 12550758539)) (node (lf 122609573945543) (lf 138553766936676) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 1022413881966198798) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957921293) (lf 3539325) (lf 127553281785876) (lf 24740957921293)) (node (lf 103916265447603) (lf 1144050653720461432) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443482261) (lf 1144052852273938476) (lf 16443482261) (lf 16443482261)) (node (lf 1859763) (lf 124809469231136) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 13691297868) (lf 103364428267546) (lf 10182836929063844724740)) (node (lf 16980091067) (lf 1035940071326973980) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 963882476215304246) (lf 15101305037) (lf 15101305037)) (node (lf 208915598835772) (lf 1044959921408114758) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1335331) (lf 1026916381478387758) (lf 7231952429390097743908) (lf 1335331)) (node (lf 5973286981) (lf 12080037940) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 1144026463994773580) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 7674584201973245181964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3408225) (lf 5903651739295679725588) (lf 1368199)) (node (lf 11142328842871013457958) (lf 113257214492677) (lf 127555966140476) (lf 11142328842871013457958)) (node (lf 53331750412365) (lf 98959670804524) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 1022418280415428628) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198713999) (lf 9060057116) (lf 6936714444521079078934) (lf 113811198713999)) (node (lf 9002857885867424645268) (lf 16912449564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 9150503890549486485550) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 15235055652) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 16643981317) (lf 7969741125347505913888) (lf 3825410071)) (node (lf 12685090977) (lf 1135024762163740700) (lf 12685090977) (lf 12685090977)) (node (lf 53332287299617) (lf 1117019159478976566) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783967) (lf 127558584336488) (lf 17114783967) (lf 17114783967))) (node (node (lf 88255274378863047984037892) (lf 1008905279020367877) (lf 7674674288259443916838) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 15033172022) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 8486529217773582450784) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 7674674273965792755724) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3391851) (lf 8560009907512451268628) (lf 1187975)) (node (lf 8781442908838841073806) (lf 1135024762768031830) (lf 118761215164496) (lf 8781442908838841073806)) (node (lf 123709085573265) (lf 963872580610506796) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722499121) (lf 1022420479572934678) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436219409) (lf 123151744991239) (lf 999913476552523798) (lf 5436219409)) (node (lf 16711622837) (lf 810743593928343580) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 1144013269854765108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 1022431476434206768) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 9060139052) (lf 7969840204539308245024) (lf 14563942553)) (node (lf 97926681079912863791333380) (lf 138546787516444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 927843785336537146) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 1035923583082487942) (lf 113258623778870) (lf 6936804530807277813808) (lf 1035923583082487942)) (node (lf 12249124497688531386380) (lf 139650460008506) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150634525732254580904) (lf 9298276032309361573990) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277113) (lf 122060555780108) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 999887087736193038) (lf 1204357)) (node (lf 12416589993) (lf 1008908580038639674) (lf 14765391920) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 136353804124246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 1022435872064864268) (lf 1958091) (lf 1958091))) (node (node (lf 2885902347) (lf 3408249) (lf 8560136008302017871892) (lf 2885902347)) (node (lf 1482805) (lf 1144039658738401380) (lf 1482805) (lf 1482805)) (node (lf 14564352149) (lf 1135030259721961516) (lf 14564352149) (lf 14564352149)) (node (lf 2056437) (lf 16845586458) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 11678031918) (lf 91269800181786) (lf 12013707411)) (node (lf 1548349) (lf 927843783054671900) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 9371972909123995729972) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933528) (lf 124809335242812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537050976269) (lf 139646903238700) (lf 127554087092256) (lf 33537050976269)) (node (lf 127008023109831) (lf 11677384750) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 9371873843126332932172) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 6789122472035066576908) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3227993) (lf 108861181181966) (lf 303109)) (node (lf 33538393350181) (lf 1035940073407561804) (lf 999906882032795708) (lf 33538393350181)) (node (lf 122609573945487) (lf 138553901154406) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501005) (lf 1022431474152505358) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 7305604289999667413014) (lf 81000833945388945089052676)) (node (lf 103915996995733) (lf 11677319196) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098999269854691476) (lf 9371756733043346669614) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389599349) (lf 16845635616) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 14362001413) (lf 118757591285786) (lf 810731505810817156)) (node (lf 1532079) (lf 1144026463994478620) (lf 1532079) (lf 1532079)) (node (lf 138553499295948) (lf 112157702848566) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 124809335406672) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 1135002771930857477) (lf 101166076067876) (lf 11208532131)) (node (lf 7047159881) (lf 117659824472116) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 1035941171509903438) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162407) (lf 90169349013516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598023) (lf 3391845) (lf 990876590349172756) (lf 598023)) (node (lf 11879702699) (lf 1135020364721520718) (lf 114362363281476) (lf 11879702699)) (node (lf 62127843434513) (lf 1008905279020367916) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 1022435872601735188) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 98965106622492) (lf 999890386807996438) (lf 7600842263877932630150)) (node (lf 11437512781245968695334) (lf 3624239132) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881943) (lf 9371954891426951331886) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 1130506871703568422) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 16912523388) (lf 6936768493214165762080) (lf 5972893717)) (node (lf 1597507) (lf 123152819290140) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 139646433361974) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227907) (lf 1859806) (lf 3227907) (lf 3227907))) (node (node (lf 1026913085091496068) (lf 98963563118597) (lf 103365233573926) (lf 1026913085091496068)) (node (lf 13893214411) (lf 16643981366) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 1135030259722092640) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244337) (lf 990895281510252556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3285391) (lf 990882087907393556) (lf 1187973)) (node (lf 62125695672337) (lf 1026943869269082208) (lf 127557308317776) (lf 62125695672337)) (node (lf 8265082710607389065360) (lf 1135009369000722476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111225344864161882050265136) (lf 124809469149206) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940559) (lf 125351036682247) (lf 14765178902) (lf 14026940559)) (node (lf 16711622809) (lf 1144009971319816220) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 9297996781644673400884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 11811971120) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224881745549475850) (lf 112159112134700) (lf 103364830920736) (lf 10404224881745549475850)) (node (lf 125907840311491) (lf 1144052852273938460) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013430876934635680) (lf 8412724206189379584058) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260685) (lf 8559955859918876213260) (lf 3260685) (lf 3260685))) (node (node (lf 3288670247) (lf 125353251864630) (lf 999900284157624368) (lf 3288670247)) (node (lf 114912724082829) (lf 125358016593996) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 1144050653250650224) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 127552744914956) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 7305586271203111387150) (lf 548869)) (node (lf 7046766629) (lf 136348368306230) (lf 103365904662576) (lf 7046766629)) (node (lf 114912724033677) (lf 139651667968076) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 1022399588180606988) (lf 811083) (lf 811083))) (node (node (lf 1384593) (lf 3482023) (lf 7674638249566820237332) (lf 1384593)) (node (lf 97318457376912) (lf 1035953267547095140) (lf 15571058792) (lf 97318457376912)) (node (lf 1728595) (lf 1144026463994478636) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1022407285701640218) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 136347495137285) (lf 6493974574551758274586) (lf 14027071633)) (node (lf 1414163272302936090) (lf 1008905279020367900) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12691900407449987498056) (lf 9150503893848021368884) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13872496543863466164312) (lf 1130506872911527992) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102264984453258) (lf 123154228576300) (lf 107762877497376) (lf 102264984453258)) (node (lf 1630279) (lf 13690830892) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 9298185936127558189114) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 82472767504396) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3539277) (lf 7305658328797149446158) (lf 1335431)) (node (lf 3020251171) (lf 1116994971095728186) (lf 103366441533496) (lf 3020251171)) (node (lf 43435743043599) (lf 15033303136) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056363) (lf 1044959917515800588) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 3219847) (lf 114359142055956) (lf 10403045515)) (node (lf 64324987297813) (lf 1117019159478976519) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482329) (lf 1117019159478976556) (lf 16443482329) (lf 16443482329)) (node (lf 2023651) (lf 1022420480244023328) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 442373) (lf 7674674281662374150170) (lf 12013756563)) (node (lf 68723570860077) (lf 1116994970222805020) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711884953) (lf 1135006070466281524) (lf 16711884953) (lf 16711884953)) (node (lf 1121530463204868280) (lf 1022425980218163268) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1297054836503805968) (lf 918829986595848197) (lf 7231916400593078714404) (lf 1297054836503805968)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003056068993060733092) (lf 8486529206778466173004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440925) (lf 8560009903114404757516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1613957) (lf 3391835) (lf 14899331086) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 1135019265209892940) (lf 990910677894496316) (lf 90673421184014633310388236)) (node (lf 8781650092566125297862) (lf 138555109113976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484301) (lf 16845488142) (lf 16980484301) (lf 16980484301))) (node (node (lf 112159649513604) (lf 9060139013) (lf 6789122477532624715798) (lf 112159649513604)) (node (lf 134702591025317) (lf 13825064988) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 1144009971319881774) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564533) (lf 1022424878559035428) (lf 7852564533) (lf 7852564533))) (node (node (lf 83573018345606) (lf 15301927012) (lf 127553684439066) (lf 83573018345606)) (node (lf 1548473) (lf 113257214492700) (lf 1548473) (lf 1548473)) (node (lf 1144037465621446862) (lf 1135024762163740726) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9335178535360133824700) (lf 16846028880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013887651) (lf 837768490630152197) (lf 14765293604) (lf 12013887651)) (node (lf 14027399365) (lf 136351522422836) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 1026938370301657174) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440941) (lf 6936768482219049484300) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204817) (lf 3359079) (lf 6789122476433113088020) (lf 204817)) (node (lf 131403519221903) (lf 1026938371845161046) (lf 127556503011396) (lf 131403519221903)) (node (lf 62128917192721) (lf 102258474139692) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 15234924564) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 112155286536197) (lf 101165136543766) (lf 3288473615)) (node (lf 66524279136281) (lf 123151745122332) (lf 66524279136281) (lf 66524279136281)) (node (lf 122609976631447) (lf 1116988373153480750) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 1022435873809694758) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 17046683655) (lf 96767761055776) (lf 10805780631)) (node (lf 14161584323) (lf 125351842578460) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 8265060181606887161914) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 7674485122781442850828) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 1135006071070359604) (lf 114360350015526) (lf 56628540153895)) (node (lf 927853687049044106) (lf 117660227125306) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608659657) (lf 1135032458745348196) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473717) (lf 990900779068473356) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 84671925010446) (lf 155659)) (node (lf 11342766245) (lf 139646903238710) (lf 108863462883376) (lf 11342766245)) (node (lf 121509793800333) (lf 13825343566) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 1022408384273760268) (lf 1958125) (lf 1958125))) (node (node (lf 1646761) (lf 3391859) (lf 7969822183543728963604) (lf 1646761)) (node (lf 3959873587) (lf 125353386180708) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 1144027563506122796) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 1130506870898262042) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 138547391594524) (lf 990879889286758426) (lf 1543675923)) (node (lf 12685107371) (lf 1144013269854748700) (lf 12685107371) (lf 12685107371)) (node (lf 12691900407449987383320) (lf 9298122882434240004148) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456473) (lf 1044959920468590648) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537319477275) (lf 7516553221) (lf 990906277968871456) (lf 33537319477275)) (node (lf 98531217821732469624815622) (lf 15301640236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 1144016568390123578) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 6936669403027247153164) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3457359) (lf 7969786151448175050766) (lf 1335443)) (node (lf 12550791339) (lf 927853678659469317) (lf 999913478834225208) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 126459138850916) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 1022405085873045518) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3441021) (lf 14765162516) (lf 13624369291)) (node (lf 93091568007182266614972436) (lf 139646433361925) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443449493) (lf 139646433361964) (lf 16443449493) (lf 16443449493)) (node (lf 2056403) (lf 1022431475360464928) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 12483338298) (lf 7674692296060883664922) (lf 29139004497941)) (node (lf 68723570810909) (lf 963882476215304220) (lf 68723570810909) (lf 68723570810909)) (node (lf 23220338714) (lf 918836583665713206) (lf 23220338714) (lf 23220338714)) (node (lf 2072701) (lf 1022431477910601798) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 963865986695086126) (lf 8560081973902582349860) (lf 15100813465)) (node (lf 5973286983) (lf 136351119769646) (lf 5973286983) (lf 5973286983)) (node (lf 61029808136231) (lf 1035940071998275660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211553) (lf 6936714439023520940044) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3539291) (lf 6789077440436839301140) (lf 581639)) (node (lf 26941189349415) (lf 1008919575154917454) (lf 14765490236) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 95665028186156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 1022407285298987028) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593089371192508422) (lf 1105948) (lf 999887088273063958) (lf 9961593089371192508422)) (node (lf 9002857885867424759956) (lf 15435874332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788998) (lf 9371783754641110941742) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712114357) (lf 124809335046180) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 1089648) (lf 90170691190816) (lf 1253401)) (node (lf 1515681) (lf 1035945568885194780) (lf 1515681) (lf 1515681)) (node (lf 1144037465621446862) (lf 1144037459110920246) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 25636626550) (lf 15235481688) (lf 25636626550) (lf 25636626550))) (node (node (lf 55528894308389) (lf 927840484519739397) (lf 7674638259462424887334) (lf 55528894308389)) (node (lf 15638077641) (lf 13690830902) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 9298194958719975735382) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 8560081960708442816524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3539303) (lf 7969714097152671875092) (lf 598041)) (node (lf 11745419407) (lf 117656804786262) (lf 14899789894) (lf 11745419407)) (node (lf 123709085573325) (lf 139646432886828) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 1022408384944848918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 113258757996572) (lf 107762206408726) (lf 5435957261)) (node (lf 11511308765289616048152) (lf 136347495268380) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 918833285130797108) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 1022420481317765168) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 98964972404780) (lf 999900283083882528) (lf 12416393365)) (node (lf 1613893) (lf 1117019159478976540) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 9371864826031473524794) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))) (node (node (lf 783718705347707014) (lf 112155286749189) (lf 14765309990) (lf 783718705347707014)) (node (lf 59928551661581) (lf 12483166266) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 9372081021903331885156) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473719) (lf 990910674673270796) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 6936696425724523053070) (lf 548883)) (node (lf 11879653541) (lf 918836587491065914) (lf 118759067680816) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 125358687682646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 1130506869958737932) (lf 1941675) (lf 1941675))) (node (node (lf 1812045835) (lf 3539315) (lf 7969840197942238478356) (lf 1812045835)) (node (lf 12550824099) (lf 1135032459349426276) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1135024762163740716) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 124809334964250) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 1089580) (lf 990882088310046746) (lf 3422773267)) (node (lf 12550824091) (lf 123151745204252) (lf 12550824091) (lf 12550824091)) (node (lf 14564384921) (lf 8486529193584326639668) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238713) (lf 1022425979681292348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143888187405) (lf 138546786959365) (lf 1044956070567280672) (lf 18143888187405)) (node (lf 118211393151171) (lf 16912449580) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 8412643151291691417676) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 84671790792716) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3424599) (lf 103363622961166) (lf 1089541)) (node (lf 837765199679471754) (lf 1008918475643289676) (lf 14765457464) (lf 837765199679471754)) (node (lf 131405666967751) (lf 139653278580836) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501029) (lf 1022420479036063758) (lf 8389501029) (lf 8389501029))) (node (node (lf 42333143965709) (lf 3359103) (lf 5903651740395191353366) (lf 42333143965709)) (node (lf 101716973740197) (lf 1144052852273938437) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 810743594062610478) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 138003608764448) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931263069331460) (lf 13691314252) (lf 990906277566218266) (lf 10182836931263069331460)) (node (lf 139100906021045) (lf 112157702848540) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980386013) (lf 1008918473160097846) (lf 16980386013) (lf 16980386013)) (node (lf 208915598770236) (lf 15235334214) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 2617548835) (lf 1035923580733145134) (lf 7674674287159932289060) (lf 2617548835)) (node (lf 7047028805) (lf 102266661453876) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 9372062994310682837068) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 7969732107153134878732) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3490145) (lf 6493947549655459119124) (lf 1630343)) (node (lf 11142328842871013457934) (lf 113258624057422) (lf 108864805060676) (lf 11142328842871013457934)) (node (lf 62127843434573) (lf 837768490630152236) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1022420479438716948) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198697611) (lf 95666437472284) (lf 999889287296352278) (lf 113811198697611)) (node (lf 31339772796967) (lf 17046683676) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110882003) (lf 9371864819434403758126) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007269) (lf 1022413883576811558) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 16644087928) (lf 999890387479085088) (lf 5972893719)) (node (lf 12685025441) (lf 1144031961552699420) (lf 12685025441) (lf 12685025441)) (node (lf 193520556769360) (lf 1135033558256894006) (lf 193520556769360) (lf 193520556769360)) (node (lf 17114718431) (lf 1859804) (lf 17114718431) (lf 17114718431))) (node (node (lf 88255274414891845003001860) (lf 1008905281503756340) (lf 999900283486535718) (lf 88255274414891845003001860)) (node (lf 630859) (lf 15301640246) (lf 630859) (lf 630859)) (node (lf 62129454243881) (lf 1026943867859796064) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522863) (lf 990893082486964236) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3441003) (lf 87970862596116) (lf 1253511)) (node (lf 1450033) (lf 1144031961552699397) (lf 122060556337232) (lf 1450033)) (node (lf 123709085556937) (lf 1008908577555300396) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 1022431474689376278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 123154362794012) (lf 114359276273686) (lf 9731956877)) (node (lf 136901614280873) (lf 918829986595848220) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571222) (lf 7527109350565335220276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1022435874480783408) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139161) (lf 102258474057733) (lf 990895282852429856) (lf 14564139161)) (node (lf 11953940559313576148996) (lf 139646433361948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714764448) (lf 963872582355566650) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178765) (lf 7674512144379207122956) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583015338118) (lf 117653515976709) (lf 7231952435987167510576) (lf 1035923583015338118)) (node (lf 12249124496039062568972) (lf 113263388508236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1117020816129196200) (lf 9372063008604333998182) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3309881) (lf 1044956069225103372) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 87970459942926) (lf 1335429)) (node (lf 15637815465) (lf 1026922976333217797) (lf 14899609648) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 138552827412566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 124809334849548) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3424633) (lf 103364025614356) (lf 9597722763)) (node (lf 33538930286629) (lf 126452763590758) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787653) (lf 1144037459110920236) (lf 14832787653) (lf 14832787653)) (node (lf 2007267) (lf 1022407286104293408) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 11678048302) (lf 6936768489915630878746) (lf 14161191059)) (node (lf 33539064504365) (lf 963872580610506780) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272265) (lf 1035926877858742324) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521933496) (lf 138003474776124) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478020865789331144716) (lf 810743599364210734) (lf 7674593222366639472676) (lf 10478020865789331144716)) (node (lf 7896134315035445444742) (lf 102266258800686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 8486466156383682871372) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293463) (lf 6936696424625011425292) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3277145) (lf 999913476015652878) (lf 565253)) (node (lf 26941055082509) (lf 112157702848517) (lf 107764756545596) (lf 26941055082509)) (node (lf 131405666967695) (lf 139653412798566) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 1022435872199081998) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 7674539171474529533974) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 12080021532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070428668052) (lf 837765192095285294) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131109) (lf 1022408385884373028) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 14362402902) (lf 1044956070164627482) (lf 1237015)) (node (lf 2089147) (lf 963883575726948380) (lf 2089147) (lf 2089147)) (node (lf 123710025162959) (lf 1117004865827602486) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703836) (lf 124809469624400) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11476967587) (lf 1135002772535476270) (lf 999902482375606308) (lf 11476967587)) (node (lf 13490512069) (lf 123157382692916) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 1144027563506401358) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 6494001588452941152268) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139269) (lf 3424613) (lf 999883789603913748) (lf 139269)) (node (lf 97318524510351) (lf 1144027563506122757) (lf 8560262135479863541828) (lf 97318524510351)) (node (lf 62127843418185) (lf 98963563118636) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 124809334915092) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190414786694) (lf 8925921308) (lf 999895884366217238) (lf 927837190414786694)) (node (lf 1515577) (lf 102258474057756) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 9371972905825460846638) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 1022424878693253158) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 16912449543) (lf 7674638256163890004000) (lf 3825475609)) (node (lf 4765294659) (lf 1117015860944044060) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 1144050653250650166) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260675) (lf 2056414) (lf 3260675) (lf 3260675))) (node (node (lf 8412526037914533249156) (lf 98964972896308) (lf 7674728331454972461094) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 16912449590) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642313) (lf 1144037459111051360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260721) (lf 999902480764993548) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3375473) (lf 8560027921910960783380) (lf 1253509)) (node (lf 11215841098488869093392) (lf 1035951068523839584) (lf 14765719640) (lf 11215841098488869093392)) (node (lf 941365585509941392) (lf 1144016568389681196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510795824) (lf 1044959918186889238) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 125353386082332) (lf 1044957169407819798) (lf 10805715085)) (node (lf 1116994424494424216) (lf 98959670804508) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 9371783757939645825076) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 15235153968) (lf 2039929) (lf 2039929))) (node (node (lf 102264984453258) (lf 113258623778860) (lf 7305793446681575456800) (lf 102264984453258)) (node (lf 13758963909) (lf 11677319212) (lf 13758963909) (lf 13758963909)) (node (lf 827491) (lf 1008908578629353530) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 81373255860236) (lf 3326221) (lf 3326221))) (node (node (lf 3825541159) (lf 126452763508790) (lf 8560118009296671146032) (lf 3825541159)) (node (lf 112713566560397) (lf 126457528238156) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 1144052852273938544) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 6936642382528994508814) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 82472901722126) (lf 90119)) (node (lf 3825606697) (lf 138546787041285) (lf 7674728336952530599984) (lf 3825606697)) (node (lf 130306960662733) (lf 117661569302606) (lf 130306960662733) (lf 130306960662733)) (node (lf 811051) (lf 1022401787203895308) (lf 811051) (lf 811051))) (node (node (lf 1646737) (lf 3506545) (lf 990888684977258516) (lf 1646737)) (node (lf 1466419) (lf 1035953267681312868) (lf 15571075176) (lf 1466419)) (node (lf 712787) (lf 1008919572671741996) (lf 712787) (lf 712787)) (node (lf 958547) (lf 1022408385213284378) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 136348368306204) (lf 6789122479731647971354) (lf 14027202705)) (node (lf 11584825526706189451290) (lf 1026919677798285340) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691792317210438467608) (lf 9371864822732938641460) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164280) (lf 1022425979412856888) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102264984453258) (lf 125351036813317) (lf 7674737335355692335136) (lf 102264984453258)) (node (lf 56630687948871) (lf 13825065004) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 9371972912422530613306) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 5903651734897633214476) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3359055) (lf 7674593210272011567118) (lf 1204363)) (node (lf 3959791659) (lf 1135009369605242938) (lf 999907981276004408) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 136354475212896) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1663147) (lf 15234859020) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 3375485) (lf 999917874464882708) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 1144040758250029158) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832836757) (lf 1144040757645852716) (lf 14832836757) (lf 14832836757)) (node (lf 2023635) (lf 1130506871300915232) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 442375) (lf 990893083426488346) (lf 14161240211)) (node (lf 68723570860061) (lf 1135009369000722460) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150593986187843141784) (lf 1144013269855240244) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072827) (lf 124809335308356) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164750401552) (lf 918829990421299246) (lf 7674638258362913259556) (lf 10625756950164750401552)) (node (lf 1646665) (lf 125356003328046) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 1026932872743518284) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473693) (lf 87970325725196) (lf 3473693) (lf 3473693)))) (node (node (node (lf 122887) (lf 3440987) (lf 127552879132686) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1144026463994478597) (lf 118759872987196) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 139654620758136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371768524) (lf 1022399588717477908) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 112159850864772) (lf 9060614149) (lf 7231844335302459260950) (lf 112159850864772)) (node (lf 103915996881045) (lf 14362001436) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 7527109347266800336942) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980582645) (lf 1022425978070679588) (lf 16980582645) (lf 16980582645))) (node (node (lf 963853893275631750) (lf 15435874309) (lf 6789140497428692369440) (lf 963853893275631750)) (node (lf 1548465) (lf 1135020364117164060) (lf 1548465) (lf 1548465)) (node (lf 123160269340878) (lf 1144031961552699446) (lf 123160269340878) (lf 123160269340878)) (node (lf 2089087) (lf 124809335472216) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 837768495663366196) (lf 14899511332) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 138550545711156) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 9150611998930776129622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 7674638245168773726220) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335889) (lf 3408231) (lf 6936696429023057936404) (lf 335889)) (node (lf 11745452199) (lf 1035945571099918422) (lf 114362497499206) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 112155286749228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 16845537300) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 112159112134684) (lf 990895282181341206) (lf 5435957263)) (node (lf 11511025036863824265240) (lf 125351036813340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 118211661586583) (lf 1144009971320356910) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 1044959919260631078) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 17046757502) (lf 7231952427191074488352) (lf 12416393367)) (node (lf 13624729795) (lf 1117018059967332380) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8412634134196832010298) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 78074720927756) (lf 3383707) (lf 3383707))) (node (node (lf 56628540137507) (lf 1144013269854748677) (lf 999917875672842278) (lf 56628540137507)) (node (lf 1679437) (lf 123157785346106) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1144039658134306916) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522869) (lf 108861046964236) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3293509) (lf 6125039686479826386958) (lf 286731)) (node (lf 11879653543) (lf 139646432886791) (lf 990906279042613296) (lf 11879653543)) (node (lf 130305886822541) (lf 136353267253326) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 1022413881831981068) (lf 1941731) (lf 1941731))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 999900282278576148) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 1117018059967332357) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 1008923970718318636) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 1022425977399590938) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 138547525812252) (lf 87971265249306) (lf 1812111379)) (node (lf 12685107355) (lf 102258474139676) (lf 12685107355) (lf 12685107355)) (node (lf 15101272279) (lf 8412724202890844700724) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456441) (lf 15235219512) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 8926396460) (lf 114359947362336) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 15435874348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 9298276008120105762874) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 7674539165976971395084) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3178833) (lf 96766553096206) (lf 1597587)) (node (lf 11745452171) (lf 927853682350473292) (lf 114361557975096) (lf 11745452171)) (node (lf 122609573945547) (lf 15301738596) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389533805) (lf 1022407284896333838) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 1044957169273602068) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 139646903238768) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443482309) (lf 1135043453861691436) (lf 16443482309) (lf 16443482309)) (node (lf 2056371) (lf 1022435873407041568) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 12482723847) (lf 7969840201240773361690) (lf 83417800140907063963435012)) (node (lf 68723570745373) (lf 1008918473160097820) (lf 68723570745373) (lf 68723570745373)) (node (lf 23220273178) (lf 1144016568389681206) (lf 23220273178) (lf 23220273178)) (node (lf 208915598835820) (lf 1022435875957178438) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 15100813457) (lf 1008901980485435397) (lf 96768029491236) (lf 15100813457)) (node (lf 7047028807) (lf 138550143057966) (lf 7047028807) (lf 7047028807)) (node (lf 65427854647335) (lf 9150621000632472748108) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244321) (lf 7231862344203410636812) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3318163) (lf 999881590580625428) (lf 1171591)) (node (lf 26941189349391) (lf 1026933971449659397) (lf 1044957171957956668) (lf 26941189349391)) (node (lf 8781650092016033906830) (lf 1116988373152940076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1022408384810631188) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723237347941498886) (lf 2953019397) (lf 87970996813846) (lf 81605370723237347941498886)) (node (lf 9002839869819446395028) (lf 917532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 7600977388355065577518) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549861) (lf 124809469263908) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 917511) (lf 7231871362397781671968) (lf 1677910037)) (node (lf 1450145) (lf 117655261069340) (lf 1450145) (lf 1450145)) (node (lf 139652943757518) (lf 1117018059967332406) (lf 139652943757518) (lf 139652943757518)) (node (lf 25636626542) (lf 16846094424) (lf 25636626542) (lf 25636626542))) (node (node (lf 55528894341157) (lf 963869282075574277) (lf 8560081975002093977638) (lf 55528894341157)) (node (lf 15638143177) (lf 13825065014) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498697) (lf 1135024762163953750) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408175) (lf 96766418878476) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3260777) (lf 990879888884105236) (lf 598057)) (node (lf 16040452263) (lf 1117010364258517078) (lf 127556637229126) (lf 16040452263)) (node (lf 114912858316945) (lf 918836583665713196) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856716849) (lf 1130494776001740822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 117656670355484) (lf 999907978994302998) (lf 3288604689)) (node (lf 12416622761) (lf 138546786959388) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 1008905279020384308) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1022425978875985968) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 3624239109) (lf 101165807632416) (lf 14563877013)) (node (lf 55530505150531) (lf 1144040757645852700) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709622460577) (lf 7896134307331279798330) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 6493920523659648335884) (lf 3260681) (lf 3260681))) (node (node (lf 8486285992611741450374) (lf 112159112134710) (lf 1044957170481561638) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 136351925076026) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1117020816129425576) (lf 1135033558256975974) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178809) (lf 999917873928011788) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7674566188674247294990) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 963872580610506757) (lf 122060556075056) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 126458199326806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 1022425976460066828) (lf 1958115) (lf 1958115))) (node (node (lf 2885787659) (lf 3252619) (lf 990895282047123476) (lf 2885787659)) (node (lf 12550824083) (lf 1144039658134208517) (lf 12550824083) (lf 12550824083)) (node (lf 14832836819) (lf 1144031961552699436) (lf 14832836819) (lf 14832836819)) (node (lf 13651122103079349665842) (lf 1044959918455324698) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10134659219) (lf 1105964) (lf 999889287564787738) (lf 10134659219)) (node (lf 12550758555) (lf 7516635164) (lf 12550758555) (lf 12550758555)) (node (lf 136904298930391) (lf 1026919678603984948) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 1022431477239513148) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537319477269) (lf 138547391594540) (lf 14765260832) (lf 33537319477269)) (node (lf 127007486173379) (lf 17046683692) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307766132901) (lf 8486430127586663841868) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211543) (lf 6125039685380314759180) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3178841) (lf 7674728318260832927758) (lf 106501)) (node (lf 26941055131685) (lf 1026932871938015237) (lf 14899675192) (lf 26941055131685)) (node (lf 114912858267791) (lf 15435956326) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 1022425976594284558) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 3383707) (lf 6493947550754970746902) (lf 42334217805837)) (node (lf 101716973740181) (lf 1144052852743716988) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 7527082325669036064814) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056518695862450) (lf 1044959918857977888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 13825515598) (lf 114359544709146) (lf 12147925139)) (node (lf 16980091061) (lf 1117004865827602460) (lf 16980091061) (lf 16980091061)) (node (lf 139103322218701) (lf 1026932871938015286) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436585663037500) (lf 16845946950) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2885984291) (lf 95666438012974) (lf 990893084097576996) (lf 2885984291)) (node (lf 5973352521) (lf 112162266251316) (lf 5973352521) (lf 5973352521)) (node (lf 135805726957799) (lf 8486511193479468286030) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309861) (lf 990882087370522636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204807) (lf 3514795) (lf 6936669407425293664276) (lf 204807)) (node (lf 11142328842320922066958) (lf 113258758275150) (lf 7969930296323065118788) (lf 11142328842320922066958)) (node (lf 62127843434569) (lf 918833285130780716) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 1022425976996937748) (lf 7449927727) (lf 7449927727))) (node (node (lf 783705509597364358) (lf 95666571690012) (lf 90170020102166) (lf 783705509597364358)) (node (lf 31339772796951) (lf 95660598984732) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 9298122879135705120814) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 1022418281623388198) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 16644104312) (lf 91270202834976) (lf 2214797333)) (node (lf 12416589985) (lf 1026943867054456860) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769312) (lf 1144040757645852726) (lf 193520556769312) (lf 193520556769312)) (node (lf 1148555360443678942) (lf 2056412) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229436579) (lf 1026919680013271092) (lf 8560118003799113007142) (lf 125906229436579)) (node (lf 647243) (lf 15435874358) (lf 647243) (lf 647243)) (node (lf 66527500754985) (lf 9371972933313251541088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178801) (lf 999900281741705228) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384583) (lf 3457387) (lf 6936714443421567451156) (lf 1384583)) (node (lf 62125695688749) (lf 1144031962022789206) (lf 14765654096) (lf 62125695688749)) (node (lf 123709085556881) (lf 102262098051116) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 1022435872735952918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 125351036682245) (lf 118757322850326) (lf 10805715087)) (node (lf 136901614280857) (lf 927837185984806940) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076770979996205891734) (lf 8264979113515059462196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 124809335144496) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 102263507337260) (lf 999902482107170848) (lf 1269787)) (node (lf 11953940561512800755716) (lf 1135043453861691420) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1013431976714698912) (lf 9150548933142830039098) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195149) (lf 990873291277369356) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 117656670355510) (lf 7674674293757002055728) (lf 1384489)) (node (lf 12249124497688531337228) (lf 117661435084876) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1117020815994978472) (lf 9372081023002843512934) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359035) (lf 14765096972) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 7674584203072756809742) (lf 1597573)) (node (lf 15637881001) (lf 1026922978548154426) (lf 127555160834096) (lf 15637881001)) (node (lf 1695823) (lf 139652339056726) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 138003474382860) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3449251) (lf 999906879348441108) (lf 10403029131)) (node (lf 33538930286613) (lf 126452897808486) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787605) (lf 125351842578476) (lf 14832787605) (lf 14832787605)) (node (lf 2007251) (lf 1022408385615937568) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 12080021509) (lf 7674638252865355120666) (lf 10403111059)) (node (lf 33539064504349) (lf 1008908577555300380) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711950553) (lf 9150620987438333214772) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 1044959920737026108) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478020867438799912972) (lf 95666437537838) (lf 7969741127546529169444) (lf 10478020867438799912972)) (node (lf 8486430125394151096454) (lf 112161863598126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 963882477960216652) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 7674566187574735667212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3293529) (lf 114358739402766) (lf 1155205)) (node (lf 33538393350157) (lf 112159112429644) (lf 990900782289698876) (lf 33538393350157)) (node (lf 122609439695047) (lf 16643981424) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315497005) (lf 124809334865934) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787531) (lf 3506559) (lf 999883789738131478) (lf 112709673787531)) (node (lf 103916265447589) (lf 442396) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269451923604) (lf 918829986595913774) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131061) (lf 1022413883442593828) (lf 8121131061) (lf 8121131061))) (node (node (lf 10256632912558071889926) (lf 15033171973) (lf 14765211674) (lf 10256632912558071889926)) (node (lf 2089135) (lf 1008919572671741980) (lf 2089135) (lf 2089135)) (node (lf 140202833862871) (lf 1144026463994478646) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054703804) (lf 1044959922079203408) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013838499) (lf 1144009971319816197) (lf 103365099356196) (lf 12013838499)) (node (lf 14027399367) (lf 125356405981236) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 8412724221582542372950) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 7674593209172499939340) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204805) (lf 3457381) (lf 8559982885914686996500) (lf 204805)) (node (lf 11879702695) (lf 1144027563976278094) (lf 118760409858116) (lf 11879702695)) (node (lf 62128917192781) (lf 1116991671687872556) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 124809469132820) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 9060139036) (lf 96767089967126) (lf 1187857)) (node (lf 31339772813353) (lf 112155286667292) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 1035923579323858990) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 1022425978204897318) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 16912539772) (lf 7969786161343779700768) (lf 5972959257)) (node (lf 5570601027) (lf 1135030259721961500) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212113) (lf 1144052852273938486) (lf 123710025212113) (lf 123710025212113)) (node (lf 3416479) (lf 15571116136) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682161262724) (lf 1116991671687872517) (lf 7674737338654227218470) (lf 1026919682161262724)) (node (lf 13758980235) (lf 17046683702) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 9372081019704308629600) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 8560136003903971360780) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3408241) (lf 90169885884436) (lf 1384581)) (node (lf 11216124826914795094032) (lf 123154228707424) (lf 14899937368) (lf 11216124826914795094032)) (node (lf 1008921229322190992) (lf 1008918473160097836) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312605488242360368) (lf 15234940950) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 126452897726492) (lf 14899396630) (lf 11879456909)) (node (lf 1531963) (lf 837768490630152220) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 7896125296833490157620) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 16845766704) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403070090) (lf 117653515894789) (lf 7674728328156437577760) (lf 10403070090)) (node (lf 125907840344261) (lf 12080021548) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 9298167921729048674362) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 5903633720499123699724) (lf 3162383) (lf 3162383))) (node (node (lf 7046766631) (lf 7516635141) (lf 101166881374256) (lf 7046766631)) (node (lf 121509793849485) (lf 13691125836) (lf 121509793849485) (lf 121509793849485)) (node (lf 909411) (lf 9372081032898448162936) (lf 909411) (lf 909411)) (node (lf 3506491) (lf 7674512145478718750734) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p36154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ac42453dd82e24f72446c8ab111a1a5aa00c1a727cb4f943cc53ffa7f204c49fec8390f1722943c553fb98c60c8463e53f9876614329fbc53b1ead4fd69f0876a907720ec44b93f38f5e06aa9f8c10d02814fbe0b48144a62b06943bbd3150eed4fb61d0844e8fd7227c3f553eb8d8a223e44f888f0d2d4fa644b883aa7cf1eac3bfc8a30efd4f9644b87aea7c721ac3fe53e1914a1dda9efc17327bb040c04753db864a0c844b653d987961c6a9ebc1a106b14f560278448a7a71ddc4528796a7a3149438f53cf8f661daa9e6c86b0fc94f2e286876f80e21dbc41e53c99076225c41847b5912e1ed254dca991536023a9e3c0fb011d4d2e0ba808e8983144c27a41838c061d420c0c183004e060225cc4b90d3e1302964c36906c212da400c801100a2132421c5592592210a996c727265920d644f883490e3182c33b934b10e14f16931858b238d4f0e2f69286a5b705e496d53c1900a20023f6c7ed10d7221443548b5916a1fdc9dfc74b0d1e0c029ded2d1114d4eee4558852904f229c45b8826a66f15fc99b53b9870e16c29dbc85526b54ed6052817ea76718fc05b92c6a7630f6c20953af8792023a9d6c3d72757121c29547b18f624ea63b78070a74f08642fa483f907e1fd642787f4a74b121c26753958a1e4e523b3c7670f814e8e3269370a74321143a4487790ee182a9cfc0b71ff14e7637c8756a7370e1c936475f8ebe22a2422c8b511721d9c3af88a7108a4cd699a93998bf61cd29a2c3d50c764d129cbc38108254dc642a937126b54e5624684f4a6e3210c3a487670d064dc29c9c8b710854d6e297852d0c024d6a9c8c087011606c242ac8b511721d9c3af88a7108a4e423b1c76310a94c76038931d05d94e46297852d0bf64e3e343872ea71b047c0a5538b8c9a4b5a9c4c6d109751fe631e87f889f3123c248803289e713e435384f2a70f196c96b538587c60f84019538385fa0d629c0c72f084a4dfe37286530e9516d62bf85b4a6fb160c330839b0df6171a9bdc213041a16829bcc5830b0e07ba9bbc76710e2182a9bac7370c16229c45b88708f93208c42b87c8a6e74a4496b484b8ec6212a9b8c8a70e5d4dbe31d936da6d61cbc95ec8a70ece210c45a92bca6d70f5c32c86830d0e1d249b4c47f0a554d9e4558844a6cb18bc32693470e914d8e1ef83dd00654d86297874908ff11fc422535f805e05fa9aed33d11754d6e3468748a6b316142c38032a6af1b9c3a44821910a20829aac5370c8a1d0a9a9c63308aa0f4c05b83f2a6a319e49a7c8a9115621fa9a6d28b10f91f3631993390cf21f349a5c8b710f94d26360872ea68f0f549a2c8b90ebe211445a8767114e1cbc343852aa68719343a553418c8618a299fc5810d9e19042d047f98e6a1f564538767116a1d223b0c2770cf9109699388b484af15fc3fc87fd0ebe1d843e7886710ee095c2da84250c151d963b287d48fa31f4499ec89f10d14cee1148252a673088c13b825290e721cc3055337870e16d299ac52b0d0e1cca999c28d06014cc62fe86090cfa093c215532f84520a34184532d8a6a1b4439e532b8a560fcc42188b710394ca64219327916e229a3e9c8850fa54c960f6866303e14c8e02981ed0cc64b9a990c2eb263f01c498ec7f30edf21ec3b7531b86c20e7a169c043041a06ec0ee42c985921a84169531980a6083c12f81eca62f1e2c98ac8a50f594c4e07481a4823b047408d86b680cf019c030809501714c4635486b509e14c3e26a84d90d6d4c36020816d011d4c2e2df83c325ed4c260dd81db03b21b5c16653078376076a8c3c05506ce0f6c1ce517da2fa0eac1d4917ea2fb461c1d8917ca60b190c2f85303887e0d9c1ce4c4f887e313a980c66125ff0f6c31452f780a64bda97ec11902754bee00780010406074297cc11902da04ea97bc1f100620e8297ac4e909c61ada979c3bf08661202978c0550786023a977d19b0cea463a976c34b22c94bae2c187290dee1ada974c119058604ea060c03f01811ece45287b2a5cf083402981bb03e14b9612f8053041e07ca971c011000e000403883890ed2204e4518812a5c311d404752df8ece229c39b52dd8fee1ffc3b38763114e212c296852f0d0e17ec39b52db860e1a54298473f8e4e1904367873ea5b30be417d808ea5af1ba43a852d5879a023a969c7c5103e4aa430483f49fd302dc7f452d1916e1fda967c309259b4abc3a552cba56e1552964c8b710a111fe3af88b888f311e4043847ea58f114c1e983f2a58b114c2ac52c38ff21ffc3af87631172212c3a486010a5d4aa631f92a8a54715f4362863925454b0614782d08b3f16042cf52bf8f32225c3c152bd8cb20f5c3a4868d0a554aee191822706094ae617982cca56f4a2c42847418e4e1d0295ac5810702169a959c6c30c7a0cac39852b18e9a0c0c957c8b9255b22ac3fc52ab86061a3c3a652a9816e0922953c28b06014a96393873ea547073c2c952a188a6155294fc8a7253b1d9c45a874ca5370f242fa5299908621143b3875f114e22e439785f90e914a5e32287270a721d0a417c77f114620ba94ac3d50a5d4a4e3a688b90ebe21141ea863f25261a4429552938cb6088c3a592918c1622e4439c8ab10e54a3e35d863b0e614a361468306a51722dc45a52898dd21d32627c367074917be1148227189d17b62f6808d0bdd) (ReplayFast.packedGroup 6 0x199c9ce54ad8c761cba9f6c64327d9525632286d12929528611494a0a9570ccc39f54a98c824cb2a53c6bb294b18eca4794a3a6521cbaa50c3270e62527e9de8304a93b03ec06e549b8c8a4a92a4cc6652739525e32294958a721cf2a49c1050361524626b8526a91f121ca46c3d50a55522e33285410ead4dd6114832726e95226363871ca90f08742f8548587ae14aaa1dc121028950a61cf802f0289502608f8144a7e31aec9c053ed8daa4ee61c0859e892b13cc278849502894d1e36485f0a67313fc3825331842a0762984c21d0be94bb637892e98cca1d5a415c82b106a133296dc0f901b9111e30d8446916f48dc381927e91570d841d048a587aa21da451c6c52875095e32e8256913f197499840a7809e029a44ec02127d9225e1ea92da8f9b09dc3e6489580864c22449c6eb277122463179346885f0fe4217488b832e50a2442c04927e1220e2bf940884bf014c12f487b8ca24ce2437c16d25d121961a692ec8b1b15f42c6412f807204ba2d8c57f0b61074e01d81d283ab00ec0ea41d1807607421b9c03d06e50dc601e837086eb00f41ba40bd806e02f205cc037017102ee01b80ba828701240a141418092050209fc049027d04ce01c81328197011c06540cf808e033a066c047019907ae02581ea826b00e409a4377807a0dda098c03902610e2e026838a871b01341c64389809a0e221c7c04d071d16ce2bf85b28f8722ac3e1485b9156216a3b9c8b70ee5215e45b8864802f21ec00b480d90f620323dfc87b0f7d1dee43d877a903321ec43747dd90f61f723c2c87b0f09205e43d88188eb7225c3ad480b912e202a3dec8970f791e6644b87988f1b225c3c64805912e205a3f3c8050fcd1f2e40287ca9047215c41147a990ae1ea243bc88510ed21764428882909f227c44e47e3913e1f8a408c89f10b9200e40188109083200c4204833900620ca40dc80310351f7e42787de8f6f213c3db4759914a1d62404c8a510111eee45187ba8d2f225434b487991261a5a43ac8910d2d1dce44586968c1721e4305477190ea182a038c77300e11dae3b880708ed31dac038475d8ed201c200bc75d002d1d6e3ad80168eb31d6400b458f8afa163a2c8c57d0b21164e2be8592a7df01449f754118d9a50429cec72927394c8e1069322a64b014c992548381fe03029bdc58126f54c6e02a931aa71b01449c653558e4e4d52a40c65926ad313e02a8c4ea60701549815307841a4c1a97cc04125f14c2e109930aa5fb010497e547f813e03020f6c05303d907be02981ee83e3014c0f841f580a607d21d0c05507410e9602a83a4873f01541cf439d80aa0e721d1c05507451d5e394875683e7014c0f941db8086076a062c03f0189071e2c381c686d716141b5413b808204ea06dc04f01b5171e2c185c6828f01440a3414b80a2052a0a4c0510291037602780dc81af013c06b40d9809e0362061c03f0185031e01f80c6828b01440a245a18b0216822d2c5810b4917162c185c48b87160c2e141d9808607620f0c04303c1077602181dc83bf010c0ef4383808a0e0a18cc72b0631168e2c085a28b4f16042d347458e4e1d123a1c7270e851cf6393873c8863013c218537980a64de2a3ec23f04763eea39bc63d0d861cdaa3dc33d030151e618d8358a8ef1b2c38e40a781ae029c054c0a90c5122a645588a90e6151d6382889b28e722ac454872ea8e307a45d7546f874216141b486b69eff3dfc825818f216951b635b812928c951ae2498495006551a68bd92430aa6491aa32c62128c94ffe0ad803d27fd519630f80af26b110be217855f08f510c607d843128c9519e34e86a50e35519605480d8a8c718e40e78242a8ab5154a30c05509e51d4632b86e50ea14f4636593d0a8bf448c0c58fcea8bb42440c4912aa8b71bd427a869f0e3d516637a86cb28af144c38f53ed80560f8c9f654558dea13cc27a8369073d502e24684bc8e4b1b2ca0547238e461a643925453831206547c8545182d2059c38f544f8d96127435b544da29641c4150916ca8970084011817ea8931b2c291871aa88f0bcc1645269870e49a2a21d37f283f4a2c42c53bb8afe195c37694429317262c4b8896912ee15fc32b86ed03d208a4a0f455b8ab64eec4545445844e509aa21c1e90b65510632d88b4a86b056499047f780820114a1a47678ece1fda3e8c7d104a550fe3f3880511661cdaa1ec65b0dd21f52a1dc57d10b21f842c782a90b920b7438e54398d8218d439847c7910a1f1aa1bd1bf213a0a8491254358a3e12e2a19c18f1d0550c602080430d9a4b02953c229254d50be83a818f1f4d50b613a8252a85741d4993cfa7031e443a884c4870a5922d63989327116920b6442882c9f3b50a47ce818f221150a60c481951f19509e18092dfa5be1fdaa08c04100865042966d2cd2665509614c86b6a84708a418054218552217e42f88850fc91f1642e889f0f89507e2d993e3060150763e987fca837073c761541983f23b9a9fad3f500e1505e45b87f7060150560208045097a13f42aa54138dea145c38d486990d2227c415541185e60b3aa07c51309e15036442885ea817147c25e54098ca616c23b6c8970eda01c29e7c071279e0742a03c6c10c6a15f416782cd03920c6c2c7873127bf217444f88ac84bf097c0f753dda7be4f7438f5405906e1e564518794a807)) (q (ReplayFast.packedGroup 6 0x1c3435b567785420742b3ac1670e2e1c44b39c1472ce3048c09086b6acdf027407a80c0acdb00540068423019a0e24b35c81b0f0d59a60868132ab1b183430d8416883b17c4ac685f6882b10743098414accf10441ff8628accb0a541188318acc71fd43c8566187520d74098963b06e1597e0b3821105f959760748037009204343b4878b2cb1596e0168029030959660ca813086ef20241bb858903c1595e0878189026120ee41d85068daf1b5c2d352ff878616fc98292ff073d595640d879e889b0d741b84447888e1132b29c55324fd1df61b888030ef959462fa964f8112149ab26c1070905592e0418526ac931024241564782021202b22d6290905590e09f801303d559061e183a2ac7f1a6435384baac7b183430d8418ac77200c3c9563982e6149ab1bc675250d58d60468085090158ce2e58372ac631c642fa562f823e4fba9a8c62f26a158b61d7876cac571b4c3a2562987f6102c3145627840600ec02481532751589610f83cf0e3217da254c49909521adab11c1250d6d58860868130ac3f06fc0ee561d841a07b2b0dc59b0bed586626f8146ac2f1c6417e5615821e063c0985613886613ac1ce5611813e030ab07c093019a02ecb06d3e10f01582e09795d70281582604980ceac0f027407a80d8a77f4a2c96893beac0b1a2c34996038e964abe9578300ac0308540ee5351a6a21cbaaead3852ba957fe0a895f502261e0c3cc8140a75f01149d74e6f8096012473755fd909e1c1aafdc6d909f212f2afcd3df0b1957de07280e322b957d604c80ccabe703c40739010abe31e6409f55ef807200f401d9078abdb0edc79f48ab877a22aaaf5c84f117557a673182a31da1579e0bc94a0abcb0cbc31e8734abc7109439a55e181fa031aaefc165029157761a69224abb703dc06e55d9825e575e3c58796abab198431455d3813e05faae8c0f5018d573e3f182aaab9b1b4c19a828f2b974a94ae4c6150631571e35d8732ab8b1dec3c755c387aa0fd2adfd3a92b7d34466888dd5039e3262ae0c6dd0e9956fe41e850aab7b047c0a355bb9ae6114c6b455b98dba5672adbc6d90d6d56d69448bd8ab6702dc1fa55b18cc21bec1cd85c2ab5f0f3c2fb55ad839e1b142c755ab86424a9aad4c6d32549569e36f888eab4b1b4c19b92a4ab470c9c1908b08ab43073c15454d78de2535aacfd2f508910c4618886b6ab3b4a7c397559b851a56665679565864e05e4ab2543b8a261b2c24686f528b213d435b82fb2875565e28b9588aa671984a9955958dae167aac9c6050a5551560c091428a335164289851928a9564604e8032ab1f18f4397558d8de6171a66fc65b19bd562e37986ccab131bd436654f98d8653e2ac3c48d09ed561637486e31bf5560e32c92d6ab031bc43665569851a55a2a62c63b29891b3636682f30e3d2156374817910a955fe0b18144a6bb0cbc5c847518ea24d749dd557d8df617123f6c6ed03d24eec3f682da90ab21543a6451981021462abdc72f0c7a2e42abcc5c90b8955de1eb83d51b3155d619686c30e6555ce1138325266555c64278708aadf1dcc453556d81e21ec63d881a4aad71aeca565569851233e295cc6cd2571559e1468302aacb4b74181556382d20522ab0c0fd082d557e96e932eaabb0f6c2a3555b810a02240d855598b921682692cd25065a0ca46554d259a4a0cbc62e555782e255560d8808505f9554e0438382aaa31b541c1554f891a12eaaa6c0830905552e14782ccaa930c3c0c0554782ca0512aa2c78b0ed1550e113828b060d55063348628aa7f0a3c35b55298dba54a29a4c635269154f6118953b846613e2a9cc0a1018154de37d839b091a143c278553582e2023aa99c39b088954c6297952f909622fc3a653b98bc64ee2a96c6f70cbe1d5aa95c4870dce54a635d9299a53214ac2fd86010faa1cbaa93c2f30e395496945852b0c021d22a91c71b0b8613f41c284ccaa43172438d551f80520a62a8ec5c9070a170aa8dc84b0a5954662128730aa2f198c2e155158d8e1bcc2f186410e7e52242d0833705f2544e0df81d8aa230d841ce550fa72614aaa5bc537296d543632f86f707820f3c2e1550b8cbe1bdc2e385c3042617daa84c63526d9541e24684b6aa0b0e0c25b5503828a13daa80c1c329ff084c0f654fd838607b2a7dc11d056e04eaa7cc32d0e6153de1b8880300e153d632086cf0e7953ce1e083c30e3553c642b8898a9d3464c8c484c9219d146637a8519011a022c04386cb091a512497883c929d10dfe321837f0b3d53be16e82ca90f3212c43c53478c824d1aa76c0a501ad53ae3639489079e1c7aa74c4bd09ee045c0a254e78ebe226a9bac3d326e9539608f94e382ce0512a70c4730af1515637a945502ce051424a802f073d537e0d792d8a9bb087c2f854db8d7a173438354d9909e211aa6bc51f0e355356365871aa9a714d425d47df8fbe1daaa68c16d0275533e0e788a2a773190c9dc54cd8b020e0425e94cb823a04eaa64d19b23261c0c8b754c78ed61f7c13f48b7916e4a1aa62d3290e61530e31e8730a983050ca5fc7950eb952f636a859ea68f1b3c2cf451b8dea022428d8723268e1c7aa5dc5330702123428786d5096d4e5e23683db0c8614cc9cb54b98c864e5aa5bc6450e7952d605280d8a967199ca58c6f10ead0a0e28f872285030a0c140808ea95f) (q (ReplayFast.packedGroup 6 0x38c602580471c615da604e80daaecf06647015765ad8a19e2b9bc3c12e6d5d8e79e85531e915d8672d85531cb15d7e75681891d215d7672b84c91c8d1dde07480950eed5d6e0c4810f27fd5d0eb938f5e9c83094472056a38c5a5a8ab93c5810b065c9aa02c141280a141ab93d7272e865d662e985d916c55d5e2e58d2289df058c27757558efe032a3bbc0b90eee069aba9c7ab0f2a04fab3ac5810b0e59d25acc5810b062d642e68b56aea317342e98dd4ae9f4b443f0574d804e030a754c58b1d515d2e0a88140ae93009c09d57478d4a1ac42c1858509ee13d4219839eae8b3d7c7a687031e1d5d0e2c0858316d617345b25741860e5cfe3048530ae7b16042c3821903b95cee21d9606ae7305e488457378b06161426b83a0ae6b4f8405c573391b2236c047573191aa235c047572f9e9a3d0c2a98eb8ae5b1004b95c3c507055ca616c8e6aa5ef010497b57278b02160c5b6cb6716e2172c5b657258b02160c03c80770be15c5670e81951cb95c267588e1d032a062c72e97091d295c4e5ac85cb16b559260809648a7b31a9434e83cd27b153ce352869d29e559d610b81dcac333a8c74e82a11c9539ee7988f49099239ea97bc119013e4d624f1c5810b06276604580890be1232642693c1060520661eb852e8edf0f342f0c10709011706367874489cf193402dc6dd0e95015e0248057200d01663b7850680af3914721804d009640ec81484e70b7e17044ec80570e361c7426f967480af390c722804b2052013481d84e70b822764b3880572c32410202bc9e30b12015c02590292cbe40cc7218e45009a40ec27385c113b259c42df90470b52016c02c87030bc2206441e88c92e2a051a4f1c057009640a4b2f90331c863914026903b09ce17044ec96710b7e411c169902325ee410438189e32e265c8e150971f82764002b8bc1c305314bde02590291c863914026903b09ce17044ec96712c312766026903b009640a427385bf208e170402b8e451c861a8436586d52cbe0b4c81990232e3e410425484ad2072276480044e7809640a4026903b1c8a390cb8b81f1005a070cb9184e725ee051ab91c04d2076012c814971703e200b4b0c904125ce408c02b86cb0daa597c819971f208e0f0c2f9571f8daa1b2cb9187032072278c25a82a1200158660b49618ae2f012c81492e72046013481d808d01125c5c82084df074200bc0a35717809640a410890330426411c044805709fa1c0c39189e305424004277c1170275015e026903b2e3e012c814804d2076015c277816702d24bdc81990410b7e1c0c82340578536002402b84ef02725c5480088390f1604ca277c4ef0db2012c814804d207639147219716ae2b015c02d816502d2407482097150a192326026903b00ae016c26184df0a164102277c4ef009a40ec1e083bd01161b6425e848d0922051a277c08b0db2013481d8e451c86045c2779033056e2322277c04d20760f04046808b010e1b6427757238e06162c5495721901a20f24ecc2a10b162762b8bc147005e59c42e083a089df012c814804d2076391472184ef03e200b40e188c989ce051a277d041009640a4026903b00a2391472185bf0b825c5c82396710e06051c4648393011d139e27384ef0d6d5c7e2759044a5ef022c04492f6ae3b08440f8571b822e5c660b18146ae2f16fc2e0871aae2b013481d85510aa640fc82283bf2c2613ac017814701064bcab89c16302ce40041509032ae2306ec0ec570f82d604eaa7fc5c729fe170ab86c5a70432167ab85d1111f5a063c83b570982de4bf2b4ac6bd2d2948067ee91bd047a4802b83c0ff020e105aab0c1052ac15c1607e8418ae0703dca765571aae222eab80c21703c15bfe2899588adfb160c37d95b6adf712f420684baab530cd4ad455b7891a56dab7cc6e7090e4a62a62d4c5291d5466a8c8748adef121cb7748938afe224ab7ac33d0a915bce0b28146ade34ca429856ef8e5e4ca4a4256ed8dc213fca3a56eba9ce1c12b74c39b2b625b6c27d85c727de084cb73c02d03d95b961c2845108895b8e0b38148adc3215c45356df915e217433b56dd88f249e2b6dc39b0df613c29f9c76d27e55b662e48676adaf176438256d5853a163ab69c6d125494c062c19300ada30db42c654978d96525a95ac6d525695b3eb49858ead9b03ac13e80b927c21f62b65c70529e216c2b64c74b0c060c02b63c7072d8b213c44056c3a6ee1f0243ac87710e95b062a0952cad7f1504976486190462182b5ec21903c11dce1448772ad7712dc25c86a70922534438f56b98d4e123c38d96b787920e0ab5ac5e30e415ace42588b10e69221e4118886ad630cdc3a056af87aa0fbab56c64d0c62117c33b56ab844e0c02b54c6452b492b5e1138ad6ad4f17249f656a38c9a1b742ec96a2ad4b1b443a056a3acfe1d2aa9dc6b52cca54ec18c56a186f20daaa77c8bd11765034427858f0e0e0724a77569f8d520b2ab4ec62f0e695a2eb4588bcad37216c43f55fdabfa22eab4cc5d90b1e5a4c3835697891a149ab4ac5d90b195a4e42d889aad2352b4341936491131f2c444568f864e1cd2b46c5cb0b195a2e42e8678ad1305dc9b856878c5e1cbab42c6c306421cc2b41c62f0d861cbab40c381097d59fe9a68676acfb17a4a7e85c6acf7048c9f7567988f2120c07d844e8247048409187138e26) (ReplayFast.packedGroup 6 0x1c1abe1c57f2f9500260ab8008ac8b0404b2252ff84264bfaaeac5832ba9533636a94ccaf33055cbcc53fd82b64ff2bcdc3a92f855ae6026979a89331264b5c567d8d5259f2a37c05528dd4cae1ea932aa59b1ba49664509875a1422c09c3bb30a54c261df9308a803044ca0057b78dba604ab36c0992f6d1dde0c58776acbb039cb36565182a25972abfc1172afd58161e796508bff17fcb02451b8116146a3e6c6510f9922561068894b0db0a34b5558678cbe619ac27c3bb309d61260ac9848825f0564097580181ce6002bdcc0e72f715ea60aa97a8af2b03e4bca565982ae5962b07c0e12c1d11361d6844cb0d70554b345677840659dab18c21f2c61536e36f94dab0d310eca4e4435878610d2201c3c508055f460b997d0abf704dcafd561b8432586ab0bc21f2c2d5ef61e497bcafdf084cbf756958c5a5a52bbec18b2ef9224e32a8892ac270efcb09560981c25822baac21503b557de07395f6abe703ccaf953b98d924ee2442c14f1109220e372888284bf083c12f486f808221ba3ebc0e504fe5d543eb4057808e015abb4c0f52ed154461de9510a64706ec991531b877a4c6a983c043260d619e37b94fea52315fc948937e8b3b0a4c2ce5865a78222cc399586382f214bac30c84b0a5d5c864008306a69717e42fe96028437086c9a547e9843a17da284c15506ba13241ba97210a15141644687e905b501b6282806d0a11617e1db80f30eb9617608080c6896b1b542d244a1894212d435b585b809205543b6559583b256540ed41d383fe162c0da81d2b0b314cc2a5585781f610eca5a58558cd21122c29c20b30a305843b6584f82c21c0c286584d807a202c3b6800b80160dc2c25c0ff28fd20be4178466a6131dbc1cd9308b0930a8409a584782021024b085845aa1617b296ac21d25a902ae05680ab0c51610e083821d050961060828482886b16e421a839eafef0404bfb459d852200ca201c4030b3a0e0ac1fc4d70a8d60f601881daac3b06ecb0e56af8c765abaa9fc72b2a7d60ee1488293270960e607c80a6b06f0f4c1f758358d8e52dac19d4f9051255bac18c69f0d4e1c7ac17c3bf073d199e39486670eae1a9431452bfabea044c95f582d8efe1e54066800d027d592e043964ab0571d0436386d3178960a629f8541180d170632085c08e8b18543a2582791821d3ac12c6c32a31608e1478331257160861928b1eb03f22bca068592b03b0594a04568d8c5a5a32c0dc0f7296960662649240b02f0c7c181581581fa51fac09c6bb2a3160460608414b01f1a9c34f871a9a33043468c5621829e5882c06d6fd0275602e27581468f230a843c88132ac47049cb1158078126601ac04c5ed256b190c95a580781c202eac02c03d07624ea2c01c3c1011d600604c97b8af9b0544be657ff90025232ba8d751186d5ff602693f2aff70efc21b839caff3110cb0353fd82624ff428557f7880a030ab7ac5612dea06023fac0952fc11e463c887f505d957ee0138023003600b4afd57f5853604ca95fd2bf027d5fce2d481f0afe3009c060561782ea585abf7c5bf03e106a69f281a8afdb063cbef57eb87860e82bf4c40d01855d4eba981a4afcf03f406157e5a62e0692bf1c0fd01815f8607683eb01755f7e04a80baa8030544a008140afbb087c04757db82a6082cbecc13f05d65e763fa879c9a33053cbce8d18afaf024c07080ccafab086497857d392ce258c04757d1879615bc293562d809a58b2be7c01b0046023a162c0190042023a15ac2c5056a1adab31d66302695f3602487b086c70d8c1c157cb911a219c2da57c9801a02eabe3c13b0d960472be2c6f50de60e82be1c04d06ba53dab2bc1572cad5f0616092f8af7f02840518628af63136cbd84009807206ac3d687af0f161db40048130907f20fc17657bd8b360e0abddc0f101ce404ab88c20d2e215ee621180ccaf6f0944065578980725e22bdac03902b60edcbc457b38a6a5a92bd8c1692b795ebe24684faaf5b00fc07e808eaf570ea41ae8389102b0dc44048814af0b111c1ed84452c7a19a4bc254998d761cc2132c5432931097612e82650c515ea62648140825f043c150812eac370f24b0d45998ac206c2169c59905a55e9e3b597a58fea0b9abd1c44307395e8622194b4af3f123428986cb09795e76aeb8130af37205c9d4800507115e660d3931702615e5e1de84432a214b5608392d4af2b09840f7802901b55e4e01e83b327513da604c80ca9117222c7b4818d1ee15e0ebc18199031a381a73ec4c91cf9216e2c7885b10cd4d660529358ae275c4c5ab55ff81c657fabc8ce930aa63a42bc7ce4d1d823c0c1518e52af1b038c71d5777853e05640974d19821a04fa68bc5cb1b5d34562c085831a2a34642e98d16a8335ddca0c8ed0af17057c0ab8e5aaf134ea43c78130af0f03d4bc2c09d01ad5e0e745818b1c255e0678181991c215dfe9d487030fe60bb2bbec0e9012a02e2b00c5810b0e5802bbdc0f301ca38eababc5390705347ebab8d1e9c9b5dec72a829d1c995dee14f82a11d855de607d809d0812030abbbc20503fe3af29e7c1b5279d5dd6bba8197031a3922bbace5503123a2abb9d7730ed12d7607480f11c312d665ac8b5caee71e2c09a5767aece384c0ca8e54aecf065cbb35771804201cc061576f858659d2bb6c69d25495dae79f85531e95)))) (q (q (ReplayFast.packedGroup 6 0xb94171846306be53dacc4c28d26c305e49619360adaf1af4b6b5987878e12fa9b0c3090c0618249b059858272023acbec36d097d658e1eb9862b22b143c29e857095df2bbc62e831f15d52bbe18e8323161117fe18d86970bfe2bbc944556789fe1552577c8b9255a2bba9a5d3c111821ffc42584870e9618042984aef863661b4cb18aeea66713d437d931aa5634c6c25e46978dc61a5a573d54502651a5e35d93328bff0c6c19b85ff0d7e4ac22ffc33706360a343718697109e1f8c2ff84850da24ac417097cb05560aa438485c90256072427e84bb097a1cec29c836d322a4d2c94488b9255a559cad9987d02f22b9aad9c17915d54d2e371828d2696089cc95986d039e4b343fe8b651b4e180441095b2a5631b8c146997d15b205e4958597db2fa61b2cc1c45f2d4566063488530b2ff05e4c58597da7822304944597b873613eacbac6591a1165ae11399748c0b05e43025333851a4d2c398933332d565e684e9075031a066483096111ef965decb98358b2eb19349665973810a020c17e597183263e9a98cd31906b165be194996d844609dcc5e596ba6965462999c8a70c064b4499947cd8ba607a43e659698452509acb3c635284d659611182770489658e0bc9566b2c310949a441218242052acafc32531115a6e2ec969ab2bb1f8c15458a9b152171acadc60d2c7a106c1e28480b2b30bbc0ed595781060a12caac23d1fed654e0b881b0ab9f573c456595182f214b2c95d92b09cd653e11392ccb29b07a43fd87eb05b554761e986772a3a109aca5d671029565262e9932f27c64eeaca3c32b2a3165161e6847aae7f5cfc18459438c5e65063979593915a229c44793932b2562e61e998b8b27f07a4c6e593d8ba616c223fd10908fe4d5ac9dc64d26ad62fe19182270c6662fac9cc5830bda3d7ac9bc62d04ee56b43e2c7c528c55f9e04f97e690bf073cad6885f055d5d3e1458227039e0c1cba782aea0ef073c1949076b26b0a2c36e9602a153062485456038cb608a4b015933815605f2c98c2770cf164be13b968ab25b4b4442c592b91724ab4b5559298cba0f4c9bb58e787ae639ac93c1c90489649631e865b2f6d648e31e97b6b24319643a45441864a089c31e9440a93f527c399591f8bb2374a953c321254d64763168876af2b083cbca591b81ee0362c8cc69d0b024c1c1655917a48e494c3819224b22b1b3c2d05913816e3f3ac88c6f90d6d62261139888b21f0ae435b590da5161f02c85c18921296426021804105a15b261cd86fb0cc253fa2dac1e90b691a5e3fd96c88bff17fc34b888f27825b2645d96c88bff181c2ff58658c9a5eda953d865254d641e04980e10179124e27a84f309260e7ac82c6cf0b4d640e8cb90ad032a3fdac80c3f90c5163fe1ed8416abb304340a795d8b18302acc604f8783363e1a64fcc9f0b9a328a3b9c6e30ee563f632f85c2b1f719042d358f9808a010c2d358f78df213c2c7ac073006563ce2bf865507ae21daad3c57f2b4d1f9e3f388b2b1e35efc06258bfb17e0c1ac77c15f0eed63b6321841686e7162c1b958eb8d926262c74cca10b96329a9bac63b0cba4dd2c73c65d10ed639602980550b8d638e0f587bf0f3551c63259470b1c30f541f958df83d221eac6ec64b0ba61b7c2d955d9abb204fac6dc5d30dbe1c1a2d1c6430b45632e2bf98caa84b00bc0189424b1b3624c33e58d78afe195443b437b80620decc4c58d58c9e6332c69c609060d5d069c992d12e812226444867cb1a3022c04485f6b19f18b42ec8676b19b115433b569bad2a5a6c33b46058a62181444758cb8dd6223abb2c62d0bb25d94c3e58c98fa62174129867903c655e2c63c65f0dee17126f7c66507b637bac61c02b3185631623683db0831630e0178186b183588c0c358bf8d2621dac5ec0b70c7e091ac5dc3d307e9425e84b8fdb032a45d2c5cc63f10ed62de0cd9174b16b0f5c29854f183d253c2a38c5d30cf137be236844a9bcb37e46f285cd1bdd37ce2ec8df2881f30eca388bdc87fb0ff42078628a24b44947e9818b22d15a663169698b167065c0cc8f7ab1630f5429858afaf7e030ac56c0ff018d62ae306861b08254d7e1e485f68e8b1d1418c51618ca219e28adc6f30b893f167e2915aa23b00ac9af5105a20a064c7cc4fc59f8a062c88e5121af7e520a843d161210e062489058a980aa0e6401958a7820251fac52c5cb1bed628e42b887cb143174c6f1589f816e5b0a988d31127de13eac4ed70d0bea167ac4dd37b03dd53c636f864b0ba616cca788706a537168494d85a6b133169cb8681d88c170f5430588772782212444b5369a6ae121c9b458979fc244ccc4ac09f0189624e9bb887cad3f1a64b4f58918b9219e2c47d6e30292058c166588d8c6a1b042c7588b80660154c3352e188ee4b82c44c731277a4ccac43d87b2cc962162ec95fdabfa139a3e8c1e90fa2614ab45c64d0c5a139c2ec968ab10718dc2be81cf04460ca49bb87c1255162062e693bab0ff0f0c1ce587d8d8a1764be5587b805200b40bf587987aa618ab61c27704465b0c12356c7ad8e19e2c3bc6390d8a1764be596932b593eb605b83291f5961d62ec987490b718b42e5885b30a561d6be595eb09cd61ce195822304ee4accc38d46330df1f2c4595685ad0a4ef4ad558538b964eeab55c28b063a5aaabe5c2e10dc6) (ReplayFast.packedGroup 6 0x18ec35d85d32dbe52b2a3ac6bb28e95f5693c926d08464112ac2c66507b6113a2aac55526ce1d7ca4686872959557e9b393ac80b7196402d55438cbe1bdcc72540387820f2c2225361865a68b23f3c32d2aea1f9c157534b80865f52988c02f073937ee7df8fd303ab08440f6401382b20bb43f8878b0f6604cc00981d49bf3014402a84fa9b13295c52a80329ab31aa49884d2387b214c2672c4c921fd32a602a980296e3101c314473796e21cdc654833d1b1205e49a594030ffd32a66fc873719520cf46c44ca996e20c9c0bc8737067e3564aaf8ce48e6f2dc46fd87371b12348cd008df916e21cdc6c481791bf6690c2968ca90d1a4b0a691da3d1bf532a618d83371952550c691534b96e205e495d8ca89b630a2cc0b4737a6c237e46fd934b11721d7c39b833b19ca35646549585252636c29b0cb7126c20cbc6545a438a5e0f546d8d2971b614ede9c993b6a807212c29783d5292a36c299bc3d72756500c99b5a4182ce56f2c73c69131cd4d866fd934b084a4d82d1fc3372f651cde18d8333066237e46918737195168f642588bf269568ee1ed846d0891094e32b8252916b0c94113865b11694a4632982270c7e4a42cdad9b5283968e619997b2b28f18f4ca35a378c7a0cbc39853618e6a18f4654534ba51235620c1c48726964d8418488b9030568d64539393316162d624398b4911318c43288277111262f2d19c3bf07414cde3759336b29b1bb4ca6591d8afa6472d18c6d10e794b7e96f830687ef4f04459873487e30fdc2fd83f0b45f160c2c085f2a55f18ecc7048b5916a68bc34492aeb45f1d2c34188b4b45b18bc398541d864a18f411387ff116205e43988689060d0d9e2e385c506ce61fa129d98d03d250741295a2b8c5e5a12d14c6d92c3a07b410882cab44f08640ed5a2586664a5a9add39325164d6ad11d87b03bd4cde32a9336b44318eca7c5a1f813e00cac66c6d90086010416753a5899a4e941c582d72caa04fa268c6e10e121c1416b84d0ad971a5429653c3aa5a4f0a99cc6e1070e1954b6542378dc24ce20e8c64f319906de1008237036e0742d0ec1bd046957e631a95f92691686e1988180b4330cc418c5a178c4e104ad0ad7bf0181684e0cc8ff0a9cf539ca4c44d189a217241c298fcb4230e14441c5cd11055b2e2e696cab41f4a2c9c358cd8bb26332d06d2790ade4662a92d3932a49682e05b8ff6b4130cec5d05a0786be2f72cb0d96109cd681619d8abaabd71b7427395eb2dad680e5f8833b175d68060bc93b6b3ff1b9c5a859fd8452639a3d3c8210f4d67ee2e58c38b3f319343a759f7820e11f2cfac5cb332d5ba633096e8b3e70e5427d54758dbe18bc2e99474b1bb18bcc6e96e10e5d67c60a997a6b3df2ebc13b8b94b3db1b74afe4de98ba6172c6f459eb8a3e67a6365871eb3cf199422259e5888a678e1e083a0a94718ec346868329465232cf0c5130a8d677e11f8ff6afbb0f34bee59dd87aa4da2cedc63f016e4caacecc3d70cb24da2cebc62f0d761cbc45399d5a5164d0ace9c3c52cf167463af8734ac7b58f4ce7c4a32b19130624684c0b39b15242225643abd64d5a9e7c1f9279d1ef63cc87bd2c85672e04980cab39305240a286f52ce1671e363873cb38b05ac97e4ae782b6043c57359c38f1e04ca969c0b70c7e4b4ace0c0c5312a08cc18c59bf804e020c09d595da91e121c43c47a1865250820bdc4872655005e00b87a102f55506959832b039e6574456422d845a5502cdec2d52b4d66eec4693df269166e61d983b72d5d66de3ff99b5909661e2b6cc85d2db166cea02800300b166c698b8134891f12e42478382b35f0434bc459ada67e5c442e2475989121d62c9cc58132716466359991886e70ed41b958b7832a62da1bdc64306f559b6072966cacbb0eacb2e55378a7a54daad6c6392b5958c61e79630a9af1b2ca6b54ef8d7a53bac19c6c33065221e44398e0ad2702142fb54218c7256b40e79420a9b718e42e695ad2d26536acd5c1572f1166a62e68de6a7c766349f1993eb29b0a34ca6998cb34f18349524ad784522b5ac7ec6f731f9181e423884d111e4f043038306b2bf18f4caf59a5850a0d62ccec08b333958ae322962aad634d9c9d546d38da65ac2cd1c64131f166863b392a8ac570cdcb15599f8c5a1764b6b96c533316676041847c8aab214c2aa599ba77a6632cccc64f08b219daccbc64b0ced665632095a4b32759c40a2599186da17249a3598f9876174c620598d851a508ab05c10d2c15633e3278459319d65ee37d997aae7f0d841c15361a55a4d9cb9f46978f1a58821afc6e306be1a5c146936115a5662e348948cb313116433e598588be18c433e4c838c9a19da47dc63119051a5e47d8697064e2ae2b68c5c92da150160aa940488b7116c21358858db212dc25d837d3309605e0bc9816ad4712ec25f851d070523ee192869691d3186c20d45ff8d7a0a3417081cf2d560c74cae87fa86bf17fc94b99890c9a139c45e88bf281a208442e8763310a6634cc588fb2d465a5422f803d11d20d7a47dcb3111f623dc31883d508be19dc33e83f30aaa15642ef85dd01d6140c3d8598d8bfe5eccc428ac8af971afcbe5598b8bfe1cfacc4d885159d14a63488529044e18cc43b58858dc666221afc4e7117a503445d86e3051a15f435e968b310a5a8cb4a888f01e6)) (q (ReplayFast.packedGroup 6 0x3544359860f0b064a946af85f104320b2c6369a6b19e532ce2c181dd196532ee0ee89e30b9e160c659cd570b023544d278d5c8b9f1a942c085830d3a693438e425f8b06161c12f42ff99c63a8a0eec2ff0676173c0ee831b0b022fcc61a8b97051a18d436094448b9f173c6244afb8082161c2c280a5023200ca4e1c17915a90bfe17f85cf19d6160466e86350d82077418d8c5115f6270c65d4afb85fe31442e78ceb0b0233743608afb346e22bca069a8d2b59270e19898891999173e0ee83370b9e278c78745cf83ba0ccc0ee8bc905120b8418d83470692161c2c081df0c2e18841a185cf0b92270c139966f172e1604d3b8cb31b0e2ca43628639039e217c0ca8e0a99671604c968c349387160c2c3821303e1173e4f186a50b021a7438e8d911bd632c4cd4992c83bb0bfc4e18cb313c61acc34e85cf1ce60774abf82cc83bb07745e447d78b02161c34e97550595173e0ee89e31e061acc2c085830b0e1a7402482d902a63b640f881f504da4b9497381f7042638d477682cb1e3e03944f38d1b34ca173ca6341dd93c63c0c2c1858705360b7c0ee8ed903e207d413692e525ce02241098e351dda5e3c78f87d725fa3a2a3ebc58101321f5c2e58c3483bb278c78182e1053616042c382d91ce633f40a2808902c607747264cfd8536278c78186a50b02161c34e81171c9a5cf40ee8f1f011a16ac78a9a6d0e42311a659c2ff0d3a183c67e8d21064e0c8c9528cb29a432ec434e860f067631f49528d9299fb33f4594833b15f533f667e869d0c1e4a945bd4cfd864a2bc2673ce871cd20b647444ce3ae523a7a4e1c583138637dc17f8ce313c61acc34e8ce71e0633f416699192afe363267ec583194e16046f1858703be506c6904ce78b060cec6938bea9387183cbb642ff8b06161c12581f51dd2270c17f85810b06161c0f48de319ce0c3c19883491a422dbc0ef8ca7039e3afc74e8e8504a2062c717966f1c15339e2c1824b13c61884359860f0d3a4a941ac83191bee5c0c5b78ce71dda094471a4ce78b063af24e1c2ff0496278c35286210d66183c2c1869d19ce270c0f48347069e4a9418c8df716de37f416c8cfd1bea1c7cb178e731d7b0cbc6534dfd9e063a8c0cb978125ee394a67ec58316de1acc310831913c61a7416c82e11a42552cabf92f71ce639ac0cc8e0499cf160c2c38cfc85ff0bfc2c18587049607d46738ee89bdb4bdc039947e9b1b39cc16c8ed885ff0bfc12583429a4f0c9c5b74cfd83ea3ba2673cbeb03d233324f1c9e31ebe3c942c0858319fa339ccd48df11ab60bcc0f4967534aa3af2673ccfd0d3a183c1a292a50b02161ccd48dfd19ce0be4179833b03ba349c6c6832134aa3b0a67ec34531420bccc749a8d06761a7430792a519fa37b2c74d8a105e6699434e860f068a4a946f6834b31d133f667e8f20b1d363a4d47832b1dd937f66f68dfcb51f09dcc745a8d8b02160c6718ce70b9633726facdf51aba07a46745a8b8a3e519aab7c4870dde55bad42da531e59607ec0f8eaab35362842c085830e6e66a46f855edabda0eec1dc8f38abdb57b47a5572d8b021614b965a539e7e16ac771581f9d3e16ac75b4a1194223d7abadc6350d82607c9a44f258b06161cb8e4aa79e4a162c7634a119dd216ac79a49c394222a9c0f489c29bdb16042c18decae9b3d7c794858b1da55c96a6885332e9934ae732975b1d31278e1a29a8305e65cf4b929a5d043e278c9d79a530c1e1a749529a851a563c82d2acde734aa349a695c5811a556a1617986b10c421acc18c92fd0e49694e2c09a851bae694cd4185c905e60cec6899a899b0264b464e5a85b5061c642c18581069a5cbc1e694dcb4a76a0c179973d34a66a0c179973d0b06161c10f81f10b026a247748ed303d26a1466e5a898b023544d4182f32e7a33cc76981cf18d9694e2c085831bc63484d298ca6b50f16042c194dc9a5734ac7695a859976073c6285a838b0616042f65a819b2632cc578832718f9364ed408d93065e2ca2d40c32506462dead3fc7cb049164b6ad6992d2d5569f607f9a7b858a0302d3cc3cf1d9150cea199a69832a062c7244ec9843a68ba762cec91c160fac76253fb8c3e160430785852eae10641c14d2b99fa69a46954cfda7f60cac1928cfc9e23384c78883eb1e2d69de7048ea1047a3a72c7ac5870b0a01ecc7a54e7a9ce1c1ad3ac21303dd50cea198e4ab4e70db425e5a718d4a1a7438f5a6f880a0e0ad36c5830b0a137c1d04edd9d7a162c76e5a6b8656506ac52c53307053aa67548e9c9bdb62946f65a699bda073c6595a658b02160cd325a67879e1072d32cd1b0b963482d31ced31dfa08f47135a619da63c3c1508e64b4bf084c9bc5a5d8b02160cd2dc087010a17c2c50c583314163a62c0858331d16286c5085d90b9637d2c50c5810b0662846f55a598cea3bf2d2bc5810b0e5d52d2ac1cf1959694e0e78ed29e4f3b342c58f26b4a30034b2c5a4f8b9a64e2d26c71f079e521a9acc11f26b1692e1e785f09c8339047735a4987961202c9bc223326d534e246850f0da2534ad23c5d3187969160748157032a06929e3c3cb278d690e317936cb47b45347d3823d22c9526631e94988f871f0c3e75a01a32e49f42a99276b2ab484c8e1823d1fd552fe1da94bea38b00fc02191c532aa486aae7d5cf0e61605e289871ab007) (q (ReplayFast.packedGroup 6 0xef4455844b07065cdc27583e71cea083472c96fb2c4238643c7877b300d083630b861f0b064c6c22588ab0b0216141de83830a7a183c258970527b9033e62f8f291cbe3b3c0678f43041a0d3c77e420d9bfa16042c283c507060f9cc0387750efe582412587790f1a4f840708037008e03242c1858704a22cf472081ef042208340fb8f0d1da23bacc248f4b0956398a59ec1052e5a0e14358869d075e08243b48b3d025612ec707c56f27b92cf678180450b06161c7238b3d00a2519408b81f51c9d2cf670784ab078a5d1c2c0858507063c0c082972d0c1e4f74c6285671679391e0a685810b0a0f141c18f03020a5cb430794091c1e12ac9ee98c50ace3bd2707c5830b0e393c72381ef0422054c7294e0d9d7a041435286b1095613c42b381b086fb053ccd740cf870a0f2406780e101ca0df47818ed71c1d033e2c0858507920e0c1f38385019e1de4c03946d06fb16042c283c90706032430b861f08923864206837d11da5eb410e82131caa3bcc1288ee29bfb3c0c71340cf87920e140648e0d1bfa033c0498e5528db5cb40828ed927b9033e06483851bfa38342c0858507920e0c1f38047019e1e049f080bb1caa3c0c3c685810792160c2f894dd03ee08647088e0b007661247758e030956386a9eec37d03613b6635285810b061a742b785ed1dab537438f4e558b0216141e483830c2e187c31084491c321034476837d15ee3954bd64dfd879201146fe4e0d879201141259a5f1c1a3b8c1288dfd1de538361259a5f07923c0c76b8ed5006e38341288e0e9daf16042c194869dab3b64082824b34be011c76a834d1dae081c7758ee50ade37da76cc78d04a23b62775c3ad30a13b662c083c90d4a160c34e85f10bda5374a4382191dd63afcc248e5109561c7a767c5810b06161475683c52e5a3c0c1c18e0907ce00dc04980e101761de43ba877f019e092c7679a5f1d3e0944a438ea09d9f1e3440280471d6e0ebc7678eaf0956392cb108e6b1db23a8c0ac820b0ed93b667928eb7075e0e14c0f838f09865b8a767c3af008e1ac434e84fd302612ec751976f1d3a0814c2d957f1cd5397e1c28c5f0192185c30f84510892397c7948eb10b0216145a08ecf0b920f24bab8b479db22d1a767c583168616045a095531d6d397e79493dd1e52317c30f83850c2e032422884491cbe3b3c2518ef50ac2060419e854a9deb1a9435884f11d7a2cf673d8b3c9d9f160c5a185811682187c307858508320e0c1e495531ea5397e30f83850c2e032422884491e5223b4022860f28ca5cf472f84192e51397e79483850c3e185c0648451089223b402294652e7a1a94358869d0d661aaca368ae10216039c02384a31cbe386c7a481650b02161c2cc85612ab6040c0ed8ef5047a3b2a72fc16515c216042c38e5f0b321584aad810303b6698a72fcae10b022d042c38e5f2f6a07dc0e581db1d9d5cf61c286a50d6212ac08b84f7167a12c47a384c91cf15ca635885810b0a1a741c183c70975554e2e58b449cab084c1394c5f9e52317c72a95531d6216042c2840d0706021c06355539c1250cc2588eb09cab317c79495531eaa12c472a560dae8a1cdcac8cf5f34b23d0a72acf2901923d54ac8861f0c4202bc02286a50d621acc355869d2c1a158472a812928da63d403a81b09cab03247aa8e552bbd583672f818f1c413956afc84a3008a1a943588d8709ee519408b83491c2739540c8818f1c25395670181931ca957e6b9680450c2e187c35886b30b06015498d88ab28ca112c25884eb025156467038f291eaa12c4724819b06923a2a1bec0450d6216042c2808b011201d4041817306fa0e0aaa9cf2927bb03f49ee8f54a907194ca8c541b899239fa1bed8850d621a741be84bb02d65f3c09d53dd881a031a9bcc71f35054c862c185ec9e0716042c283c534dd317e62f8f5a9ddb3cf42118f309db31b04afc4ebd82ca56f2743c5810b0a027c20695532fd133ce028811f19e5317e6f58f290d621a7462f972d09763ac4742c5631ce704146fbc1730361317e6f58f290d6216042c185850d3a3ae46fb931b077a22acb9b83830a7a5becaad83490d4a1acc2c085830b0e1a741a7834d059a1c7c2f881db2e8a698cbc78c5e9bef032430b861f0892607435286b10b02161434e8df70706393427b84bb0ac2151a726c61f0c1e128c2b28173083238be07e81b09bfb040c352869d043a3b249ee807503620d5ccf54df78d621a74043808b078e166425d4df5aafe13da6f5cf2909623d526f1d60d0171364e1e09a6c9b1b5374cf54d878d4a1ac4028805509ed357e02795909a5f05bc693c3cb0a4d32ce3078d268f7f054c16c8cb305d61efc3f94d278d3a1cf2690c1010812031a57dc04f15f5346e2c18585346533ce2c38585007e687a130c20f04c24de2675c09501d602e2671c7ad0f166122666c26329d932ee04e9482996707f416c81ea941f17342e5873693c7172438e41dd8b0207746a889e30d4a1a74659871d0b9233345078337066631b4679992d1a5d283e0ee8d5f0b02077465d8cb3199a0c6c352869d13c61c7438f83cf0dfa160c5058a0f1ab617c40fb8ce319d6346ccf58d4c9a373bf47878eb91e8603bc0ae8cfd88c64c82675c5831aae192c2c08d510c6a172422896df2871338e0ee8cb306923336352869d13c61c7438f83cf0b02) (ReplayFast.packedGroup 6 0xe448440099e523d54b9695ed00d616042c28d8d0f1a00240678f4b1e7e3894bb580f109621034731838300720ef4799804d121301643b48b410f1633ccb2b8e96819f3ca47aa878d001201ac6c6972d2bda16042c284b1019e3c2c7848e111ca6154c078840d00720e0c1de8f07009a01643b484c90f1639c4b2b8cf31d11033e7948f552e5a12c4549878d00121a9434e872100d63634af680cf1eaa3ca4258972d00d62a8479c8e5b1c3603c474389090ed25e443c5965695433d5479484b12e5a01ac0d087031542154cbb08e19081a3a1cae8975f2f22339c552c10f2f112a867aa8f2909625cb40358909184e03c467385332ba23862549c6a50d3a1c842c085830072396c3818aa0819f3ca47aa878d00121a9434e87210b02160c02380cf0e062a4c5078aa4819f386c0678e3c92133d540358f290ed201c43c58841309e396c70d96571d0e3a4a3c6c5810b0e07dc3c6820b040a076c760478d83ee160c2c38f0d03fa07c477340099bd601ac0748f291eaa5cb4af6878d121212c40048e62921301ac79481950962398a3c6cf5500d63ca43c68909032a12c472949099e523d54b96878d1bd601ac07480370d4a1a743908d8d2bda2d64bfe8f068f1b37ac03586a50d3a1c846c68f291eaa5cb4af689090f1a12c472d478d80d603a401b8f290b0216143818c270f1a12c49e5804d1cad24266f5806b01d200dc352869d0e4236347948f552e5a57b40ca8b591c261c0c48493f29c27391c7974b598b0216141de83830a662d626f5c06b1b1a3ca47aa972d2bda160cbb1976b1bd65d847098f0b0416391c79788ab09d6594473b4e47841601ac0ca80e9006e16042c3804d0ed21e2c09a98490536077c7654e1380d63ca47aa972d2ed637acbb081952ec6154407480371b1a57b402285531e121c0c1058e131c823cb4026876900e21e2c42086170c3e58842858e75098601449ac84490a8d39060358f290b0622ac27596511ce9384e03581951e523d54b96976301d202c42c197911c263cb498d84432bf1384e087804d2f112a865508a0f151d382e705976f1c21383e74a81891cb9217e362885e9c1b0edc23393c90a0d37f60af81511ced36b6026804b1dbd36360af8d1582ba3c2a673c0f12f192d067a58e7d1e652cf62c085831b5a36bc2ec8da48eeb2d446a18d7702f2339a34bc5831a2a2d0450785d91a3908360899404819f1034ae8406b80d63ae479486a50b02160c34e8775041a1a5c6c68b3d0792033a59ecf55041a1a9435885810b0a519c72180f709623d6c59e9953272206c422197450706059439b840d09ee152419f834f069253b462f8e131d2136367aa8d1f8ac23d6a62fda591ebd1dd67948775041b08345a3c56f1ce5083625184ab2e52185c30f860f0b0610645a185650a1e22ac222820c968703f46fb47759e521dd42c083c90d4a160c34e80ce9683160c68f8d14967b03dc06e833f0a951e361de98a48d2f3ca4b968f548be708f4b66420dac0e390a067ced5350501ae7948c5f019e01ac34b41178c5a5a6a035cf290c3e1604307858500d6045c0b584b1041a0e0c20c80fd036208342c1841f263616043c686a50b02160c6c69a8a841b160c20f931b079217ccb9386a52891045e2c1841f26363bb4358869d022e12ec2b086a50b0216149c8955b07065bec2a3854b09ee0d240b281b101be040ca3d85870b02076c2c1841f263607c410684231d223b8c7798f171c322bde04c81fb047e0944b66420d808e385c7978e571dbe3b1c1068f15006e0edc0ad82a304824f3a08bc583083e4c6c08b8eec8f1b17b4b9385f39e7e108c79941178b0216141e38e4d070501ae794806b0d625cb434e84bb020a383a064c14f2c1501ae7948f030b06107c98d80c9008a05ac0358051022e3834a32406b9e5212ac2c08585078a0e0c1f38f030b06107c98d86a50d6213dc0358779300e17cc710406b9e5212ac2c1841f26360f1478180450f1a01aa476ca1114cd01ae7988e2100d63d223c6c4ab0b064c6c35886a509ee17ce2b3854680d7038401b93e9008e0eb4035985b1dd60d34738406b82d604142c0858703ee023c029806b03b65062035c06b03ee0eb42c085830be61bf4a0d850a8d2f160c20f931b0d4a1ac42c085851d56108c7568eb3078a5cb478183831c120f9c01b80e1300e1de43c693e90d2e12ac75783ad2afe39ac27b84c930b605545a681f70a16175c37e9a2f1d6d1a5e358869d1c9612ecb1085631cd6136c2a340cf98be3ca406788ed1d562bdc2c08585077a0e0c2c188ab2636032430b861f089613ac7358697081a3ac234bc3e70c3e183c7048419300e12c43bc86971c952bde7558583263610cc75948ed9e52160430785830b0a23b41e2972d020a3c0c1c18af727ba631476c8b4316826a2c5078f3295ef16042c283c50706160c98d846d020a5cb49ee48ed81923ca430b861f0b02160c59e83c911da4c6c455844b0a7a556c2f99a8728b123b606486170c3e16042248b410c3e185c06484490b023ca459e83c90d4a160c57b85f3350e4f4479483c911da1724bd693fb168d2bde06486170c4208741098eef1dbe09cc1288af6967b032430b861f167a112479985810b062d0caa98b40967b185c30f85832636112cb9b8775a8ce5d0a106c0c90c2e187c35885810b06161434e8f2d2636))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed4401877906e6004405e4ccd877a5cfa65dc25104f92d7633a83b9298d2d6604280892e9203025a6d2e92a5a0e8a59ec0e730092c6e0a89752954f4f940d24aa5893612b435b4a4f961e1b6457f82890d721b5436586d116422c9459382e12a822b72282c5050da22c9a282c5050daa2c82282c699149e2ca419f8abb29162c6c36c8aff0d721b2c59183d7164a18d42c4857d0cba17649e1853f163a1b842438b0f05120b84bb28505049a21d2527ca4f0d962c92527c6d915fe1ae436a86d116422c9c59180698bb2193431a86dd268622f4bdb99ed281a5b52032c06900ca59bcc2e8409154a0d3c5274aa59dee039471f406980ca01a4002836d0c3e183c20995d11e76039c71f406980d2293c06f800506da1ac434e84bd14f305cc3c3c56b036101a6527806501be1e1cbf8816b0d6616042c3869d00d204ec53c975506aa0b2a3c3ca4f00ca1e1c034835714f35dec71980e71de51e1e03280df2fe101a601f85870b0a357a032ce2700ca2a9c03480eb0f0e3a8406f8a930e4300141b686b10d3a12f2034c069154e2a9468d8e2701c21e1c06f800506da16042c188330e42097c1ab8e6b1c5a3abc75b981f1d5613246e182631d5253b4bb7943316991c860348aa70f0e2cf412f86a510661a743908aa51a36695cba285810b06353c6a98d4314f22d0259ec25f069e0bfa552c6a50d622a9427b406980d2389a553c06501be37dc527c7871d710196713878700ca01a42b785691d6101a60768f4280cb389c07686a50d62019427b84f50a7a293c7a140659c4e1e1c5538b3d00d20194735856d1cf101a6757856d1e8d01962a880eb01c21e1c0328069000a2d647168ea11d5620cc130835d0992607c1c68813106e141a5acc56d1ea92cf671380ed0f0e3ab479d85611e792a9e71380e101da160c2c28d1b074a38ec2218f3c954b0efcba34a9382d606c2484c16b0b311e1e48480e90f0e038c7008b5d04c661a4710490981c624247214a79800a0db455385ab1db9293e2c18585305d242665d878690670f3476b481b86ba0e22402c01106e11e36c71813e8f0f03bc77e400983ee08241028008800b3ca400284a31ea911ae9f0878b08d51bfe07496572b8a20f2263c10f2f310e2e1d593a8800b3ca400283c90b02160ca6e80050d4a1a749bc40098b02161c0ed8ebe800b00140fb80090b02161c0ed838a88d303e4666438b9e4a5062035c18b280100167948f550962001472d806b2f160024234838b1e523d54b968f3901e257b45508e93098e3a1c70d44c7800a01ac7948f552e5a57b4bc58e5b1e7203c40048469071600e43b4878b2ca2596473b810b29c511a6234806b1e523d54b9680051e7203c400482dd2bda16042c1858526360ef420f8383096214cc1f3840d2f16396c2338e1b100a065441888f30ed911a67948f552e5a01ac0d0972e800b3ca47aa972d00d6242403580050aa600247948f552e5a57b43c6838b02be16042c2846900721da403893e10f16206c42084c70706021c5528aa10a165e4437e86ff2c22386237fcf2d032a5964b288135002a39d414d838d2cbe6a12263cf291eaa5cb4035855307ce103470c819508d7694405d446980d600147948f552e5a12c4bb040cf8ed24f8441e400580123ca47aa972d2bda1e341c580cf00d6057c16e85810b0a00141f38383096211ac234880500b2130c26396e32eb9131e1c5815f05ba20149e5805901162a842618e99098e065470b84c92b7a3812263c6fd2e4d11a67aa8f292e5a57b4004878d0b0a160400283e7096211ac53c83830116021c1c580cf00d6057c16e86170c3e3a1cae880c30892009c23480391542016474784c30992051c734446982be160472b8e491c56108cc0087830f0e4fa43b688330a0e143401d8a4f08d2131c37f969894f30e2c035815f1e525cb45528e5900720162235cf292e5a01ac67395d116b900167948f552e5a01ac4848f551e525cb4af68009019e1e34002838b00d6057c16e8a7915262014713876900e24f84419883d08d612c472b446bae5a12c420f8e591c9211ac21186751c56394407c94b495273ca4b9684b1081a396472b84232ba238aa53ccf551e525cb4af68009019e1e341c5806b02be00e4038876d10661ebc53c8e27081a01649e58aa50dfa11ac2e98b3c94f301ac0ca81aa907b062cbef4805807200ec01b8e0b1c050e2e7928dac800b01ac0af8f292e5a160441e8a93154a119c41893e90a1a3cd4402962d000a0e2c2e68a790a6628da552c4c300d6057c794972d1e5a01342648e7502ce56f47488aa109623962550c18915492a4e794972d00d6242606f8ce716ba0274bf4483d82be141c41b8813107a03c40778ce71e5a3bcc1c7826134a520f6283883d1c1a5ae4796478d9e523d54b96806b0b02160c2c2931b077a22ac20f8383098612c41f3840d0a6624245ae878c92133d5479485810b0a0ef41c1840d09625cb403597630aa65d847208e188f1b057c2838e0d1082386472c8037032a23cc03840cf80d6057c7948f552e5a16042c185851e7e5dac07880cf26360ef4455841f0706130c1f38e0c819f01ac0af8f291eaa5cb4bb580cf1c4a3cfc07895ed1e66013401b87690f16002425880591cc6130c5a0965902ce042c0a340cf9e6601340358f291eaa5cb479f80f12ed6057caf684b11cc6) (ReplayFast.packedGroup 6 0x89436a86d912fa29344298067007e010c19d8339145e141450f8e3f138d28be11286d912fa214c03e807b00fe020451799b52e6528be19d897d044a1b64429863f0d7228bc45392d12d5528be9598731064a271a112ca4d14b228bc112896294b3296451788531ca6258a52cc06714aa28bc02180450b9212d452c89632a56298c2ec8a6a94b3011402185c9096a29345428a2e94ab0104022848d0a1e12f24beca4d10a6019c4b18043008a01fc0408a55096a17d44c789970c9a4dbccee897d2a6e260252ac98f1312214c1ea8a4d12c628bc326936914aa65845394a55808201144b18853145e2934af584fd0bb21af424684bd0db2139ccf693451b192936517806700fe02041b985350bee29344c78a5513112936033807f01020dcc2fb8963145e214c020853529a60dccd1f83d5149a193452a936914c529562ec9284949b2a2c4ee8903039e02dc7234a2f90a6019c4b18041008a293429a8ab126de18ec52c8a2f14de12342879537097a2a8c35c9380949b019c3dc8a6f10a6258c517c737122b1934cee485380ce010401f8043008a01fc040885314864ad429989151521214e03389630086011403f808110a628ec51c8373096a1b5452285f51c6654ac9b68a332a6e28ba525c6dd0082011425c87b909fa28ccb2187049477010401f8035003e010c022807f01024ad429984b9082a1ee4228856308da17dc545839d1ff2683494390b124c649b40ab80e90bbe5e6a429c067008200fc021804500fe02042c488530a66245625c84150ac617dc9e2928690a7258c36e80bd09fa214c44c96d7147d214e94e8962817b1af40208045097214d4522952b0c6a1cbc519936d115e1234517886b097a54dc29e869914766844278406790a6019c05e89ef12c60d7c19d8a148f6b0b8414482a88eb70124a6045038bee120c11cc03f008a3fec93283eb24f50896504835f012f0cec51340678472214c4b18067012e13f4af58a7e812f1af44b18041008a025c5268225295a54ac4538a612516123425e86990a064dfc53e450380fa006c726422592c6010402283d50dba2a0436884bd090a54bc2954097808201141ea865926de4da45408a5514c1019e1ea82390c6e214c2be8963049600d472b87b5122a13f427f85010a06292c32c845300b622f445c88bf104220b443b93670ec64b1cc1b84270856025ca46852f258a062c074836f009a3da424587830f021d6c3b693e1044a019a525c041008a296c5258a558da2502a48ac7b512c608e4429998314aa4a8495b805a8f6b0cec48a89630472214ccc183d50dba16243a688b926ce523c3da4e5b8db21b444f247b580fe02042fb8a2114d64a443da4e5792c608e431b88530d7a56e2429c963017a08e44298ab114861b0431b94a32b39392605b890690a702f45218963184e1b441ea87370c9a117c9b48a6f091a5054429885126ce4a2ca4687d98d1a4d0a11cc7d9017a258c03d803f008601140408e49184e2a4452186d50b4e18ac39b84830472264a724c9631c9229ec1b98a811ca329fc35d8e57130939264b187d9017a01ec0218045010239241b986d50b4e18ac2418e51148a25ec51f86bb1caf563c72ac8a72516139a728c03f008601147288e53155608e6326845f1fd6470c92d8f410cee0fa411c98929ca71b7402080450d7655ac45688a7109e4e4c38284fd097a1214a464e51932e263cab5864d08be5b7a724c7d9017a3922726c39b2a05392651c807b00fe02042fb8e4d15151f664b18043008a172425a8a9113f60d7c13ec33b143d02f64b1949500864ad405e827d0fb22a1654a85d915551f664b180bd04fa010c95a87d912c6006c00c801d003e2a142ec863526da3622542c96314a2378c9b647d984fa172402192b52a561f645318a8b2b621f6e2e98a848fb317242ec85cd14d61ed6ad88c3684fb1724a4a8043256a2a4455886c104fa283c55195b12df229ba13ed4951562010c95a8a912a12296205ec07f0102010c95a85f712c6010401f8ffb216602f454887370c5a1934a4a8ab1120e063c9b840bd808601fc04092b50bee0104859803f1ff652544b180bd15562a2c35d86350e5e240c453818f276d02f602191c9008242cc01f8ffb292a02f413e8e490db23634729427d808242cc01f8ffb00fa01ec4869287032a16648cd40bd92c6193436e83e704961aec3178e512d0e4d44456823d01d6080413e884f0fb61f6438387b527c24bec05e4e5380fa01fc17e92389ca31aec15182a129cd392603e8041008a02047244e4f80fa01ec021804500fe02042e485d9096a2a6a726c48308be49ea724c4b92d2e12fa723c03f00863eda70bce170835390e19b94469c8315f49f54e3f839e3eb24b1c33f12c538f627f86e10e11210e421948e9c77172425a4e338c5618d431798f9151538b602080451c571a6435384be9c4b14b4297848707aa28ca464c8c90a5938860bc892c9c330ca40bc974e9c2f0f6c2404e13816e05e47ca4e119ee2419c0c590569c1705748464e05848225b2700ca1f06e6289a6f5c9fb06e628226f1c6350c7a26226e1c6bb2dd9363650489e505c22ac26afc63d2889353e04980e11bc6672a68dc57d26ee1f04a3144fb873e13ea3e2d5ad063a1f12673c0b712211ee602080450a1e12e2367c62f27010dce36799a283a703ac11e81d30f72)) (q (ReplayFast.packedGroup 6 0x21fc52283e910e5214e01a8aab0faa196c020803f0086011455886dd14b2422c7e78a55132e088c120885313ca1afc15081cf2d8e38ec54a485390a61f5252cc07b00ce01fc1424a55806a2aac31989969497010c02298f90b4a18acc484a33808646fc19983730faa196c51d88f911c628cc14593bf121a1b1c36d88a294770ccc01f80431f76010483f801b0032063c0c2911894671f544719935120d27f601f804328f927ee03e807f13ef274417e89bc93e7010401f804320fe09047be49d18082010c14e829f20fd26f6020804323760a8c84849ada91a1a34949490d8516580a441c7d50446196c46c89c7317a4efc3e048538cb600d452d8a09259a289a112c6bd008608948d1858b0e0d1fde4bb8229259a25c23eac7d50fee019c01a89bd136e19344b48883066a214a441c0670faa25a44db864d0fee1b6402080432582214e4cf994f13451fde36c803500ce26f4020804306364b044cf89a306be025c4dc47d580ce267401a89bd06e626cc3ea81cf12d11f560338035137a25a4033803f00861f5494b89a71f5a23523eac06700fa01ec00d8019008601fc04083331346214cb9845a3808601142d147b980ce2a044b440358f7200d4453928b0faa29cc9a147b9806a229c94587d532764e1c4fb8035114e4a2c3ea8041008a5e7c2738a04806b00d43ea862f0c9a010cb4393490e6a1aec361831b0f721fdc45e885d11064ad44eb88f928625a3c50f488380ce010c02289a7147212d42e4993112f51fde3ea96870d064d0a3dcc04314864ad45484035806a1f54317807b007e010c04083e709061ee422f888323863fac3fb88af2ad61cd412089928fef01ec04080350faa0f9c24187b908be220c022925b0086470c32687f70c5e217433b85c90b1612d42738a9091071ee43ea864d0fee64ec0338041008a5e7c48647f788be18bc0338043008a22f445c885d0ebe19dc33e8a590b9212d44d9827713111ee601a87d50c9a010402287b9184e5e7ccee8a608f7300d472840bd88be49da01ac041007e00d400f8043008a01fc0408883017a29543dc84b90fee26b495a84150bee11442368563341a0e7494391c71ff242c4931815724da0814074979a935b010402287b9097213f444187f70faa19340218a430d76292caf585c9096a28e23dcc0bd14aa220c3ea862f0c9a14cc4738a3326e21b9c9d08179065a285452d89ca817b220c36586d50f7214cc2528a43017a28e23dcc6cb0db2220c3ea8041008a12e43dc84fd135a27444f092b31325274636a86cb2bd628ec51c49ad8faa229c94584e70faa19349ab8a6e91071f5444189ad0d725a1a4d6c8830faa18bc32699dd14aa010402294ad0e6a1aec361831b14de274454299089107220c453928b13e629544d649f3914e4a2c3ea86d90d96139c4f048839b1a2a8c36a8883114e4a2c456884f0faa019c9c389b330fa26e2441c7d50c9a67749b78aa30daa1a7c34c8d8d115e21ac4fb850f13e654dc29e84f1070a28144fd888313f92a8e52a8aa29b1b0104022979f1547229c94589ad8faa193403399dd121b26b49c389f68fab2a8c39b86bb0dba019c4db865b121a1f54a564aa380ce26dc32d890d00820114bcf99dd14d52a1635a872495034e1c4b84a7380ce010402286dd0dce26e4bcf89ac921b263c0338043121a26dc51f92b515161b04a208a5b1441243631e806714021ba44db89dd0cb62432531c04100860c6ca2393da94b7010402186d906624b02517c2891c81286e9a18981884a5a1a4bec8bd10ba320a4b1c6d92a4d23be4cb8373131109f602180450c86169a13dc64d0cf1025e02080431c85019e0338041008a23bcbcf827b012e0dcc531949504fa28e2499c5350fed09f61ea837312c64da43268a8a84f7019c02280412f3e258c02189fb13ee4ad4499409780fa006c022806700825e7c0a386cb11de258c00f8043010209f454a84b50b4e17242f18aab0c560e844cb80970c9a4e2cca788bd0646217413d867884fb23bc13e898f1312258c3268067008a0104bcf8043256a2604cee897a84fb18f413e8a5b2ae60c941fb427d8c7a01f400d804500ce0104bcf814711de258c00f8043010219344be8a1b065e0c9413e84b50bc617241d0827b0cf228bc43e427b808200fc021804504f209ec11d823f1f5e3e047b68fb107520df6024837c9437258c326863d00ce010c022994f04fa12d495a85c913de19dc19d8a15138e117ca0882f314361aa4cf549efb3a221fa4bec9630c9a18f4374890d86566092477c90d11de019c4b18041008a5e7c3fb85330a6a4d245398a4507aa4da43268aaa91df24344778963008a019c020979f13ee4d245049495126727bc1ea93690c9a2802477c04500ce0104bcf896311de29849a48a81292a28d41ea93690c9a29fa477c97d117222fc9b387632692256c0339495008a0104bcf893311ce523c4774933808a019c020979f1c4a1b2c01f8933097a13f42ab8a7d831606247be4933890a52344994a5b8676288252cc6c129592936a9288a6945f4a2c4bed28912c5243648689630dd24a7a486c067008a0104bcf88a72516258c4fb993b1401214e0c28179223114161918906844b00fc021804523663f4411e91f480cf25f411280671cb61b545268a95039e1b64429890d016e01f401f804300fe0bf46c68faa80cf) (q (ReplayFast.packedGroup 6 0x1bbc243994086e7019c48d4239812e256a112c459070e499a0e9d6ab039e4b444514187806a019c4e085c90b9a631c4da4097919601040218097288e01ec033807f050a061c4ce896d110624ca04bc22503a627cc04b83730e5a010403f80810bee264c47788f90a0a42ca112c1d3012e1ee41b9807b00fe020411296a90bee120c47c8955047214143ed8a8a847300fc7fd82390336239a112c187012e0cf44e389e106e6275c0e994951396140c57741d3830e232c1b980410086011403f8081237e48f40e982c913ae162c2fb925283a7232c022923d007e3f8402191bf0f720dcc033807b003a01fc04082252d5217dc0f682850906494c8ed920524860fac0e9422580fa01fc17e4187919601f4021807f0536061c11288d5237e0a8417e922491ab061c14d89fa844b061c14d88cb00fa010403f89f72139061e465807b00821b1c952864511aa269c1a6818732f227cc468418791961b1c952860f012e1bc4393801d067a006c14d82990d6e1d0432287b911aa269c1a684970032061c03d8081090601fc03381ed01ae0a141128043054645344de85532385235614d88cb0082235484e422580f6019c03f82850dfa1ee44d88a7f044a26124dec03f00863ed48899021233e46a40cd8af691ab1ee403e807b0362025c19e801b0032232c0c3803f1f3a23524d3c9d1137924ce465803f0086241e9028fcf048246ba465c3371195240e0ca81891f1523e6033801d00fe07b4c6348dd8452094a3edc5050fb5236636295a091ab025c37886c7067a0dcc03388d511f2236447188d1051618e40e788a325a2663446e48cb8636025c19e807d00f600fc00d801900fe0204a4a818511965ccc4e3896d1c26272a465c01b012e0cf400c8185292a232c481872d007e010c7008a1512ee073c05b8e211f11240e1b9828b10a6240c3fb8a389207214c145804302f21fdc4bd81cf2231214e0338229044e25a23fbc179336e0c1a3eac6e132b9025e01a8097292a292204bc035012e27a41b98a99007e010c4cd81cf19ce3eea281c3e70f720dcc03d807f010217642814097806a025c55987b906e62a6403d807f01025aa42fb8483155e29242ec8238812f00d43ea809713d11f5601a949514920114020979f14ee523c42487c706e62a6403389c11222266c11181cf06524aa23dcc93306e61ee447c8067136600d403f807d00f6020454d803f1516525451c85351c5a522c142898914a211f413b80b708aa3f1a3dcc37300ce01f403d807f01021ee44dc97310bee1f54a4a89a68fab019c4db85d9007e14d47fa80b712d11ee63dc857d187e18b43288907292a5ecc521831b07aa627c4c947b9806a1f54a4a87b9155e5eccd1f85d9063627a4c9b899a8fab240c2ec97b3347e0c6c46c993711a11ee603f808106e617dc033807b050a1ee451f897b0a6a176413b92188f73006c00c833d030a01fc04083730bee1ee44bb898f02f2176429a913c8f7302dc29a9a3f1c8e073c49045058bb2173454e43e98646073ccd096aa844b0dcc03d803f008601140408277044a29ec4ea81cf1f524694a4a8483146a0fac8d3422586e624cc54889e1039e0894a4a8a42844b010c01f8e491f5100d601a83e90faa196c4ee8993044a141419987f68a0b1b1c03d803f008a02049528fe1247a19144bd83eb248624cc241422593ca0fa401a89dd13261b1c3ea8505044a263c31688531106196c020803f008a0c6c15192a51efa4284322858b12f61ee41f5967e93cb2774020803f008641fc7dd89e5237e066c46849e587d2277451d88d093bb1f54282885311060fa411282230c72073c4fe8a329107277413b896c90a70fa4282807b00ce01fc142803f0086214c4b691af1f9e090490283331106272c29c91c490a701ec033807f050a010402191af21160a8415191ff068a4812112c07b00ce01fc1428373008200fc0218a8b1312275c13b91af21163f3c52a82a1240a47fc1a988f9032a459201ac50507d20dcc3ea806700fa01ec01f804300fe1bf401a82fd050a214c1998225151626244eb827705c247cc8d182411f8508963ea86bd044a279413b987512d9279603f807d0dfa0bf401f804313ba263c0e782e1236208fc7d5422580f6019c03f82850faa4e1c45d884f00fa1bf417e86dd2d1627744c782e1044900d64f283e9006a1f5432d85050dba01fc04083730dfa17dc1998a2700f6019c1428a01148a37aa52ac041007e09041518f6e948b00fc02186bd0c5a17648d696c71f9a480c14e8e04944f28043ea827712e1279603f808107d20dcc37e85f70dba14143ea80350082010c51389e504ee23bc4bb896d0d7a176448695fd053a0a7c83e4a278dba1f5451089dd121a0c7c48149e58a0a00d44f2968b11dd27961f48373006a5a2c700992b13ad14161f487d50cb600d40208043066e296c16482dd0a0a1b744298a011bd625c435e862d0bb209dcb6348538faa00d41af8a2112ee64bc700450587d2296c04b87d50cb6264c5028a250a0a653a1f4c85307d2019c03d804300fe0a148d74853806a2aac42987d487d300d455587d507d2214e13b899687d3214c3ea865b006a010402183e913ca296c1798a09144e0b24114831b25990fa601a899710a600d455587d50cb6019c03d803f008a01fc1118633039e0a1454a920b1f9e3bec3648a4b04fa) (ReplayFast.packedGroup 6 0x528c9a2937f0e92252432489118df6639247cc4e7283e5a5220cc8d100aa013c1ed88e3083223be03980210181239e246851307a5238e306861308911f7e0fd87df1975236602a80510a261bd427b48d582be057438448d18a96015402788cbafaa24e2441c1912eed0b3e36c82ce90d3136cab1416782ce05140a484ed2ce1214e20d8419078a214607d8480907b006496c482980325f723edd3910a4d033e01b80ce898f038c26347b982b20654671931287131e1440b80cd00220e22385c35d07520dd22d2c3b1007a03c40ae87688b4700dc070875c8a0b1ceca344503891a1bd4a07442b8e560a3cb7e4429810e02142fa43f78dc2193c1c385d30b6221a421343ed80321a9c38d9831043e54d21e9c6cb09750dce074883c854b00e401b8f6a84fb1b8427f96d684af193c42e882d08aa5472127c3d30c9e109a11cc49102fd086e37a86cb302d07be22f948f27262144ab341878c66088c13b824281b70a2417088d8812f42740ca8fe081030ecc1b84035831600d203fc155028101f611780d5015d01ee22f84551ae1019e36385c90b961c6c3798bea808b0cd496040438ffe4f0442588b3273214c2020c019011e086c10e871c807f006408392d504361c7201ac03701d25f3200ec03d07d60ec4a7b40198032007414398cd0db20d14c84401d847200fc360863500ce00d400e899f0452509c00e803504720c944b8401d806a08e402083250039010600e803503de08e200ec035007e08e4a1c88a725a20104456884f00860b7403f8067003a07b4360998d0dc6061c383404180f6019c4dc998d140900d601a8239269200fa01ac019012e27ac03d8a250dc6019c4d180351456010c16e807f003a07b411c803f0d8215f436c8041008a22bc456886b109e223cc40848517d6631c2e4870b09fa12f2021c097125a0064021804105920c6c11c803f10a601f203dc07b10a6010c00c804105e60b2418d9411050e01ec11c803f00fb1b04cb3407b812e24b201fc09700321b64033807b007e0074021804500fe01f44d18a1f04fa16940f689eb142a25dc1428a2104ee020451285e311c62fac05b81e91f79020604b806700fa268c0228019143e25dc0218a2104ee194436c85a50b9208e435d935080fb093c11c80190db201f44c4827d12e225ec040899301b607be19388d081b766349de928e810300644b8828d0086011436c85a50b92025c11c806714c6178c4c5407d83de093c11c832500fa0204328827713de0064a0886a905e61b644f18678810308e4192824f14020fdccc6407d84720c941278067003a01fc0f6825710fe01f4500998d278222cc39886bb01b62a4203ec0190db200d403e807b00fe020432882770cf2292c2e48a9b1522631c3ed425784724ab43af998d0e621aec502424f8032019c021804513661b5c315896910a608e41928067133e0a341279417114d093e11c83250e6907be11c80190086011431586d71bc5036e021804500321b642d285c904721a2435d94230e6e1ff42f1886b14024eec54e409794b6006200fc7c7115e1cd200dc223064662f43b3998c8033019c48d892100360a24281833d0032025c4ad89210c5e24b4361824e8037140c19e80191242025c0338a09133e68ac4f540199402019c4db850303de172447c8a9d03d21bb404b8aab01b62a2c31a801d0032006c1b9801f1b12248419e8a210452095cad541ef81b607bc545424f864265a206dc0db147e010c95a41ef812e2aac49099bb039e263a06dc0db06e624da06dc07b01020dcc1f3847d00ce00fc021807f01b626dc22a828532aa25a206dc1ef0c7e088c06d83d30a06248404b824f08aa2aac95988af31ae54b454e424f885218fc111807b00ce01fc142865d07a602041b983e708fa248404b8041008642148d38ef1054a0a8c43998b910fe22bc33e87311555036e03d806700fe0a1432e83d301020dcc1f3847d1242010402180450856036c12781ef044610a49039085234e3bc415198b9115e0fb20f7c097131e07bc4cb442b8a06248404b845508a62aac4c78a7f0d860cac29f94c514d50fb6021807b01020dcc1f3847d234e24840209085054a3bc404b804507da346c439887f0e622aac54a8e3b0cf510a613b894c849f019c020803f003a010c7ba8fb31f8e0a841288dfa81b701ec033807f050a19741e9808106e60f9c23e801901b6248404b8041007e010c02290371eca407c7ff902b08560fb411e82a3054a20a4454899683df18c449086c30e5e1154318865d07a601ec040837307ce11f4281801900ce036c00e807f115e229c416885d0cfa19dc2e4824f085238e41c2992931fa09340f79026849f11543188067003a01fc1278251325207b47704503806a2484557837314be140c456884f114e4e4c04b8035156e1b0c0208045275a29dcbcf8a0d15660b843718e4f0e0d140e01a8aaf012e2adc49086c326c224421b9c03506e62abc49085050a062a0c4cd8097006a2adc3178067138219449599873115e2a6442e867d0cf2117c2e485a31491141601a8067138209dc4cd4503812e00d41b98ab700ce2704490807d00f600fc022807f0102140c524846d07b6105c4cd86430656088c95998711535140e1b9803500ce01ec01f807f050a266cc89891086e7253411c892106e618bcb4286c3067a09944f58a190512)))) (q (q (ReplayFast.packedGroup 6 0x23ac0c383db045a2aea02ec0370072067c2a9891f0006017402f806300c200ec01c86c30fce0ac434a868f05120bac2d887ef0fe65ae43ca813f099d007e4a3819d0636256400f891287e318bcaf1993a803f007c30182270446268419f8a290dca1fe200fc63d006e00ec00f42a7806e00ec01e863b0e6a22bc41087c707ea1824124898307e226320cec3370666525c3638727063600f40028037007600e40ce8a1311c227144ba83d525a618fc3f195c3103a4e4c9d58a170dea1234a2c86b705ba0a1c153419d806e00f401c87a50f4627244b581790c7e06743d395c28f4b00dc01d803d11ca233c1ea863f044e09243e483f48f4700dc01c87a30f4a05e40ce47a3851600ec01c87e30f460aba1f8c037007a0fc23e1c65326ad164e365851f0b231bc438f45379f0a3fc42648fe68927027c0be442181fe0a12156c9470a6e25644a9859108420ab2233c8932abe219a156c94b128e119ca6b8a970d920ab4a098a74855b18bc50584930a3e4fb43918a47055a1f94410882d0b2629741c3824e8927124c4df81e9133228143e1887a88cf252c4a1846712c10ab601d803905ba0bcc4f386c30559164e9cb881f148d124e146859288cf17ac36485c9128e192c01e80052d7e119c3f6851f067e26a437895810e3e0b7424947ed867e147cac0893b124a246448f86eb070e07a424386c305125f0a249c9f1139a0a243f644678de25afc39485170a7e124ca2899c88843251c2c889530842250c372855100ba017c031803d10ae22445168a530c5e4d0c45e885d118e1724641846710624fa4286851f0702497a463c6e511224fb45164891a6ca294a42bc953128e16444a1851f0dca4e5c42b8891043628c49b28a6891234e5c42b85c90bd6224453488c70a7a516441e89d529c1224632986e5268622f4448886b146216c429e83850a05215e24388570dca27b44bf89c90d860a24c6588bb268628f24bfc2f30e46172451e993b117a22e443592ad2776269419d89792ae6284a210c5911286251c32986e512a600dc01e8421070e520445e882110d616c42e4897f27da27b431d98ba92ff251c4a98421070e194c3729481117a21ac2d885c911761f8c416894b049e00ec01c851f27da1c8c16e82f313921b0c4c344218a3e10823f0c27528f110863f086530dca268c179872313ea1724534862f132222f4435885d0b624eec33b89ab08420cecc6b8a17044e25fa4d1c7e10ca61b944e786c3328e25fa4c8c6e532411f8628b86f52b2e1b2438f82dd0e3617243f0862f0ca64dfc45e898110ba1b0c33b8455297627223f0c03b007227fc4ed86c305120ab43f0928b2b05215e31d83d5090e286440fc037007a570a2c8c9470a6e207c42b833f156a2aa431694430b21215e4dd8aa90c5a164442c885730a6281a4c3c2890559241617d82f913aa27bc2bd48f78e320d6240fc03b007a5d6a2c9c33b145114de01b803b007a207ca548a8f0b26290429b962b26aa277c18d833313224a8c511863910c6089cd3f4593903e52a454786372f6668e4d1f831b120a164c4c8481f903e268c2bf8535265a5eccd1c94f50c560c6c50e8987151223dc113864b0c15268ec1a94a9146d207ec1a881f0c6e18e44bc481f806e00f44d195c3103e2044d1f8a248b2700ec01e92d3102228842c987a31389268ec1a88e512f25ecc01c8337066627244d18a12944b28844ed8591807600f42e5859087e3117c1f84a21807600f43628592943f1a5418347a38d121a1c01b803902f20674ba087a29433543c40e4a15b21a1d2a506d3292759282631a943927be00ec01e86c10b25281601b803b32c9007e00f824894030b64aec49fd81d607ec9fa8cea90571bac1c3865507ae121c4158426803300649e349fb80324d624fbc019195127ce00c98a893df006497049eb8032622a4f4c0193075167600c859c93cb006496a49e3803254f24f0c0192a75277600c95d493af0064a35428180320a024eac01929bd274600c9384939700649b144f9803213e24e3c01925e100ce00c8032811f006404749c19f92483c1f59208937b31c4645832715c126e6d138722936f3f8411e91be91331ac4cbe80048ee75f2c3b98898936b1ca4c88488d8afa1b14144888c93671ac435386ad0d3e652a4d8c153027d25a63288968871701341c547db82e61f6a235c0e908d5269e0898b1a93471b1470c43e9844e0fa23dfc1fd0f7d060e3738182933f1ad46ac41d18c5a07424cec6bd2671266e36195408f431b143d0485f8c72217a263c189098d093e22a824e845b1cac1164997808e2cf23e2c2270f89264e0b281b0931f05942cc43678c360d9a4c5c6c326c1262635d98dc92670c744994883821e220a40dc3a9103501f61f1807c808b1b6402244898912348a4c2c0e1339525ee36c954a92ef1b64a9f42cb8db20b2a168c6d905a10b3636c82cc91b3123446c4971809243fa4b6c6d929dd25a631996c292cf186ccad47d18c961f424adc6d9311d255637d96e8929b1b64a03445b8c9e116a49bc6c5284124ce362974e925b1b0c95347738d7e1dca24cc6bd2d31007635f987480231a7c24c400787d661343bc80bb000e004400e492182324ed2169c6d905a50e2e078838a92370c9ca4f48d1a87a52b220cc04f00aa2344223854912ce013c02a88d111c6106449a9a3112be) (q (ReplayFast.packedGroup 6 0x26be5ff8b852d564b4418e874d0c6626bc319831d138a368c37a89ba938b2cec4dfc179090e23224ddc1dd2d564b4418e829b0d8e533c6d5873f13730d144d4d4f50c821b1c39389a8935f0a6c36386f1299e2fec4d5c6f10d8e1c9c2c086410e7e53d41a289a98e3e522424b84a30e2663ac0df85a6934b18e4a6747618de626a23a6c74d0dd267e469d465997f22e1436389a505160c7411396ab0ffa4b443e386591b3218cc3b08d9b067e1bc466794cf04ee061c6ca81c9267e178c6cb82531a611d866cc864d329e34c232ccb85134a1964b5587ff10961d84cb18b348ec35aac3ff884b0ec2658c59d4761ad56116432787ff10960cfc3b0996315e926a62f199ac934f151ca9647618c665aac3fe885d0ec126964d2865909322f8232cc65933f21d2c3748d3a934b36646b099f90931268e37889a1868a1c7a4ccc34528b126561d8820302b20bb43f99805132e589c0269004932305e43de498d805e00c414c4987858a5f3c0c24983a372423c913922d1fae44a48ea91fb009a0eac11e818f13f925febd680212fc525e64bc815902ba0d248384979a11e0d240ab916c92eb080c4b890ef209e4334875834707520a8486e82ed01de4c7a4b7c5fb0a5d182e113863f0c15246e29583d517c124360da87be91430a24632443184d610c4314488da6ce618c44483d5063e315a444d2ad26ce21860bc98630a5a182450f485b984e1b1c572872711724d9c45e940d171a525463f987918ea0ccc63492a50dd2183c42d98b1111a05dcae68c5a90b7309c2428487191e086c37a891b28b2172436682fb0b1a5f1cd3943358db20a3c19a8744904b0c7c486455987aa18c422f85590a5d204614881da8f4307a499b47718d6e12dc1b680048b63375c2e484993511163e2e595ac898b1b8499e884f2b4e16c426287048933126419d858f067a0ccc6ad8cc52f664a5c6a68d3f0f421dc46ae96a5310e20423b8c63107aa19440f78d470856355c2bf85d30cee21fc439822318d9163ed1c858e8b6b195c2da458fb44a209419e83330e7e126419d828f2b5257343158177188e1b8c3b88dab1b66335464285d90b1e22040cf4771851e0f5442d8ddd1bae336c64e85d90afa1944111858f0ee1216e1ea8c43172e2ec422f89748933126419e8bc8904b126419e83330dfa60acc438bc910230ccc39f828f05e64ae425389b90595163e35e8811109e163c38381c905ba0b2a24cc3330e7e12623d0cd5b1a7e117c6a6477385c21b8c38444998ee60ccc24c86c729360cf43d08c6d1ab634fc1ea833b198a1944c418b188f430cf45cb849906661dcc362857d0d8e4a94315860d29360cf40e7833b1886209459d8abb07aa088c328885b26ee21cc5b788590f412096602832907aa02dc4b48bb08fab1f540f647a1ab5a1f3c37987a08fcb1bcca0687d32b5a1e863d095788fab0844109871c8f43078c43d477386661264363949b067a36ac6f38ca1254a18acbd98dd716d2117c05b98e1104a1f2ccb787a089331dcc24c833d16d20ca46f3833d06665ecc94b8dd71b56117c44487a18676337224cc8610ee60cf4199857d2f664a5c24c8db516f21cdc1ea8329016e25a419d8ce889330a2417084991bba25bc5b044998dc60b840e786c50afa0a2424c8db316ea1f5419487a11ba2036c2e485cd0fca37c441095b1276636f2430c33d1aa21dcc19e83330c7268e46ae8d4d252e34fc58c83d51ab602dc2ec845f2b5a21841f94773867a32c43b99a3919391dce19e8c6d067a3284199877302ee32b4c3e889b26ce4a5c94a8c848ee70cf4199833b2cca32b462882e10d8a15f42ec987d0ee653c44508487194e217464b96c9319e32324bac6330446194413b867d10fe4d9ccc088728e871d043a186a12b9125be2ec87a09113088c444496b907a51624a9c08b2a99251e10c821f059d250e318845f332d24ee31d96b3291d247ecc384ba9237144c2878c269233194c3268cde92030b0427748eb81d2062c4d348e585960a440f648e1821a5dda467c0f72f41141e0aa83ad0992141a463c0ed2fd922460bc828b063e618c96198d28ab315640c598e08efb5f841f5877c8f7b546c418478d84122d72007c1fb0f7a1e0c065800d001e1e3242bc6f30bc61b2438e4309851a05e418447c982f21f22418c8bf0fdd207e0bc92ba8fdf67e4ada47e78e7e1b1c39382f30d9a522424b84a70fce1ada3f6c6f30bce51223f3c2c90522689a3e4c8bf0ffe4aaa181c17906051ea637995228f4f0cdc58447a582f2246a3d1c3d52de252b23b7c6d1097916f622283cd2cf10fd61e68482856316f497342a7a91e05e4b90419f84ee45820cec1070ede0dfc240413f827600b40ec4063806213e41b5406185b2269a02fc6430e5618a4119837b0065017601b803b007a00e483d8f6d081a41e200fc947055a067418d801f066201745038aa900be0cf455a405f932a00ec02f833b1375017e0c39a0f0f81017601d80391412017431e88cf12d61b0c4b782890fcd017602e890113b600e401d86c329f222b43f182af0d2a1a3c94c833d15590176153805f00ba250a02fc735115e1f1c01d8979030e0cec4d2405d80be190cb53805c80bf00ec4e98983256622bc3e38187067626ba02ec64b007a001401d8735115e22b445887c710d621743f188350f52666433b805d119e) (ReplayFast.packedGroup 6 0x117c42e89da8a0b0a7436392a500ce16340e985050e7e59940ef833b09321efc31581cf0cda196455d466d8afa0f5432d82233106229456788bd33f1074e03387bf0b1a1cfc5c68c2f0932193419d8acb174e2f54cb786e91429019e39f806717d2019c4b4858d07aa1efc39f96ab0ffe212cc318aca80cf19b44b487bf0b1a1b1c952862b00ce0a2cb5583e903a61fec36d86f10dea39042438b5480cf2b044b487bf053a1414033466d92d219b43df858d053a141436392a50c561cfcbd987a91b062c846bd80b71062117c41198e08f531ea4033cbed0652073c39f806724a65af48df40678d8e4a94306873f29361d042e480670b96129c5f587bd0de64c1c2e247a9963e2c8c22f99f90f5226ec45e466d8f7e163436392a50c561cfca4d828b063a089cb5587fd27821f1c46089b90afa0fa4c9681d328c62294379866d0ca62daa4dcc9b9016e05e4c4b49b9b3f22d924d6cae5135a2baa4b4c7bf0b1a0f544b489b90f922ae24edd52119051f260bc831f30c21f224dcc9690b1a31943748c770c9a1d2c45e88b9117e5ecc41093670ec631d42ac8adc935b117c3d4496997062e445cb858d07aa1efc19f89690ca22df24b4c73f171a25a42978179157125a6424884d323a4f046d88ad68f7f14143df8b7e903f20849b387630ab11efe2c6829d0a0a1b1c952862b0e7e5ecc3df89ad137225a455e845f07aa02dc1f9881d25a2207c5da496987aa343c6898b0519ee15f419f80b7064625a465c49b98c9a276c6878b05137233da4edc64d07aa20c4cfc884b0ec6208c45e948d0a5e15642948afe935b33e45848aef02f244ca3dfd7b30b1a141436392a50c561cfc24c833b17860f5432687bf1a1e33bc65c857d04464dca3dfc83110961d8c41189ad0ab22bca3dec329039e41dc888970b031257848a4458daf661414363949b0b1e2eda14ec29d0b1a05dc28286c72936276c41887bd1096121c29783d50a2633fa3d4d2cb33f10a76bd989e7053a1634363949b312a05dc282873f0b1e144c1ea852f1092211c426940d106a4f043df89f12d561ea46bd89ed1b7d27c65728c8f1b6231d44f6c4990c9a11fa3d4c6c72936163cb5581cf2b5a3eb43d449e78a0a1cfcd1147a98d8e1724952860d0e7e2d2458f9713162a121c24c86e90f5106fe0df81de853b1cfc2829a230539074e18e81d2853b279c92886c70e82279c2c684a70e7e526c2519895238e0a74151908f1ef2427cb1288a3215d279e4ed87470aa21634289854890b3547c0c2458d8d8e526c0bb97b30b1a163c1ea852f109620c44ed47bf99322d6c6888fac8b1b1b1c28287bf25f205dc952862b0e7e526c4ed935b10b220c43de884b090a1a1c243852f097a0f541b68d0119fe16344efc5c90435276e24c818093a7163c62b49cf8336066483849cd867606024cac47308e2023a00dc2770035217eb2992788fcf406c838914b230645b4a2680e713291efe39f87230d8e1c7c37989d93062141497e885f0e7e1c8c363871f0de627642f89487010a0d64bd981b08a0b1b1c952860f0e7e1d0417987e70d525a7c16684a70e46689cc3d82f30d8e1d04952860f0fce1aa416684a70e461bcc39f969f043217c4d1f93910a091d8622f845316891416ae682f30d8e1d04952860f0fce1aa416684a70e461bcc39f969f043217c41e6949b344e00a4062945900625fac0d981372e324c1c3789a3f0c26183437e83590fca092cce685450f7e1d844e289cd0a0a154cd0949cd80f630842be8c2517f211546db8db9190e194c30549c996b62cbc22a8b3e8f7f43348aa87bf22d9271607891f1228648dc03090fe937315f430547678ece4a324d7cfdd213206548bb49378ac24942451c24110c7162c5c6485f879212f23f2c087011a0a12260c6f509811f2e900947d243901ee03d95bb1af901ee03d8d6508b235823e2d123226e19d48a24761a45a43cc3df91e2854f0a341138323054d182e191860a85d7478c91691c1121a43ca01dc03d007600dc7d74279844e0c7437e81cf0f8a228cad6885f126e09e4968886302b20c1c3e582eb04921fc43c596148e9b16044d44659865246fa2c7c6591172163c95696ab1709163e32c88bd0e9a0a246338d2d281a1b1c199833b254a1cfc69d8cbf0c1a34dc3f2858f1a711d365c2874d17fa19645ff88bd0fa650342c7876106661cfc69b98df134b0cec66847618cb222f4a068bff0b1e1d846b3873f0b020a6c4dc47618cb21d345ff88b926ce1bd43b08d63090e246a3b0c6f50d52196445e940d0d8e1264199864d254a1cfc30a831902ee1d842c78bfa8ec311fc6ce474d8cb222ec3f588bd281a1b1c37987610e9a35a46d38499066656b49528d3b0b921834a4485c505ba078c16d47618de6160c39394f50bc65454a2793468e9b18cc3798659117a1b1c3a68d6709320ccc32692a50c1a0cec6688277044663223a6c6f30cb222ec3f588bd0fa6503494586c7134a56b418d85c9254a522430682dd0b8a078c43d874d05b634b419d8cbe85b71ba416d474d893235b419f8cc68cb32e1432c874d093226bc3b08be0937713f4a0680672b591d8614d86610ec21bcc363828b063a5aac96889a51b4e5aac968831d05161b1c31994cf17f526be3a68b85053626ec14589ae937712646b68d6917d60cfc6638277044626ac69687d11acd))) (q (ReplayFast.packedGroup 6 0xee0338337292a007c37885050e9a5af4009803b10460bac1a483470eaa4f44a75810f067e0ccc0c086c70e4e696c2f883f503ee084c13c809901ae009c09d813d014e1cec2c789c1036a117c1f4cc2f159e0bfe5c88bed07d22f0a0dad18d01de44dc8f090a32456514c030413d809204f4002806505fe05440da8e911cb21e9c79641b5836a3ba217fd61905fe69dc62941b5800a0ec409e806500920544769876b036a39947879a630f6e59da04cc7270d8e019c19983371046007c378850529d609e4a4a874d34b60fd417585470e3e238c04c84a7338d09e6a37898d0741026600f86f10a0a53ac0338337292a1d342f8821303ee696c1fa96bd002600ec41182eb0a8e107c1a483470eaa1b1c38f85c9021e04f419f833303021bf4393844911c6187cce384970d6e0a1c38995f3013209e42f987b323b117ce8be8f97220623048314279abe6012413c815305b233f45ec4279a3fe0944819409984f21ee416c87c9220e3e6c8ac914720ca404c04c818f0be51f268ff912b21223f648dd903303121f223dcd1d92be604f48ab87b39f8225a43dc91a08e271bf438987b304f21f9c16c91512102477c7df91dd075259423f3d0311fa644948da87c9847a353a13ccbd9198632d465f8cbd04f2312a3d9d1cd23ee24348d347138e2605443d991cd23ee40ac88f82d92bee4afa3d9c0ef0f66402c8138fff2062062403047b384a2474c840919d0f723efa175c067066e525400f86f10a0a1d34b5e93d129d6004c087813d067e0ccc0c088230dfa1c9ca9694b125da2d341a3834934b617c430b847901ba084cbe387b3207a48448f1825105d51ece8a187e7138a1e460c490b08e27405c8a8825122b9043e389801f0de2208c033833706661b1c3938547068e0d141a489ab29124f4438f80130292043c25397c70c1e1cf2087d0e52d7a435c3c896bd2bde060437e810f088610cc867905104060a8417687f10fe61e2cb2b90b92006265c85e479182b20574825410f83021bf40878203216e42d485c9049217603bc150804d07524c72087c2030dfa1ecc825810f0f211ece10190df21da414487880ef009a1e9e1d48aa08e27007c378882300ce0cdc36386fd0e4e52c41a283491356185ca4494eb27a21c7cb5e80132cf62d34be390d52bde438c4bc897485f705e45f6401f904615240338333030252548a18349028e466417d90ff003e18da17dc1492ac6254c42f401f90461524033834923320d1491b83330302450c0a39495003e0cdc18d86fd0f4e0b648f8971105f6471c389928911724ab4c36888d15711e9e0898bd911d65f6c4264713976a2fa40e78b828c6f270c5f9458f80ce0cdc4dc858f0c6e421c65b82771a0509e631f82788c6f019c19b89d285f71b1c32085a705f64cfa2dec02d027516c6c1884bc8a0b0d14033436380ce0c6c4dc97ff06010c0e2a9913683a70a2c45041b78d8e14d428f96ba80275254033833706661b1c39382fb2d6e004401781b7002614d428f99eb09761bcc4ec813a836f1c3c42d4013a92a26a4411801f0a92004a00fc067066e0ccc18d81d28027019ca4a82fb2d6e00ac0628333318600bc19b87270d8e004442d86f313b204ec1e485f10426021424186fd06da00144c68713003e2294666948712f2260c0098971069207dc36d89a906c6172441181b70f925134074885f0b62141412582eb028e417489c90bf032a0434bda41b78b9252543d3888705da22242de87f10c9219a43d9874b060622e44a1885f238e0f542be863722c606dc43949b980ce0cdc2c78b009353525417d801100ce0cdc19986c70e4e1bc442d450592320c0e1818b61193a37646c0857f0c150c0e3a588bd0f8e0c0c58f8cf71afa31d4cb78cc886071d2c45c92ad063614143d3830319dd141614596ab0a0916261db850c85f753d40338823096252a42c48337114a0db400282fb068a26a43788548935b0b6495f4969a12241d48308f7d210641440c580609183063c1be4859ac46216217dc6fd068a250a091c0b71711004e0338337114a0db4002949510460ccc36386fd0e4e13bc09195df271a0bec4b4814913521624a5489530de21524460814710be2664009914a828f2b240bc8be6824714940918146933345bc9188553245d25a6b5b8011005e216c0a386f313b1250e91b91c70027004c85848c1a0ba44a488b801384060a8400948a58b365af2443c47906361e9c444888719ea01ec7f48c549113341c9cf8c62910f221c1818cef19da33c462980b710990c0e14686e90e9622e49568302910f1934cba47a786362bf43d38aff161a65ac56c47c99ef23f5c1508fb883a7163c62b81d319e9141628283d502f2060c3e48c5885f70bec387967290b70db4b5b800528492136318845f110e5ab2411c99900cd1efe1ed8661089107160e282350533009c14c41d383a6340a3decf7d30ba4292336c849109a20843e393c107e662f433798be8cb3014c109808e8b1b42c40c491988a0b2bac5728ae9268622f442e8942853b222445c937e83a7341c326994f19d9019e0338499053a0cec28287a90f7e074c36286c7254a185418c86a90b1a1964bd9866c8f53193432d8c4c8cdb1d3c36392a50c561cfc37e88bd117222fc42d882126ce1d8c2ac8b908cb31b1c952862b15d62b6c32697b325ae26b457288bd09fa) (q (ReplayFast.packedGroup 6 0x2b1c0f78ac2953b1994b3c99e68aab2a6c2aa4363ae6e0d8a54dcac308be2b222aacac9158615545694a99a94a2b0a11cc09f04711de63bc97c6952f631c1ce803103d92a5656685d315a12a468498189225926765668acb158e2b144ce8ad0951f2a44547906e9523425c0cc81971eed2a3ec5b8fa0951745e4839819b1f492a262ec85d31b4928c68ca913d031242aa50cca191461272639498c08ec327243b0845916552a16bac8b6c87830f041d14a8389521052540c16f299529fe1fe8e2a94f718b435e96cf2dad29de4e8844894eb2e0c1908b9494e727c498b965691f718bc31988fa94d718bcb6f8a6a94df37a46f98de094d71b0cd164a69809a012c023902494c702340f04a61879e4e9a52dc039007a00dc7b94a3d83b2587c51e4a219442296a522c0df148a2822518ca312096054c8324a5f944a2fe252ec3cf0bee61140448a5483ff07dc0f981fe944303bc5104a5b944203cc0758f9e94b30c5435b4a05879628121d0c44707820e82528ca511862174c6164a558782524244cc69d1131294e0ff87b094a31764cfd4a4b8c2a685a22ec46308ba2fe2524c5852849291e3f281830a4d291621d8480948727c43d6878b2c42595c8604a39810a10a42fb86f70cbe171c36a8368826b588409a43e18bea17b410c98fa87431994225844707c20e8250ac049147127f60778a14854727f450a4135854604d250cc157143127f607989fc93eb08744fa490781264c4c48387ad04ee5cd2520d06b094e463251fc1bf03be28f62c386b6947708ec5c64a01854228022d1c5a30efe582251cc04d0096436251bc053041e023a151ca3721a20a8c8704a37853e0a848694a3582b2056c9184a3380725dca4e9c20b13a5284e1e98e0a921b284c6134805943e0a944ba8805209641ac832906920c6054c16c83b103fa5e9a402ca31026a1e3c486880522a243245009168921b431c8b38a01229d2016406877b07626014402890c942f03c450b4a3182b2055c0a790c4945b3bfc77e86b694571e3c3bd97ec945303c4909480587d62014bf042e985b20ba2513ca2724f60ebc9334a2787720eac9374a238f121e3c3bf877b2fae1154c034a21944203a40788fc694433e64076915c9413282480880e11f31287e50f8a231441289622f845917e9288e07680e71ec128867cf80e1202d287e07480f101c63d9250ed0c321ea401cc0090f0943305740a8904c942f038c81f4a15abee57cc8154a138ba6647a505c15733620692504c0e901c63d8a340c3cf0a4d19fe42e86810bf219fa263d02f22ca422c2639122940f0f241b08ccd0bc60e7a502ce170905251e36c894725d617d24ffc0d30211191e103822e85db1654323422f82b2598c17640a9845e02a413949fd81ca405a4fac5f52a86023a4f8c1570349172e2ec85cb194927b607280eb1ec1279e086814286d354441ce8369097d276e85989b7220127662c3860f0d665654167400b807a0bb43f887f31012002c9d449d387765dfa4e2c101090516963c585a4938313ac0a549bb8d92167a4dcc15703125f94b2b49b78a4e130c4d6c8852bae58824d5c3c109be05a429349a9807a53da4cbc4c914cd1df61d8835d0ef9260e307861f082d1de615d8aa48edb59ac40d40bb81da1d743b6877f0ef25f5c22980ba857b1b6415e86b692f319a41a149758096011c807497192e247e410091b692e3080c10391aa83ff25c40ff820903f6475a0ffc971239607fc8fe497183fa082c10391ce928747640fd91fe921b3e5c0fe8f9a920f06949f380ca91d758ec38548c98abe101c4a942e7af3a0b9a45acc811b5e34f4c6f8cd2911722340cc888a914b1bec27b48a18bb264b2448c19103263daa446cf9d1c21003e128800e91134ffc00680150ef9221e93b8ff707d6498242dd02f08464832003c3b1000d2136483947d136d20ee848900120c2414484181531359209e1af8b7490470bcccf5480186f200ca3f3d8c717d51f2631e822307ae19743e48877109222bca4286872b1d1f2634886852ddd1ee60f489888f6f116432783d7084e209cb4347b38bda0f0c98d989c8f4f14ec926406380c600ca3a6c2b725f10fbe318885d10420fbccc886768e2705c408288288d8f1b64c8745f38c7a22d22cdc48d0a2212f22c7c1192ba5141622f83d50cfa21fc9b3998b10e50066027801887eb054c086829f026506f60de81d887d30edc10643d382b6057c0b0906486c7187c30b844885d7166cc1e97bc80030124c1680cd00021d7214cc15f107509e61c183e70dfd074e2cd9306836f132408693fc836b2f64170873683070224cab413d838a18a2087c45533b502660bc81828077089c1458179060e1ffc4258890803f2004884401380520a62008c067066e525400f94a90a6a147c0db801300221c8c1e9835329a215ec017972a803f019c00f86f100760d14a44403b803e1bc40338333066e1724282874d00762ef45f38b8b325a308201dc067066e525400f86f10a0a1d3404c9a5b018e00ea04cc82305d6007c3aa86f10d8e141438f93d129d60cfc033833706661c9c2c197c701321cec24b86b72cfa071498186288133019c1a48347066e525400f86f10a0a1d34009833f0666060418d86c7097e163c24283e901322aec55f8ab915822af4111828906c5026622f99db16fe2e0c0e981791191) (ReplayFast.packedGroup 6 0x2b4cd158aba90231f545224805837e31b43eac0ef13d917a6445840919a10e5e4268ab8826b185431084a90d6e125c50241098a4a148c365875300ce151c1ed86651022558c09a82f30e3a042495c82c906b227d41489a270702190cb8341098ea61b2c03385471022558c09a82f30e3a172419f85250a460f6c332841f292a1ca41a381092f0e0d8c22482a3261608bc1cb86b728de125c9dc883b18c62b4c4a68aca872f0a4c14882b9256a0712117c0850bd232e406041c5938e17c405f839713d5042603385471022558c09a834705e61d4c365871d05360cfc37e86650e522a0c14882b90faa4ad4084844334ce07dc50a8a21143225a40df8a33045e01841d592288213288429283db089204244fb85e9115625a40df8a0b100906fe4b48cdb264d04d619e833f0a4a148c365875307b61994a4a8339026a5e1c2248055197e0d6415187191942330a09ac33d067e148c36583db0cca1ca44458a830d66004c4c681c50c52190c0df813501ae037c07c83590e32330a09ac3db0e5219942248a1f00aa2a8c1a5871d25fe28644458969026a1e2c3d68a19034a2802551c359021220f24fac71d059208649a593d5011d204629285230d961d4c033854707b6525439481b12ab60d3c1a6833f067a0d2407e871d15062a8c9dc8811050e587c42689f499bf063c0c88fe095474c145514cdda0be066c7c94a7f8d4a599c53f4cdb92d2062466ac1951f29333ece78966990f05440ae90e493fb440486f867521e923a630688e8854727f41514b6fa426479491790f5207e03940a9800e9547696c1c0956095430bcc16549f596de2e0c5be892d17290da607f89f480cf2a8c2ae806706d22a825b6c33f05090da65b68aa30aba019cb2584a706d2333a5b6caa30aba1f6c033caa30aba0da4033853a8f7b463c3de913695470da4b528c8716da2a8c2b2836919a132a60b786809547321c1b496a516da0da464387db2c96031c5514c8786d25a9428f85230a4a32a466a8c872c9a02f2643c33f06d20d64179833d190d33560d88105017932a629285230d96147c378836919aa2a8c4e28ca911ee32b266ac5250a3e0da40d880fd249a44fc0c98ff699a3465c926818d227d333e063888a99935f1c15b8aa4997f03fc02040bd958602f45644cb98056678a650cc530f8a06340c4909c86d30d1c1b4477994a24a121b4c3690ef232e43948ca10aba32b4d4184ad197d331e2568aac997f1d4c5564cbb9f9e3fec33a8fea99431de465c836902de1a042538cac86d30d1c1b4490380f201d4293436986d21de42ae84a30e52592c56d8cb9194232fc39d85470cca62bc2528cbb092e2a844818a5d2c0a169c37b92eb198b1b1ca8949039206314a550cac915422b4265dc3690ef215749c88cba99871f146298a73147328e48454cbf86d2157429d4a4784c64b6a1b4c34706d1155619f8a4686d31de42aa86d129ea32fc65c85410a3a0da4c228cac997f15543bc94f5197232f652e8cac99771594b1c4cb98796158c65bc9530a4d28e6859867521492806867907522de455c500914c8f7b29cc85245558ef215542a085650ac6147419f8cb701622db406380c50f7a021401481ed147132de5798b6d95a22b0c56394a715a520ae5628b6d158e20ac56645558ef2592c27e87db018e2bcc2aa4c8dac0a32b23bccc8d094e1de2483c1511fee241c8214779991a1bc43948778995b49dc90d867525091de60b78f550ef132a607f9771008132961e584829943160c2c09a4b2b21325e10c9512991b147c27e8011069214ec632855480c301848c74c8ba11619d48594061a1ea44dc8f28061245d321e561863118fd321689a90a30312463263fcabb15822b4cb428abc98e3463c8528189226d31b662b916495e72bcc8cb4c65a15a318e8cb8189227d316e3e28c5303124292518c5e9011d1ef662987c5146206243de4c57a11606248914c53a5de4592541ca83094a125c25189830d6d2a0e44c8a82985b30b455c863d15a531465658c2d189b17645684c4b8572544a61fd5392ccd30b65688ac9158e370c5694ab186c611245588aa4981325dc5404a9d8cca1ca41d080a701ae184c015940333c62a725b7cbbf178e2eec5d9857d0d8255bc9a44b1987b652e2129c27704a52ba67fa819324952ade0a98b1887bf0f7c0574367a56a0d9ca5c4aa9851e6702551caa315523f6c0c591309553063455449039206290433a8ab695c32b6c4484367ae220d9a545cae115152ade55b8b6f20bd240e574890303163dba5d3d5110702542a5b7c1951f252db65628455158529065208b6d1eea062c82c4b6d831206547c74a41a2163e7c0c78a4096bb183c30f84129693183c30f841a967f20441664a31a10e19d45184801939620040314b3d880e6402408c81105912cae35d96f6964316741664b1b8dc21b8c36f8d4094bf289452f845518112c6616c800e95ff06543b04afd85220b3a54bd50d152e63f2502ca0508292bde22b846318112bcea29905b03163dda448c17505f922360f78ac89117222c44688911f0e414a574c90320a92b86c598fdf032a426a56dc08d2c9d156e537890d0c5e156c39a4ab78312062c7bd4ab5a8663824559da691c0606247034ab193d22a02557c7e9318d2ab655282bb15012aae4558e2a955306647c84aa3a2ea3e840c9910c9543)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c1ed802b1c56500c13c42c5878e04d4185803f2a5a236c9f684fd32060b141f1830b0aa90f8e1e38135061600fca9688db27da13f4c8182c500ae0f1cc8187d5007e04d419f830b2a5a236cb258adb04421d5c34c86a71c56247c45585272b0a05340ba9a49098d0f1e09a803f061654b446d97d1069e32b2162cdef133908863328966826b558c01f833f061654b439483c725d2199434c86a90d4a0cf41f1813506960d1c16682c508d203e4c1c80d71116184c01599e3088a296411042c5807e0f1c97486a9026a0d1c1a582cd2a5a0c2c19f83e3067a1a641d08a59151e08863a0883a826b00fca96830b067e0f1c1f1833d25d21a94332872913ea296453e8473026a10c406b94ed005207d401583cb0d4e1a642908e2b2d460b142ca84032952319411082ef107504d601f952d06160cfc1e383e313ea0f2c33292e90d4e296419e86a90d3238ac455844f0c261cf44a387d50302319454a8135232927d601f952d06160cfc1e383e3067a4ba435286a70d5220142bb952d0a6a14740c089f5128f58c44a381c4900b592c54e43e38cca5f441d080f701ae00ac1f199e4878f0c2c40283c70aaa2a0c01f8a472a5a0f0427e85352a5a26f6bea8a5c878f26f44028a83007e15dc1e349bd869e201601f952d067e0c2c27e89bd152e0f3c2fa84292c62084c06e833d030220144154a97937a0c2c54b8a5928f627d254bc9bd007e54b427e833d0302319441549bd807e54b41e0833f06165f44aed87db0ad632b453085ed29ea0cf41a49251109a5f544de4a83879667da2e5c5cb171910c621880a694fb0f2c65b49f593ea28e46298a2114e61f1252ecc11181e51d46054097812e45ea52cc3cb0ad232da4fac9f518a5294ea158a4b94fa33548304a098c5e18c459c47d58faa28224c6c199032e3df2483c56908f1216648390fa90a7055c0a890508be30ed41d7925487bf15ac6564379a27e42b40c78ff6861700fca58952d25da0f0437887290d96149428f8a4b131a0c2c147818114a61ad430d861d0c1a0de4251841706d6692400c83de86f3186c30e860d0836259c429837907bf01cc1ef859c861700fca588a4b0e521bc4365898d0c2e0c2c18a8858861700fc525830b292a52cc19e85f1069a222c41d45f1807e1b2c28f8a4b0e521bc4a58898d25da294c291952d0e3a17c4a8992b494a70214529430b8e521bc401f94b10d96292c4c685230a3e4bb4a96830b05660ae438e92b50be2696c529d635199d21663948858861700fc39486f129621b2c525898d061625324c6c61709522632525ca4b0a3e004429d4a4b807e147c976847914be49d2522c9770301290e87a91e505b248ba50ac2c32e01282e0de8628940b592ca3f4a0194a228047fd425384a629447fd919b1403065485949f7879e61124faccbb032a28e24f6c75314b127ae16c91ec931b1adc24b88e889270c54249449b832a3f3a007d165203a25a4867800f22ad00fea3d803e878f465c7fb927715fe42b2033c34d0e3900fe033803f0a8215942b1855d078e05bc3a9851f131a0f3cd4188db174e10541b48729095a126c35b8a81155a0adc1ac498d895612b424d93ed16ba1ca435b8a81155a0adc14887792632631a4b4d16f219e0b648ab48db879e17d410c9808898f2a5c6298a39078207cc01c8a2714a50f1e46d8067007e15042b2855d078e1544290851d2c0e13f4632833f098e03fc51b8369318e243e9f6899c898f131c55d82771571236e28f803e878f019c01f85630aba15042b284152a220f1c28f837907022e9cc228af304f32a147fd919b216609e48a241c1838207b246bc189032e44ca408cbc716fe0c945da45e987b66152139cc530f8a316c0c48c8a826b290c85941098c9619445d4403f80ce151c33287290ea600fc481810902de34bc25584ad094e2954558966f0829042601f964b00ce151c332872902120f2c46b803f15b6592c5b68753007e019c2a3810908760f2c13986d90fb60f6c332949510220cfc09a82532d4e30b209ac3cb0a4e05d40b48adb2c961ca417c81bf29fa04d2139c03f15b6592c5b6803f02120f2c293817500ce1f6ca4a833d038b0ce41ac4109807e2b6cb25810916da00fc03385470cca59bcb2583630e5230fc01f8067038a151a129cc51159618d4569422f83060d620e2cb191979042601f87db15b6592c033854707b652541f38b6d021229741c098ec82131f146298cbb03161bfc852908b0cea30b201fc75300ce151c1ed86650e5200fc2538109086610ec23781c51eaa148ca9c9644838b129c25585250a461b2c5028b490c2a190cbe38cc9023a2a941ef871d0522018c32c807734cd042625384ab0a4a148c36583db0cca1ca420a8b5d14962c64b3797c71992047455284490e3a0a4402a930b045e32fc13981c4807f149429186cb0ea6019c2a386650e520424219843b08de06c401f9563067e0bcc38e85e904a6235ea9c8409113259122f4c2f330860d62129c7530a4a148c36582f30e3a19642e381b1067a0cfc18d83470bd22b0455f8abb15722b3456b82528bd3149429186cb0e3a196440242f9956a18a42038af2807f14940338547021211bc0d885230d961d4ca4a833d129a17a419f803f05f220f4b989733121e24c201fc359007e24c446d88d7121f68ac487494da92a0ce241dcabd1582) (ReplayFast.packedGroup 6 0xa947bf4785951e02f44a3859509b213545a18c53094a129c4ce878492cf063c3e24947817a32ec2ca84d909aa27f428984a50a221454253899d14721f140c789b692835f5c817493fb31e3112483c88507121e6a1a9c3530e391de6629883b083e259a066cffb24de4994823881b012659ac06645f18be20824077804d14b61d743b4881310121de493148598f5a69123bcc35d2c660e32152c2a500923e9c83a919b22ca46140a78885041203aca5f43738ef20dcc0a881a5100b1eac3d6879527c25f240a0478584e628e43c280ef14511e164fe84c310090dce861885306e51de67c287611f290dce98a83728ec305440898aa7028101ae035888508be241a333c88527a65fb22bbc1132e9512fe49f8940827b1abc09e40bd9eaa02f2222c00506da591c5a48478817b144c33380bd091a11146fb955b085256bc37d86d5133911162898667017a37dc21486fb10b2199c28980bd1bee556cad780f7097e39cc2468b430aaa11144d584470ec112fe26c84db017a05cc5a194931bee03dc42c844589861e1205ec0bd2505100ebc3960704da4df205ed5490cce0f3c201844509b2144c42c8c650179111626d84c30202591c4e2840b1546107c21c98a7342a3a6c75d8e812bfe3912201d2832a92144c3bc84d9097e1354333831b058a02f425584ad080615dc44389b5088902f626b84d5017a15544f989f70a9512fea4a86d1128e12fa3bcd2830a26199c54a84d509b613643bc88599eae331a3bcc55510b1199e65686670a22144cb2389c52b624fb43bc4667952e14543338ad7292632b256bd57f3205199e54b84db0a2a199ca4985948ccf32b42898a9709b62ac4abf86669563144441d80fb2b62120c9f68a85250d199e54b85150faa50243334a97995a2a5c28a9492952f2a5c6564aaba16226dc87f4a97aa92144c54b84ab24c24a148cb90fb24363fdc89f83b5041200d254bc5150a22319442c93ed152d2a8e21d883a93e72c64544411f823e574a4a0c94127e512fea7a8511091a1b4439e84bf0c1a0e0c015802f006232b4ad785ed042627ca544d5af151217b254ed5ff208d2a5e5658c4d13b521661e589c5194a640c07d8858952b17b4ad796351513084c9be47858f0a0de405e478587ce2a247fb921b0f0a410a547c4db0b292a26856888521f52a0e5688ad515820d7c55f400781da001a2bbc6a10aed284e0ab8a1280d703a4035419f8c66067a53ec62f333111ae0ca846a9057053cb34436386c620aa4f3c14f13cd29ce0b58e2e85d7086417549fb809e27ea52ec6952749134634a84d094b30554cd947df80961f7a523c03915cd033e07480ce8f1b03cc3c640698d7e01a2521c6c32b9d28ae325980293e71bec4f9423d9f2a08f488c49f5831638724cec3110301259e8c497ab230921663ea8858928f1c9c6598aac923f5254063490f8c32188c2274761a4ee0de43b04907a7a60dca46dc3cb113b04142404859a32e216490d483b81f66922415c61f0c2e112a188c72b0621201644287950f5627c23c2c7970f364f843c2990704ee26123ded165203a03940074221a31e429411091368ccf42b48cb8c6514e644fa2f9c0ed1455165693c9637243915de35786b31559155636a968084b72a2412d44c7a6864d3413d449382ae04c2222cb3b0c9a2ce459d8b370c5e5eda202c62f30c9100e5ae8aad0c22188c20943ff87b6238c20943e3807250d21efc62d0c662e321e3cbc916fe2f1c5da85f317310e8659f81e0861700a406042c5a32e3fdc0c5913e84b7345c6d4403f807e129c1ef4135879e62742f640dd864a2372020c2f306b100fe18582c5008200fca9680dd081204d420883ff04b65e1c1d0844480830374162830b082204d401f83ff04b61bc407f828500ee1294292852300810c2e06e98ad02690b1606e813501fe00fca9683e325d20f1c06e803f07c60b14185840330ba15da201d2e90d4a54b453e833f10090f8e06e813530960f8a12dc25b0ccd0f8e20182c5061600fc1f14403826a037407f9611058a00fc09a8a830aee297ca9684fd190a20aa1efc03f25050f1e1e384051c550f1e5559784826b0f1c06e803f2a5a04d41ef966f0742102452c43df826a0f1c06e960707be100c222c03f2a5a0f0427e85391379100e06e989501ba031c06e813507be0f1c162803f2a5a13f42148273105504d601f952d088a0f2c09a8aab169904d622283cb007e03741e382c5026a54b419f9787092619942014493807e03741e382c5026a51fc222803f01ba0f1c1628135079611f41f1d52d11b613f41f14445878e0b1401f952d0aee3232201d585113a030a1f1cc65121d0f1e01f92ed01ba1bc4a5886170e520c2c1ef83c7094a125cb1184930d6d0f7e2048906878f147c01f92ed01ba581c16282a32a5a0f0419e83c70f7a2b1422c8ac8878f5f545f1817922850c2e01f952d25da0f0406e9607058a0cf40c0830b0796040428f848086173194bea8ac4858b0d3c185803f2a5a0b1446d97d107be1f6a185c0dd069a1bc407e817333d606c2162d5e101b909e607380f3205d094e5218b6e844303bc5394135ac9604042bb40dd861604d406e803f2a5a236ca4a93ed0a661f6c12940dd807e0cfc09a83c7058a03742bb846d293903761e39903058a04d4185803f2a5a236c9f6833f2c96088406e80d729da)) (q (ReplayFast.packedGroup 6 0x65fa54ac6a51529260635d898109cd2e6637986c92d692dbea4a98ac969b1aecb7595c6969305bc52a4b438e56302259fce0f1d6127d675889f51d292bfebba8ea495ef42748bd818922652bcea2f91648bf317e439a49cfa78222ccb4e458d8b1a450a3c2c78522c526be4e789ae93e727cc92649cf939e3e8c0cb8f7895df129c9264ae7894e4a0a3e2c7c518a6062c65d4ad7851a5592254c6b70952125c20d4ab781ca2ada559c6a928ed2ac64e880629557309c4869750954730fc06349679472259c65d41d583aa4c6254ec0392a8a220a54bc1fd040e47424c1c00506da260a057c233015d123e2479388952b1a7435986b10ee12a3e1b097bc9513085c0ec4a258116020c2404395944a0e52181c303221d29d67d385531fd5217e42f9198862759941898233025200ca408ca7510212a1e92699df24351c3e38a870f0d6d29d653a831d06562fc252dca5b150e0cbc1938c74950f326c1918d7e90df21bc1ac422fa5fa4be41174a5b96be60845724a4ba87e0aba4e3c155138d0006c1680010eba1e0c00195f0948312e49c4836586ca5caa514c1011451271e0b090c4935726ac8af901922d6432c55b91528bd308744e385e9050928a6c2e95392c51288693e90fb099249aa50ec6a7096d28665918b73064a2baa500c08b05f927ee92689f7a32e06647fb49f3a32e065c85649db95de31dc1948cf8833b067423c497d92fa67e24e9c0872d2526f663b832b19f126de10a808e935726ac07780e3205926ae8af80e52031251e0b089d2923324643a7491f8d9a1aa495c48db8c525efcd0e48c7865e3152442c6bb2b71214e5f58d55265e338241dc83b18890bde66699d285eb0bdc17a455b8ab635fa41dda0717e1209eb3780c530ba028c22547618ec21cda3eac6bb29411e46030958d31811e1684481951f951d865918827162d1b5e8a18ff9031e42c22adc55b1bbd199e1af8bd28cb32c541af8b1e8c47400412890828c231b7435f928905c255c22f8c2e13299156e1af8d4a89f7008c010817f156a233226fd3c1304d13560278055088d0c06a118301044e2df225fd34526fd0bd617a808e88bb4dac95e8732880757847fb439597fe114c606437394a264e21a9ca11150d04d609a91988567410c87d913f2bfe465a152c395006508862e284fa8387294405e41bf8f2250aa09ad0b1032a3fe2066c62f274502f6880919b153a4512004c34700110176326864b1879002602e8009019a56441e580bd2c9216042c1858700220cdc0ef8f5f34c6172a004c0bd00ba1a9406695910796129cb248c5f000a16042c1869d063613f409a81bf1ebe389c00483b50386156c1a98eb8838739fcb288e64837f56441e596490946185c30f84c309b6364c4fd9679089e0f9c46d8efd1ebe3ae47328f3502ae17c209ac05d019a56441e580bd2c92317c2c08583063613f428984a7026a2acc2ad9938826b16042c18a853271033605e805d09461a7430785830a2604d202ec3492a920172030c6110c46105a02ec0cd079e02f403096490a2613f425284a300ba57440df84d909ba1bec22383e1137906fe06683cf017a018402e84a3091a1294289853b123e2214b49405d817a128c25280cd0a26199c37d82b3019a144c05e84a50946199c1e780612c92100c02e806b87361efa02ec0cd0a2602f425284a30cce018420183cf2c92145437d8373091a129c02e95af256a1e141528f5d0d6d017602b82a31432130c0fb82190426017412987bd15ee1ec43ae885309ae1e42030c0bd0946033403096310df60aca030c4df038602f42518515091a129406683cf0a26129c26184d500c21bec1108885151201aa030ca21079e130c21485f50cb207dc0df8061143228841e7883b0ec2117425f422189aa14ec05e406b9076297c0358a41044113560e180bd0946129428980cd0cce135454483db31d9199e2f686430269135605e81c307ce137c25280cd0a26129c37d84d5042616fcad797af054a4ad226aca191442130c0df84d48387137c28980cd152a02f4251848d094a0f3c0e1848308521bec442853a83872a542518515091a12941e784a70c864ad41fc86d7026a5c3437d866705661bec3ea82a51eba2aac0e186b689bf138405e84a50a2626ac26d848d1eba137a442c7270e760cdc35b970d2a26169a3b0c76108be1352429c8530efe1e5450e8141110a044c830483ba21e41d4867942f136d01ae86f91231f9e422c03592128daf12942518a95080e5c3400c42b3ac4a585c15f82b30dae1844adb47918f22450a3bcc0fb1949126e1ae83a907190be624d908a838706fc3bc81c3264a0be23c2c21918951356510876109aa06943d587ad0f2a4f843c29051100a3df23c2c8852186231c7c24761944243d48c78761226d1de613381c08ccf4df4237865889ab41d47d3910f0cce433a152c4d50a961ca466289b4819b0d2405e85130f0a0f2cb2482a5194a11e406f80fb083e56c43bc80cc89bf59c44cf86b6819b02f42518515094e2944261919b019a280426f89da8ef3128c9a3853a854b02f424684a50a264fb4152899d09b21bec5289286854b02f42528515054a0dce26d84e11eba664a152c785079602f42899649094e0f9c25187790faa130c152894706e51de69f683e7098620ec55184372b621de45008ab0854b0a9486749479496) (q (ReplayFast.packedGroup 6 0xa745f6482597062e5c5c0835f1725133634c84cc87fb060452943c789f2344a051c3fd0672353c1fe8339078e028c39481810eaa209406380c530ba2264bdf873b18c922662c09a5d04e62e445e18bed185e1cdc2ff8bd8904b25341fec3c7014606041fe87390e5233443aa99732a72031cb33869d15fe526c26943fd8e520d643aa80fd2a7257846fb882511320ff2412c7212ccd1ce607e9952878f29cc6788b59067235741ac40a38302152c051955b14e603f4ca995e12fc600a40ec8d4f0672134c45b8f231e4250dc20897bf0cd20f1a051cd71067233c4b378181129a5dc406380c530ba00ac014802701460284632808503b2021c19c87270a92152c0c087390e7612344ee8429253609cc63a8737186e135c36f98551049070e2f681c28567130c20f82b3017b130c20f853b081201ac95a85ed017a29442988737188630bc31a88849ae315242a5818106b235c439f8cf119a234846bd821f2b6135ee2f6827313b62bda6b8c3590302134c57b816d16b20bf2213c4270e6d07860de934103c1109e60c8427188135863818736884f2f0c2138bec9abb05b417e4d5b891a35661cd88a49aaf30146008d5597c20d7c5e6426b84d60d0a4becd5114a20f7c4be8bc917be30f46238c35172e0b84a6d4d53887228a26a8c73717b2310c1af8bec904b310c5d58bc3104a2fb234dc02729a21a6a6a7d4952bc1167e20084350b3d140ebcf8a070a05343e90a8d0f24e5353697c8d2c940365cc063421f843e28042fb4d4782f22faa6a1cd4332e2443a6a1c18d03323e526a0d16f2256062c7ec4d3fb38a175269cd45d22dd34d6c238d2c9a6364e4d30869691af235c0c8910e9a5f612c696c98d012d34a62698af6931b26347d3819b20e9348e9218feb032644da68dc18325f9345e0c690609a270e0436a84bc9a23578436b4d0f8cea4a0245bd0ad227e064492645bd8b2a22da0f9c553215244ea044c1f303ea02242de44ad8e4e12b42538cb3102906267338e9b03123aea67dccfb1d7534364cc87bd04a6154c820921521ee2adc8f4442d864610b2683c1951fdd1e9e26987a699ff134c31c4cfda1f647b491a921b156e410a430d0c303163e122adcc270ab6229c94588612b82360267dce9b031638a267bc3ad0766495267ad13b03163fc2678d495192933562468cd499df13dc66684b699bb33740c881931ef533b62df9a74902b1364540438d86ba0ea440a838c99b713bc2604a59a446449c0c98fd4938f1b743748a589357336c8474863a49e46f491d87cb10c5156e61395c70ab51a6e39084bd0d365efa0d1c9c7034626aa675cfe3032a427a674c03313ae67ca152c4d5054a111a671c6990d3e13d252cc6e51aa528c60248a5887730ee45189271076a495a548cce31521284e509918b076645fa509c3b7076246021dcc3b70771057650983d302b93296674917289a7134c65288c6938f057c4e3415da2d605640ae906c87730ec41dc925c94630ecc1dd92589377178c4dd45e78bce28c20adcceb20ce056c8b94ceb82be055c84a4a91952245c2674d90b225d339ebc18ea487d3154c1f44ce399c606340cb905899c7442c0c8906a99c3123495898f699b745b40ca8fd699ab13bc25384f4999f0edc02c4cc99ffa06248044cc7af3e4c6c28147df81ca1f7a61fc0ff187d18e631c913294fb05aca654a0bad7a08643218a0a87fb0ff425c463999be4272124c1cf0c720922421c45f1085095e32f86f704ad226e2e99687269e29f22fdc2371b86226c2fd96b089bf137ca114cc58b9229f21d2c3c10749330e24395928ee71afc3b94cbd939e6632526c8450fdd17e62fc84871499231e19388c680770ca401d4cb9903e4d0a65bc65b0ff1290eaf08c9518c917e62fc93a08ecf290c3b344d3994a134c67d4ca586520c7c1968c7a903f22f445c881f117d0dfe36485eb06fd3286211882e992b0314cdf80c698c300a46254c59a20a06340cc8f8a916f22dc39b46718dce19c2604da35344128be24386ef145d0e9696483a494f707e49e54a6f8d765a1a521c32d065e316245ac6bb346d225ec218722908f0a2431d8a428ecf34341948c948bdf1aec69486c31bfd1176196845c860b05e42f78737060a1ff43ff87d310962e9c45a466da7264b4444b460b8c66089c0bc8ba707aa02dc336442587aa182c19184248e0b1f1ccb646938c6609dc11182468d1732041af8c668d0b176453d46718dba1ba46a144258d0a1092302d17b1fc2062c89944578db2115a2eacff7249a066c856453194de3792269c31f06463182266c6a70979116e35d870488af0bd438f442d844e1d9cc5e44278d761b8414586052ae91096348868b0d2614c21c3c05b084a571a115c3870caa1bac2bf848707ae30244248847105a21ac41a842d084e116c44984cd09a619c422b85d530b667f4c7987830456032a64dc84b1162571a646c6f31045322e3178b2a990b1aec6584605914e4e4c45684870c0931d6a4a83830edd318ec51947098bf525469a4861a5a24e4c430496f82f225bc62a4c5b98b62622262d8db05aa1312625c6431895316ecde98da98ab1cc4453939302f214bc29686090d2a4b7a629d8a30ced3146330915a8c0f1aa438f45318c0e14c2626c57f3065312e1c086d5313120be073882f2be9095e3188256981305e4c5a4ba7890e) (ReplayFast.packedGroup 6 0xca41f083fd081a44841518013066e0c6c14d834518da34e402b82070f8a31c43d381f320ea284c523919287fb020c313861d14aa1124c2c43e18652319211ac61d0c2a1894bdf862706620d1419f88db04690ca6d0d801283ff07fc0098625045a0aec30e861506621b643a989c90d6e127c162426b8e6e13fc60c423595fa08d20ffc01303fe08b419b82c106620c6c1a3826b05ca129cabf818107721f12172c267068508b6009833107f907fe16280130662187430a8625015605f408c99028387399c71481951d75022635781253265004e0ff81c30d66004c04499c10d3a526c2c085831e4264e434b832d0a6102f6002836d312a629c5ae408980260ccc009833d0386161c2c081df03fe59bc3078013061e0d241a28347067608b42778c950a9602f4044422d8b0e16040ef8d308387004c0ff897d038601ac3a1822d0d42526c194422d8e56670418c861d046654e461f97e332ed070e0358333002501ae009833d05ca25f40099665045a07fcb3783e109de29cc6908c9530b2312c2a4841f00d6253426181c287c30b944be801303fe286c3ba80fd1bee54e418c86a10d6a5bea1c3ca9712850ca6af080c7315a65da186c329178d0b9632282e4817b02f42a442e5802608b40ff8a1b08120c6c4be966f06760d241868345068e0e1c27784a70a92152c3e285a3017a266424183e12e220b946864387845a004c39581ff2cce1924208840912fa31b46388d3912ce168c2e599ef0e0219cc1f0838704ee5edca3a9301194d286e29d822d92fa08b40ff88b714e63342116c013067a0d1c116860d00261cac0ff966f12fa290c2a583db069231942778b590a920784159422d802607fc4be966f1486152c1ed822d01131cac1a4830d068a319498084ef011233f24bec1ff302a25f24ffc58f13e51f163e28c2692fb004c0ff830f309665dca3f47bd9c4e3ae40c58e9887732bcc6a083b903461ef24b3c7371882310c5c899251755218625994ca8e03168c24183e105c21c045e48a1b178d07fe0ff801310c2556c1a4834d069e59940ec884d17022dfc5c982e11fb244ac0c9922490c3004c0ff88610235235e62c8fc490c30cf42d1833b06360ccc1a283471a822bcc0da848307c267bc170862f110a2f22322c33d0025168e2d186e30dd2311a2d1cbdb0dba2f7a1c3c3e109060b845e48bb9070e2f1a241cb9b17be2f7465b8b8087c32eb46238b93196e31121dcc86107c22adc88d818b1f810c5ebb38e091d4a066c72540ad815a05fa14ed7151d6107fe0ff86a50d62160434e80130e5628fc4ff99c5069a34c2128c32f171907fe4ff955b272225f4c3d911d12ce004c395834d069e0cecb7a833d062a0c5cb8181ed0a964df42fa81ff04a252acbab829d0c8a0f6c2418416853b5b4cc2086d1053909469c8937d2ab617d420f99c5223a004c395853b07b64fb402b894d090628e465d819b11ae28d481a920523b60ee412885a28907120c5b849ff8026259c19d89ff1a3634b24ffc9671a9a0d624edc10525e5266e196832f16fd25f64b38d3f13f6259e18780128773289c1dc84af25e925365e18c2f172231045ec81b50512266a455c8ab0999235e252963d261e151ccf188c7aaba11223e2cc251852101461547a7860644ea1f2d49507c91dd657b88d71a2e41d239dc08b011a0bf231cccc92029172e5d78b7d1762648c5d644ad881211e20dac1b51785120e21c889c887f0cb446343f58f160fd21f2c6d129ea54121f0d00d03163d9a1d0ca5f18490bfe12d845f155504f60bc8bee823b040c5494013802606041a78347023a028c66880ff018e10440c096d31a5104760098347069e060408d84ef00260d3c0c080ff018259bc6788b5900522db4998854b05661522051c34f068e222a009c11d0026028c0c0955714a504760098345002605b4aaa80a30302046e6a186048027028c009811b023a0d24051811b07f904760c08359020a04744e9873f19fd04764b389db0c71046e0098083010a04fc09d8491023604f419c86d105fe4bac214811c860b2eac61b994d17d9047699f87270ea6047465984a72e8a1cdc5288f5e85ff004c041813d067204ec2488085027e13bc051854b0a9212b46ac8429267e0d246ac8343129a27fa09ec013010604ec08d802d010a13bc0518359020a03dc09e82ff0e520cfc3a981ed060a5b4c368860f14f90c1629d8cfc85ff152c2a487a70e4e5b4c368860f053b4bd4471413d820a020c042813f256a52544e984d3240a0604929884d248644cc33a95b31705004e0518013053a04f4aad93910692060431c84d313b61cfc1d085f7109a259c66e92f32a16172a14ec0130146152c2a4813d2ab64e444c98df7053a120c1a481811ab617d44b3873713b6645a14ec0a3292a060419c8cfe827b004c05183fc8027028c0c08a93058a06040518a9306b20ce414e833f0ea652543aa84ef0e4e0c6c39d84a7096212cc24f8a49002602241f0813d08f2254c2a194cb2e8a1dd41828bee827b060417f4013a5d6004c09e811b2e2e0f9421f85c685ff52f43e28c2f05fe2ffa09ec583027a4baa14eca930146060416280a315260d642a484ef091a152c19c84ad1ab20c6c0c0873b096212cc1f094bd053a1f144a6c45112f90a762a4854b1ab20a721f0c5ed07c26414b868899811604fa14ecc371886)))) (q (q (ReplayFast.packedGroup 6 0x3d4c7668f27147509be7aa826f00ca1a9434e871d04820f2c2b489c5062f0ff4130424180ca144c2c1858500ca678c13786a50d3a090438e426f817a23dc03242178dd6520a05ec0bd1ea904bebb78260817b019425386a50d3a085c05e83a1042e1a9434e871d04de019205ec2170d4a1a7438e8065025e02f418b8329002200141b6861f0c1e612c20b853a8653147c032431780ca085c137c26f025f16042c18219349502f6033821700ca0c5c2c185850a26678c05e80051d723d0c7698e651d323c3c10185a5025d0c5e10b826f80ce1bf435286b10d661a745168e651e1e69843234261800a0db42c0826e842f160c2c280650a26678c38c821700ce00141b685811e4a2844ba68b628483019438c80670b0656445b58f25142106de2ae8f5a80cb0194d3840bd862e09846d6406587721c840328afb0b06161cb8e8e3102325f04bb78ded143e5cbc002836d0c3e183c20b80bd00ce16042c38585165e2d5c47a8ae51d8a3c4401981cb048202447048e1b02be06da032c067017a0ffcb9780650c421acc18c860f0d3a4a940e6c00506da187c3078417165e296c7884065ae5e00141b6861f0c1e0ffc20b82e50e425dbc05e80670b020b044808b05165e2d5c4798065072a3b140e6832887ff1c8405e972f0c421acc1ff83450821085e35286b10d56160434e8217057e28f21fec00506da183c2c382172b2902f6d3880bd07731a942c085830d3a1c6c9ec94dc817b1a7435280bd0e3d0ca6002803d0ed24fcc9f08ead1d061fd470441f99da607e477441b785ca019c37e8005007a1da49e593e11e725f8470d40bd817a0b942a882f32ede1bf4002803d0b06161c2778065072a5c7419481b71d5e3a7453d8e9e836f019c37e8005007a06ac9f987af27d24fe476581f91dc902f62a881b728ce16042c183b919e602f4a6e43b98dfa154475c80051a563d321cacdfd07710d8e1fe8d151d5d0c5e02680471c6d0b9600283b107663ce214ec3b1111106de0028f4d0766019c37e80051e9a3d0c73288891c4d02f6a7983a700ce1bf47a68f351cca06dc73f4067817a0a7417286a50b02160c34e955b3496019a05ec0bd0a620a7205ec363017a0c5c1ca98471e363ac40cb8e5c874320cc38e40bd817a1114690836387420a741b184a71ea10e8614e86a50d3a0e8438e836309060bcc272448389420d8e7ad83a10436120c352869d07421c742ad829d05ca06042a3854906825e1c1b1455b868a0e52298c4a71ea90e867ad829d07421284002836d0c3e183c20b84a713ea2bec14e836305ca071c79d44e5894e5c22250c29d05ca00141b684a733c22d74ae8836287430e84241c317088b552455a43a1853a1c64a2c829d05ca151cb378362853b1a9434e871f053a1a9434e871f0e420e84209c2f325f10e86d3883a1068a0dca208c31914b63c821d0c6a50d3a1c6c002836d0c2e1ac430782f30d360e82206c40902025dc441443ff8c1e1a7467882c125490a7614e8087350e519a14ec2e50d4a1a74ca9871e817b0a7405e8b3e87fb05840af8ea285cb0b947ad43e1a6de2fda1dcceaf02aa39aa194c04b009239b2172c2e50aba0ca2172c6a50d3a1c7c1dc816d05ca1b3497e43b9800a0db4358872485cb188417286b306321a7435289a085cb1a9434e82e51eaa157438d853334ba031a1d0da5d01810e5657f97751d06064472542e585ca06044fa855d06e62ad4352860f0d3a1c7c99682c106710dcebc18ce71c12064c74143298d56147c54a42e58d4a1ac435986ab0d3a15842b28770857703fc61f80c685670c8c1978bf0801f0d24007426fae9a698c5c6425380f201dcd17400f84a6003c2c085830bda0d14434974504dd094e1a38253001e16042c185ed2b2216042c18c373272283c6174253801e094c00996350b02160c2f6800506da0d144ec826f2e8a0f2c253844484df16042c183730e6d094e21d80130662003c2c18587068a094c19f81f5030233f469087bc84a716042c1993914a23542007c349001d08f6c35963b089908d627684e512ed07fe1ea9530838f0e541d0400f83fe0ca40078f5700260cdc198831b094e1ca467d8d211e9e3aec7a285530ab501f635d889a801f08d4194801303fe0b1c15d82c1001e0cc419b831b068e094c00986d9093e1adc3a9807d2cce0d0c334985880fb004c36c849f0d6e1d4cabf84a705660d0c11e804f04da071c2a5807d088604dc2588ab0847b0d0c57983b904de209411e9a3d03163fc459e8a7485671d4c3e2425384a608d4194801303fe0cc419b831b0db20acc3a98755155a28a4d008147227d0aceb37854b1aa61f14d0084ab16920ffa129c329058908d6009833727ee0ca400981ff058e0aec19883370db208d43a98aad0d6e127c162913f30ba68040a34235aafe15242a5853b058a59bc159422d907631220ffc01307c208b40ff8729001e0cdc3aa96670a7507fe116800f00260cc419b83e1030214ec0c4966712f2152a0f9c9d304e5068e67a9192801f1874312861500261b640ff91212cde28a4a9c98f103e60b0415d82c72afe08d424f840d094e1adc2d3875300260cc419b82a306360b944e982530f8a068c0078d510aa6343a11ac6270c4a185420982350ea6128211ac6270c3a18942a5959f0a9107ce0ff8013046a07fcb37861d0c4a28a4a9c861531e2) (ReplayFast.packedGroup 6 0x15041308455294e60a2222c445082718dc2098327047235b2222c4450bde3014a528c1e888b0cc41b38177180a08e61ea852f109622c4b4e9687065e32120b6c239159e05b422286cb28160d4a222c16d0e4a121462196bf2b0255dc295884b11623104208cbff34422f0a0b6cacf08221bd424f86cb28b205b41fe958917b255a42228c408823127c2088c4306a70d4c6204445aaca2fb220bcad717d90d4e5ff8c19291e212c45888bf34422f0cac5937f186d08e611c849f08220d4a209c62f2d3a229c9c9852f0a5a0f543438c551ad9104636587290de2535c1ff859286a70d5411c849f0d9615441a984c328261bd4a2c816d07fa06041ff8f4f1d763cac7a28e9b031a0ec4791820d12023a021ffc00502da53ec38743fd800a1cac4bb94ca83cb07942d943ed8c5e307c5ef8c05291e212442587d3116253e45e48c8d067630f45d898df172d0d4e1a98373180a307c5f9839583f22e5a1b9c64d05d20c5c19381cd17c10d4e2bc854f04725c6c3658373023261ec88e95d3276a104c391871f0de65fac53b8649072a312460f84870a6e53a40cc8352872b0ba4326862f2d110dce1b18c051892307ca5286c317920cc41b3caa902350d8e32682e90c9a0c5c18d8d43065a2aa43a79345176d0d565618ad3039a2b5211cc6cb281608e439286a70e3617245048ac315a62b1ca4781cd10922b5442e96bf31aa2b12194cc0518122f2211cc3290e4a1a9c24286cb0e3608e42e483531892300cb5f8631291a3044424885d31a90d4eb4e88a727260d4cb5f9485291a2fd21a9d48d18090d465fb997f17c90ca639286cb2816193411c82e9062f5a74453928b268664ec37481cd1a6508e618d898d04721dd2174cc1d33ba300a172c64b32790b46d238c4684e709cc160d8ad14a509be5e48c4705c22f7a130cc0108aa303a12fc6dd33fd094e60284551825091e60884551805090635086068477001438a816683f30c8c30541dd8cb6137a090c12112b5019e0a98066839b4d14a51934281771a3c52e4047808e02ea0e5cb1906cd06de34484d0825f18c4282411d8d3e0fb205ec6a314fd019e0fe82e880cb1b2c2d840078cb2309a002cf55000a01cc03a80070f0e0192003c00500e6008400384a7018213ea003c005000e04740398021018202f40334065800a361c032825300aa014c02885831e9a39fc50889971e690476032825300aa014435286b10b02160c6fc89031cf629c45328a670b9a3d6205ec007000a0194007944b06e5019e6c3806504a6015402885810b0623c448588fd11fe17345a0400780ca0014129805500a6014435286b10b06001c6fc80670ad239ec4764067800a001c2bc84a70a665dc427d40078abe019400282530aba001cac8805500a6695c18b40079b0e0194129805500a216042c18a6d151a2a7c5078b40800b3d6c05e81b72c02019c0328013025e0d5c1608007000a0474bc741b7817a04bc033835705821acc08e82cc800b5804002836d0b025d34583412f839a02f40db84a7000e072c09741cd817a019403382c10d66004c3eb81cb836e5dbc0e582c1000e348412041cb800e07e4160860f0d3a4a940db82c104760ca20dbc067017a0b040db800703f106de03286b30b02161c1378012825f695c032800506da1604ba2974d16cd001e05e834f017a0194307869d000e4a9476483c3106669e417280670c421accb97872104760c6452d8f171e2a3a2c0978373039904bec56966f07ce328471a4007817a0194419858134f2019c002836d001e0d54d2b972f16ae001c5b7853915ca2cbc76281cf066e2c12003c0bd00ce01941aa9a79001e20cc2c0972f06a20d8c5ab831b0b9209d40028b5f0c6a50e4457940d0f8e623457281cb025e091c0038f42825f16045ab863500ca309c3018223044e5edc57c8b1f0682077205ec0bd00ce183c34e825f036e4a9205ec12f017a05ac033949304be04bc05e84a700ca564439b834d2e8908ee03392f706a502f6160812f00ce129c12f81f906b25dbc05e8d2104c102f62c095912e5e37546ed8c99065e02f2097c2c100ce01942c085830bda08ec35985810b0e04bc0ef423b80ca1acc16880132e4e3be478f8ed12bd208ec56c42c184be019c0dbc065001e07e2033c0670abe3d6a033c1b700cd04be1fe82cc80cf347c1ca80670e4204bcd2b806535060902097c0650b02160c16085ed025d0e56033872125ee019412f974306533ae4790818d1d31097e2c08065264107e6032974280cf5524033832906a2097cd2b83630f7a00147a18e2703f2001a194c3450581019e390853300cd0b0603285810b0617b4b06406780ca16042c198ad0bda564439b9745058265ccb92406586520194033856f072a0ee603a807303610e861928d5e872b019c0328b4734e201940338105072a0f2c41e439580ca05c403381051052519a033cf55065201942b5806702e61a9434e871d34ba06c2033c06506ae019a194c69d0d4a0ca438f4353930614ea194c34d00c902f60028ec30b163c7a032c065017a173a18bc00506da16042c1974d06a509bebaa82d0848300142c08f211ebe389c4518ed2817b0d2c032c0bd06b20bcc05e80650e320904b3a8328848302f41ac826f048210240328719062d019e38c959107fa019c002836d0b025d345b24329800a0db42c08f1b1dee)) (q (ReplayFast.packedGroup 6 0x48c0c5c58303160c5c5ff418b831605e40e68bec8317033420b8bd88247032c238847312d601645f98c1f180a0e5462140598196157c02c8123031606d41028261176e11745fa4261a6de303c5e786bb11a26822102c0cb0abe10ac1988367308e4474696957f305e13ca0dac18b08a2301431d83d5036a2f24d1088af10420fcc05b8b96836b130c2a8842b050d062e228818b025a121ca958c0133b62e4a096c3e1180d048e091812d19b6140c10d412d825a06d42088c0d141a30620dac62f0c9a4db45fa99dd180d04b62288c1f180a0ca45e484870c764cac0c986c309bd048e17983550e450166065855f08a2154423884730246130c24696db12d6063c17789c704c22ffc208894f12962f640da8737178618ec1ea88af115a1aec196828910421f8c427870705560aa4b5783f30e120ed4102812d016a0162130c261176e2ff460086bf0d9d098631783d505e222bc41083f3016e0982178d4ad2d061aec5e242ef819611c4239812312d612342af96db09861544143cc0512c2311c621827388c230f20c7c00508e611c44bb818f04af0bbc1788994831f0cc42f783592d3e04e44db412381961144139818f17ee306c31d83d50d761cbc457882102460fca0c7c487031e0a1ca958256831f3014623863b07aa1aec39787a3115e05dc41083f30162063c0c9811b06621602139c47308e2114441e872333d617241aa86db0de609cc60f8c19177619341968a6a84e7121c1b9827317fe2f645e18363186d0dce6028bc917be30f41b1c63b18990d562e58331008204e44f24247848e3032186cc4509ce310217ec32718a90a1e39b952b1831032e29980ca84e718bc3269343117a22e442e875f0cf21f84b4e40cb850e09cc06582fd061a2b4c1aa8b2d0b662d421aacad1294e2b0a186c0cb15a60a1c17e80cb0b16560419f8c7e85fb0cf414342ad855a2ce45a98b77090e523442588bf09ce2dca156c2ad04be0c3417e835391724d0a186c73716e654ac5a742fd8ebe4d9c2c3956b09050ab65aa8b7b1676529c5bc4287819605b61aa8ace8197032c0b682738a7e15e20b6c16d0af1091e6058c0f180e13145e7416d82da032c13982fd093a12bc2a09511050e091c24e84af0a82544414386fd055a31045f88c1d182208ac61d4247987631041238c1d182231141eb83f684e705b406582fd0a825444257849d04e60a1e37b865f25d6171cc7e833f2a0109ce28284af093a12c400281810e521d543a986b7050e0c341398a5308522a8a186cbed18320c9c4df42fd867a032a176d687295a2ffa174c17908490b3e6008bef174e306a160cd510b464d0a137c99b061a2e52130cb8512262e4c2308b8e8197032c2bc425385d23102123c2471881056e1298c428197180c0b6826f0196056a0c4c7031a81056e00284b1031231c452987750582031c18d8c6d010e02140ad853d1aa2209413988fb0cde0984123827705da17d4bdb8bb10cc663c20adc55b06e63542065c6fd0aa212c416788110672222c54885a5194a056c06280e70b12024441b83430efe092c065426f82da180c1a984b10b9e294c3ba82c1018e0c6c636808501060bf469c833b036a09bccfc884533dd0d4e395849d095e059c1f6836306a50fb662183ed1891180ec4a816d0962552469642eb86622aa44454167800a14f437a94590436059c50384f6859f0bcc39186cd05e61aa417582ce8bdf0cc44bd45cf86622aa469645cb8662247a2d9c6bb294e2c4c58e995f15c516c6002872913d9160e19785828b4f08a41118b828b4b222cae886388a0b1b2c19e89a32b02060426985048b1718f431d8ade8b0f2cdca478b508b0b13ec6244583864e2e0a2c0cc49180a2f24137884717bd156e60f8c49188e301424386bb0c6e1e8a194cc1f1892121c19445379b1e0c8c657453193863e32282c775192a181227dc32f172d137ea628c1e89072ceca958b2c88c31aecb4388ad109e22bc42e862f28ea2624515947131b6012c0fd8461090505ee197832718f105b60bd8c4102da05ec39b84df166a13ec2bc853f294e2d3a27dc73716ea54ac9b79529268a2d3c5a2848526fe14f4b6d8b6a89bf05b40bd87370d76137c5ff84fb0af214fca628c1889f70c9c272c33d17d9137e0b6817b0e6e2ffc621863b2a564dbc60c8c0d091a14f4b6d8c370e6e1aec9c08c4282f705b40bd8ad315a22b0c1aa85790a7e529c563448b89161d62262c6bb2d0e22b4427864b0ba613144c444d18dbe0b92250c6a10d523354a05448382c2333a209c27711ad095e6008c47122a306a0bdc16d02f615e42a882570a7e14f46228c491806304412384e70c620f548c79273117a22e40af882126ce4d4c1f987770a5d07fe36e81fe84af15e41748541188a300c60e8c11048e0f549d683f71092095c61d42e998921934174417b8c5e15e40b6817b26da07345fa8c010a7a08e6a958bf682f715e40b6817b0a7e14f42098c05047217bcb4388af1042304c9a98b9684730cc411c817706cd05ee317857902da05ec0c58541067a06043ba8c7106365a74453939309061a1c2438c551ac611546b74483b2a2246a222ccd31ad65a14682418b988e3014a538c1e82f718bc2bc816d2e3611142a0833d030205ec6008bf716562fd20bdc62f0af21544241918f24e6496c87a913703160ecc0bd820c8907) (q (ReplayFast.packedGroup 6 0x5c5f297b30a0a2f9c5f0827d2d8a661200bcbed0e7e2fa4316892f125654b4132853f07262f8c2828be70366596c1eb999f00f611e45f08303231e045c1fb836f21ea490c04d8113031a005a282d49b2d52004c5274393b0ce07541c98aae81f34b6c07c80d7088600a4a7f4503867e0cf45ce833d17de195c0f4834b068e0cf41a78bf10e7e2fa4c40886d0eca169c24e44df867e01cc03b8284895f43a416c91da803f15842ae801e8953311c5cb84a9095e0cc419b8bf31892089c45a866d114d12be2578c4709be2e5c254863f09320cec6248bb10d761cc445787c732da310a26fcb97016e12a45f981810a6112be5ef84a9172e0f9c5548bf3044e0a343fb44a9972e1614191849917e5090e31e94c330de090a24ed42d06b1120e028946086530ca437886f50a9111d601f958088c318c4c6a445d8e7e2e32222c28f12d910c602c8572884f0c9c96e8227283a0c1c42596ca884b176436e828f12da139a208c6f50d9612340c5440d881a07cca4a840d084a107c20886f70e4e14d436994f50da25ecc1a4857b333a0dcc520440d884a107c20689a708211096206841100222b445678ac7158a5254b60888d1585103619e8ac1082254b429f833f159e10345644411959a104455f441790ce0f5c439441195721044008833f1576105c3e68ace882f089c39b827711ba1f4418d873f16cd104619e8beb067a2c3c19e8b2315ba004459287cd067e2aea206cabb292a19441148ab9158609dc09743f78afa1764438425f8c5e5bda124c6b5093e0b320bdc17b0a6d07ce12f85350da21d0418d94952952147c28784fd34720cdc0c0824907ee07cc0c0840d0822682c63e891518e510466b38d6d2bd635aa0f9d85d315a325406395e103e510360bc913e87ef060417d913e849300fc5ec82fb17da2e44113928d0ffa1fec3ff87c7109609246cf8da7145e340a124c227174e02dc6e282491a15097e287825f071300fc567425f8a6a1b4439e862b0e825254a54851f0a1e13f4d1c833704be2de45ba8af116d22ca44508b0c84bf0cdc12f83f70ec2103448a8388881b2b8c5818b4b039e1a121fbc73716a22bb459b8b67164a2c2c326857d090e0f54113828b0d8a21d21c4d5eb1661097e12f8b550dc22de2175c0e708460e22156c55d00b1095e12b80590aba0d4429984a7067a13f439682eb055a0fdcaa498951a590fde39684fd07ee0bae60f8ad5188e2f7c60284870d7652b43d188ad02ee213c17587731791095e02c855d06a214cc253825703021cb43a383f78b1a0ab212bc72d0ab654b401f833f04ae2ffc39b8bed17560bec31d87d486a3147c02c430faeaa0b2a053c39b2a66125422386130106029a176c6f513ae0aa2167c89706b1091e3458c6e80b314d402c41c59a6a1dd202cc1c5003e0164065855f067e54b4123825795a62b3455f8acf15a21ee455d4247ab022b4c5678ac1157668ac55e41c5867a016200fc01f0196157c02c833d07ed06266208baf17e230ec622823532922f7200fc01f019601640c485330abe0cfca96999d067a071437c8495272a0efca1441c5848e0f5c0e286bb05da229c9c993ad06a22f945d18bf70d224dd20e2c7370c5e0b3a0c4c01f0196157c02c952d2b020cf40c0818908ee11d441e85910e461b24a4381c483131bc4394999d29ae164c1f6840d061d007e065855f00b20994b5f952d067e0cf40c48235188a007c6e68cd71af2373cca48d44803f08d400f823510a631045ee8baf32922fc20c4c0590196157c19e833f04ca5afc236952d08a2062412b8411084e10fc5f08bcd17fa4f8c5cf441184ae10442138a2b182d104635d8487084e28ac6a387a284af1cdc31784450c5e0f54167418980b2032c2af833d03020cfc132846d2a5a114412b84110d760bb4457882110ba06245fb8bff179a13145fe41898d7618ec95784170162042433b818903451046065846d00b25afc2088c00882f2eacaf38bec88230f5431d80cb00b2157c19e833f08da0994b5f952d0e6e0b3e61c82cf175a2fbc2bf88490452042443b430f868a222a0b6cceb2305043e187835880b314cc0b68533021e0164065855f07ef06048a1823582f22fc2002c00504690aee00282ba80d700140354089800a02220f0c00503c10fb6002886087c3001450543b5800a20521cac00514f90dce00294ca86cf00145a14363800a12a215ec00505790d560028a28865b00143c84329800a2672188c00506210c5e0028430861b001452242f1800a2a02177c0050d8d02a600280a880bf001402f42c1800a26d215ac00515490aae00298c08157001405542a9800a25da12ec00504b90a1e00297c684c3001415a4253800a59c2102c0052ccd029e00280a6836b001497a418f800a18a20c5c0050d6d043e02c80cb0abe15440c5818f021e11441868c031882304445e88b907aa18c4410936707e6466493f935331de2062087c123183a300c6208c11090e043c5ca418f88a211c423981b504a61234a9b818f180631046228bdd127e2f1c31897cb2d8a320a0dac96b183a300c24399db1729062e62480598a660162091c0050e5650ea02cc12300b2032c2af818b1aa20b0445c875f0b065a720c5c63728a9048e02c80cb0abe048c0da818b08a2307c602848733b62e5a0dac4c1043655fc281412380b2032c238847312d6) (ReplayFast.packedGroup 6 0x10cc50343bd86de069c56485532426448c90e84c3077a422cabf83f7a1be132490684330a8d0ef690e81a72cae1e243bf8547083e10ecafa902e865305dc1b7921d09fa069c56483290aa61214c07852d0b92212433f8ace86df487427e81a1034e0ef47e78af306de0664902800f30620ca21ded21b243a069c0cb912318ae0634902800f1a42484c24f83bc87d316e42209640877b55fc86f966f205e48740d38553076e0fa40a384c30a92151c378841f055220bc1f38c94832f069cae9858f024e422c0cb9205001e0ca63658328877712c490543a38f161eb44f843a183765fba1b7cfcf22ca0be457981992f8248121b4c43b10a10c361a4920482b3069c0ac9213020a264a14ccd21243505661a4981d224655fc84581650342069c902886523fe0564441878910260514aef802d0986487427584db241a485402683ad2ab606c49c880df01ee0a6454e838f2fe60e1a14cc41f10b64874c0584eb2621069e90d8369034e437c02884fd053201620d3d21b034e484c2af921c834f0c3490a83b706de40bc0d3921b0aa2016402a920d09925974a02430d861a486a1b7c1a72436013c186805886d34854186c55d24390a662b0921c834f48742b0921a82bf0c34ce240b988665442006c15f1f9e03a40d387af27d2141c90687ab0efe0ef41b0800d09865444bd1841f128100360af8fcf01d2069c3d793e90a0e48343d693e10f561e5414c880500fe0eec1f3800d243e2a3c42680b886131eb43c59620860b03c407480e324263f3cb9d902e81b3037c07880d90876484a0abc15102ae437cabf908a860759bc8174301a426448cc23921a859f0434b1382a1338508a625284970b6107060fe95be831319442e98c53327d04be330937d031e4dec0e0410782f22644418868d0d2a212cc3186090c024b3a07cc1af035a023a06ecbeb02f22b32065c0cb0af5026e29f807a802f03e400b84df06960d1c19f833d069e09d404d81072a5a4b9406e818928b24e7430696d3102204ba0c4d52d04ea060c3f28149074606242c997b300f608a4408803f11ba2eaa0c4c7e5030654b42f082cf0de20044365871f102200fc257830481bb041ca9680f9002e0d2c19f833d01ba51649ce860d2b4a09d40c4812e81bb041ca96809b01f2005c26f8347067e0d3c13a83012f66037403d4301aa5a09d40c187e50bc20b3c008958101bb00fc5d58c371722037462042cfaa5a149c167885f184a2e945c587cd184508a61468c1718722e3c5e086ef05c21afcb55831d21c23c0491087fb0996223a083c7530136005c07c84df06960d1c19f833d069e0da41148107051a151cbd98308820f0a3401f99e90fca041a084d02905b2401a083c03f04ea151cbd980590af61144083984308fa28dcc6393ed02120f7c528867b10fe4ab418081898726062456942298136005c07c828d067e0cf429f836f060608a41c989cf06010e4e1938325157108a65d78c1104520f5c6148c1108b22ebc32e82750fca2e542f086331e826362181c34f067a0d1c3aa830286df09d4acd8c41292a10345ff82fb085a2e421b4c33f03050c26acc8c4081370cfc0c1809a825f0a3418093c1116604bc46e8c39187652645c7412f975a2ebca4c8b7c813703e400b834b068e0cfc19e834f061209941a784df01360cfc1a5801701f20da4332828d068e0cf43948275025e0c0c371818106de2b1c56984870d76650a1b7c39319a104be5d68c270ca208a40978c01292a3114ab28ad086130da413a8bab04520dbc37b8c370cae07a499d87cf159e4ab4184436f84ca1994a458c2504d60dbc5c883a118820c9492343a18e525a940c08acf07270aec08d436f8fca149a1b4c265051a09d400886cb0b2200fc6208b9117560c9446e8c370742215c3608c2e8643004c8a143038e525a9415d818102361032167c737184e00fc42f40f9802e0cfc18180f917b61aec5cd82290f4a2afa08bc25327dd03e626f834b068e0cfc1a782cf17b22f4c07c8351022d0b3e181801706960d1c19f834f06d22f643788275007e560438f87230d721724167832086d30d2ca2c4321a8d20c849a8865119690c0e181801117b90c0e1a383032f662f7204dc2650a82026a181cbd9002e0cfc1818cc11a96194462f840d05d231a2181cbd9067e0d1c00b83030c5a0da45ec833f068e005c181863318d50c0e1818bdd06d31cfc5ea430397b62f645cd85d90afa09d411486510cf2220443f884f10e609f45e8826507ae2f3a00bc33d002e2f2a0d9d459007d026e01f807a802f0d2c19e809b002d045e167857a81372fb4a2c86f1013503e628b803e813700fccf4407b80b215d200bc34f067a0cfc1a3834b002e2fbc5f686bb0c5e01eca39887e80f709d45ce862f00f62fac37b865f2a5a03e4328892f125619e433e85c90bbe1774c7e98c7041e4c64b0e88e5005a2ed44e082e121ca48948b797bb02a210fc3d8407b98c664fa00bc347067e0cf413a80170dee2fac5f88b9d0e7e2fa45f685a70fa1005e19e80170eae18341a396d317e1005e00b807b0eaa55fc19e8729081a06041a3834f19a20aec051407b802e0cf419f957f01362c9c03d80a28137060ca04407b81fe362c6658d8f0fca060c63d8369146e1f343f34017867a2fbc1a7833d067e0d1c2818beb2a5a2e7413a86e317e21cfc5f48bed0ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x33ba084c3350a9612344739389002613f424c833b2d9224640038abb117a21740848b171612184439b4109950a067cb568ade813b0d9c6fa4007802210345b08007002252545978ae50c7e10345b08c2706661cfc58a8b5b16ae02742128b0481b354b41328ce08193045c270956280373094564801b185203245f3832701b22e9465e8bd281b32b2400d8c2901922f9c1938c2517160cfc615864d329e2f4a064c0c9067a30aa064c01b18522b245c5832f184a0324613833b174a04245de898b01b222bc3828bf88213309413b8223003630a4564832f016607240c382430f821a0ccea40d9984a09dc1118ac9065e1b0c4c59873048622bc61081c910ba1b243219559033d0326612801b18522b245c5832f0809006e0088c2700360324199929717f22e2c19d8c2b0dba4a4c5d240c98022309c00d80c91855006e6128ac9067a52545c58be717a60cfc5fc801b174903263338be681670cc41478aa0813b0044c3b8c2681270594033d57f028a0a4c1664047879a020c2178a25119210e40c740158d322872002c8eb0261000e477800320660d140019033000a40747b3903503320d2c000823f11a50016001834d2065000e023800320020144803806700a604244f38153205207f41734003813a019c0298051021240a40fe900702a6015481d80730042015c061809307ce02cc3ce880f0286000c00a876b06e2001481c901d2fee285a059c04700a60144084902903fa401c0a997a4813b011c0298051021240a40fe900700aa40ec02b8f67006e024ccf888df016625ca049c3a9075a40e42559040808f009403b829b01260a6c023406780ea008c033829b2e3e019c14d802500ee0a84049c1d92045019e028900700aa40ec82284c92082130c029902900ea01e4049809d0fe6019c37e85270aba410a04ec055207640fc1d5805300a204244629007208a1324820902903fa054c02b838b275240742b289f908ca280a049c05300a2401c02a903b208a132482084c3205201d42b18d270dfa019c3f8878b105640042539042808f01d40119722801b07f416c875a800b05ac07e81b10a66410a000c00522ca0c3490e81a7000a4594064908b14e63f3c18d804724362a4c07b816b2926064c89184b3093e003490a9213076e40bc06f955b02b2437c0aa80490302621c19d83fd0ea621940f6854b23fe47441c3841f05b20002023c1a7000a4594064908b14e63f3c54980f7205e024c006921502d6524c90983b7006e056486f815515920e5c023921b01b20b0c8ff8387041606ec90f809d0f024f84bf083ba81b300148b281a702d6556c09f40c9800a45940d3800d242a056486f80d9240a04947e7819b1592032414f834d23fd03260958abd0192247c27f8ad0824b03649028039000a45940d3955b001a48540ac90df009203f439c966f23fe0a7c09282d923a20c2c09381ed243e1c8c19d833f128e2a0c13c81910601049e0029165034e1ce48ff80d9240a0a7c07e812b024e0b2455e947f0322448a093c00522ca069c39c91ff02b2437c00680d9240a049416c91d11dfe0b4cb0e932305620cec19f82670e3e2a0c0c8921b22460814bf34125821a26c41fa879681b300141a49164813b024cbdc8985241a092c676400d800a45940d38173243606c407e8fcf094e422c006819b061900360029165069200148b2815921be05cc0d381b101fa3f3c07b902f2926484c00691ff240a23845118ace801b00141a69164800b00348918005242a0274b1790de813b001490a921b094e422c06c8fcf01d20274088c30913e10366b37921b205e00348918005242a068477f984724264874ae98127024a04441ac815701b21c4438b818a82af069c20f983f10b50446006831081b3003489198472426001490a81a7243a128c90583b12f62437c253908b01c6281426184d7120e483204ec00d2246001490a921b094e0be40cb921c801b027407480e30019027690d8005242a129c4dc908a801b0c0c7e74005801a001490e830506de08ec568400d86de069c006921b308e0ef2006c00d01b24f5a006c00d0222484a006cfcf013a422c00280d906de48742a9829d2416539400690de8223487404e908b06de0444a7289ad21bd04460d384c334820fda04ec0d906de068404e91230b1e21bc1cb409da4360dbc0d38ac9243a0c1406c920506de055c2a992130222348404e8fce822300141b78ad101b20684020409d82ee06840d287ad27c25df4426835915122854b32873f102100160d386fd01b248141b7921d159213fc563809d211626b486f83051372448c0c094e5000a47fc14f8abc813b0dbc563848d034e2b2490d8553242648740ab957f0966437c08885770f2a1eac9898fcf013a0692088d21b034e448cc23892103023f3c81785b115aa152c2d19531083e0f54b0740d986de069c19482991f9e03a406c8ac92afe2b4427f90df022215dc188d549224504460ab8aa681b3422c194831b06de48740d38ac915a213fc563848d135a437c27680d90926595c088912303020c44368852d19362b4a06cc2991f9e03a41b781572fc90276071902f013a03621ded2130aa62b22194c32905330dbc0d38ac90aa60a6490943299f9e03a4194823b834e0dbc564921b0aa6484c90e84fd1dfe1b2c1de8ac704361bd4a2c848d04760ffc25e84f70802) (ReplayFast.packedGroup 6 0x6342a18ac7081a2b4c31d8541003617246e182d395a206461c49580831b10345698ac5067e2aec3e48ab883131234365945907fe239a06cd52d159a036456381890de21b2c976819127362b120c4cacf081a2b4c56886bb01b22b1ca968acd007e174c93f9287278613fc00d8189272e2a620c4cac7159a2b14b20939a81b354b4566840d15a60994a5780d9158a2b3c55d801b0c5e116455f851903122b4206ccacf04ca1be4246952d159a103456993950a1e55fcc7b8cc701b20e1456886d909a22af4433875f2d05000e001818c855b000c156407b800601ea065c003019503e600180f8854b000c218401f8006007a04dc00301350a7e00182ec84af000c12b40598006016214ec00306a10a06001845684f3000c389426980060f1a126c0030bcd08fe0018ce88477000c189422b80060bd2112c0031641084e0018cbe80c7000c03141eb800620020dcc003132905f6001890480bf000c02f411d800604720a1c00313dd045600189e88187000c2ce40bb80062792047c00313c501e600189e080ef000c9d7407580062772039c003050101ae00189d480ab000c4e840538006272a028c00309f1013e001930c8067000c01940258006023a011c003107900860108bdd067a09945e58bd1081a52545e681f917010086396802317a2150c01040238e5a00840118bdb0d7618bc39788b10ec6229c9c988ad109e20d4370841f0a82006c11b84ff19864eac88485d30bba155c384811507b2235405d4023867e2e6c317833d04ca2f2c01f96852b022eca010cbdd124a249c332952d17ae0084a588bda80431aec317872f115a213c457885d10d615fc32585d3131251d436f947131b600240ab867702c20f44c2f88770f7609340dc81ea8013192c2e982e52dca19da001c04f00aa09a400184471272000c134829c8007002400185490012006caa189490042009449c4021919a0024134802100aa013c47196d30022003a010c0090036008caa18949004a24e43328020804b000c49e895104d201541124023800600242a44021804200240018269042614ea010c0030012254449e8269083200fc11f4009800609a4466807500e601dc03c800912a2230c49e97d32a8608ec4a48939045624c41a082788013000c1348055009e254449e864d0dce002449c874933ba22f449a940d347614ccc5587bf272e0db44a489452d1a1b04362895f347e248a004c0030e8e107c2a7400380aa008c01080510006254400484f3053e05fc0a140098a1e000e46c8269119a01540118021004a013c001800f054a120c00497d514ad000e26183b900a601ac13488cd004600844af801b02fa24c400183270eea129ca34406b80a601ac36c807500e6008c03b80790e560a3c061980d091a0b044a8895f12ae2524be9862f27e1030e1dc88cd00ea01cc03b807934f634b2035c269119a01540118021004a013c03582a51195014e1dc88cd00e60154029802100ee01e436896d329361cfc30680c3083a244416982e7151629444a842e78da209a402780552da6238c3a080750046014409d849f094e0a3c160854b09e50b4e01088cd00e61b44a4d80c30772046c03a807300ee01e44c342b1894e1d0214fc95f0c5e01d4039807700f214fc29e97d326da24e20e2c1c513e509a6a25826900ea01cc0d8826900aa01442b3856f0ada13cc14f4269919a01d4039802300420ac409d826885630b4c19b82b11262245c4af82c911990b4e46680730042030408d42c982f2109a158c33d00ea01cc03b807912a25f4c326833b123a24a4374874b11721d7c1428951119a01cc01082b10662030420989168563254446689230562262c4af42b180ea01dc008833327050a8608b8548853f08fc49e429d80aa013cbea4299a322341c85342799252252449e89390f422472134c0c114a5099e93f8ce524d9090e9658748847f01540288a20801b054c006423b8a821352001c04f00060154028926b21f649dc89f9197084657fa109c055009e231c2a342058c9e66220eed63f2a9e12e427886d5199905a637685b481a767bc6204019ab620f3c9be82130df61984c72848d32f605a40478019088e034c4aa4019891a65ec0b495b10a264df410980192b5e243c36a80c8825f1ab434f95b126fa1984c68895307b6190c227818f04d204ba0e3d99b0e65069e193999b2d1d06963778cc2832f190cc4e41918782590438d418d8ac20ab20c3c849117a1f64295416789e6338c24693332a0d0566abf82f109e9050e3688117296e050a0abc207041619e20a1c11729a6049c29a86d30a6a3254bd983490589049e08b9a39022e1b44a5b8117024e14d436881f32a0e12343938166824f045c29f8a82822f004408b85390212049c00781430a8611e40e391372486348c0c695e1231d050e0088013003635446ab80110b4632e42544127803600442068acf15862b4456a8a9b07aa139c32688bd10ba0fbcb5685d91595049618e8ad51582077455d4117ad4a045c0848011001e2a0a08bd6a50da21be4a4a94f5022e144c007840c822f553cabf811682130cf40928295051e042429c854b0022126419d94ab00265b240038acf33f22a1445e885d2d5a2cdc5888b01003a2cc2092c6d10666572a084c6d102120ccc3a24109866a1b4439386a9052a0ccc94b85c1021255fc1da8117891a)) (q (ReplayFast.packedGroup 6 0x19a4c2183590672043c092838703463fe467b919921fe00d48a140d187b61ca433283e081930e0495a86430daa5c34c7f80c9027e4fb49cb82c70586034407f80fd05860b1c1ac40d1acde69ec2f4939106b10326041813918c20302062c6430daa0e04b8693ed07b6106c9d8810101820f34d3d80290bea1494c758139097102be37c9394814b12340ee40a3af525954264849a813b5b84a614077b1365b9c03a4073a69e074202acb2515da2f145b38227323a1ff4b554045857610e4256402b85e6147ccf58c8d0a66247c391969f002a04e4d2d821900ed00762b68058801b124414b818a800f0074008849934721934003807329560ccc94b800d184e00ac316804508be3002022c64d008a368412d8daf2cfe1f0a022c64d07aa4da40c38dcb10ba67d2015cdc733ba36a2006c011093268e4326807329560ccc27388bd117222fc410885d26ce1d8c01583df0cee24342ec800c80570ccc0089a39000e0cf42a494ab00e617b494b82ff250d001e03980110932271ca558333252e68e400e864d000e1d2445e885d14a2309cb568d3d1b5e1d4419d8cd2800f004424c9a39003a193403989c72956001c3a488bd10d600ac6e98d49327e0cec66c402b802212644e3864d0e9222fc3b188b926ce22f442e882106664a5c00696ad1a6e36943a889a4801b4a5c12d85d30ab22d8a003c01d0c5a176435e8011093268e4326800700e6271c26194ab0bda1b4419995eb0e9223e4cf68161117a22e41b6803d076621749b3940b0cee09ec0ab957f01e6621c19d81f5001a1114015400d898604248a090fd23de044c006402b876605dc08c99c509124a5440c817f1c1a26a4052855312e9007603980110932271c00e8c370676004439b84990ca62f643a588bd10d662045d5401da95630ba003c7270da2032400384d906661aa426e8511091a0ac43688333003a1d1418c84a30c4e0dac11d401da9560ccc00e988700890076a55801100e617b41999297310e077cc4a911d0706471c931928724a2228c7fc40078e4e1b4427e8073002212644e3848d06664a5cd1c833d03160aa414a8297003a267c2a58013024e01549da8007159e19349a18243117a114422f87d310d62174c2a8af502922cca00ec7270da2123415484d702b21c9c368848d03160c541999297005662b4051801c80570ccc94b94ab199a1234368872703160c5426b8297052a0aa4064801100e617b4d1c802b047e11e451f80c50b2a1f2c431873715d6327c66e402b86664a5c24686d10e4e062c18a84d7052e0a542889a3900560e7c02a809d104e02bc0688df71116007204ec6d1334d01ce19986d10296067c039821d041e076a039d4ab0296067c39386d1091a1bec0c5829708560ccc94b9a3900220cf40398145096e502c250809d0736152a0a2c6fb199a075427b8183028901ce39386d10296123437d818b052a52ac0cf83330022144428a95af00e607b40edd9a72af9067e39386d10296123437d818b052e0a542158333295668e400896d30c1a067c1ac833b062a551caad939129fe5b2408481ed0bee0e64110419f8df6123439d821f29a255f42e182110732224463a414b866652ac94b9a390932004419e8671310e067c147833b2b9a2aa402281770a9208bc0ed82c30f962e343d4847f02961d2c5fb8c91103e323a0edc2cb06b2556c0ed422f851e0d2c187419f8676067a0eacccd26be545a0cfc333252e52acc439a392da6183430a81d5312a0cf4309801105ca067c3538549045e0b9c56d964b15c26692173d297135e1dbc00382f710bd0b96a558333310e68e4b69860d0c2a075400899c5223a1f6caad939118ea07b42fb86a70b89075619992973472004403c833b06321aa414b94ff199a067c3ed970f0edd067ea7f81d50b8a087c1e187e906b1052e008800715be2bb4cc18aea808b0a3c19982cd32b201120a4c1491902637c69e41498ba664fc0cf8c66825f5c6cab1814b029226cc25d84b9005e022caa841178302045a053c65f0e521bec2a1839b0032255424a812f014d0b4e5da835f17650a96277939484ef14f427842578a2e0a9212ac0fb062d063612b857a80330e6c00c4125803a2b4c06c8ad5031a229c945812515720074569818d114e4b4455f957306762b0210dc8a703234a2c3f7412595764e1c55f401d9572064455e801d15820a2c06c821b0249007606c8ad503222af400894ab15a22b2c55f801d159d086e19d80d900222a0a0c8cab9347e1b6406c8ad5003600445678ad10c9a18cc36e8abf15060cec55d938704ee088c45e968b098e1f1c3e9885d1596172412a8205330a19042d0960f324d063606c8ad5159e0634b4e968726921a1c3418acb2a4a4fb443e8ab90b920c940cf9a051581063656780d915aa5a44561417d8a3e1bcc3f6817d33d5062637a81890435036606c818d0a862b1c2068ad305a6064449d8ac283230b9455e80d9031a150c2a0840d05ce17240c88c2c85cb03640c68543158e2afc377840d15a61b0c1448cc325662ae2169c40d15a60b4c55e832b15710b4e06c818d0a862b1c2a0801b081a2b4c1728ac305ce172416986bb0bf50b9e06c818d0a862b1c2a0801b081a2b4c9f68acf159600fc9a49581115a2b44427827c85cb03640c68543158e1034569948f109622c4172956b15a21bc44b142e581b2) (q (ReplayFast.packedGroup 6 0x490c018909d22f603c44dc913301d203be81a808303020d042a440e9809a43a4018909d22f603c4125810d029e012407481310f1e1e2c3ee87ad0356098c136800123b607eccd5846304fd03a6018966f012d028e01c97892752004c3c797f4810701348748031213a04340a784c309ae0504920879b07560baa03fc07f1ce645ea03fc07f226649346908fe1012a01348748031213a04340a781310dfe1e241f3877f010502568998031213a025445b407f9ce601fc261804d21d200c484e810d029e05043ca87ab22f6028cd228fe08147611c92640838796271423c87791fc2107c041407f806203a403f80ef01464942077c3cb002258e2074ce730389028e02690e900624274086814f22f603d4042407fa4a23a148bd807f2499021e02690e90062044484e4085874604c203fc031213a611c29d8fe107ce11ac42c403181d200c4921810501dd00c603f80a3226603cc06f80e90206000407b903501fa3f8401b8aef248e0edc08e841f010e108c920839d006202140938f692cda092c0f691da824f03a407980fd1fc201fc051913301be040c00080f7206a00dc5779247076e047420f84232482544491e83eb010e0e741ad87831016020208ec04d21d2044cafa87830f32616cbd4820903f64904085d25302134c2c8ed40f381d203be926890924a1028e92680e900fe5bd4928407f81d203bc577807f338a1b64a83893701d205ac03f80ef15de671436c95070146605424681b101ee49440c0815f067a001c274854b0a76238cc7f40a38ada524a03fd25101d203cc89980a32482493427484e3009a43a408980ef247a2bbc92383b3098603a40b58f2307da1b6415e807f036a46fc3cd82b7244a589c06f8a92814744cc077923d06ba0134874811315de491c1d98155098603a403f940501461e5c3cd879f1012205c420808106ea206c28583e70b9a107c229925324860414ca240f38ac24932074c0e915de491a077c4b1249903a627e80e901de042400d40e981d2046c09240e9a49a129c0799469096248f49238fe101de494449090350216151c07481248217013487484333032042a074d17b01e60134928924d124240d408c84a728d212c491e92470966127c7f080e9006e03bc87480491e46130c085811d248206d43a6922528b2004c14d828f08f2251cc618185080e494c21a80aa823b491c02690e9070a01c4ac388a5079a1bd42f6819708f1042e20f84332fae1db492040f3803603be92882ad249902e605c923c818b03c4062924281a303a40688fe081d716ac8ed40c581d2038c0628fe1206a11b4ae840c59e4603bc07480e3240a3f8481a95d12ed20fec205825c809b013492840bb99be44ca04acd2119bd013e2b5924c809b21a4079804d009e3f84075834f240901360268fe1009f03cc08e924c809b0514912924702c20524093913301e60594026924109d6013cc05971b005e042c84e96132486011c1f5923d018a0324bc4404d828a48949238161075a00dc026809527521e3c0a491332c2a55fc84e4095829244cc04a8127028a48940798165040e082c064920524a6043c05d9242829360740794145869a03ca093c0f32afe427489988b719be047607e898e821f1df491e40c9a44a080c06491be81e703cc0924109a8d2348492640f581e203a407192431fc25cec81a40f3aafe1dd408f8d2c809f0edc0279613248501c60aa84c9247a494c1d78037009203cc90281090e16142440388031026126c40d85a90b56175c20f91db01ea01c2084c04924a648f4264815501e6481427e83af006e042440988370a16645c2ed875d01d20d5c8bd410981e648141d780370936206c2d485ab0b9a174420f91db2b7e03d6bca80e1206903ce1d7803701d608243b4875d2b7e2024409870b0b9a126a068c0f101c6493492197792069033e02998ec819348940fe820b23b6074c92940c5809a015cbcb924081075f5c81a40658b2e689a027c3ad076649041b0923c808f17ccb0a4035a7da00d436a8381008e1ab425e83cf0e521864321970d272e0f6c2fa979f0a4a01dc01298ff01ea15242254047808e013c045808327da190c36a83812e1a17d411580350a4a0192023c04f0106022c01a80c50c861b541c0970d272e4fb495a81bd189600a42fa80c10a4a63fc6898047024a61ec08e81be809f00d432186d507025c349cb93ed256a01dcc7f966f009e0dec62580d100520304214979f2fd61524223404f8702190c9f686d52e1a01dcc7f966f006a4e5c95a83db03ae013c06483c30b36111c22486650a9103261c0864327da1b54b86807731fe00d401280bf04d21c640cb4077879a11bc012404f8c861b541c0970d272e63fc027939112fd013e1c0864331fe59bc95a81d7053600d406286d52e1a4e5c9f683db009e021c1d383cf078617aca9c85e902ba344c223985500ee0a8c1248a69001e2aec00083871466188a027c3810c8663fc95a81d7006a1b54b8693ed004a69f405f826900a2065c38682ef06b100d606284a70a72190c36a83812e1a4fb495a83e701920f342378409009e00940a6813902c605ac6259711006a1cac73783392cb6204478c8ea71e0a3b6c7898e8d1c2a07f41d980ce806b4ad49f683cd0c861b541c0970d08de009409c9711037a0dec0b58163009e10242538539272e0f6c1f080470b3e) (ReplayFast.packedGroup 6 0x2a4058818106661752057c333030102a61f38403232d028e369813b005e12441f24097867201c204ac8a727265ce2048c53f022d01960328a18811b1afc3da40878dda0792042c0030a75020e1ee96a0801b1cac006401980325b6a00ec56900390206193896e80bf014c02f407f8a461494012407190220012037c2b3172901b65c68323065e3612032c065064e0c8c655406598ee0cbc6c5404d8a660e04a5c86432e1a050a024c53f015d00c6b3780308073143c0b34031a27e0b141bc834d06922964026806501ee05ac1a480492afe0d3c549834d2bb6646c19d833f04e2009c054813b05361b6436980310aca01b2018c03102a600e4036cff30326492201cc0390c5618dc2a885670a9e130ca2c950700de586c4b8806d110a2a1c5ca406d907e01b2037cae9195a3582026c34d06f20d2452c957f006201bc038803900fe110c02683ad099203dc5498551041901fe07b837902d60d2401c80492afe00c41a68a59152615c40dc8437087a13cc02682550992185418c807f04320b2cb528767249101fe01c872315d21c0c09e407181ee05ac1a4804900de0ad434c8741152615bc2b280652afe00c41a7834d0a3a03e40388219059604ec01380d70676134c9244071995a27ac5ec406f81ee0d24024957f00620d3c54986a10d521ad41ca882329160aa415e83430c6e035403784ab0aca15bcc0888870f96091a037c0c30d42154401c92c9009a0eb4264820c80cb03dc0b58a9304da576c06b8029004e04ec03286a9051e522c1a14065869268a2026d23f03263f92024ce1f03263c72023c1791705011637a945680733fb40c9924480633e0c0c990e6800b001401880d122f500c60028f23006240d407380e101ca490c7f0920524a2159c022924c806359bc0028fe101da490c928843b0ace4e444284005809e491c0378005248649441db8551009a43a4018909d021a053c02480470986132427f9241007204c4099829b002601c4912872300ca020c1f1407180de013c002834d28d10196027803105ba07f4a1b8241112a476a01cc04f248e01348748047099249042618005248649441db8031213a053c01c80491e461e3c9d48071244a0b3c0fe8207041646fc8ed920524a606ec2df8ced07d201946278259031d01c602690e9009200c484e8039029e013c923800524860edc3c793a9008e132492084c300de51a41ab8001041207ec0854047809e491c0378005248649441db94690aa201348748031213a04340a78049010e011c3c487930f2a21044f3850b05c65772023c04d21d20124018909d029e0434027924700de15440029243076e49440439469026204cc14d80130dfa142c41b879513ce0b7caee4005a4a201348748031213a04340a7800522f60714042400580de154400289db24810016023806f0aa2013c923804d21d200c484e810d029e01241d684c924a2021c03f810500e248f4002808107ce113411e8809053620e400986fd0a150206082939108f500160279247009a43a426483ad00624274086814f27fa598400283e70bb66514929407f8062427402690e9038a26b2023c047009a013c92390e900fe4904264841f206a00c484e8081120d021e01c95bf0dfa028a040c04f248e0eb4920807f88664942023c04724a101c61e28086808f01bc2a8804f248e011c1d383b706d2490a023c06f009e01fc9208071248651a402389cd2e05011e07b804f248e013487484c9006242740a78039009244cc048841f2cde3f840238095011a0f24040925301ae00a404b875d102607b4075838e812f025c0644095808e00c484e804d21d2021c460409181ee01348748031213a646caed960701223f8466f810f01020df4043c1f7019205c40124081849601348748031213a053c01c80490792494c3c68263240901c60279247009a43a42a8843b2c0e0da47f083c5079a01c203fc06f0062427402690e900fe02044d64047809a43a4018909d029e48f41f58046810301fc2218551009e491c02690e900624274086814f09865e5c91e81310f1e1dec4068081248651a4bfc991b1fc20244bf0408181f60efcbfd847b06b60f9c040407f809e01fca348031213a5fe446780ba80ff615c04a406f806201bc928807f0036000c45b98150ba901fe01889f3055a006a037c06f009a43a401889ad213901be0279247009a43a4018909d021a053c02484c324a2132492081310f1e01bcbda97930172490a037c04d21d200c484e810d029e04c43c98841009e491c264924100de143403f917b010e346204bc20906ae4812043c2e3244a0d5c043407f809a43a4018909d021a5e62027c04d21d200c484e810d00fe1544027917b018a5e6403f804f006227cc0019250810f00040fd82090402476c92983a1237d013e027807f80fe4942041c2d9021101fe03f9243009a43a4018909d021a053c01c804901d203bc04181732e0638bc81a80e7249a16640c0987b2ab6040c00380010a76128c1f3923d076207b48ed81fb0fbe1da4051884d30460dda041c07f248603bc0188087012e27ccb379035010606041148548810f01fc921917b01e2021a077c07f248600c484e913301de45ec07889b881df44cc018909d02e604947178cde81d304940748031213a03bc89988b719be03f453c40ef81d205cc03f9243036203dc07740e980fe)))) (q (q (ReplayFast.packedGroup 6 0x2f8c14680e102050556037812482a309041e78ab2809314fc287804900f5053e9b3875f271e5212021d329008500ce019813704490536379824d0e39029e42e886b0cca0cfc2a180a717d6002636f800882970d1c0004149a6ce1d7c99a414785fa04920a2c145182e01f4603414599162f3c2628c0a8283015439b413d81a6000204dc049013504ee0938124826713fc02a826a806f00dc0924131834e0492037c58300dd03169a496871b89001e00380c4812f001c04b4127800e09ba091c0073501047e003823480db001c036406f800e01ba069c00701a5007e003801e823b001c0bd4117800e2042088c007107501960038064821f001c49f4085800e0212086c0073405042e0038d248213001c4ae4107800e2562082c0071839040e0038c1081fb001c5d740fb800e2f7207cc007188903de0038c4881eb001c5f840f3800e30ea078c007188103be003833881d3001c5e340e7800e300a071c0071729024e0038c3280e3001c29d4049800e012419e8349069a024c0384059800e08b202bc007081d00de01b833d00624a0c00e92790302450c17d845502f214cc5f04037806200dc0c091430c6e001c0bc823526de4db45f08635297603c201bc031006e4a0c00e80e3000e00c493c928309861544287853324fe01641db80e7188a016c45c9367103205dc02b40e7a6de690c5ff40e3800e00c4941801d24f2107c26185511892038c0bb850f0a6649fc02c83b700af083487f957f1a2100de0918031800e14f400f8551006203a42b385652a9200dc08f957f0ba900deaa480e93036015cc3d818121f649f4821927702aa039cc0a84c30baa3fdcce2803708560d3c667800103ee07ec0f891ec81d30394aa4800481cb0c6c4ff89f681c7304c1eb852f01bb212c45880cbabca2e5a018c0070196007c87d80dd000e130c00f80cb21f644fc0898031208615448cb80e32e9605440d440dda27e044c26185510ace159493b927d076e5012065c007003e03a4abf80ca81b35a1c457885d105a18bc22c96ef113e639a023c63d044e4b7c32585292b4d00ee36a8046800f00ec00340d58a8a04d205bc0f319a102be21c80aa808f4ad41bd80ae807700ec29a81f30af60d24bd9403b8da252dc00e94a903e600ec06a84ba80770074d1f8cf10076159c02340a5b3d21c8cb68801481470cec5d8405580aa311409280a3188e2f6c9c588b90ebe57945c940a381b2015462280a3178a262c4539393067a03646228bc50d8602045f740a381b201546228b93065e579400288a725a20cc46228b93065e2fbc09e8227251a2f6a021c7330e6a1a1c34485fd00860c1a01fc50f007d0246abf80a5025d011e0929a3903020b1201dc1f30a6a15c42ba816b0145004e10a8420802305d438c8680800f00440038055008e52546aa4011824a01540038091008e0b4c01d82e10022004c02383e70e8e004441280b7246e28047fc403b80aa011c003809105a61b743a380111796049401d88248123001c04880470153041c0924091866e4a5c02380550dba02446b283d5028e54c2048c337252e0494023805501220bec0ff8d6881230cdc94b8125008e0154273881f17c1011e09280e501de02440238ddd0122011c24c8d810152039464e82e903f2192c3278dc11bb200646dc40a9808e039424c80dd000602a206ec181054102460488047172d024607280a9008e126405b809108be18dc0c091371a423e52048cc43008f126402395a50c1a024431580f5081a006c072805501ba2e440f78b8881bb02dc1ea80dd0a5e212441083f308be2f645f682a71831037617d817903de2f92023c01101ea103424c805500260604a96833f008e0c8417d817901ba2e743e68bca808f011c8a140f581ca1034077c5350151039624c80e501ee52542068be101de03d45fd831b00aa0044a5480132a5a0cfc5e68bb717fa17c45cf40f58e7e340418f800481df0cdccca96a908ba359c077840c81cb1264072949517c1039624c80f7292a103402a86bd0afa03e4ad2860d347e02445fb801b01ea0a340bc848701c903d607a8d3a81f32edc02a8bcd0bfe2e1207bd495180903d6b9c94d904f903ce445840915210396377887922110156a4a8125000e004402a80f300260392079c01100aa309c07a95a50e6e183431580f301ee0c8c07c8107196103e607a801101e6015461387372b4a183431580f70646117c0488c93090e4cac0cc884281ef117c63c80b707aa638440e88212726061ca478d911aee0246048939c81eb00446004055802268e4d1f853503e652a45e28055015203d40c0813d1ad636a449981cf02564454531848e80ab004439b94a9347e68e42068b3716f219341ea805481eb00440548c8081e70cdc0024077818601dca5c40f182f22fa2077c323000903b642f801a81d706648cc40638c4e08cc118806281d355fc63240e5830204f48a140e1aaca049206bd0f923d60b6491940d586ca12e2068c34f30960d1c69640cb869222da064c0590af5031628f80ca81874fb41c086432972106c1e69646815f5c4405740bb8dce17e205cd3b9006900662468018815f171cc3f85c481530f9c36980a9034202e405481a1015e0b12051c6d10da61c9c1b980a3078a0052057c0af2d4902e6c4a8cf118c902a605480b9016e44fc023c007008d02e68cb86d3338a) (q (ReplayFast.packedGroup 6 0x4ad40eb93ed04320e04321803d0aaa12e4356849100a20f3c02994b908360404050807f004a29842909301144900f695a81d727da086436a81370272014c0268076804f00341c093ed00ca009c95a802f858e0012013c6db0b9203c426684fd0e1a2d3439b400da56a075c00f93ed0702190c3958027277202e4b20800d0de21c34afd805300c6063c19d866a801b0cc495a81d7004e4ee400f93ed0172590436a800d03d60e0402982a90c8601e404f841b019e14cc0928249093e09e42a38134804f1cac00f93ed0c8600f42f280270b76461c2dc82a9011e063a013c01f27da0e0436a8331009600bc013800d026e57ec1128e2b0a660042025c643256a0e049f6801f03ae00f4198828f0e56014c03181eb00ea063c18c865f0b6e027c154841b019e153c24f8125049209e44d7403d851e4ad40eb93ed04320e042fa8a61079a0f0cafd80cf00c607ac04f9a18803f4ad49f682190702190c36a801f0e5600f414781d70856104401a85f514c21ecc2cd83cd2bf6018c0f582c7019e027c18c403d803e1cac24693ed07021b5401e86f52f3e4ee414383ff0a3500f600f848d256a4fb410c83810daa00f425e804b0df622642fa404b8702123436a803d097a13bc39593ed299a00340c5958701160a540cb85b900bd00f6395848d256a4fb410c86d514c21beca89818a803f025c2468381256a007c01e86f5057a5e7a01ec04b256a4fb410c83810daa17d42cd82c70079012e00f92b5091a1bec177803d80ca001200fd4bb0702190c0928065003e26ec002800f1eb9007ea5d801f024a1a8c24693ed256a190c36a92e7007a00143d98a61001e13c201ec4c3256a4fb410c83810dfa144cbcf837f02720b0c16380251e0a3c4c78c8edb01be00f40b083b30096070200fc4c307020f9c01a839b0b523cdc1c68f2a8033150c00c401781020492009c12500260d1c1a7801f02361dd4002808501fe005c1a382752a72031c95a806d06760c64142828f16b1004e1a3834f003e046c0098004810b0d1c1a7801f02361dd4002834b024e0214009c013067601ba042c6cb02720b2cb4f824102a2084a036c12300ca0474b45806c803f02141a38005069e024c00f80e4812702141a7807b15ce0342042c347069e34bc00b8347069e02142a4800501ca129c076984701d63fe2042c181069e0d2c1a3801708d2163c049800513ee129c08c872b2afe0214a2d84f31ff20504984819929910216042817f0a96101c0574093800a27dc253811903021cac18a80ed015a021425884b30a9656340da8448812303bc002407382d64d2cbf58aa1005e5c3a034c88b0249019e39185bc80b702e42a24059807203da02bc0e12d822faa024c0f70cb603f401c80f701f6010402c80e3044603e436e80f101a64d0c3198001098e22f445d834f0306177c2ee87c70fa62174427887b0cfa078c228804901d20cc4147834b000a03ec083810900ce25a41658c87039255b40cc824480930b843b984fd0192006c1a58998808300e407b804900d2006c020829b00b6038c078864d0c66013c08b833b01f603f406986e92716088c00084c7117a0d2c1a785c90fa6217424e820503c6015c62880e080b701040248513020a038c01c80f701e264ec0a588b901a64ab419d805a808301cc02080d30295010609280e900e60bcc024804f0122010403780b30bde085421084a713f50246039834f027901ce01c80f7049602a408640698a3e012607d803901ee012407980690e461724a2c810526fe22f443593bb021a0a3404c812480d30bcc074828905ba00e407b804901e61b940789343117622e43f592ad05b6015c19d80e300b75aac07a40498de65354ac580e9007203dc2e485e301e2024c07d86e9268622f4a0695ad01c500e619f833d01ea03ec07e812500724cbc3ff884b32c65ce40708265020900e619e811e806f012401b80f117fe4dbc6214037809200dc01c86d900b500e602480370c5e193c20f850f0aa2130c034815b180a00e400e812524e6032c457882110ba5abc95799b90cee19f41b680b50b9209d4104940b146255fc4fe40698092690c01b405b8d721b2c36a814100b6053c9b7806917f5016e6028c3500e652b201bc0e7006e016a01cc50f2a9e0494018957f007100de03580e101ce115401b406ba8b2143c24686f504ee0e4429e84c1012201ac12b4037806e0384287853d098249e4048c46d003a024202dc14101ee016c45e885d105a143c246824f08c20e1408786fb09e200c4092412d8a6605f2081da4301c1037660f810301ba18bc070812d186a05649dc8b2b028105660708c1f0a9e1b542998c3d074a49a2096c6c104bd03760708159025a049406e93ac82b304b4cec80e0829f4dbc5db412d825a307a081c0e10a9a040c0829a43183d040e070810302b2006c07084590d825b74317815d290230d40a793ed10fe33120aec62f029e22e20acc0e104be040ecec80f681c30384606815902065a1c453928b18264e2c5e74157980e05640ab8103067a5be46094159981a055c39581030d76303c3618bb9051e10446038b87024a0cbc1f8833d1825055e5f18103179e055c60988550249055e5f18103067e2e840ab892d1771055e19f8ba1179e040c0ab81590d76303c1799581036630320accbe3038e040a0abcbe30726040a070cbcf067a) (ReplayFast.packedGroup 6 0x3400d801f026629bc19e800d00aa1aec456884f08b6174c5f5828d1985007e02a833d001a1aec3178be5182e0a3409283272d1e22bc45680471711006600b800d0026015435d96870012006c19f8125114e4e4c19e801917965ce45e84019867a0034317801f00322f9200fc0550dc622b44278835001a1aec09981b7198500660d38ba28013005c19e800d0026015435d9687115a229c427939300125214070833f0042006462d800d0c5e2ea40988bea8013005c37c800d0026015435d86d90036121416082910012197c19f801929fe03841c287b680131b6400b84850582003400980550d765a1c457801b003e0024010401f801a1aec070833f00fa03645d4400990ba21ac19e8055001a18bc3328543067e0454053800902622ea200bc00d0026015435d801b0c5e003c5ef896512c2168c53788af115a21ac42e884f002e130c00f8c3d05a201744c4807d31b651d426880870cee079c0b082d50a02119497195a709161da200fc013001e2f7c00685a3002e015453786bb0c5e1bec00f9593090a0aa40a38bf2803f004c0078bdf0b46005c146842b17e5005e02a801b001a29bc456884f106a1aec0078c1f0266121c6618e3d05ae133a009d6ff08ea003c0098bf3183e003409280950195004e00796ff08ea2f7c19d80b32c3a608c198812108ea003c19d8bb1183e0bcc00686d90a92035c09c8249094e04941fe80cb0de622bc61e886b03d205a486d84c923cd003e0078a4d0019003e0aa800f0676005c059961d304655fc147800d05e61bf418d874700160334d21817701c2599418c801304661fbc14f88b90a921d7c9a4801f23d643e490b923301ae07ec0a981132fb1007e0068071024a02e4128401780160046006898100a9003e006800f024a086caba400f82762ecc374800b0c9a00343fc8b7e801b003c020800c801f00e419d804901f900360888058801703c400681491172002c00787ef1885003e27280f10e66229c9c98016801b002c00688a70322310c078833d07262fb2006d57b01e1002e00680f10d761b0c3608737178630bc28982f3001656045cc8bff188612fc61b400d9832003c0928bed01e20bec193800c801f03c460c8125067a310c9ae80ba801b010cb9c400b801e002c00f92b527da08641c0800d0a6638ac25c851f0a4229840a181ca801b00449f6800d003e172460c815708ce30da008d3ed001a007c00586d506f661fc95a821903b200b464b800f0702190c1f380f10b5226ec01387370a8a3d749369263071a004430d85b70186062c092849704ce61ecb79858c80230f9c1c080270a8a4fb436a837b30fe49b42d49263071a1b8485892b5043206f42e4803b017a13347fc84fd024a066c5a6400d87b6002c95a93ed043200d4330800c801f003c05c800f27da4ad410c80250bea19841ed800b001b03c40f0872b001a0242007c01f001e002c95a93ed04320e0436a83e706f661fc00880250bea16a4013854524da498c1c6971b1952099a013c6f70cbe00ea012d2b527da0864005889880234ad49f682190016003c00f88990a664ad49f68219070217d4008801502de04fa008c533256a4fb410c81d900520e0401d81cb11d211dc060400f8016003c0858124801f4fb49dc801f0b92003c6518c8908ce3242007c00b27da4ee400f85c9001e342c68e84671a11003e078863d001e4ad49f682190016076401697112772007c00896410b920cf42a28c3701e21b0c31e92b323e249b445788a70b5e16b4435928b2a3200946e8401181e21b0c9dc800b003e4fb42e4801110ce22e4a688593004a37449bf8dc8804b03c40128dbd042e36ea012c893290237c2008c6c31151003e9dc800b003e4fb42e480f1001a003c5f58cf91aea31dc6b988930d860272007d3b90256002c00f93ed0b924ad40e480f1001e18f411380111a163474684857f0caa105c44940118c7a04ac95a81c90d860a2c525400f81e231746518c8919221b0c14582af279a224a006d5a31379002e95a800d00ca00bc006802500ca14cc092801f27da1724078800b0172003a005c00d004a01942998125003e4fb42e480f10016003e0078d7d05923262007c0f10e6e1aecae388ad114e213c9c98237010235d2005c01f27da4ee4b20800b003e0094299872900b63d72005c00d004e002c00792b503ae4fb410c83810daa004425e808304c20bbc03f80bf006500461bf8025004e4ad40eb8051092e02fc140400fa56a075c1c086430daa0cb40678061052612441298128801700942998125004e003400f93ed256a190c36a83f9079a1024008889d001e002c01e82ab00d206fc15c854506c6560201ec72900b6398471181951d69002e00793ed079a009429980110902037c44e86d5033a007c204800d00ca049401392b50c32002c24b82ef009d002e37e92b507020f9c00595810a89002e14d89af02da0a6415f83b307a626ac00582070f09003e9f683cd004a14cc008889d144a007c2048125256a075c10c86430bea349c68982690d5a003c32f80d4801f02ac00780688023009420493ed079a11442998125004e003400f8381256a190c36a80b9006a198401e84bd2c72004402581c305dd012e1668089016d00f601a86610172009420493ed08a214cc0928027001a190c36a86ad0556003c1248279016d003e00786d6804b))) (q (ReplayFast.packedGroup 4 0x143ca83801509721b641524003801a002c0818001000614cc23699150002000c9cb800b0c9a003400386e7327622e43af812513164e849a4952b177e0c6c0158c30800f00040019397001a305436080c50002000c9cb8c15115e503400686c10002000c2368533001618bc72a81410a3e001c1a680a48007000400580130012050414e834d33d61b6c1a9800100120504035800d024a000c005864d33ba1d7caf28b88801300240054003801600440008013003a000c365851f00d60a745fb834f035a06bcaef834d04ce019ccf58241029a0d2403988aa8027005c00c8bf70036004c0a0401b801a005c11c80198002002c0358010802f002c0e6800c80270004035812f0a3e1b2c005800d00260d3451099eb05060f0c96497c480271934317800708a211c4239993b004622f4b6c828280131b74ceb800c80030004004833d012d003e21f80048003003c0068bdf00122f245cb92b3115a213c3f188af1042004c1a3831b0002005c623808d01b65f2c0e48c350b92003425a800b256a0db433a96af1809005e009800f001a2f7c0048bc90d860a2495981a5183e22bca0680170d920d140224017979230d44ef95ac8027003c006800509f60492004c00b003600340098055002e002400c801f0042051200fc0090026015400c8b1b002e) (q (ReplayFast.packedGroup 3 0x34005833d031a0d24092800908ea003a004c0010006001c092809b001a06341a4800b0c5e0cf402a80050d760c9c5f28bcb2dee131402b40078016000401f8003801600340928003000e301406588a727260024a478c1e801300340018007180a25840008551098600dc070806b2a6e09cc0a04007824a000c000800d0a66002c317800701ba4e5c2368c3501961b0445787c705fa2fcc004836d082a2e5c058832f0d26028a004c125001600340018001000e032c457940d01ba4e5c61a86c12d2a5a34623812d1879001e00580010a660494001800d297600c461a8f57019622bca06800706da5a540c48c46800f) (ReplayFast.packedGroup 1 0x2000c394833d000e002400e812500de00141a4818100f60b143aa83548013000400180070136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36154 : (runProg 6 (evenMask 217) (s36154,get4 s36154 0) p36154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36154 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R (R Z6900 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R (R Z4354 u91 91) u120 120),(R Z7649 u47 47),(R u4 Z982 4)⟩,⟨Z1961,(R (R Z4999 u15 15) u79 79),Z1961,Z1961⟩,⟨(R u53 Z2728 53),Z5954,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3828,Z7101,(R u68 Z167 68)⟩,⟨(R u96 Z1213 96),Z4666,(R (R Z7848 u64 64) u128 128),(R u96 Z1213 96)⟩,⟨(R Z2081 u120 120),(R Z5135 u86 86),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2885 u64 64),(R (R Z6232 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4033 u78 78) u120 120),(R (R Z7292 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z4787 u78 78),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2259,Z5357,Z2259,Z2259⟩,⟨Z3068,Z6493,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4154 u86 86),Z7463,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1755 106),(R (R (R (R Z4906 u15 15) u79 79) u86 86) u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5571,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z6750,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,Z6954,(R u65 Z24 65)⟩,⟨Z1018,(R Z4406 u120 120),Z7690,Z1018⟩,⟨Z1978,(R (R Z5036 u15 15) u79 79),Z1978,Z1978⟩,⟨(R u117 Z2748 117),(R Z6018 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R (R Z7151 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1302,Z4697,Z1302,Z1302⟩,⟨(R u106 Z2171 106),(R Z5182 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2934 121),Z6302,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4058 u15 15) u79 79),(R Z7339 u46 46),(R u65 Z427 65)⟩,⟨Z1507,(R Z4820 u78 78),Z1507,Z1507⟩,⟨(R u106 Z2281 106),Z5411,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3102,(R (R Z6566 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z758,Z4197,(R (R Z7500 u64 64) u128 128),Z758⟩,⟨Z1815,(R (R Z4926 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2608,Z5677,Z2608,Z2608⟩,⟨Z3446,(R Z6789 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R (R Z7030 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,Z4501,(R (R Z7753 u64 64) u128 128),Z1093⟩,⟨Z2020,(R (R (R Z5052 u15 15) u79 79) u120 120),Z2020,Z2020⟩,⟨(R u117 Z2784 117),Z6094,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3886,Z7186,(R (R Z275 u78 78) u86 86)⟩,⟨Z1326,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1326,Z1326⟩,⟨(R u106 Z2188 106),(R Z5215 u91 91),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2951 57),Z6358,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4095 u15 15) u79 79),(R Z7395 u47 47),(R Z515 u15 15)⟩,⟨(R u95 Z1594 95),(R Z4853 u78 78),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2435,(R Z5476 u91 91),Z2435,Z2435⟩,⟨(R Z3207 u128 128),(R (R Z6669 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4250,(R Z7554 u47 47),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R (R Z4947 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z5801,Z2659,Z2659⟩,⟨Z3527,(R (R Z6817 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3782,(R (R Z7067 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1161,Z4594,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1161⟩,⟨Z2046,(R Z5086 u86 86),Z2046,Z2046⟩,⟨(R u117 Z2844 117),(R Z6160 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3993 u78 78),Z7238,(R u4 Z335 4)⟩,⟨Z1398,(R (R Z4757 u78 78) u86 86),Z1398,Z1398⟩,⟨Z2225,Z5305,Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z6425,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4117 u15 15) u79 79),(R Z7430 u46 46),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R Z4888 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z5521,Z2484,Z2484⟩,⟨Z3335,Z6716,Z3335,Z3335⟩⟩,⟨⟨(R Z916 u86 86),Z4302,(R Z7619 u46 46),(R Z916 u86 86)⟩,⟨(R u117 Z1909 117),(R (R Z4967 u15 15) u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2690,Z5855,Z2690,Z2690⟩,⟨Z3563,(R (R Z6847 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z6922,(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z4362 u91 91),(R Z7663 u46 46),(R u4 Z989 4)⟩,⟨Z1965,(R (R Z5005 u15 15) u79 79),Z1965,Z1965⟩,⟨(R u53 Z2735 53),Z5970,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3832,(R Z7115 u47 47),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R Z4677 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z5144 u86 86) u120 120),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2918 57),Z6250,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,(R Z4039 u78 78),Z7297,Z384⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z4795 u78 78) u120 120),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2265 u42 42),(R Z5369 u120 120),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3075 u64 64),Z6510,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z653,(R Z4166 u86 86),(R (R Z7473 u64 64) u128 128),Z653⟩,⟨Z1787,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1787,Z1787⟩,⟨Z2560,(R Z5581 u120 120),Z2560,Z2560⟩,⟨Z3412,Z6765,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z6970 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4417,(R (R Z7717 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z2000,(R (R Z5040 u15 15) u79 79),Z2000,Z2000⟩,⟨(R u117 Z2752 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R (R Z7166 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1310,(R Z4713 u120 120),Z1310,Z1310⟩,⟨(R u106 Z2176 106),(R (R Z5187 u86 86) u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),Z6318,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z436,(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7350 u47 47),Z436⟩,⟨Z1517,(R Z4825 u78 78),Z1517,Z1517⟩,⟨(R u45 Z2313 45),Z5416,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6626 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4209,Z7507,(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),(R (R Z4932 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z5695,Z2613,Z2613⟩,⟨Z3456,Z6794,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,Z7037,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z4510,(R (R Z7763 u46 46) u47 47),Z1101⟩,⟨Z2026,(R (R Z5056 u15 15) u79 79),Z2026,Z2026⟩,⟨Z2806,Z6106,Z2806,Z2806⟩⟩,⟨⟨Z281,Z3963,Z7196,Z281⟩,⟨Z1335,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1335,Z1335⟩,⟨Z2198,Z5228,Z2198,Z2198⟩,⟨(R u121 Z2974 121),Z6378,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4104 u15 15) u79 79),Z7401,(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4869 u78 78),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5488 u91 91),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6678 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z864,Z4265,(R (R Z7566 u64 64) u128 128),Z864⟩,⟨(R u68 Z1860 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,(R Z5807 u120 120),Z2666,Z2666⟩,⟨Z3533,(R Z6825 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3787,Z7074,(R u4 Z154 4)⟩,⟨Z1167,(R Z4605 u120 120),(R (R Z7827 u46 46) u47 47),Z1167⟩,⟨Z2055,(R (R Z5095 u86 86) u91 91),Z2055,Z2055⟩,⟨(R u117 Z2848 117),Z6170,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4003 u78 78),(R (R Z7256 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1418,(R (R Z4763 u78 78) u86 86),Z1418,Z1418⟩,⟨Z2232,Z5311,Z2232,Z2232⟩,⟨(R u57 Z3012 57),(R (R Z6446 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4122 u86 86),Z7438,(R u68 Z581 68)⟩,⟨(R u65 Z1700 65),(R Z4893 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,(R Z5528 u120 120),Z2491,Z2491⟩,⟨Z3351,Z6732,Z3351,Z3351⟩⟩,⟨⟨Z935,Z4310,(R (R Z7626 u64 64) u128 128),Z935⟩,⟨Z1931,(R (R Z4973 u15 15) u79 79),Z1931,Z1931⟩,⟨Z2701,Z5860,Z2701,Z2701⟩,⟨Z3574,(R Z6871 u47 47),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,Z6934,(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z4368 u91 91),(R Z7675 u47 47),(R u68 Z1004 68)⟩,⟨Z1970,(R (R Z5010 u15 15) u79 79),Z1970,Z1970⟩,⟨(R u117 Z2739 117),Z5986,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z175,Z3839,(R (R Z7127 u64 64) u128 128),Z175⟩,⟨(R u121 Z1270 121),Z4682,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5161 u86 86) u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2926 57),Z6270,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4046 u78 78),Z7310,(R u1 Z396 1)⟩,⟨Z1479,(R (R Z4801 u78 78) u91 91),Z1479,Z1479⟩,⟨(R u106 Z2270 106),(R Z5399 u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3088,Z6538,Z3088,Z3088⟩⟩,⟨⟨Z658,(R Z4177 u86 86),(R Z7480 u47 47),Z658⟩,⟨Z1796,(R (R (R (R Z4917 u15 15) u79 79) u86 86) u120 120),Z1796,Z1796⟩,⟨Z2583,Z5585,Z2583,Z2583⟩,⟨Z3418,(R Z6775 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,Z6986,(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z4477,(R (R Z7726 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨Z2007,(R (R Z5044 u15 15) u79 79),Z2007,Z2007⟩,⟨(R u53 Z2756 53),Z6050,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z3878,(R (R (R Z7171 u47 47) u64 64) u128 128),Z228⟩,⟨Z1314,Z4722,Z1314,Z1314⟩,⟨(R u106 Z2180 106),(R Z5191 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2942 121),(R Z6334 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4068 u15 15) u79 79),(R Z7358 u46 46),(R Z462 u42 42)⟩,⟨(R u96 Z1527 96),(R Z4843 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z5443 u91 91),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6642 u47 47),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4226,Z7512,(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1831 4),(R (R Z4936 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,(R Z5702 u120 120),Z2634,Z2634⟩,⟨Z3472,Z6799,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R (R Z7052 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,Z4530,(R (R (R Z7767 u47 47) u64 64) u128 128),Z1135⟩,⟨Z2030,(R Z5072 u86 86),Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z6122,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z311,(R (R Z3978 u78 78) u86 86),Z7204,Z311⟩,⟨Z1339,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1339,Z1339⟩,⟨Z2213,Z5252,Z2213,Z2213⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6394,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4108 u15 15) u79 79) u120 120),Z7417,(R u4 Z551 4)⟩,⟨(R u96 Z1643 96),(R Z4873 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,(R Z5498 u91 91),Z2454,Z2454⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z6690 u46 46) u47 47),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z885,Z4278,(R (R Z7577 u64 64) u128 128),Z885⟩,⟨Z1871,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1871,Z1871⟩,⟨Z2670,(R Z5813 u120 120),Z2670,Z2670⟩,⟨Z3539,Z6831,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R Z7079 u47 47),(R u4 Z158 4)⟩,⟨(R u95 Z1175 95),Z4612,Z7835,(R u95 Z1175 95)⟩,⟨Z2061,(R Z5104 u86 86),Z2061,Z2061⟩,⟨Z2871,Z6190,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z352 4),(R Z4016 u78 78),(R (R Z7277 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1432 96),(R (R Z4767 u78 78) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2236,(R (R Z5323 u91 91) u120 120),Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z6469,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4130 u86 86) u91 91),Z7447,(R u68 Z589 68)⟩,⟨(R Z1734 u42 42),(R (R Z4898 u78 78) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2501 u128 128),Z5535,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3357,Z6738,Z3357,Z3357⟩⟩,⟨⟨(R Z967 u91 91),(R Z4325 u91 91),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R Z1946 u46 46),(R (R Z4977 u15 15) u79 79),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2715 u120 120),(R Z5865 u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3582,(R (R Z6877 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z6941,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4386,(R Z7683 u46 46),(R u68 Z1012 68)⟩,⟨Z1974,(R (R (R Z5025 u15 15) u79 79) u120 120),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6006,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3858,(R Z7134 u47 47),(R u1 Z186 1)⟩,⟨(R Z1282 u91 91),Z4690,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2164 106),(R (R Z5174 u86 86) u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2930 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4053 u15 15) u79 79),(R (R Z7319 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1498,(R (R Z4812 u78 78) u91 91),Z1498,Z1498⟩,⟨Z2276,Z5405,Z2276,Z2276⟩,⟨Z3098,Z6552,Z3098,Z3098⟩⟩,⟨⟨Z666,(R Z4185 u86 86),(R (R (R Z7487 u47 47) u64 64) u128 128),Z666⟩,⟨Z1805,(R (R Z4921 u15 15) u79 79),Z1805,Z1805⟩,⟨Z2601,(R Z5659 u120 120),Z2601,Z2601⟩,⟨Z3425,Z6781,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,Z4490,(R (R Z7732 u64 64) u128 128),Z1082⟩,⟨Z2011,(R (R Z5048 u15 15) u79 79),Z2011,Z2011⟩,⟨(R u53 Z2760 53),Z6077,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,Z3882,Z7180,Z249⟩,⟨Z1319,(R (R (R (R Z4733 u15 15) u78 78) u79 79) u86 86),Z1319,Z1319⟩,⟨(R u106 Z2184 106),Z5201,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2946,(R (R Z6346 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4080 u15 15) u79 79),(R Z7389 u47 47),(R u106 Z482 106)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4847 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u106 Z2391 106),(R Z5449 u91 91),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3203,Z6654,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z823 1),Z4242,(R Z7519 u47 47),(R u1 Z823 1)⟩,⟨(R u4 Z1837 4),(R (R Z4941 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z5737,Z2645,Z2645⟩,⟨Z3496,(R Z6803 u47 47),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3775,Z7062,(R u4 Z146 4)⟩,⟨Z1156,Z4542,Z7806,Z1156⟩,⟨Z2038,(R Z5079 u86 86),Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6146,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3986 u78 78),Z7220,(R Z329 u79 79)⟩,⟨Z1349,(R (R Z4752 u78 78) u86 86),Z1349,Z1349⟩,⟨Z2221,Z5292,Z2221,Z2221⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6410,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4113 u15 15) u79 79),Z7423,(R u4 Z560 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4884 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5503 u91 91) u120 120),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3319,(R Z6702 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R Z911 u86 86),Z4291,(R (R Z7587 u64 64) u128 128),(R Z911 u86 86)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R (R (R Z4962 u15 15) u79 79) u91 91) u120 120),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2677,Z5846,Z2677,Z2677⟩,⟨Z3546,(R (R Z6838 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,Z7087,(R u68 Z163 68)⟩,⟨Z1195,Z4649,(R (R (R Z7841 u47 47) u64 64) u128 128),Z1195⟩,⟨(R Z2077 u120 120),(R Z5112 u86 86),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2881 u64 64),(R Z6218 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4026 u78 78),(R (R Z7287 u46 46) u47 47),(R u68 Z366 68)⟩,⟨(R u96 Z1438 96),(R Z4777 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,(R Z5336 u120 120),Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z6486,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4141 u86 86),Z7451,(R u45 Z609 45)⟩,⟨(R u106 Z1743 106),(R Z4902 u78 78),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2505 u128 128),Z5557,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3375,(R Z6745 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z973 4),(R Z4344 u91 91),(R Z7639 u46 46),(R u4 Z973 4)⟩,⟨Z1952,(R (R Z4995 u15 15) u79 79),Z1952,Z1952⟩,⟨(R u53 Z2721 53),(R Z5869 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3591,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z6901,(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R (R Z4356 u91 91) u120 120),Z7650,(R u4 Z984 4)⟩,⟨Z1962,(R (R Z5000 u15 15) u79 79),Z1962,Z1962⟩,⟨(R u53 Z2729 53),Z5958,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3829,(R (R Z7106 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 Z1216 96),Z4670,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u96 Z1216 96)⟩,⟨(R Z2082 u120 120),(R Z5136 u86 86),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2914 57),Z6234,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4034 u78 78) u120 120),Z7294,(R u68 Z377 68)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z4790 u78 78),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2261,(R Z5359 u120 120),Z2261,Z2261⟩,⟨Z3072,Z6494,Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4161 u86 86),(R Z7465 u47 47),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1761,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5573 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z6760 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R (R Z6958 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),Z4409,(R Z7693 u46 46),(R u53 Z1027 53)⟩,⟨Z1984,(R (R Z5037 u15 15) u79 79),Z1984,Z1984⟩,⟨(R u117 Z2749 117),(R Z6020 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3866,(R Z7159 u46 46),(R u65 Z208 65)⟩,⟨Z1305,Z4698,Z1305,Z1305⟩,⟨(R u106 Z2173 106),(R (R Z5183 u86 86) u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),Z6306,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4060 u15 15) u79 79),(R (R Z7342 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1508,(R (R Z4822 u78 78) u120 120),Z1508,Z1508⟩,⟨(R u106 Z2282 106),(R Z5412 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3103 u128 128),(R (R Z6568 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z771,Z4198,Z7501,Z771⟩,⟨Z1816,(R (R Z4928 u15 15) u79 79),Z1816,Z1816⟩,⟨Z2609,Z5679,Z2609,Z2609⟩,⟨Z3451,(R Z6790 u47 47),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z4502,(R (R Z7758 u64 64) u128 128),Z1098⟩,⟨Z2021,(R (R (R Z5053 u15 15) u79 79) u120 120),Z2021,Z2021⟩,⟨(R u117 Z2785 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z3898 u15 15) u79 79),(R (R Z7187 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1328,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1328,Z1328⟩,⟨Z2189,(R Z5216 u91 91),Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6362,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z517,(R (R Z4097 u15 15) u79 79),(R (R (R Z7396 u47 47) u64 64) u128 128),Z517⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z4854 u78 78),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2444,(R Z5478 u91 91),Z2444,Z2444⟩,⟨(R Z3208 u128 128),(R (R Z6670 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,(R (R Z7556 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R (R (R Z4948 u15 15) u79 79) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,Z5802,Z2660,Z2660⟩,⟨Z3528,Z6818,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3783,Z7069,(R u4 Z151 4)⟩,⟨(R u95 Z1163 95),Z4598,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u95 Z1163 95)⟩,⟨Z2047,(R Z5087 u86 86),Z2047,Z2047⟩,⟨(R u117 Z2845 117),Z6162,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3994 u78 78),(R Z7245 u47 47),(R u4 Z339 4)⟩,⟨Z1403,(R (R Z4759 u78 78) u86 86),Z1403,Z1403⟩,⟨Z2226,Z5306,Z2226,Z2226⟩,⟨(R u57 Z3003 57),Z6426,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4118 u15 15) u79 79),(R Z7431 u47 47),(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),(R Z4889 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z5523,Z2485,Z2485⟩,⟨Z3337,Z6719,Z3337,Z3337⟩⟩,⟨⟨Z917,Z4303,(R Z7620 u47 47),Z917⟩,⟨(R u117 Z1913 117),(R (R Z4968 u15 15) u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,Z5856,Z2694,Z2694⟩,⟨Z3566,(R Z6860 u47 47),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z6926,(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R Z4365 u91 91),(R (R Z7666 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1966,(R (R Z5007 u15 15) u79 79),Z1966,Z1966⟩,⟨(R (R u53 Z2736 53) u61 61),Z5974,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z172 68),Z3833,(R (R Z7117 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z4678 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5146 u86 86),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2920 57),Z6254,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4040 u78 78),Z7301,Z387⟩,⟨(R u95 Z1474 95),(R Z4796 u78 78),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R Z2266 u42 42),(R Z5386 u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3076,Z6514,Z3076,Z3076⟩⟩,⟨⟨Z654,(R Z4170 u86 86),Z7474,Z654⟩,⟨Z1788,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1788,Z1788⟩,⟨Z2576,(R Z5582 u120 120),Z2576,Z2576⟩,⟨Z3413,Z6767,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z6976,(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),Z4418,(R Z7719 u46 46),(R u53 Z1043 53)⟩,⟨(R Z2001 u47 47),(R (R Z5041 u15 15) u79 79),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2753,Z6030,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R Z7168 u46 46),(R u65 Z218 65)⟩,⟨Z1311,(R Z4714 u120 120),Z1311,Z1311⟩,⟨(R u106 Z2177 106),(R (R Z5188 u86 86) u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2939 121),Z6322,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z440,(R (R Z4065 u15 15) u79 79),(R (R Z7352 u64 64) u128 128),Z440⟩,⟨Z1518,(R Z4838 u78 78),Z1518,Z1518⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5417,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6628 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4217,(R Z7508 u46 46),(R Z784 u32 32)⟩,⟨(R u4 Z1825 4),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z5697,Z2623,Z2623⟩,⟨Z3469,Z6795,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,Z7038,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z4518,(R Z7764 u46 46),Z1129⟩,⟨Z2027,(R (R Z5058 u86 86) u91 91),Z2027,Z2027⟩,⟨(R u53 Z2807 53),Z6110,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z3974 u15 15) u78 78) u79 79),Z7197,(R Z302 u15 15)⟩,⟨Z1336,(R (R (R Z4745 u15 15) u78 78) u79 79),Z1336,Z1336⟩,⟨Z2204,Z5233,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6382,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4105 u15 15) u79 79) u120 120),(R Z7408 u47 47),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4870 u78 78),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5492 u91 91),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6682,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z877,Z4266,Z7567,Z877⟩,⟨(R u68 Z1862 68),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,Z5808,Z2667,Z2667⟩,⟨Z3534,(R Z6826 u47 47),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3789,Z7076,(R u4 Z155 4)⟩,⟨(R u95 Z1169 95),(R Z4606 u120 120),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u95 Z1169 95)⟩,⟨Z2056,(R (R Z5100 u86 86) u91 91),Z2056,Z2056⟩,⟨(R Z2857 u120 120),Z6174,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4005 u78 78),(R Z7269 u47 47),(R u4 Z346 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z4764 u78 78) u86 86) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2233,Z5312,Z2233,Z2233⟩,⟨(R u57 Z3013 57),Z6450,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4125 u86 86),Z7439,(R u68 Z583 68)⟩,⟨Z1706,(R (R Z4894 u78 78) u120 120),Z1706,Z1706⟩,⟨Z2493,Z5529,Z2493,Z2493⟩,⟨Z3352,Z6733,Z3352,Z3352⟩⟩,⟨⟨Z938,(R Z4314 u91 91),(R (R Z7627 u46 46) u47 47),Z938⟩,⟨Z1937,(R (R Z4974 u15 15) u79 79),Z1937,Z1937⟩,⟨Z2706,Z5861,Z2706,Z2706⟩,⟨Z3575,(R (R Z6873 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z6935,(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z4373,(R (R Z7677 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1971,(R (R Z5011 u15 15) u79 79),Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z5990,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3840,Z7131,(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),Z4683,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5162 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6274,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4049 u15 15) u79 79) u86 86),Z7315,(R u1 Z398 1)⟩,⟨(R u95 Z1484 95),(R (R Z4804 u78 78) u91 91),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u106 Z2271 106),Z5402,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3092,Z6540,Z3092,Z3092⟩⟩,⟨⟨Z660,(R Z4178 u86 86),(R (R Z7482 u64 64) u128 128),Z660⟩,⟨Z1799,(R (R (R Z4918 u15 15) u79 79) u86 86),Z1799,Z1799⟩,⟨Z2585,Z5586,Z2585,Z2585⟩,⟨Z3420,Z6777,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R (R Z6991 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z4478,(R (R Z7727 u46 46) u47 47),(R u117 Z1069 117)⟩,⟨Z2008,(R (R Z5045 u15 15) u79 79),Z2008,Z2008⟩,⟨(R u53 Z2757 53),Z6054,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z242,Z3879,(R (R Z7172 u64 64) u128 128),Z242⟩,⟨Z1315,Z4726,Z1315,Z1315⟩,⟨(R u106 Z2181 106),(R Z5192 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2943 121),(R Z6338 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4074 u15 15) u79 79),(R (R Z7361 u64 64) u128 128),(R Z464 u42 42)⟩,⟨(R u96 Z1530 96),(R Z4844 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2385 106),(R Z5445 u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6646,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4230,Z7514,Z811⟩,⟨(R u4 Z1833 4),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,(R Z5704 u120 120),Z2635,Z2635⟩,⟨Z3489,Z6800,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,Z7053,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u31 31),(R Z4537 u120 120),(R (R Z7768 u64 64) u128 128),(R Z1151 u31 31)⟩,⟨Z2032,(R (R Z5073 u86 86) u91 91),Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z6126,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z317,(R (R Z3980 u78 78) u86 86),Z7205,Z317⟩,⟨Z1340,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1340,Z1340⟩,⟨(R Z2215 u47 47),Z5255,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2979 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4109 u15 15) u79 79),Z7418,(R u4 Z554 4)⟩,⟨(R u96 Z1644 96),(R Z4874 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2472,(R Z5500 u91 91),Z2472,Z2472⟩,⟨(R u95 Z3256 95),(R Z6694 u46 46),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z887,Z4285,Z7582,Z887⟩,⟨(R u53 Z1874 53),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,Z5838,Z2671,Z2671⟩,⟨Z3540,Z6833,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,Z7080,(R u68 Z160 68)⟩,⟨Z1178,Z4614,(R (R Z7836 u64 64) u128 128),Z1178⟩,⟨Z2065,(R Z5106 u86 86),Z2065,Z2065⟩,⟨Z2875,Z6194,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z353 4),(R Z4023 u78 78),(R Z7280 u47 47),(R u4 Z353 4)⟩,⟨(R u96 Z1433 96),(R Z4768 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2237,(R Z5326 u91 91),Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z6470,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4132 u86 86) u91 91),Z7448,(R u68 Z590 68)⟩,⟨Z1735,(R (R Z4899 u78 78) u120 120),Z1735,Z1735⟩,⟨Z2502,(R Z5538 u120 120),Z2502,Z2502⟩,⟨Z3359,Z6740,Z3359,Z3359⟩⟩,⟨⟨(R Z968 u91 91),(R Z4326 u91 91),Z7633,(R Z968 u91 91)⟩,⟨(R Z1948 u46 46),(R (R Z4978 u15 15) u79 79),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2716,Z5866,Z2716,Z2716⟩,⟨Z3585,(R (R Z6878 u46 46) u47 47),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z6943 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4394,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1975,(R (R Z5026 u15 15) u79 79),Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z6010,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3859,Z7135,(R u1 Z192 1)⟩,⟨Z1288,Z4692,Z1288,Z1288⟩,⟨(R u106 Z2166 106),(R Z5176 u86 86),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2931 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4054 u15 15) u79 79),(R (R Z7331 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1500,(R Z4815 u78 78),Z1500,Z1500⟩,⟨Z2278,Z5407,Z2278,Z2278⟩,⟨(R Z3099 u128 128),(R Z6554 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z669,(R Z4186 u86 86),(R (R Z7488 u64 64) u128 128),Z669⟩,⟨Z1808,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1808,Z1808⟩,⟨Z2602,Z5662,Z2602,Z2602⟩,⟨Z3427,Z6782,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R (R Z7021 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,Z4494,(R Z7745 u47 47),Z1087⟩,⟨Z2012,(R (R Z5049 u15 15) u79 79),Z2012,Z2012⟩,⟨(R u53 Z2761 53),Z6078,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,Z3883,Z7181,Z250⟩,⟨Z1320,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1320,Z1320⟩,⟨(R u106 Z2185 106),Z5207,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2947 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4085 u15 15) u79 79),(R (R Z7391 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4848 u78 78),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5450 u91 91) u120 120),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3204,(R Z6658 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z840 65),Z4245,(R (R Z7521 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R (R Z4943 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,(R Z5743 u120 120),Z2647,Z2647⟩,⟨Z3498,(R (R Z6805 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R Z7064 u46 46),(R u4 Z147 4)⟩,⟨(R u95 Z1157 95),Z4546,(R (R Z7807 u64 64) u128 128),(R u95 Z1157 95)⟩,⟨Z2040,(R Z5081 u86 86),Z2040,Z2040⟩,⟨(R u53 Z2821 53),Z6150,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,(R Z3988 u78 78),(R Z7224 u47 47),Z330⟩,⟨(R Z1363 u31 31),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2222,Z5297,Z2222,Z2222⟩,⟨Z2999,Z6412,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4114 u15 15) u79 79),Z7424,(R u4 Z561 4)⟩,⟨Z1659,(R (R Z4885 u78 78) u120 120),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5505 u91 91) u120 120),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3321,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z913 u86 86),(R Z4297 u120 120),(R (R Z7596 u64 64) u128 128),(R Z913 u86 86)⟩,⟨(R u117 Z1900 117),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2681,(R Z5848 u120 120),Z2681,Z2681⟩,⟨Z3547,(R Z6844 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R Z7091 u46 46),(R u68 Z164 68)⟩,⟨Z1198,Z4650,(R (R Z7842 u64 64) u128 128),Z1198⟩,⟨Z2078,(R Z5113 u86 86),Z2078,Z2078⟩,⟨Z2882,(R Z6222 u47 47),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z367 68),(R Z4027 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u96 Z1439 96),(R Z4783 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2241,Z5338,Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R (R Z6489 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4142 u86 86),(R (R Z7452 u64 64) u128 128),(R Z620 u15 15)⟩,⟨Z1744,(R Z4903 u78 78),Z1744,Z1744⟩,⟨(R Z2506 u128 128),Z5566,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3376,Z6746,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z976 4),(R Z4346 u91 91),(R Z7640 u47 47),(R u4 Z976 4)⟩,⟨Z1954,(R (R Z4996 u15 15) u79 79),Z1954,Z1954⟩,⟨(R u53 Z2724 53),(R Z5870 u120 120),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,(R (R Z6883 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z6910,(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R Z4358 u91 91),(R (R Z7651 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1963,(R (R Z5001 u15 15) u79 79),Z1963,Z1963⟩,⟨(R u53 Z2731 53),Z5962,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3830,Z7112,(R u68 Z169 68)⟩,⟨(R (R Z1231 u86 86) u120 120),Z4674,(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2083,(R Z5137 u86 86),Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z6238,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4037 u78 78),Z7295,(R u68 Z378 68)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z4792 u78 78),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2263 u42 42),Z5360,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3073 u64 64),Z6496,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4162 u86 86),(R (R Z7467 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1765,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5575,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R (R Z6763 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3679,Z6964,(R u65 Z26 65)⟩,⟨(R u53 Z1030 53),Z4410,(R (R Z7696 u64 64) u128 128),(R u53 Z1030 53)⟩,⟨Z1990,(R (R (R Z5038 u15 15) u79 79) u120 120),Z1990,Z1990⟩,⟨(R u117 Z2750 117),Z6022,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R (R Z7162 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1308,Z4699,Z1308,Z1308⟩,⟨(R u106 Z2174 106),(R Z5184 u86 86),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2936 121),Z6310,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4061 u15 15) u79 79) u91 91),Z7347,(R u65 Z430 65)⟩,⟨Z1509,(R Z4823 u78 78),Z1509,Z1509⟩,⟨(R u106 Z2284 106),(R Z5413 u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3104 u128 128),Z6602,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4205,Z7504,(R (R Z779 u15 15) u32 32)⟩,⟨Z1817,(R (R Z4930 u15 15) u79 79),Z1817,Z1817⟩,⟨Z2610,Z5693,Z2610,Z2610⟩,⟨Z3454,Z6791,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,Z4506,(R Z7759 u46 46),Z1099⟩,⟨Z2024,(R (R Z5054 u15 15) u79 79),Z2024,Z2024⟩,⟨(R u117 Z2787 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z3914 u91 91),Z7191,(R (R Z279 u78 78) u86 86)⟩,⟨Z1329,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1329,Z1329⟩,⟨Z2191,(R Z5221 u91 91),Z2191,Z2191⟩,⟨(R u57 Z2955 57),Z6370,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4100 u15 15) u79 79),(R (R Z7397 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4855 u78 78) u120 120),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R Z2448 u109 109),(R Z5479 u91 91),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3209,(R (R Z6672 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z854 65),Z4257,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R (R Z4949 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,(R Z5803 u120 120),Z2661,Z2661⟩,⟨Z3530,Z6819,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3784,Z7071,(R u4 Z152 4)⟩,⟨Z1165,Z4600,(R (R Z7817 u64 64) u128 128),Z1165⟩,⟨Z2050,(R (R Z5088 u86 86) u91 91),Z2050,Z2050⟩,⟨(R u117 Z2846 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4001 u78 78),(R (R Z7247 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1404,(R (R Z4761 u78 78) u86 86),Z1404,Z1404⟩,⟨Z2228,(R Z5307 u120 120),Z2228,Z2228⟩,⟨(R u57 Z3010 57),Z6430,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4119 u15 15) u79 79),(R (R Z7433 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u65 Z1694 65),(R (R Z4890 u78 78) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z5525,Z2487,Z2487⟩,⟨Z3339,Z6725,Z3339,Z3339⟩⟩,⟨⟨Z926,Z4306,(R (R Z7622 u64 64) u128 128),Z926⟩,⟨(R Z1919 u109 109),(R (R Z4970 u15 15) u79 79),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2695,(R Z5858 u120 120),Z2695,Z2695⟩,⟨Z3568,(R Z6865 u46 46),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R Z6931 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z4366 u91 91),(R (R Z7672 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1968,(R (R (R Z5008 u15 15) u79 79) u120 120),Z1968,Z1968⟩,⟨(R u117 Z2737 117),Z5978,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3835,Z7123,(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R Z4680 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5147 u86 86),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2921 57),Z6256,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4042 u78 78),(R Z7303 u46 46),(R u1 Z389 1)⟩,⟨(R u95 Z1475 95),(R Z4798 u78 78),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R Z2268 u42 42),Z5388,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3086,Z6526,Z3086,Z3086⟩⟩,⟨⟨Z655,(R (R Z4173 u86 86) u120 120),(R Z7475 u46 46),Z655⟩,⟨Z1789,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1789,Z1789⟩,⟨Z2581,(R Z5583 u120 120),Z2581,Z2581⟩,⟨Z3415,Z6769,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z6977,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z4469,(R Z7720 u47 47),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),(R (R Z5042 u15 15) u79 79),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),Z6042,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1312,(R Z4717 u120 120),Z1312,Z1312⟩,⟨(R u106 Z2178 106),(R (R Z5189 u86 86) u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2940 121),Z6326,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z452,(R (R Z4066 u15 15) u79 79),Z7356,Z452⟩,⟨Z1519,(R Z4840 u78 78),Z1519,Z1519⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z5419 u91 91),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3158,Z6630,Z3158,Z3158⟩⟩,⟨⟨(R u96 Z803 96),Z4218,Z7510,(R u96 Z803 96)⟩,⟨(R u4 Z1827 4),(R (R Z4934 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2632,(R Z5698 u120 120),Z2632,Z2632⟩,⟨Z3470,Z6796,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,Z7042,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,Z4526,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1130⟩,⟨Z2028,(R (R Z5069 u86 86) u120 120),Z2028,Z2028⟩,⟨(R u53 Z2808 53),Z6114,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7199 u47 47),(R Z303 u15 15)⟩,⟨Z1337,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1337,Z1337⟩,⟨(R Z2210 u47 47),Z5234,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2976 121),(R Z6386 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z546,(R (R (R Z4106 u15 15) u79 79) u120 120),(R (R Z7410 u64 64) u128 128),Z546⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4871 u78 78),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2452 u79 79),(R Z5493 u91 91),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z6686 u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z879,Z4269,Z7572,Z879⟩,⟨(R u68 Z1863 68),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,Z5809,Z2668,Z2668⟩,⟨Z3536,Z6827,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3792,Z7077,(R u4 Z156 4)⟩,⟨(R u95 Z1172 95),(R Z4608 u120 120),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u95 Z1172 95)⟩,⟨Z2058,(R (R Z5101 u86 86) u91 91),Z2058,Z2058⟩,⟨Z2866,Z6182,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z347 4),(R Z4008 u78 78),(R (R Z7271 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1420 u32 32),(R (R Z4765 u78 78) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2234,(R Z5315 u91 91),Z2234,Z2234⟩,⟨(R u57 Z3014 57),Z6454,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4126 u86 86),(R Z7441 u47 47),(R u68 Z586 68)⟩,⟨Z1712,(R Z4895 u78 78),Z1712,Z1712⟩,⟨Z2495,Z5531,Z2495,Z2495⟩,⟨Z3353,Z6734,Z3353,Z3353⟩⟩,⟨⟨(R Z964 u91 91),(R Z4321 u91 91),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1943,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1943,Z1943⟩,⟨(R Z2713 u120 120),Z5862,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3577,(R Z6874 u46 46),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z6936,(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z4374,(R (R Z7681 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1972,(R (R Z5023 u15 15) u79 79),Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z5992,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3841,Z7132,(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),Z4686,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z5163 u86 86),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z6278 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4050 u15 15) u79 79) u86 86),(R Z7316 u46 46),(R u1 Z404 1)⟩,⟨(R u95 Z1485 95),(R (R Z4806 u78 78) u91 91),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u106 Z2272 106),Z5403,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3093,Z6542,Z3093,Z3093⟩⟩,⟨⟨Z663,(R Z4181 u86 86),(R Z7484 u46 46),Z663⟩,⟨Z1802,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1802,Z1802⟩,⟨Z2598,Z5657,Z2598,Z2598⟩,⟨Z3422,(R (R Z6778 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z7000 u64 64) u128 128),Z35⟩,⟨(R Z1070 u86 86),Z4486,(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z2009,(R (R Z5046 u15 15) u79 79),Z2009,Z2009⟩,⟨(R u53 Z2758 53),Z6062,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z243,Z3880,Z7173,Z243⟩,⟨Z1316,Z4729,Z1316,Z1316⟩,⟨(R u106 Z2182 106),(R Z5193 u91 91),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),(R Z6340 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4076 u15 15) u79 79),(R Z7384 u46 46),(R Z466 u42 42)⟩,⟨Z1533,(R (R Z4845 u78 78) u120 120),Z1533,Z1533⟩,⟨(R u106 Z2386 106),(R Z5447 u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6650 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4234,Z7516,(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R (R Z4938 u15 15) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z5706,Z2639,Z2639⟩,⟨Z3491,Z6801,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,Z7056,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1153 u31 31),(R Z4538 u120 120),(R (R Z7802 u64 64) u128 128),(R Z1153 u31 31)⟩,⟨Z2033,(R Z5074 u86 86),Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z6130,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z323,(R Z3982 u78 78),(R Z7212 u47 47),Z323⟩,⟨Z1343,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1343,Z1343⟩,⟨Z2216,Z5257,Z2216,Z2216⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6402,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4110 u15 15) u79 79),(R Z7420 u47 47),(R u4 Z555 4)⟩,⟨(R u96 Z1646 96),(R Z4875 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5501 u91 91),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u95 Z3257 95),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z888,Z4286,(R Z7585 u47 47),Z888⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2673,(R Z5839 u120 120),Z2673,Z2673⟩,⟨Z3543,(R Z6835 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R (R Z7081 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1182,Z4617,(R (R Z7837 u46 46) u47 47),Z1182⟩,⟨Z2067,(R Z5108 u86 86),Z2067,Z2067⟩,⟨Z2878,Z6210,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),(R Z4024 u78 78),(R (R Z7282 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1435,(R Z4772 u78 78),Z1435,Z1435⟩,⟨Z2238,Z5328,Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z6474,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4133 u86 86),(R Z7449 u46 46),(R u68 Z592 68)⟩,⟨(R Z1736 u42 42),(R (R Z4900 u78 78) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2503 u128 128),(R Z5555 u120 120),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3372,Z6742,Z3372,Z3372⟩⟩,⟨⟨(R Z969 u91 91),(R Z4333 u91 91),Z7635,(R Z969 u91 91)⟩,⟨(R Z1949 u46 46),(R (R Z4991 u15 15) u79 79),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2717 u120 120),Z5867,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3586,(R Z6879 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R (R Z6945 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z4397,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1976,(R (R Z5027 u15 15) u79 79),Z1976,Z1976⟩,⟨(R u117 Z2745 117),(R Z6014 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R (R Z7136 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1299,(R Z4694 u120 120),Z1299,Z1299⟩,⟨(R u106 Z2167 106),(R Z5177 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2932 121),Z6294,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4056 u15 15) u79 79),Z7333,(R u65 Z422 65)⟩,⟨Z1505,(R Z4817 u78 78),Z1505,Z1505⟩,⟨(R u106 Z2279 106),(R Z5408 u120 120),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3100 u128 128),(R Z6556 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4190,Z7495,(R Z677 u46 46)⟩,⟨Z1813,(R (R Z4923 u15 15) u79 79),Z1813,Z1813⟩,⟨Z2605,Z5675,Z2605,Z2605⟩,⟨Z3428,Z6783,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R Z7024 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R Z4497 u120 120),(R (R Z7747 u64 64) u128 128),Z1088⟩,⟨Z2013,(R (R Z5050 u15 15) u79 79),Z2013,Z2013⟩,⟨(R u53 Z2762 53),Z6082,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,Z3884,Z7182,Z251⟩,⟨Z1322,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1322,Z1322⟩,⟨(R u106 Z2186 106),(R Z5208 u91 91),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2948 57),Z6350,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R (R Z4088 u15 15) u79 79),(R Z7393 u46 46),Z493⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4850 u78 78),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2432,(R Z5451 u91 91),Z2432,Z2432⟩,⟨(R Z3205 u128 128),(R Z6662 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4246,(R Z7528 u47 47),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R (R Z4945 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,(R Z5749 u120 120),Z2648,Z2648⟩,⟨Z3501,Z6806,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3778,(R Z7065 u47 47),(R u4 Z148 4)⟩,⟨Z1158,Z4549,Z7810,Z1158⟩,⟨Z2042,(R (R Z5084 u86 86) u120 120),Z2042,Z2042⟩,⟨(R u53 Z2822 53),(R Z6154 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z3990 u78 78) u91 91),(R Z7235 u47 47),(R Z332 u79 79)⟩,⟨Z1394,(R (R Z4754 u78 78) u86 86),Z1394,Z1394⟩,⟨Z2223,Z5302,Z2223,Z2223⟩,⟨(R u57 Z3000 57),Z6418,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4115 u15 15) u79 79),Z7428,(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),(R Z4886 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R Z5507 u91 91),Z2481,Z2481⟩,⟨Z3323,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z914,(R Z4298 u120 120),Z7606,Z914⟩,⟨(R u117 Z1903 117),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2683,(R Z5849 u120 120),Z2683,Z2683⟩,⟨Z3548,(R Z6845 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,Z7093,(R u68 Z165 68)⟩,⟨(R Z1203 u32 32),Z4654,(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z1203 u32 32)⟩,⟨(R Z2079 u120 120),(R Z5114 u86 86),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2883 u64 64),Z6226,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4028 u78 78),(R Z7290 u47 47),(R u68 Z371 68)⟩,⟨(R Z1444 u91 91),(R (R Z4784 u78 78) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2242,Z5339,Z2242,Z2242⟩,⟨Z3052,(R (R Z6490 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4146 u86 86),Z7461,(R (R Z646 u78 78) u79 79)⟩,⟨(R u106 Z1749 106),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5568 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R (R Z6747 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z978 4),(R Z4350 u91 91),Z7641,(R u4 Z978 4)⟩,⟨Z1957,(R (R Z4997 u15 15) u79 79),Z1957,Z1957⟩,⟨(R u53 Z2725 53),(R Z5871 u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,Z6891,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z6916 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R Z4361 u91 91),Z7661,(R u4 Z987 4)⟩,⟨Z1964,(R (R Z5003 u15 15) u79 79),Z1964,Z1964⟩,⟨(R u53 Z2732 53),Z5966,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3831,(R Z7114 u46 46),(R u68 Z170 68)⟩,⟨Z1235,Z4676,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1235⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5141 u86 86),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2917 57),Z6242,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4038 u78 78),Z7296,(R u68 Z379 68)⟩,⟨(R Z1472 u61 61),(R Z4793 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2264 u42 42),Z5362,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3074 u64 64),Z6506,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4165 u86 86),Z7468,(R (R Z651 u79 79) u109 109)⟩,⟨Z1782,(R (R (R Z4910 u15 15) u79 79) u86 86),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5576,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,Z6764,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,Z6965,(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z4414,(R Z7715 u47 47),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),(R (R Z5039 u15 15) u79 79),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2751 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R Z7164 u47 47),(R u65 Z213 65)⟩,⟨Z1309,Z4708,Z1309,Z1309⟩,⟨(R u106 Z2175 106),(R Z5186 u86 86),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2937 121),Z6312,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7349 u46 46),(R u65 Z431 65)⟩,⟨Z1510,(R Z4824 u78 78),Z1510,Z1510⟩,⟨Z2293,(R Z5414 u120 120),Z2293,Z2293⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4206,Z7506,(R Z780 u15 15)⟩,⟨Z1818,(R (R Z4931 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2611,(R Z5694 u120 120),Z2611,Z2611⟩,⟨Z3455,(R (R Z6792 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,(R (R Z7036 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z4509,(R (R Z7762 u64 64) u128 128),Z1100⟩,⟨Z2025,(R (R Z5055 u15 15) u79 79),Z2025,Z2025⟩,⟨(R (R Z2805 u86 86) u120 120),Z6102,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z3958 u120 120),Z7194,(R (R Z280 u78 78) u86 86)⟩,⟨Z1331,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1331,Z1331⟩,⟨Z2197,Z5223,Z2197,Z2197⟩,⟨(R u121 Z2973 121),Z6374,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4101 u15 15) u79 79),Z7400,(R Z543 u91 91)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4857 u78 78),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5480 u91 91),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3211,(R Z6674 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z859,Z4258,(R (R (R Z7565 u47 47) u64 64) u128 128),Z859⟩,⟨(R u68 Z1859 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,Z5804,Z2665,Z2665⟩,⟨Z3531,Z6823,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3786,Z7072,(R u4 Z153 4)⟩,⟨(R u95 Z1166 95),Z4604,(R (R Z7822 u64 64) u128 128),(R u95 Z1166 95)⟩,⟨Z2052,(R (R Z5090 u86 86) u91 91),Z2052,Z2052⟩,⟨(R u117 Z2847 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4002 u78 78),(R Z7253 u46 46),(R u4 Z341 4)⟩,⟨(R Z1415 u32 32),(R (R Z4762 u78 78) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2230,(R Z5309 u120 120),Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z6442,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4120 u15 15) u79 79),Z7436,(R u68 Z580 68)⟩,⟨(R u65 Z1698 65),(R Z4891 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z5526,Z2489,Z2489⟩,⟨Z3341,(R (R Z6730 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z932,Z4309,(R Z7624 u47 47),Z932⟩,⟨Z1924,(R (R Z4972 u15 15) u79 79),Z1924,Z1924⟩,⟨Z2700,(R Z5859 u120 120),Z2700,Z2700⟩,⟨Z3570,(R (R Z6868 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,Z6933,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z4367 u91 91),(R Z7674 u46 46),(R u68 Z1002 68)⟩,⟨Z1969,(R (R Z5009 u15 15) u79 79),Z1969,Z1969⟩,⟨(R u117 Z2738 117),Z5982,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R Z7125 u47 47),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),Z4681,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5158 u86 86),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2922 57),Z6266,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4044 u78 78),(R (R Z7306 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u95 Z1476 95),(R (R Z4799 u78 78) u91 91),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u106 Z2269 106),Z5397,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3087,(R (R Z6530 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z657,(R (R Z4174 u86 86) u120 120),(R (R Z7478 u64 64) u128 128),Z657⟩,⟨Z1790,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1790,Z1790⟩,⟨Z2582,Z5584,Z2582,Z2582⟩,⟨Z3417,Z6773,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R (R Z6981 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z4470,(R (R Z7722 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨Z2005,(R (R (R Z5043 u15 15) u79 79) u120 120),Z2005,Z2005⟩,⟨(R u53 Z2755 53),Z6046,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z3877,(R Z7170 u47 47),Z225⟩,⟨Z1313,(R Z4718 u120 120),Z1313,Z1313⟩,⟨(R u106 Z2179 106),(R Z5190 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2941 121),Z6330,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,(R (R Z4067 u15 15) u79 79),Z7357,Z461⟩,⟨Z1520,(R Z4842 u78 78),Z1520,Z1520⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z5430 u91 91),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6634,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4225,(R (R Z7511 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),(R (R Z4935 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2633,Z5699,Z2633,Z2633⟩,⟨Z3471,Z6798,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R Z7050 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,Z4529,(R Z7766 u47 47),Z1132⟩,⟨Z2029,(R Z5070 u86 86),Z2029,Z2029⟩,⟨(R u53 Z2809 53),Z6118,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z304,(R (R Z3977 u78 78) u86 86),(R (R Z7201 u64 64) u128 128),Z304⟩,⟨Z1338,(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),Z1338,Z1338⟩,⟨(R Z2212 u47 47),Z5247,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2977 121),(R Z6390 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4107 u15 15) u79 79) u120 120),Z7415,(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z4872 u78 78) u120 120),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5496 u91 91),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z6688 u64 64) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z882,Z4277,Z7576,Z882⟩,⟨(R u68 Z1864 68),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2669,(R Z5812 u120 120),Z2669,Z2669⟩,⟨Z3538,(R (R Z6828 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3797,(R Z7078 u46 46),(R u4 Z157 4)⟩,⟨(R u95 Z1173 95),Z4610,(R (R Z7832 u64 64) u128 128),(R u95 Z1173 95)⟩,⟨Z2060,(R Z5103 u86 86),Z2060,Z2060⟩,⟨Z2869,Z6184,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z351 4),(R Z4014 u78 78),(R Z7275 u47 47),(R u4 Z351 4)⟩,⟨(R u96 Z1431 96),(R (R Z4766 u78 78) u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2235,(R Z5320 u91 91),Z2235,Z2235⟩,⟨(R u57 Z3015 57),Z6466,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4129 u86 86) u91 91),(R (R Z7443 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1718,(R Z4897 u78 78),Z1718,Z1718⟩,⟨Z2498,Z5533,Z2498,Z2498⟩,⟨Z3355,Z6736,Z3355,Z3355⟩⟩,⟨⟨Z966,(R Z4322 u91 91),(R Z7630 u47 47),Z966⟩,⟨(R Z1945 u46 46),(R (R Z4976 u15 15) u79 79),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2714 u120 120),(R Z5864 u120 120),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3581,(R Z6875 u47 47),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z6940,(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4385,(R (R Z7682 u46 46) u47 47),(R u68 Z1010 68)⟩,⟨Z1973,(R (R Z5024 u15 15) u79 79),Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6002,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3854,(R Z7133 u46 46),(R u1 Z181 1)⟩,⟨(R u121 Z1280 121),Z4689,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2163 106),(R Z5164 u86 86),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6286,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4052 u15 15) u79 79) u86 86),(R Z7317 u47 47),(R u65 Z415 65)⟩,⟨(R u95 Z1487 95),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2274,(R Z5404 u120 120),Z2274,Z2274⟩,⟨Z3094,Z6546,Z3094,Z3094⟩⟩,⟨⟨Z664,(R Z4182 u86 86),(R (R (R Z7485 u46 46) u64 64) u128 128),Z664⟩,⟨Z1803,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1803,Z1803⟩,⟨Z2599,Z5658,Z2599,Z2599⟩,⟨Z3424,Z6780,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,Z7010,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1077,Z4489,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1077⟩,⟨Z2010,(R (R (R Z5047 u15 15) u79 79) u120 120),Z2010,Z2010⟩,⟨(R u53 Z2759 53),Z6074,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,Z3881,Z7176,Z248⟩,⟨Z1317,Z4730,Z1317,Z1317⟩,⟨(R u106 Z2183 106),Z5196,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2945 121),Z6342,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4078 u15 15) u79 79),(R (R Z7387 u64 64) u128 128),(R u106 Z476 106)⟩,⟨(R u96 Z1539 96),(R Z4846 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2388,(R Z5448 u91 91),Z2388,Z2388⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6652 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4238 u120 120),(R Z7518 u46 46),(R u1 Z817 1)⟩,⟨(R u4 Z1836 4),(R (R Z4940 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2644,Z5733,Z2644,Z2644⟩,⟨Z3495,(R Z6802 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,Z7058,(R u4 Z145 4)⟩,⟨(R Z1155 u31 31),(R Z4540 u120 120),Z7803,(R Z1155 u31 31)⟩,⟨Z2036,(R Z5076 u86 86),Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z6142,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3984 u78 78),(R (R Z7214 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1344,(R (R Z4751 u78 78) u86 86),Z1344,Z1344⟩,⟨Z2220,Z5283,Z2220,Z2220⟩,⟨(R u121 Z2981 121),Z6406,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4112 u15 15) u79 79),(R (R Z7422 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 Z1649 96),(R Z4883 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5502 u91 91),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3258 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z899,Z4290,Z7586,Z899⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2675,Z5842,Z2675,Z2675⟩,⟨Z3545,(R Z6836 u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,Z7085,(R u68 Z162 68)⟩,⟨Z1186,Z4618,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1186⟩,⟨Z2071,(R (R Z5111 u86 86) u120 120),Z2071,Z2071⟩,⟨(R Z2880 u64 64),Z6214,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4025 u78 78),(R (R Z7286 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1436,(R Z4773 u78 78),Z1436,Z1436⟩,⟨Z2239,Z5333,Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R Z6478 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,(R Z4134 u86 86),(R Z7450 u47 47),Z599⟩,⟨(R Z1738 u42 42),(R Z4901 u78 78),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2504 u128 128),Z5556,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3373,(R Z6744 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z970,(R Z4334 u91 91),Z7637,Z970⟩,⟨(R Z1950 u46 46),(R (R Z4993 u15 15) u79 79),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2718 u120 120),Z5868,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3589,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,Z6953,(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z4398,(R (R Z7687 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1977,(R (R Z5028 u15 15) u79 79),Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R Z6016 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R Z7149 u47 47),(R u65 Z206 65)⟩,⟨Z1300,(R Z4696 u120 120),Z1300,Z1300⟩,⟨(R u106 Z2169 106),(R (R Z5179 u86 86) u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2933 121),Z6298,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4057 u15 15) u79 79),Z7337,(R u65 Z424 65)⟩,⟨Z1506,(R Z4819 u78 78),Z1506,Z1506⟩,⟨(R u106 Z2280 106),Z5409,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3101 u128 128),Z6562,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4194 u91 91),Z7496,(R Z678 u46 46)⟩,⟨Z1814,(R (R Z4925 u15 15) u79 79),Z1814,Z1814⟩,⟨Z2607,(R Z5676 u120 120),Z2607,Z2607⟩,⟨Z3430,Z6787,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3730,(R (R Z7026 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R Z4498 u120 120),(R Z7750 u46 46),Z1090⟩,⟨Z2014,(R (R (R Z5051 u15 15) u79 79) u120 120),Z2014,Z2014⟩,⟨(R u53 Z2763 53),(R Z6086 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z258,Z3885,(R Z7185 u47 47),Z258⟩,⟨Z1325,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),Z1325,Z1325⟩,⟨(R u106 Z2187 106),(R Z5210 u91 91),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2950 57),Z6354,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4093 u15 15) u79 79),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z514 u15 15)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4852 u78 78),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2433,(R Z5453 u91 91),Z2433,Z2433⟩,⟨(R Z3206 u128 128),Z6666,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4249,(R (R Z7530 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R (R Z4946 u15 15) u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z5796,Z2649,Z2649⟩,⟨Z3503,Z6812,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3780,Z7066,(R u4 Z149 4)⟩,⟨(R u95 Z1160 95),Z4550,(R (R Z7811 u64 64) u128 128),(R u95 Z1160 95)⟩,⟨Z2044,(R Z5085 u86 86),Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R Z6158 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,(R (R Z3992 u78 78) u91 91),(R (R Z7237 u64 64) u128 128),Z334⟩,⟨Z1396,(R (R Z4756 u78 78) u86 86),Z1396,Z1396⟩,⟨Z2224,(R Z5303 u120 120),Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z6422,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4116 u15 15) u79 79),Z7429,(R u4 Z564 4)⟩,⟨(R u1 Z1668 1),(R Z4887 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2482,(R Z5508 u91 91),Z2482,Z2482⟩,⟨Z3331,(R (R Z6710 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z915 u86 86),Z4301,Z7612,(R Z915 u86 86)⟩,⟨(R u117 Z1907 117),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,Z5852,Z2684,Z2684⟩,⟨Z3550,Z6846,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R (R Z7094 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1207 u32 32),(R Z4658 u120 120),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z1207 u32 32)⟩,⟨(R Z2080 u120 120),(R Z5131 u86 86),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2884 u64 64),(R (R Z6230 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4032 u78 78),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1447,(R Z4785 u78 78),Z1447,Z1447⟩,⟨Z2248,Z5354,Z2248,Z2248⟩,⟨Z3066,(R (R Z6492 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4153 u86 86),Z7462,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1750,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5570,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,Z6749,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4353 u91 91) u120 120),(R (R Z7642 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1959,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2726 53),Z5872,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3595,Z6895,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36154 ok36154)
