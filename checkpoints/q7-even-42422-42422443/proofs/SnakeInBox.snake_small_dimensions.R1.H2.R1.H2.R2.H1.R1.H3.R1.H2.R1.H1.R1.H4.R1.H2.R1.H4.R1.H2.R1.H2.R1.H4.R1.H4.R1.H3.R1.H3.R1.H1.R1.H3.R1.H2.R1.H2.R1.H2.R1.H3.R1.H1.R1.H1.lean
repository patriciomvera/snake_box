import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16912449541) (lf 90117) (lf 90117)) (node (lf 6936768500368374268044) (lf 9298276018015710412876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8855378520966094717072) (lf 855771900063236116) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974965)) (node (node (lf 7453250302387237781643) (lf 11543412780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819161239) (lf 9298276023513268551766) (lf 12819161239) (lf 12819161239)) (node (lf 1117015867454570648) (lf 936831192174034966) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905641238713)) (node (node (lf 5972893719) (lf 125358016593996) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 127558583844968) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 990906277968969808) (lf 57731139018789) (lf 57731139018789)) (lf 3195173)) (node (node (lf 125905692598437) (lf 1116991671688134708) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132727140421) (lf 936825694615896076) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 14497054808) (lf 1941731) (lf 1941731)) (lf 3424627))) (node (node (node (lf 1597587) (lf 1135009369605242938) (lf 1597587) (lf 1597587)) (node (lf 131953275011240) (lf 8855446074954330406990) (lf 131953275011240) (lf 131953275011240)) (node (lf 51132995510293) (lf 101165002326036) (lf 51132995510293) (lf 51132995510293)) (lf 1859795)) (node (node (lf 113259295359110) (lf 927836086876094508) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622837) (lf 9372026978707803340900) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057741) (lf 87971265757210) (lf 68725987057741) (lf 68725987057741)) (lf 1711436586065690716)) (node (node (lf 483355) (lf 15301640276) (lf 483355) (lf 483355)) (node (lf 98530627489893313900199942) (lf 1859772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 104464611000356) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 3825541159) (lf 7600977394952135344186) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 8117243010447808053262) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 127556100358206) (lf 7315693645) (lf 7315693645)) (lf 3506557))) (node (node (node (lf 1237127) (lf 125351037140997) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 1080981565829988436) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 114359142055956) (lf 119311441748119) (lf 119311441748119)) (lf 16712114405)) (node (node (lf 14027071633) (lf 9150620983040286703660) (lf 14027071633) (lf 14027071633)) (node (lf 102816351084699) (lf 1022431474018287628) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338127) (lf 120956614574106) (lf 6510338127) (lf 6510338127)) (lf 17114775790)) (node (node (lf 6375563279) (lf 136354475212896) (lf 6375563279) (lf 6375563279)) (node (lf 7047028807) (lf 6051198665889813790732) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 936845485825196080) (lf 57731273498665) (lf 57731273498665)) (lf 3211601)) (node (node (lf 15637815465) (lf 9150593969139103825978) (lf 15637815465) (lf 15637815465)) (node (lf 114912858267791) (lf 747675609777618958) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 990900775981645894) (lf 1957999) (lf 1957999)) (lf 1144008871808172037))) (node (node (node (lf 1646737) (lf 1144039658738401380) (lf 1646737) (lf 1646737)) (node (lf 6936804533563976614036) (lf 1144046255204073556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 1044923084547358742) (lf 66526963769429) (lf 66526963769429)) (lf 17114783975)) (node (node (lf 5704687637) (lf 139650057355316) (lf 5704687637) (lf 5704687637)) (node (lf 8523341883) (lf 124804636852246) (lf 8523341883) (lf 8523341883)) (node (lf 123709890961569) (lf 104466222415934) (lf 123709890961569) (lf 123709890961569)) (lf 3326217)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 936836692819181580) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 120958627840056) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)) (node (node (lf 11068532859376786292748) (lf 8855401037858544992332) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553310987325458780586000) (lf 972855591146553358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 127558113624156) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 14362001413)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768495663366196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 1008919572671791182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 972865490375082004) (lf 1728595) (lf 1728595)) (lf 974931)) (node (node (lf 81000834017446539126980612) (lf 136350985551916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974287270054) (lf 9371972933313251541088) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14832787659) (lf 8560280124589605617686) (lf 14832787659) (lf 14832787659)) (lf 1121531563521933496)) (node (node (lf 10268893333) (lf 139651667968076) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 1022424878559035428) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 118757993988184) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440941)) (node (node (lf 8412526037914533249156) (lf 9298122882434240004148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947140) (lf 990868890144440332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 8117450202418946539582) (lf 1958091) (lf 1958091)) (lf 3408249))) (node (node (node (lf 172037) (lf 1026932871938015237) (lf 172037) (lf 172037)) (node (lf 1466419) (lf 9150611994532729618510) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 103364025892884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007157)) (node (node (lf 5435957263) (lf 1080958476085788716) (lf 5435957263) (lf 5435957263)) (node (lf 136901614280857) (lf 9150666050922397696102) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241820749) (lf 101165404979226) (lf 6241820749) (lf 6241820749)) (lf 139104127525053)) (node (node (lf 1812111373) (lf 16912449620) (lf 1812111373) (lf 1812111373)) (node (lf 127007486173379) (lf 124807858077766) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 96768163708966) (lf 131407277777095) (lf 131407277777095)) (lf 3522881)) (node (node (lf 7046766629) (lf 8855364999165921312826) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 846761401870663694) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 114362363281476) (lf 7315497005) (lf 7315497005)) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 136347495596037) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363716797751741530132) (lf 1080987063388209236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 9932881940) (lf 118211661586583) (lf 118211661586583)) (lf 16443547829)) (node (node (lf 10403094675) (lf 9372026947921477763116) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 124807187382286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8523604055) (lf 103365100175396) (lf 8523604055) (lf 8523604055)) (lf 3162371)) (node (node (lf 6375858199) (lf 131956697071716) (lf 6375858199) (lf 6375858199)) (node (lf 5973352521) (lf 666609716973174796) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 11811930160) (lf 66527500738633) (lf 66527500738633)) (lf 3490133)) (node (node (lf 3959775267) (lf 9372026955618059157562) (lf 3959775267) (lf 3959775267)) (node (lf 8781587041621250719886) (lf 101164599672846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 972891875030270032) (lf 8523735143) (lf 8523735143)) (lf 12483338298))) (node (node (node (lf 7379454317793767374980) (lf 1135039055815114757) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857884217955877012) (lf 8855446079352376918102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 101165136543766) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2023655)) (node (node (lf 810731505810817156) (lf 117660227125306) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17047216314) (lf 1022431474957811738) (lf 17047216314) (lf 17047216314)) (node (lf 1013430876934635680) (lf 1540256) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211535)) (node (node (lf 8338730055520019054755) (lf 7600977391653600460852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996939) (lf 846773496364531724) (lf 5167996939) (lf 5167996939)) (node (lf 9150634525732254580904) (lf 12752224318) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457381)) (node (node (lf 97318390292621) (lf 8855446073854818779212) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 9530228750) (lf 123709085573325) (lf 123709085573325)) (lf 132507192074417) (lf 15301640197)))) (node (node (node (node (lf 1597573) (lf 1116991671687872519) (lf 1597573) (lf 1597573)) (node (lf 3288702993) (lf 8265105228598277226574) (lf 3288702993) (lf 3288702993)) (node (lf 14430134467) (lf 846766899831537684) (lf 14430134467) (lf 14430134467)) (lf 111830139851395718072385586)) (node (node (lf 918813498284261508) (lf 8264952087519248678956) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989973884518550) (lf 9298240000213807661152) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14765670554) (lf 792721505682587674) (lf 14765670554) (lf 14765670554)) (lf 1121530463204868280)) (node (node (lf 10805780629) (lf 125358150811726) (lf 10805780629) (lf 10805780629)) (node (lf 125907840344261) (lf 15235072038) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 127554087092318) (lf 128108474179749) (lf 128108474179749)) (lf 3391797)) (node (node (lf 1324080283297005574) (lf 9371954894725486215220) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344827939109294114897932) (lf 5682263785514463297550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1663147) (lf 936853182406590526) (lf 1663147) (lf 1663147)) (lf 3506553))) (node (node (node (lf 1220741) (lf 113255335444485) (lf 1220741) (lf 1220741)) (node (lf 1482931) (lf 9298194954321929224270) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 8117423157731438084116) (lf 52232775721031) (lf 52232775721031)) (lf 8121131061)) (node (node (lf 9731956877) (lf 9150548925446248644652) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 9372063008604333998182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 12617728026) (lf 16980386013) (lf 16980386013)) (lf 139104060407996)) (node (node (lf 156132396138508) (lf 126458199326806) (lf 156132396138508) (lf 156132396138508)) (node (lf 8486430125394151096454) (lf 124809066037336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 936839988267057190) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975)) (node (node (lf 11342766245) (lf 1080966172667183162) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 84671925010446) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 1044942872669569092) (lf 16175177901) (lf 16175177901)) (lf 3539327))) (node (node (node (lf 1384583) (lf 1035945571099918422) (lf 1384583) (lf 1384583)) (node (lf 103916265447589) (lf 1035953265466703956) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 8117261029244364079126) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8121147479)) (node (node (lf 12013723795) (lf 112162266251316) (lf 12013723795) (lf 12013723795)) (node (lf 139100905971885) (lf 1022425976996937748) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051161) (lf 855780696961564720) (lf 53332690051161) (lf 53332690051161)) (lf 3514795)) (node (node (lf 10805772432) (lf 131956831289446) (lf 10805772432) (lf 10805772432)) (node (lf 14027399367) (lf 720660612170072076) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 8117423177522647384120) (lf 136905372803303) (lf 136905372803303)) (lf 3277145)) (node (node (lf 11611234443) (lf 8855365009061525962828) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 104463134605326) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 13959413840) (lf 17114734831) (lf 17114734831)) (lf 13825064965))) (node (node (node (lf 10403029131) (lf 1144046255808168048) (lf 10403029131) (lf 10403029131)) (node (lf 12416606359) (lf 8855464093750886432854) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930391) (lf 103364160110614) (lf 136904298930391) (lf 136904298930391)) (lf 13872496543863466164312)) (node (node (lf 10256777027746147745798) (lf 131953878499386) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 21475344432) (lf 124806382223408) (lf 21475344432) (lf 21475344432)) (node (lf 1013430876934635680) (lf 12751994942) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293463)) (node (node (lf 55528894341157) (lf 9371864822732938641460) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679563) (lf 103363489021964) (lf 1679563) (lf 1679563)) (node (lf 892971) (lf 13154877508) (lf 892971) (lf 892971)) (lf 3457383)) (node (node (lf 97318390243469) (lf 8855464088253328293964) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 720660612706942996) (lf 132506252353743) (lf 132506252353743)) (lf 132507057660081) (lf 15435874309)))) (node (node (node (node (lf 1204363) (lf 102263507550266) (lf 1204363) (lf 1204363)) (node (lf 11216124826914660876304) (lf 9150548944137946316878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 96766955749396) (lf 48933972369429) (lf 48933972369429)) (lf 2007219)) (node (node (lf 9961593089371192508422) (lf 8855274919476792344620) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8120639513) (lf 9372081019704308629600) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 891800697484918810) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 14563942553) (lf 138552290541646) (lf 14563942553) (lf 14563942553)) (node (lf 1026932878448541828) (lf 124807724630084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8707908163813707907236) (lf 101166076067876) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391803)) (node (node (lf 1035920284480454790) (lf 9298239976024551850036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 81373390077966) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 990896377935134782) (lf 8389533805) (lf 8389533805)) (lf 3391869))) (node (node (node (lf 188423) (lf 1144027563506122759) (lf 188423) (lf 188423)) (node (lf 1532083) (lf 9372026966613175435342) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 107762072190996) (lf 52232641372183) (lf 52232641372183)) (lf 7852564565)) (node (node (lf 10805715085) (lf 8855446056262632734764) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 9372081032898448162936) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 891797394923503642) (lf 53332690001999) (lf 53332690001999)) (lf 14093884496544902529086)) (node (node (lf 1812127759) (lf 139652339056726) (lf 1812127759) (lf 1812127759)) (node (lf 1646665) (lf 15571116136) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 104465416306736) (lf 1908841) (lf 1908841)) (lf 3440973)) (node (node (lf 11879653541) (lf 8855401027962940342330) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 936836692953399310) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 114362497499206) (lf 16980484301) (lf 16980484301)) (lf 94563637493765))) (node (node (node (lf 1384581) (lf 1080987064931844192) (lf 1384581) (lf 1384581)) (node (lf 134702591025301) (lf 1117019159478976596) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 103364831658006) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 7748434236364146507923) (lf 126455917625396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150198956) (lf 15234924564) (lf 138551150198956) (lf 138551150198956)) (node (lf 1585320401457348696) (lf 103366442352696) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211529)) (node (node (lf 123156108083344) (lf 136355548954736) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270277) (lf 792721504743063564) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 108863999754296) (lf 132506789388489) (lf 132506789388489)) (lf 3408225)) (node (node (lf 1417261) (lf 1008918473160163404) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 107761669537806) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 14496284760) (lf 17114718415) (lf 17114718415)) (lf 688133))) (node (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 12416508055) (lf 9371981935014948159574) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930377) (lf 8117450180428713984022) (lf 136904298930377) (lf 136904298930377)) (lf 136905775456473)) (node (node (lf 963853893275631750) (lf 113263388508236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161584323) (lf 124808529707088) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 13154648132) (lf 1892579) (lf 1892579)) (lf 3490077)) (node (node (lf 99517413499043) (lf 9371873829932193398836) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893197963) (lf 104463000387596) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 13289095238) (lf 811051) (lf 811051)) (lf 3408241)) (node (node (lf 130304007577741) (lf 9371981929517390020684) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 738678309751390228) (lf 132506252353737) (lf 132506252353737)) (lf 8892402629997261095088) (lf 16107217008))))) (node (node (node (node (node (lf 548869) (lf 16912523388) (lf 548869) (lf 548869)) (node (lf 8707709976289488486564) (lf 9372062994310682837068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8855446076609906966672) (lf 882793497827508244) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958547)) (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 16577454231) (lf 9372062999808240975958) (lf 16577454231) (lf 16577454231)) (node (lf 1117012018962432152) (lf 114359276273686) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136905641107641)) (node (node (lf 3825410069) (lf 126457528238156) (lf 3825410069) (lf 3825410069)) (node (lf 55530505150531) (lf 1859744) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280644) (lf 114359947477072) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861)) (node (node (lf 125906229502117) (lf 1135006070466052148) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 114358605185036) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 14765490268) (lf 1941707) (lf 1941707)) (lf 3539315))) (node (node (node (lf 1597603) (lf 112155823800325) (lf 1597603) (lf 1597603)) (node (lf 131953275011216) (lf 9150593980134220103758) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726248130400632900) (lf 882808890990297108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1859763)) (node (node (lf 1187857) (lf 8855364991469339918380) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 9298276031209849946212) (lf 16711622825) (lf 16711622825)) (node (lf 6510321741) (lf 1044923084815794202) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347548)) (node (node (lf 12550627475) (lf 15435874388) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 15235317828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 107763145932836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425)) (node (node (lf 7046766631) (lf 8265060181606887161914) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 675618015739559950) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693613) (lf 7674737355146901635140) (lf 7315693613) (lf 7315693613)) (lf 3539325))) (node (node (node (lf 1368199) (lf 125353251864660) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 1117010363385823316) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 118757188632596) (lf 135804250415303) (lf 135804250415303)) (lf 16712114357)) (node (node (lf 14027202705) (lf 9298194935630231552044) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221098) (lf 1022435872064864268) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8523620447) (lf 10335535130) (lf 8523620447) (lf 8523620447)) (lf 140204243271870)) (node (node (lf 6375858203) (lf 138553498501216) (lf 6375858203) (lf 6375858203)) (node (lf 5436416069) (lf 846758103201513484) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 114361021104176) (lf 66528037642343) (lf 66528037642343)) (lf 3244369)) (node (node (lf 15637881001) (lf 9371954898024021098554) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 91268994875406) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 120959567364166) (lf 7584211047) (lf 7584211047)) (lf 1144008872278605868))) (node (node (node (lf 1384601) (lf 1080990363332509798) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759972) (lf 1144050653250650196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 10738647062) (lf 66526426865737) (lf 66526426865737)) (lf 17114783959)) (node (node (lf 83418980840614172431630340) (lf 112162668904506) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1040447) (lf 15234940950) (lf 1040447) (lf 1040447)) (node (lf 123709890896033) (lf 114361827065936) (lf 123709890896033) (lf 123709890896033)) (lf 3178765)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 972865489838211084) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 12348801080) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375461)) (node (node (lf 11068532857727317475340) (lf 9150548943038434689100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553901283135817486237712) (lf 118756785979406) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 15570108510) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 14362386518)))) (node (node (node (node (lf 1138821) (lf 918833288956182580) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 1080977167783460942) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 990879888884596756) (lf 5839167571) (lf 5839167571)) (lf 974899)) (node (node (lf 112711552835723) (lf 138550008840236) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974287270038) (lf 9150621011627589025888) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832787611) (lf 120956346138646) (lf 14832787611) (lf 14832787611)) (lf 1121531563521802424)) (node (node (lf 10805780631) (lf 13825114190) (lf 10805780631) (lf 10805780631)) (node (lf 97926090784102505085681668) (lf 1044959919126413348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 14496825432) (lf 130307766132901) (lf 130307766132901)) (lf 3457325)) (node (node (lf 8412526040113556504708) (lf 9371909858729212428340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827885064449117683724) (lf 120955675049996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 882809986878046270) (lf 1958059) (lf 1958059)) (lf 3424633))) (node (node (node (lf 303109) (lf 1080976068271767557) (lf 303109) (lf 303109)) (node (lf 3959857203) (lf 9371972923417646891086) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 12617678868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8389599349)) (node (node (lf 3288473613) (lf 1116987273641623596) (lf 3288473613) (lf 3288473613)) (node (lf 1116994424494424216) (lf 9298240003512342544486) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389369941) (lf 855787293628678170) (lf 8389369941) (lf 8389369941)) (lf 139104597410012)) (node (node (lf 6241345557) (lf 17046683732) (lf 6241345557) (lf 6241345557)) (node (lf 127008023044291) (lf 15235334214) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 101166210285606) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 3825606697) (lf 9150512904345811009594) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 7674539167076483022862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 118760409858116) (lf 16175177957) (lf 16175177957)) (lf 3441023))) (node (node (node (lf 1106053) (lf 136347495596039) (lf 1106053) (lf 1106053)) (node (lf 11363716797751741415444) (lf 1117015860944044116) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804116066455) (lf 127553281785876) (lf 135804116066455) (lf 135804116066455)) (lf 1135043461982748852)) (node (node (lf 12013707411) (lf 9372062976718496792620) (lf 12013707411) (lf 12013707411)) (node (lf 103916399665325) (lf 124804099981326) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523604047) (lf 11007164452) (lf 8523604047) (lf 8523604047)) (lf 3227907)) (node (node (lf 6375858191) (lf 136354743648356) (lf 6375858191) (lf 6375858191)) (node (lf 7047094345) (lf 81373255860236) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 127555160834096) (lf 66527500738601) (lf 66527500738601)) (lf 3424599)) (node (node (lf 3959775243) (lf 9372062984415078187066) (lf 3959775243) (lf 3959775243)) (node (lf 1071971074416656526) (lf 12617629710) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449927759) (lf 118761215164496) (lf 7449927759) (lf 7449927759)) (lf 13690830853))) (node (node (node (lf 1138699) (lf 1135039056419192944) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 9150593984532266614870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 855787293360242710) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023639)) (node (node (lf 98966046916740) (lf 123157785346106) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228325425) (lf 1022435873004388378) (lf 4228325425) (lf 4228325425)) (node (lf 123709823844512) (lf 882809991307231294) (lf 123709823844512) (lf 123709823844512)) (lf 3195157)) (node (node (lf 1351717) (lf 8265060178308352278580) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 96766418878476) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9150666052579047833768) (lf 972885284268736580) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3506533)) (node (node (lf 103915460059301) (lf 9150593979034708475980) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595533) (lf 127552879132686) (lf 132505178595533) (lf 132505178595533)) (lf 132507191877809) (lf 15301910628)))) (node (node (node (node (lf 1138823) (lf 1144013270325116980) (lf 1138823) (lf 1138823)) (node (lf 7583703085) (lf 8412679181188222074958) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 7231862348601457147924) (lf 14430134419) (lf 14430134419)) (lf 2023669)) (node (node (lf 918828891447050372) (lf 9297969755648862617644) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 9372026976508780085344) (lf 1515577) (lf 1515577)) (node (lf 14765605018) (lf 103364831690778) (lf 14765605018) (lf 14765605018)) (lf 1024123)) (node (node (lf 12416393365) (lf 126457662455886) (lf 12416393365) (lf 12416393365)) (node (lf 918844288368394372) (lf 124807187660848) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705543946405) (lf 1310814) (lf 134705543946405) (lf 134705543946405)) (lf 3424565)) (node (node (lf 10847144904496058220550) (lf 9371972909123995729972) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 720657313769357326) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986468854513834) (lf 114361960628286) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3187075))) (node (node (node (lf 1351813) (lf 963883575726948357) (lf 1351813) (lf 1351813)) (node (lf 12550840499) (lf 9371981930616901648462) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 855765299369590804) (lf 52232775720983) (lf 52232775720983)) (lf 8389566565)) (node (node (lf 10805715087) (lf 9298122878036193493036) (lf 10805715087) (lf 10805715087)) (node (lf 11585104751532957843482) (lf 9372081023002843512934) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353229) (lf 855768597904474138) (lf 16980353229) (lf 16980353229)) (lf 1139544861982818492)) (node (node (lf 156136825372692) (lf 131955757547606) (lf 156136825372692) (lf 156136825372692)) (node (lf 8486466154191170060422) (lf 14496325720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 101166881374256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)) (node (node (lf 11879653543) (lf 1116994970223018042) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784583) (lf 792721504877281294) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484325) (lf 13154107460) (lf 16980484325) (lf 16980484325)) (lf 11543814188))) (node (node (node (lf 1646727) (lf 1080981565829988357) (lf 1646727) (lf 1646727)) (node (lf 103916265447573) (lf 1117018059967332436) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 84672461881366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800679)) (node (node (lf 14161207443) (lf 113261777895476) (lf 14161207443) (lf 14161207443)) (node (lf 103916332548268) (lf 1022431474555158548) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332690051153) (lf 990888685782925360) (lf 53332690051153) (lf 53332690051153)) (lf 3547567)) (node (node (lf 123156108083344) (lf 136354877866086) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270279) (lf 846761401736445964) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 7969876246530466807864) (lf 132506789404873) (lf 132506789404873)) (lf 3277151)) (node (node (lf 12550758563) (lf 9150512914241415659596) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 7305793436785970806798) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 127557308317776) (lf 16175194319) (lf 16175194319)) (lf 13825515598))) (node (node (node (lf 11476770955) (lf 1144050653720461432) (lf 11476770955) (lf 11476770955)) (node (lf 12819308711) (lf 9371972927815693402198) (lf 12819308711) (lf 12819308711)) (node (lf 123709622509721) (lf 12617695254) (lf 123709622509721) (lf 123709622509721)) (lf 13872496543863466164280)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (node (lf 4765294659) (lf 124806919094328) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 891820489096872004) (lf 827491) (lf 827491)) (lf 3391773)) (node (node (lf 88253503491431971867082756) (lf 7896134304032744914996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 12617613324) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 972886383780364358) (lf 909411) (lf 909411)) (lf 3359083)) (node (node (lf 130304007577765) (lf 8855473095452583051340) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573265) (lf 846761402273316884) (lf 123709085573265) (lf 123709085573265)) (lf 132506789224625) (lf 15436128358)))) (node (node (node (node (lf 1335435) (lf 1026922976333217797) (lf 1335435) (lf 1335435)) (node (lf 132503030833321) (lf 9298122896727891165262) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133264076869) (lf 7231952420594004721684) (lf 51133264076869) (lf 51133264076869)) (lf 2023651)) (node (node (lf 79174434898054) (lf 8265060173910305767468) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511308765289616048152) (lf 9298194966416557129828) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555767885) (lf 936836693758705690) (lf 53332555767885) (lf 53332555767885)) (lf 14020088513050675347548)) (node (node (lf 14564139161) (lf 139651802185806) (lf 14564139161) (lf 14564139161)) (node (lf 1026932878649892996) (lf 124808529936464) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 103365099634724) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955)) (node (node (lf 1384489) (lf 9372026952319524274228) (lf 1384489) (lf 1384489)) (node (lf 130306960662733) (lf 5682272792713718054926) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 8560280146579838173246) (lf 7584194637) (lf 7584194637)) (lf 3416479))) (node (node (node (lf 319495) (lf 117653516222469) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 9298276019115222040654) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 8117459186528457113620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852564533)) (node (node (lf 11879456909) (lf 9150593961442522431532) (lf 11879456909) (lf 11879456909)) (node (lf 103916399583387) (lf 124805308317708) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 114359544709146) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902398014)) (node (node (lf 4228079639) (lf 125359358771296) (lf 4228079639) (lf 4228079639)) (node (lf 4899528773) (lf 720654015100207116) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 107763951239216) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 12416524453) (lf 9150548933142830039098) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 990879888481943566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 8117540278809540624454) (lf 16980484269) (lf 16980484269)) (lf 963864884028997637))) (node (node (node (lf 1646725) (lf 1080989262411497477) (lf 1646725) (lf 1646725)) (node (lf 103915996881045) (lf 1144040757645852756) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 855771900197453846) (lf 53332287348821) (lf 53332287348821)) (lf 16712130791)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (node (lf 138551150149804) (lf 124807187447830) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457348688) (lf 882806692772347960) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227913)) (node (node (lf 123156108083344) (lf 138554572243056) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012101) (lf 103364831576076) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 114361557975096) (lf 132506789388457) (lf 132506789388457)) (lf 3440993)) (node (node (lf 24741897609229) (lf 1117004865827668044) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 891790797853736974) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788341966) (lf 127557845188696) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1089620))) (node (node (node (lf 13624270987) (lf 102266124582956) (lf 13624270987) (lf 13624270987)) (node (lf 16577405079) (lf 9150666042126304673878) (lf 16577405079) (lf 16577405079)) (node (lf 136904298930329) (lf 107762206408726) (lf 136904298930329) (lf 136904298930329)) (lf 136905775456441)) (node (node (lf 1253401) (lf 13690896460) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 124809066578008) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 936857584882286662) (lf 1859779) (lf 1859779)) (lf 3522845)) (node (node (lf 125905692565667) (lf 963869282075836468) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663171) (lf 8117450174931155845132) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 13960183888) (lf 614443) (lf 614443)) (lf 3441009)) (node (node (lf 103915460010125) (lf 9150666036628746534988) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353681) (lf 792721505279934484) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919390896) (lf 16107044871))))) (node (node (node (node (node (lf 286731) (lf 17046741118) (lf 286731) (lf 286731)) (node (lf 8707655931444491223180) (lf 9372081008709192351820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609906933904) (lf 891800697082265620) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 958515)) (node (node (lf 5167521805) (lf 123156845821996) (lf 5167521805) (lf 5167521805)) (node (lf 16577257623) (lf 9372081014206750490710) (lf 16577257623) (lf 16577257623)) (node (lf 9150593986187843141784) (lf 8117540252421261557782) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136904835801273)) (node (node (lf 5972893717) (lf 136353133035596) (lf 5972893717) (lf 5972893717)) (node (lf 55531042021443) (lf 1022408385884373028) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 13959954512) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407)) (node (node (lf 6641602578041397330052) (lf 1144013269855010868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132727140365) (lf 8117540246923703418892) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 1540190) (lf 1941675) (lf 1941675)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 112159112200268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131953274978448) (lf 9371954909019137376334) (lf 131953274978448) (lf 131953274978448)) (node (lf 102762089264516544363790356) (lf 972880883537870868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1728691)) (node (node (lf 1140973581) (lf 9150512896649229615148) (lf 1140973581) (lf 1140973581)) (node (lf 16711622809) (lf 9372063007504822370404) (lf 16711622809) (lf 16711622809)) (node (lf 8389402717) (lf 10738679834) (lf 8389402717) (lf 8389402717)) (lf 1711436585663037532)) (node (node (lf 12550627467) (lf 16107044948) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 1022431477910601798) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 8117459195324550135844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)) (node (node (lf 3288670245) (lf 8855355991966666555450) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 82472901722126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 891820484667686980) (lf 8389501005) (lf 8389501005)) (lf 3359103))) (node (node (node (lf 1630343) (lf 131948912214021) (lf 1630343) (lf 1630343)) (node (lf 29140480991253) (lf 1135024762163740756) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 990873288190951444) (lf 119311441649815) (lf 119311441649815)) (lf 16980549861)) (node (node (lf 1543675923) (lf 9371981911925203976236) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221082) (lf 124803965763596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418639) (lf 127553684439066) (lf 69825364418639) (lf 69825364418639)) (lf 17114775742)) (node (node (lf 4228046863) (lf 139653010145376) (lf 4228046863) (lf 4228046863)) (node (lf 5973286981) (lf 7010429357724455305228) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755017) (lf 118759067680816) (lf 66527500755017) (lf 66527500755017)) (lf 3342673)) (node (node (lf 1400875) (lf 8855464078357723643962) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656582) (lf 792711606051405838) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523751535) (lf 13288325190) (lf 8523751535) (lf 8523751535)) (lf 1144008872412823596))) (node (node (node (lf 1646745) (lf 1144040758115811430) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759956) (lf 1144052852273938516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 8117306065240637866006) (lf 66526426865689) (lf 66526426865689)) (lf 2089207)) (node (node (lf 810731505810817156) (lf 113262180548666) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341883) (lf 124805308432410) (lf 8523341883) (lf 8523341883)) (node (lf 123709622460577) (lf 120958896832604) (lf 123709622460577) (lf 123709622460577)) (lf 3195149)) (node (node (lf 12013838499) (lf 8264979113515059462196) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 87970326233100) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 127555697705016) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391845)) (node (node (lf 11068532859376786243596) (lf 9298122895628379537484) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553901350691461298454544) (lf 990869989656068110) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 13577312605488510795824) (lf 14362001415)))) (node (node (node (node (lf 1204357) (lf 98961684070407) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 1117005965339295822) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 87970863104020) (lf 5704933395) (lf 5704933395)) (lf 811059)) (node (node (lf 112711552868493) (lf 139649520484396) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107986675349635222) (lf 9371981940512506298464) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832722075) (lf 10067099670) (lf 14832722075) (lf 14832722075)) (lf 9187586568371679461560)) (node (node (lf 12416393367) (lf 117661569302606) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 15235055652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 120957017243740) (lf 134705812644037) (lf 134705812644037)) (lf 3211569)) (node (node (lf 8412526040113757855876) (lf 8412724202890844700724) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100344827939109294114947084) (lf 9396011020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 107764890763326) (lf 1859787) (lf 1859787)) (lf 3449251))) (node (node (node (lf 565253) (lf 1117004865827602437) (lf 565253) (lf 565253)) (node (lf 3959840803) (lf 8855473096552094679118) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400518164) (lf 7231979442191768993812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121131109)) (node (node (lf 5435957261) (lf 1144008871808499756) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9372026979807314968678) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 990895282450038810) (lf 8389369933) (lf 8389369933)) (lf 139104597409980)) (node (node (lf 6241345549) (lf 123159664394326) (lf 6241345549) (lf 6241345549)) (node (lf 127008023109831) (lf 124808529166416) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 12617826342) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 7046832169) (lf 9371873833230728282170) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 7969687072256372719630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 990899676470018116) (lf 16980517101) (lf 16980517101)) (lf 3473791))) (node (node (node (lf 1187975) (lf 139646903238740) (lf 1187975) (lf 1187975)) (node (lf 103916265447603) (lf 1135030259721961556) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068102) (lf 720660612841160726) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8523817079)) (node (node (lf 14161191059) (lf 9372080991117006307372) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021045) (lf 15234875406) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932668993614) (lf 11141382182) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3416479)) (node (node (lf 1288081174635429910) (lf 138553766936676) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 7047159881) (lf 720658413146783756) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 103366441812024) (lf 132506789404901) (lf 132506789404901)) (lf 3178841)) (node (node (lf 11611234467) (lf 8265069198701746569292) (lf 11611234467) (lf 11611234467)) (node (lf 1071971074416623758) (lf 8117423154432903200782) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735119) (lf 990906273539784784) (lf 8523735119) (lf 8523735119)) (lf 13691297868))) (node (node (node (lf 1006739467) (lf 1135039056553410672) (lf 1006739467) (lf 1006739467)) (node (lf 12819308723) (lf 9298167937122211463254) (lf 12819308723) (lf 12819308723)) (node (lf 103972048137830297449857048) (lf 891816090379272214) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2039929)) (node (node (lf 98966248267908) (lf 125356808634426) (lf 98966248267908) (lf 98966248267908)) (node (lf 175926021652528) (lf 124804905287706) (lf 175926021652528) (lf 175926021652528)) (node (lf 123709823778976) (lf 990896382364319806) (lf 123709823778976) (lf 123709823778976)) (lf 3162391)) (node (node (lf 55528357404707) (lf 8855355988668131672116) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893214411) (lf 101164465455116) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 990899682778251332) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359079)) (node (node (lf 103915460059277) (lf 9298167931624653324364) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 720658413683654676) (lf 123709085573321) (lf 123709085573321)) (lf 132507057856721) (lf 15301640199)))) (node (node (node (node (lf 1204359) (lf 1144013270459334708) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 8486466157483194499150) (lf 7583703081) (lf 7583703081)) (node (lf 1728707) (lf 8117306064141126238228) (lf 1728707) (lf 1728707)) (lf 2007267)) (node (node (lf 918828891648401540) (lf 837764094328520748) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639541) (lf 9298276029010826690656) (lf 8120639541) (lf 8120639541)) (node (lf 120960373571738) (lf 855771900465889306) (lf 120960373571738) (lf 120960373571738)) (lf 1040507)) (node (node (lf 14563877013) (lf 131955220676686) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 15235153968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 15570567272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309881)) (node (node (lf 15503532199) (lf 8855473082258443518004) (lf 15503532199) (lf 15503532199)) (node (lf 121509793849485) (lf 7231790287708884205582) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 972881979425620030) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 1613957) (lf 1080977169192976462) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 9150666037728258162766) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 104463537258516) (lf 48934106488855) (lf 48934106488855)) (lf 8389566549)) (node (node (lf 11879456911) (lf 9371909854331165917228) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559987) (lf 9298276037806919712880) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103322218701) (lf 104463939911706) (lf 139103322218701) (lf 139103322218701)) (lf 2089087)) (node (node (lf 156136825372684) (lf 136353804124246) (lf 156136825372684) (lf 156136825372684)) (node (lf 8486466157489772093574) (lf 15235481688) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 103365904941104) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)) (node (node (lf 12416524455) (lf 1144016568389894202) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 103364831592462) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 127556503011396) (lf 15906676941) (lf 15906676941)) (lf 918828887084204037))) (node (node (node (lf 1187973) (lf 1144031961552699399) (lf 1187973) (lf 1187973)) (node (lf 134702859493557) (lf 1144039658134208596) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004270018969750) (lf 792721505414152214) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8523800663)) (node (node (lf 12013756563) (lf 12080283700) (lf 12013756563) (lf 12013756563)) (node (lf 1135011022429913260) (lf 1022435872601735188) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018385) (lf 96767761432624) (lf 53332690018385) (lf 53332690018385)) (lf 3383707)) (node (node (lf 15033704600) (lf 138553901154406) (lf 15033704600) (lf 15033704600)) (node (lf 15638012103) (lf 693631314737446924) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 8117450199120411656248) (lf 132506789404841) (lf 132506789404841)) (lf 3318163)) (node (node (lf 12550758539) (lf 9298086866831360507980) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 7674728318260832927758) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 990910671586295896) (lf 17114718439) (lf 17114718439)) (lf 13825064967))) (node (node (node (lf 13624254603) (lf 1144052852743716988) (lf 13624254603) (lf 13624254603)) (node (lf 12819308695) (lf 9150621006130030886998) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043081) (lf 8117423158830949711894) (lf 136903762043081) (lf 136903762043081)) (lf 13872496543863466033208)) (node (node (lf 14429659287) (lf 138550948364346) (lf 14429659287) (lf 14429659287)) (node (lf 13356277955) (lf 15235252384) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 990899680899203140) (lf 843875) (lf 843875)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 8265069185507607035956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 7231979437793722482700) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 990900782289879110) (lf 909387) (lf 909387)) (lf 3285391)) (node (node (lf 103915728511117) (lf 9150621000632472748108) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178595473) (lf 693635712783958036) (lf 132505178595473) (lf 132505178595473)) (lf 1085498367919587536) (lf 15435874311)))) (node (node (node (node (lf 1597579) (lf 1026922978548154426) (lf 1597579) (lf 1597579)) (node (lf 132503030833297) (lf 9371909873022863589454) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076821) (lf 7969822183543728963604) (lf 51133264076821) (lf 51133264076821)) (lf 2023635)) (node (node (lf 927820697673220230) (lf 8855355984270085161004) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416622761) (lf 9371981942711529554020) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 972865490777735194) (lf 68725987057749) (lf 68725987057749)) (lf 1711436586065756268)) (node (node (lf 7969822190145161576596) (lf 14362001492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 15235252318) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 12617809956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491)) (node (node (lf 2751782949) (lf 9372062981116543303732) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 720658413281001486) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 120959030493246) (lf 7584194605) (lf 7584194605)) (lf 3441021))) (node (node (node (lf 581639) (lf 117656670355540) (lf 581639) (lf 581639)) (node (lf 1466515) (lf 9372062995410194464846) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 891794096388620308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852433461)) (node (node (lf 14026940557) (lf 9371954890327439704108) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 124807187365900) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338135) (lf 118757591285786) (lf 6510338135) (lf 6510338135)) (lf 14093884496544365527102)) (node (node (lf 6375563287) (lf 126458870415456) (lf 6375563287) (lf 6375563287)) (node (lf 5436416071) (lf 78074720927756) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 891809489551409200) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)) (node (node (lf 15637749925) (lf 9298122885732774887482) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300559) (lf 10738581518) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 972886377472131142) (lf 15906480301) (lf 15906480301)) (lf 1026915279751708677))) (node (node (node (lf 1253521) (lf 1117018059967332359) (lf 1253521) (lf 1253521)) (node (lf 134702859460773) (lf 1117024657037197396) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882133) (lf 936836693490270230) (lf 66526426882133) (lf 66526426882133)) (lf 16712130775)) (node (node (lf 46730922074131) (lf 136351522422836) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564735) (lf 1022425977131155478) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 1044936279357980728) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260681)) (node (node (lf 2617548835) (lf 139654083887216) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 855771899526365196) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899561) (lf 8117540271112959230008) (lf 136904835899561) (lf 136904835899561)) (lf 3473761)) (node (node (lf 26941055082509) (lf 1144026463994544204) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 108861181181966) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1044956066809102428) (lf 1974385) (lf 1974385)) (lf 688135))) (node (node (node (lf 11476885643) (lf 112161729380396) (lf 11476885643) (lf 11476885643)) (node (lf 12819259543) (lf 9298239994716249522262) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454570696) (lf 8117459187627968741398) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775325369)) (node (node (lf 1677910037) (lf 117661435084876) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 124809335013468) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 1044943975939375174) (lf 1859747) (lf 1859747)) (lf 3522847)) (node (node (lf 125906229436579) (lf 1026919677798547508) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663115) (lf 882782499087351820) (lf 1663115) (lf 1663115)) (node (lf 109412288176133264657432618) (lf 990910677894529112) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457393)) (node (node (lf 130304812884133) (lf 9298239989218691383372) (lf 130304812884133) (lf 130304812884133)) (node (lf 8855446076609906966728) (lf 828750302298963988) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1085498367650955440) (lf 16643981317))))) (node (node (node (node (node (lf 286739) (lf 17046757502) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 963883575726997582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8855446076609772716176) (lf 936836693356052500) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 974947)) (node (node (lf 5167751181) (lf 125355869110316) (lf 5167751181) (lf 5167751181)) (node (lf 855785096216887446) (lf 8855464099248444571744) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1117015867454455960) (lf 990874387702579222) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1121531563521933528)) (node (node (lf 5973155865) (lf 138552156323916) (lf 5973155865) (lf 5973155865)) (node (lf 55531042054213) (lf 124807187562532) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598382910851810972958756) (lf 990910676015480920) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 8855401024664405458996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132458639373) (lf 118756651761676) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 15570796648) (lf 1958115) (lf 1958115)) (lf 3375481))) (node (node (node (lf 106501) (lf 963882476215304197) (lf 106501) (lf 106501)) (node (lf 1080961228892078224) (lf 8855464089352839921742) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974726248130400632852) (lf 990895282047385620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1108019663920054450)) (node (node (lf 3288473615) (lf 9298086849239174463532) (lf 3288473615) (lf 3288473615)) (node (lf 136901614280873) (lf 9372081021903331885156) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725718556749) (lf 96767358402586) (lf 68725718556749) (lf 68725718556749)) (lf 139104664395965)) (node (node (lf 102264984453258) (lf 16643981396) (lf 102264984453258) (lf 102264984453258)) (node (lf 118211393151171) (lf 1022435875957178438) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 990882084283973668) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440961)) (node (node (lf 3825541157) (lf 9371864826031473524794) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 720660612304289806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 936856480941473860) (lf 8389500973) (lf 8389500973)) (lf 3383707))) (node (node (node (lf 598057) (lf 131950321729620) (lf 598057) (lf 598057)) (node (lf 31339638464533) (lf 1144031961552699476) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 120956211920916) (lf 135804250415255) (lf 135804250415255)) (lf 16980549813)) (node (node (lf 10134659219) (lf 9298239971626505338924) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 15234859020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6376054863) (lf 828752502127525924) (lf 6376054863) (lf 6376054863)) (lf 140204243271870)) (node (node (lf 6375530511) (lf 126459138850916) (lf 6375530511) (lf 6375530511)) (node (lf 7047028805) (lf 7231790286609372577804) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 120958090969136) (lf 66528037642341) (lf 66528037642341)) (lf 3424597)) (node (node (lf 3959791659) (lf 9298239979323086733370) (lf 3959791659) (lf 3959791659)) (node (lf 936862535504150670) (lf 96766553096206) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211023) (lf 127556637229126) (lf 7584211023) (lf 7584211023)) (lf 12080685108))) (node (node (node (lf 1646761) (lf 1144040757645852679) (lf 1646761) (lf 1646761)) (node (lf 9002839869819446395028) (lf 8412724221582542372950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 96767089967126) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16577781975)) (node (node (lf 83572884127876) (lf 12482936890) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325179) (lf 1022425977399590938) (lf 17114325179) (lf 17114325179)) (node (lf 123709823844560) (lf 12617777246) (lf 123709823844560) (lf 123709823844560)) (lf 3162383)) (node (node (lf 11476983971) (lf 9371783757939645825076) (lf 11476983971) (lf 11476983971)) (node (lf 5167996995) (lf 10738565132) (lf 5167996995) (lf 5167996995)) (node (lf 8855486620552901755048) (lf 104466221875262) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424613)) (node (node (lf 97318390292645) (lf 8412724216084984234060) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461164236816) (lf 120955809267726) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507192074449) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 1026919677798285319) (lf 1335429) (lf 1335429)) (node (lf 3288703017) (lf 1144027563506171982) (lf 3288703017) (lf 3288703017)) (node (lf 1761491) (lf 10738630676) (lf 1761491) (lf 1761491)) (lf 679987)) (node (node (lf 774698310208405636) (lf 810742496564248620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974287171734) (lf 9150666047623862812768) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14765670602) (lf 127553416003606) (lf 14765670602) (lf 14765670602)) (lf 1121531562716496056)) (node (node (lf 14563877015) (lf 123159127523406) (lf 14563877015) (lf 14563877015)) (node (lf 125907840311491) (lf 1044959919260631078) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 14765260892) (lf 134705812644005) (lf 134705812644005)) (lf 3309873)) (node (node (lf 1368103) (lf 8855446060660679245876) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 127552744914956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 891817186132803646) (lf 1859755) (lf 1859755)) (lf 3473785))) (node (node (node (lf 1155205) (lf 1144026464464650316) (lf 1155205) (lf 1155205)) (node (lf 3959840787) (lf 9150621001731984375886) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 7674701299961603538964) (lf 1761367) (lf 1761367)) (lf 8121131093)) (node (node (lf 5436219409) (lf 8265105209906579554348) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 9298276032309361573990) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 103364428546074) (lf 15101305037) (lf 15101305037)) (lf 139104597278908)) (node (node (lf 6241296397) (lf 125358687682646) (lf 6241296397) (lf 6241296397)) (node (lf 7896134315035445444742) (lf 15235416144) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 891803991993270310) (lf 131407143297191) (lf 131407143297191)) (lf 3211591)) (node (node (lf 7046897705) (lf 963872580610719802) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 8117261024846317568014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 120959433146436) (lf 16175177933) (lf 16175177933)) (lf 3506559))) (node (node (node (lf 1253511) (lf 139647037456468) (lf 1253511) (lf 1253511)) (node (lf 103915996995749) (lf 1144037459110920276) (lf 103915996995749) (lf 103915996995749)) (node (lf 972895731106496662) (lf 846761402407534614) (lf 972895731106496662) (lf 972895731106496662)) (lf 8121147495)) (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021037) (lf 124805308383252) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 103365905481776) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 1288081174635429902) (lf 139653278580836) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 13490512069) (lf 82472767504396) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 12617973816) (lf 136904835916005) (lf 136904835916005)) (lf 3211609)) (node (node (lf 12550774955) (lf 8486430127586663841868) (lf 12550774955) (lf 12550774955)) (node (lf 1071970524325265550) (lf 855762000834707470) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194343) (lf 120960238452816) (lf 16175194343) (lf 16175194343)) (lf 13690830855))) (node (node (node (lf 9597722763) (lf 1144046255673950320) (lf 9597722763) (lf 9597722763)) (node (lf 12416606375) (lf 9371954913417183887446) (lf 12416606375) (lf 12416606375)) (node (lf 123709622509769) (lf 972880883672088598) (lf 123709622509769) (lf 123709622509769)) (lf 66527500640313)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (node (lf 21475344440) (lf 124805576917028) (lf 21475344440) (lf 21475344440)) (node (lf 123709555343520) (lf 104464342827070) (lf 123709555343520) (lf 123709555343520)) (lf 3211543)) (node (node (lf 55528894308389) (lf 9298077846437966217268) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 990895281510514700) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 107764756758596) (lf 909421) (lf 909421)) (lf 3424615)) (node (node (lf 103915728511141) (lf 9371954907919625748556) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178595529) (lf 82473304375316) (lf 132505178595529) (lf 132505178595529)) (lf 132507057856689) (lf 15301927012)))) (node (node (node (node (lf 1597575) (lf 918836587491065914) (lf 1597575) (lf 1597575)) (node (lf 7583703057) (lf 8855401038958056620110) (lf 7583703057) (lf 7583703057)) (node (lf 1728659) (lf 90169885884436) (lf 1728659) (lf 1728659)) (lf 2007251)) (node (node (lf 1171471) (lf 8264979109117012951084) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 9372063005305799114848) (lf 8120639529) (lf 8120639529)) (node (lf 14094516378) (lf 882793498230161434) (lf 14094516378) (lf 14094516378)) (lf 1007675)) (node (node (lf 12416458905) (lf 136353267253326) (lf 12416458905) (lf 12416458905)) (node (lf 1026930679425286276) (lf 15235219512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 96768029491236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359035)) (node (node (lf 15503515811) (lf 9371981916323250487348) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 666610816484802574) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 118760007204926) (lf 7584194661) (lf 7584194661)) (lf 3375485))) (node (node (node (lf 122887) (lf 1135020364117164039) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 9298239990318203011150) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 8117450179329202356244) (lf 52232641470535) (lf 52232641470535)) (lf 8389566517)) (node (node (lf 14026940559) (lf 8412724198492798189612) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 9372081028500401651824) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295948) (lf 107762474844186) (lf 138553499295948) (lf 138553499295948)) (lf 14093884496544902529118)) (node (node (lf 156136825323532) (lf 138552827412566) (lf 156136825323532) (lf 156136825323532)) (node (lf 8486466157489704943750) (lf 1859678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 12617908272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211)) (node (node (lf 15637749927) (lf 8265105217603160948794) (lf 15637749927) (lf 15637749927)) (node (lf 52232238784527) (lf 855771899660582926) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676909) (lf 936857580453101638) (lf 15906676909) (lf 15906676909)) (lf 918828890909671468))) (node (node (node (lf 1253509) (lf 1080987064797626464) (lf 1253509) (lf 1253509)) (node (lf 101716973625493) (lf 1080990361923141716) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 828750302433181718) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 7986798679)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198964) (lf 124804502634516) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944728738600517712) (lf 11812470832) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 15033704592) (lf 139653412798566) (lf 15033704592) (lf 15033704592)) (node (lf 14027399365) (lf 84671790792716) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 107764488110136) (lf 136905372803301) (lf 136905372803301)) (lf 3375457)) (node (node (lf 837764100167843978) (lf 9371873843126332932172) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192783) (lf 882783598598979598) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 120960775323736) (lf 16040911055) (lf 16040911055)) (lf 13825531982))) (node (node (node (lf 10403045515) (lf 1144052852877934716) (lf 10403045515) (lf 10403045515)) (node (lf 16577454265) (lf 9298194958719975735382) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043033) (lf 104463671476246) (lf 136903762043033) (lf 136903762043033)) (lf 13872496542763149099064)) (node (node (lf 14429642899) (lf 139650460008506) (lf 14429642899) (lf 14429642899)) (node (lf 13624713411) (lf 124807858618438) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1044942876427747396) (lf 1876195) (lf 1876195)) (lf 3473693)) (node (node (lf 88255274414891845003001860) (lf 8855364995867386429492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695947) (lf 8117423153333391573004) (lf 1695947) (lf 1695947)) (node (lf 909355) (lf 108864268386374) (lf 909355) (lf 909355)) (lf 3375473)) (node (node (lf 130304812916909) (lf 9298194953222417596492) (lf 130304812916909) (lf 130304812916909)) (node (lf 132506252353741) (lf 84672327663636) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367919587504) (lf 16107044869)))) (node (node (node (node (lf 1335443) (lf 1116994971095728186) (lf 1335443) (lf 1335443)) (node (lf 97318323159184) (lf 8486511193479468286030) (lf 97318323159184) (lf 97318323159184)) (node (lf 48933972254741) (lf 8117396136133673811988) (lf 48933972254741) (lf 48933972254741)) (lf 2023603)) (node (node (lf 113259362508934) (lf 9371864818334892130348) (lf 113259362508934) (lf 113259362508934)) (node (lf 12416622745) (lf 9298240002412830916708) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 990879889287249946) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756252)) (node (node (lf 1269787) (lf 15033172052) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 127558584074344) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 8117423166527531106340) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 3288670247) (lf 9372080995515052818484) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 7305586271203111387150) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 12751454270) (lf 8389501029) (lf 8389501029)) (lf 3473789))) (node (node (node (lf 1171591) (lf 117656804573268) (lf 1171591) (lf 1171591)) (node (lf 12550824099) (lf 9372081009808703979598) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 936830092662407188) (lf 119311441748167) (lf 119311441748167)) (lf 16980582645)) (node (node (lf 11879587985) (lf 9371972904725949218860) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 1022425976460066828) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 990876586725834778) (lf 69825498701903) (lf 69825498701903)) (lf 115457101795695841518534718)) (node (node (lf 4228079631) (lf 131956428636256) (lf 4228079631) (lf 4228079631)) (node (lf 5973286983) (lf 720657313635139596) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 108863462883376) (lf 57731273498697) (lf 57731273498697)) (lf 3457359)) (node (node (lf 12416589993) (lf 8855446063959214129210) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967751) (lf 90169483231246) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007367613317292) (lf 118760544075846) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1080958476085460997))) (node (node (node (lf 1384593) (lf 1144039658604183652) (lf 1384593) (lf 1384593)) (node (lf 134702322458773) (lf 1135039055815114836) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 990879889018814486) (lf 66526963769431) (lf 66526963769431)) (lf 2040055)) (node (node (lf 5704458261) (lf 138550545711156) (lf 5704458261) (lf 5704458261)) (node (lf 516155) (lf 1022435872735952918) (lf 516155) (lf 516155)) (node (lf 123709890961617) (lf 12349341752) (lf 123709890961617) (lf 123709890961617)) (lf 3293449)) (node (node (lf 2885984291) (lf 138555109113976) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 882793497290637324) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 118759604551736) (lf 136905372803273) (lf 136905372803273)) (lf 3490145)) (node (node (lf 11068262641749675245580) (lf 8265105227498765598796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62128917192721) (lf 114358739402766) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 14764720220) (lf 62129454063665) (lf 62129454063665)) (lf 1106004))) (node (node (node (lf 13624369291) (lf 113261241024556) (lf 13624369291) (lf 13624369291)) (node (lf 12013854871) (lf 9372026971011221946454) (lf 12013854871) (lf 12013854871)) (node (lf 1008925627905540248) (lf 891795195900248086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 136905641238745)) (node (node (lf 3825410071) (lf 123158993305676) (lf 3825410071) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 15235022942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 13288865862) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 99517413531813) (lf 1080962874132299828) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 107761535320076) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 118759873036376) (lf 1958125) (lf 1958125)) (lf 3482023)) (node (node (lf 130304812884109) (lf 9372026965513663807564) (lf 130304812884109) (lf 130304812884109)) (node (lf 8265082710607389065360) (lf 103364831641620) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1085497268139327664) (lf 16644087928))))))
set_option maxRecDepth 524288 in
private def p25529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d62790c65f1d353c266f782ee8d3f1a4c34f404b9e1200d428a804b0fd51c5e6078b6702523292025c04b0f6605c438b4f058ba60fc42fd4e4d8aa2173c2fb404b80961c5e0198cca8097200c0258f211e091a7634e8e4d0e2d3c1632f8f050aa21fca782c0351e0a0b8c6d085011b193c1678288048e7f1dfc39f4f218cbe3c1431b8f209e470b843e44f218b3e2014781c2e31e35012e78185510fe60b74401859f0c6e090c78d804b05ae00c45ff800d0016049c0178f1d96b604a4649404b80aa00bc005804b0066073c173820901360adc78e80311e3f2fc45c9814118193c76070884c96bf00c4017803518062d7c0948c969e07200c78f85011e06083416e859f006218dc3498f1d18953c7e781820d05ba167c01880350c6e1a4c61c8f1d8d3a091c3d186d305d93c6e3498e810d393c6621f86269e2f13847224f1585b209a2787c6431e1d3c4e2c585fa9e230b5c1044f0f806200cc11882a104cd3c360ce8b0e9e17174c1f885f49e13015c02a81509e0f015402c821e9e0b17443614f03805e00cc2fb858b04093046018803301c20b6c6084cdd8b9e14ca66dcd651a3214046ab4cc7806600d46638cdd0a02336a780c4030e453bfe25b8e089dfb197423886868a2b13dc28a4eb584720a2228ac6410aae14523d2c7a50f4e3ad23b4c77f0ed13bee2e485228db71e1436d80489df30f9476bced700913bde3b3878d0f393bd608680689de71d34376c7930dd93bc623d80689ddf0a9403446eb8f2a1baa236c34508d93bb619983ce9dd711ec774c3fb00d13b9e020804305211e063c687810c211c463cd87108dcf1e4c37347418e821b963ca86e49dcb046405f80689dc70b741444ee18082010c1464edf86ba1a1a76ec0c100d13b6e18084229db311b436ec0490dba1d4276bc6db0f0a1d0a76ac85f10c201a2769c0b700d13b4608d80689d9f07d416c4ecd881e0bf41974ecb85220a24067810d01f13b2630e848e9d8f03040ac806508093b1633085d50d851d2e3c6874a8e3f1cac38f47718efe1dc2761c32d0a611c5e3d287170d731a5435c860b055d3b0620187969d7f019c1134ebd9cda164a75dc15516053ae616786b09d6f1e6c3ac4e8b9d161e6275ac75709b53ace32985c90d6d3ac605a809c9d5f163431084949d5b0c7c2914eab82aa33a2754c5ad0d613a9e0438309071d3a961b683a49bd7379c1638deb047e090473d4ea38dba01226f3c59103a607546f347158eaa1c52750c52d0ad13a7e2d785f49d3b171435b4e9b8ba21b02742c5b106ee3a1274cc4b10d5e3a5e30b848e9d2b198c3604e938d26195435d4e778c4a08fc1208e77092d3a4620a80248d9b1b343cc46bd8d2a1af2747c1d5024a0b1a746c06100ca054a745c6cd0eb2136a744c5cd0d791d7e0aa8d128da30bc4240c7990f361c92072c5d301c911f6368875e844711f403284808443088c02f82209bcb0b9c6f24e878cc6115617386c4889f115430e844e9d0b174c2c94e8386f20dd4012469b8d2a1a6c740ce591cff1a5432985c90d71149e27a85269cfb13e42eb832d0cce14da4c0c63513011a9631a86a48ee706dc0d885168dab13e427e81988afb1b543b9857c9cf70df473b4e7980fe048c73bc37b004939d61b9836f004939ce10985e29ce314ec2924e6f8ede1eaa736c4fb09fa0092262c655098a1ada735c79f0e771dfc39d4e698b3a0f541b280870719399e2f18e658f321e6c3bc47298d2a1ca435c4e638e460bc23bbcded0eed39862de80e49cbf171472ec6950d71396e27b85b701c9396672687a48edf1e343b74e578b323956349869c9ca7103c24746b78d2a1ada728c11b0555393e20784569c9b1e9c3cb46dd8eea1b72725c23d0c4e034c1454e4985ea0cc2723c0430a560662135c033036205840c4426184c218641354e45817e056a047c02f03ea023a066c40f0921032e06680cb0c4d390e11982c29c8319ac07c4e3f84620a2a71ec0310c8603b271dc351077e100267dc33f069233ea67ec031022601a2297c4f90a5e164a67bc161030d33ce02282fb06da0cba1a3c34719fa0cec67b434786820d1c67940e5839e164a002c0c901c900060028001034e05ca71cc3710b2538de08b81509c6b34542ef8d049c6707ec7164e319c5a02442de82029c5f02e40a84e2d805e023a380c7950e0138ae08b81589c53073c1048203058e01c405d80909c4f05c43674e258b6619143564e2386be01a239cc0c701d51b3e25483090c72021c27985090ece1b3c0f1c7090e72078c710c57b071d387e02e847e9c3b103c6fb84971bfb0dec19844038f4e1c5a1fec3fd00c2100a0abc157092d078e2d481e28c7713cc31d85a31bf9386e11982689c3313dc28a4e178cd6189a70ac3710929384e30b84949c231a5417281211c1f071c15947298f620bc4369c6d30e51383611c86269c1737b43ab430f861e0092704c40f1c0f0ddc2474e0586ee125a701c2390585380634a86bb0d7a18042b7869c9bf30ac43028df89bff1ea438cc79b0e31078e04381e29bfb05c42844dfb852a0bba6fcc2b30ae21a726fbc3771beb103c24b4df38c620a5433a4df185ea0d3c32083169bdf1c8c6f6c7a70f4937ae24a8625058d37a604381349bcf12540abc415082e00920aac15500ba055a6f2c6650d8d159602e8063044d158e2b180670ac9) (q (ReplayFast.packedGroup 6 0x1a8c72c86ba9fef199c3134ff587d20db47d9c5d71f653dc631b8f709fe719643624ff180de00927f7c65b0a6d25fe31b863512fd3fb631b86a29fd719043454fe988ba108a7f3c1830a2d3f962d3889c9fc718dc34f4f5b8c563d6a7f0c591040d3f7e03181528d87184c30c86c30b160b0a75ec12502460afc75e4fdd80c20c527edc119090e01840ac4fd9886a37023c8c47d0f213f5e02e84069fab04841584fd3846609920fec1fd0b253e262058f889fa3060c7e7c5b70a393f362da83169f97102c2114fc98caa116c7e3c6bb1c1613627e2c1cf05853f0e11986269f8318d422d869f1f7f1e6426c4ed79dae0f8a7dec2e30d753eee2cf86330d453ee603c80a09c87073c7214fb7822e01a2773c3711dcd3ed637c81349f670cb41e24fb18bae185c309832d0a6219fc2264faf8c6a195422d87598eb213627d6c2f906253eae3308fa98baa1b027d3c5a71ca93e966ff86ba8e571cac3a147598eb21d5c3668ded0d4615bc35b4fa38ed2140a7d0c15519e13e7e29c831d0a613566070813298d3356421a8c689f3b14e47cdc4590ce13e6672c8e549f2f05940c24f958e8e1e827c9ce551d820ac225ac4b51ed13e4629b8531036e15b2192c065081e37dc192846f089a113c7c7c0cf1c813e3620f8c489f170c741e24f8988ba10ea7c3c5b30c8a1aaa7c2c7330f0d36fe1b08dbe9f0701dc04d4f818d9a1e227bfc11b090d3df60e185669ef718b429e86729ef3060c2b347058db21c140c84f7780ee02827bacd151a1619bc66f4f738a7a383e2d08e0e9ee3169c3514f6f861236ba7b6c64304c93dae07886ed0d95387632e806308ee1a3c70e868a9ed316e43554eb180ee3ac27b3c07701393d962c186aa9ec70fa41b683c49ec319643604f5f8a7211643474f5d8a06108c3a3876a9eb712847acc5a50d453d5e2dc84b30d553d561bb84b1091d3d4e76082b29e9b02dc04f4f358b721ab277dc5d91d293bae06081529dcf12bc2474ecb8c7e1a22756c1c10acd38c631784610ce1387632085669c1f0c242814df98cb237762ec86c0982302d404f43c78b120f1a3d3c2f506651e6e22e86708f2b00f47aa4793848630423c6c03f1ea51e2e27b8ddc86f3004c1bc478587f23baa3c1cee71d951dfe0178e308efb1a4c6fc47758cae3ab23b6c0451c391b3e2d486ce8ecf13d47a647658c3a3cd23b0c4f51df51d5634b8e0e85671a5c159450389e6140a291c4f50a4505d6015817482ef00ac0bb4173805605ca186c02d06190c2e016830a8113009c04440f1807203c2071c02901c5026601b8098832700ec0c9419180760642191c03d06450c8601e83208d771a5435d452589ea1492379c79b0de51d263cd87648e671e9c3b647318eea1cca004c78500111cae3c287308dfb1cac37e46fb8e561bea3a3c7610e911cf63b0873c8df31d8437c47458efe1df239bc78d0f151c4e3c687128e6b1e343a3472d8f1a1d9a390c7210e891c3e39087348e0f1d5438747058eaa1c1a381c7550e050dae3ca836a8dc31e5439646c98f261b2236fc7930e0918463c1861086d71cdc1b540498dc2012236cc6df00911b5e36c80488d971b5c02440098d960022738c5c309ea39c2744c6951d110abe34b82ae85631a5c15846a38d261a8a350c6930d411afe34a86be8a0b13cc282450789e6141a284c4f30a11389e2d48e269bfb01146fe4f47807e3d1a79fc4fb1e7d3ac601f8eb099bb13e466e4f3b87d63cea79bc5af1e6d3b360228ecc9c8301047204e478366391a047c0bb011d1dce27b87729c93011472444c58b9a131267bc1b119ed001601880049c6701c4719419980860662199c04506650cde022833686630114198432f808a0cba19ac0450669061e0198186812700bc0494091805e02420b4c4fd02d10bfe27d82fe81d700c407540e78062039a050c03f014114de27c85368e7300c439c40f9808203e204fc03f013d026e01f809a813b00fc04e4095805e0252074c03101d103b601880ec8a2f13dc28b451b89ee146a29ac4f90a6914ce27c85328a6313e42984185806606120c6c033031906260198188831700cc0c54315806a0c52189c03506250c6601a8318862f00d418b431b806a0c6a28cc4f70a31147627b851c9e9700fc7a545158b56145236ac0430da937c601a8df08d931b240044f55815e0cf477c4f53813601e403d85929ea3352c6a2866f1a65222e4ad821311150bf619984fb05fa189a7a7c411082600927a6c5c90a493d2e05b83bd1e8d3d2630a861b0d0d3d1e03d809c9e8b132c2648a1a9e8719042ab86869d8719742e984f90aa23b0a348c6911ddb01142274ddd89fa163c0c482049b1f0a946c74d279bba349c2808dac86f300741bc8eec8d231974227845105fa0cc2347c68f0c261a427a0c11902b53cfe1a9835905fd3bc623c8ef09e7b043c086868a9e77174c1b683ca9b23197c773829105123b2c07a8d8f854601a261fc65f0ac20a8c3444c3d96ba30040978cec972f30fc5cb83b518792f3e5e78d91076a363a79ccc9f18be04e45dd4f378ba60fac2fd4eb79bda1d8a3ccceb70f311a76349869c9e6b185c220868a9e6718cc2cf8e549e63073c102470b8efe1c2a797cd1d1856091c6a74f2d82b22c0a795c12915c93c9e2cf8f028097012c7934f298ba617da793cf0f0f8d3c966488bfb0252) (ReplayFast.packedGroup 6 0x2efc1238501101d0a161bb83ca84ff2ef4085803b178600f45ee8acd05020a1413f82791c9603e4224844b0c4d43d605d8e2ca1e708e4334828a858708fc0e982c2a1e314740de8e18a1330f641eb88f89a6b18b484c4b7196e2346c0ee8d34a1df02ec06183a8a1db02cc7c150eb8996130c48750e98b22074c748848ea1cf0dc425784929cef189473b50e58b22074c0ea8156a1c702fc7a050e185c61a6a81ac4cb2069437e1b8848ea1bb06ec0c650db8c7e405a86cc5cf0aa217d23c3c7871bda435e171901aa01b16b4166900c8bff197c14545fd8bfe15fc2fe50d58b5e0fdc2fa477589ea1dd2869c5d11bc9434608580f8a19f3e9c732859ca19b1a8c865cf810ce1432633186c4a18f148c338831d08b21132680c4b702aa0ff41ec8d00a18b18fc7ab50c38e661e5a860c5890d8139de24b837d1ced42fe1968667089942f632f8e0ca1770b8c72e50b98a8e19c285bc2e30d793e366d98f8d1bb142d61808502a167066414450b189863aca857c377078942b629d85c30b3942ae3c486709f0b19c47c28522a15339742bb82ae88331c4c39b87810492106433a4e738e6e1dea2cec59d1ce5429e3328e9aa14b174474a50a389621aba850c66f0845427e7d6831305ea113284ec1bd031942461ad831a9e0312c43554ea59e020bb26f5c66520dd1df60e382ae8eef171432685470eee397238cc3e91d490c3e79985990b8a0c3c35084ab11ce395430082e11cba1ea438c81210ef9235684887ac861f166418786a11caa12ac300863711aa0b2c2e288810fbf084c394c2e30e510c3e2cc8779093212ac2568e550c5218dc46a823312421f7c3ed88fb1bd6048c74785b52136060c0be830f2139426e119909aa13b0dc474783ad074a02f4716509b9c36098c08980e68ef3166435047498e921de284cc5470a051e263a487889f473e8c3c7509782323baa84acded1cb9424e29d8502a1231d142f1508f8cbe0a8471f508d822a11fa7f3c5b71fcd1dde3bb85e0a11712743525089a10a043c07c844104fa4112843c561009601a2842c0d101a6411633f86790c4d03ce00f801901e64112841c0d301a2189a840c06f0162026a83fc0b302a13fbe06280e2875f159c7f7856c874f0ebc2c183a6a0fb0e8c1ca8592a0f3044407350778b6e145a80ec027015a1b2a43fc5ed0bce164a383c6490a390f3620f82f306150f1e1e383cc842b1b64383821882eb085468981750cca3774260887e9fbf01742424ec7873a101a70ec06700c611fa666c063203921fe25e890c8faf0d5419a47d18afe16241d546e38cca37720bac175042b133c0aa419388061c8c177417582ea3bec371821503250f762ef8de2842b018c10b82151a0a38d41eb83dd038606dc0de87d10faa337c6668ccb02ba41f438241938dc605d477d8fab0bba21fc6828d131c6a0f5c26a87d30fae342c1b0819300d238742b5487f8dc605d41098e950b12162c2bf8efb1f56018410685dd1a0a38d41eb83d90ace21fc47c808d0752144410246e382ea084c10b86631df6177426783fd06fe344c7638405016e02f45de8b6700da022437186e709820262763c35106ba0f7e207844c861b14ec18641938d0a15aa0bacefb0bba133c0ba90771d8d05d62ee84cf20f205d41ef819282eb41e47ef85dd099e05d41ec81929fbf177426783d703273f7c6824175a0f217742678fdf1a0a133c2ee8fdf044207641ee8175044a02ec05a8b67177a01b404486e30dce02620bac063033606fc0e081b90366337c68a8ccb199a00ac0ae803b20fa1b5c36587010dbe05d429d8192a0fb040c07f8c0f18c641ee06380e69fbf02fc7ef8224a0f3133c0aa8cd69ccf16647334ec7899e3b1c66b5077818610140338224a0eb166431b8e54a0e708c482b439f8cca1b121c9c5bb0c8e1aca147c393073e164a143c28f0c3e0a1a838c0d50c4d41be1188626a0db14442b6506b885e11fa834c0c901cd09ee13d82710c4d419e2888316a0cb0cc42a684048dd301c404846e58dca1ba2831c23d004902660368098a0c301bc058809c8d731c9439187191bda1ae2306c6230c360a32303c6070c1a417e72e8dff9bfe0aba82ec07320b702f4048505983720622733ce670d45415e32f8288a0ab18d424e869ea0a7103c22850518ade3972827cef70a05413630582aea097044c12982aaa09319a429b50478b4e18d472a50459e9e1142737c6531cfe39bc3b050438c4a11423d3c34f0f4d410639b87aaa07f05740b9503d83e2061a81dc0b5043d40e611c8e16a06f04540764e2793362a8471388c8a06b0b8c744503388b603842058426a06302e404a502f8166027a816c5d7032e14da815c5d70b252ede09c8bb6a0530384124502785260bba812c62b0d3d408e22d84d8a0431684801501f84560ac280ec05d04493bce23580c51de603c2234cef308d1406e32686baa03329846ac899a94bb2974520846114f5297622f845b14b9405e2dd82cf0d59401e32f900687cf02b41f387418e82022280ac0cf01f13db61508f6ca0271ebc3d086bd0d7615bc30086a2a00f190c80350118bae199c19685309edb08c47b6500f8c6a1a7a806c6470d59402e31f868aa01308ec0cc500785421a2a802c6490c4d3f962d28fe4a0070c24284500192da0f4c4bb4fff8572189a7feccf1194a3fee15b8ce89ff3))) (q (q (ReplayFast.packedGroup 6 0x103c7734e998d62160c74c50e9803607341014f999f323972774c3f91dd11df6115877c94a3151c52850878abe421a832c1d521d1000e01e80029f970d448324fc1893a3f027e4c4bb1f910bf602282fc8c0f18d47e540f380ae03ca2b9c5730c0d1e2e2c0878aa3630d5c8d84edd80823b72802c4f72009462e1bd918aa26702d489943cd867e0f327bdc64f1ef5473e05d91cea2ef06f48bb51bd837a46f28acc10922b141b60de906ca27b0d6c89e514d89ca453281fc19d207d20462c088109a6b165c69a5073854241ca3bac5cb0ee940b6334902c8133029404c503d837240f27f2c5991fc91d9e32987668ec3194c3b0472f83660662037c06f0e5d476e088906884bf00dc12f480f869e203a7e8c6491fa139261a78e4899ef00cc67b51ad846e46b28ecc18f0511475e20182aea3ab184c74d505f8ade15c482f51d3873a17ea8e8c361090d3b460df8ed0a39f06e40f88226a39b0d7c2f981c10ad909660898258a30b0c4c8c28316a3970d2405786caa39302f404a51c786ba120a8bbc35b22ed096612c915280cf019c0308224a38b190428b51c38ba608928e0c5d30bf246fe2c183caa37b14440c451bb8b6217e28dcc0bb1b7946de05a8f82a36b02f41ce86e8a367005c18b51b1806a02f41cc8069002e0c528d7c65d08ad388e0e08e2280ff01fc03e8592a35b08d401251ab8ba60db42d78592a353055c8d3c12300493b760858edca34b16bc79d91a3816a1e327e5c4a71f9546861b283889ccb39942f2519f8c7e12d28cec6170c3a1a2a8cdc4fb09f2188430d844d23330d441985197822205427efc0611fbd1b762d986dca32b05ec0b44fcd9f9a0eaa8c9ce6d1be20bd4313823f004946463cf87690a11424e2cb9092a31f02cc7b3518d8c3a0a2a8c5c01d004210540938494a31318641454dc9817236f60388e2c93b312b425589d897c32f846e483b51b79461e2e7853088d73a8c3a8846a99e70f1c3d3916719e6175c1e55071865e450c19940d781ae41c28c2c5b50a2d458e1799162851f0a3c048518386ba01a28c0c35107820cba0a9c4cf02a5449605e9124a2ff13840a9517d87820272105c4e10232121a100c2010b0a082a8bdc02120cd45e608c83e2a2ef14442b45175803238b28abc11b22ad45ce1ad8316a2e30d54199516f874202428b6c11b0d0a0d84241516b817202428b4c0b91c5940161189004a2cf0bd41a78312a2cb0d6423f5163867a0c828b0c1c300d1457e84180f8a2bb09f41418626a2b70d4c19740b180de02c40485159818e03e2136c27704da189a8abc1c30555455606491348027002c00980689c7b38f407351538196039a8a8c33d07660f828a7c05d00c2121a8a6c35d01820ffa8a5c2f7062945260748e3d9c7a032a8a3c1c30ad145161f98ef0a287175c299514187d2088a89fc07300ea164a89ec5110629419e1ad9066a27707dc11051018b6244023a0c10f20291cbe0588e2c87c700bc05c806886870d0c054838300da1d041f143bd877a0f0c2c9430b86760bcc190830b0dc21cba89cc5d90d8d44de3158e5487270b441c94f0b85f20c620f2c5ab1e15077e0ef857103c941b61ad906c8e0b143c135403b82ba00ec3825135822a039a70fc0611c3d1cc60e181bb0a2d000e3988ea300060c82711c0c31c4544ce0cc801b0139096612c90f6a263191c32281888407080c10480bb012144be15090f6a25b01dc7364f0d85422f0a528c54314a1068e0d18f0d1615416627b84fd20b144ae08a8486a0f7042483d51298222056a893c0b902b544961ce8090960b0b1c17441a989ee13ec89241a38352068c5824b09805a00ac584512587420c62891c0b504494486009804d0121447e57d8aff09aa2be288ec05f00ba0aaa88dc06500ce0aaa3bbc5970eed446675d86150b763c0288bc10b02a1204602a8810a22b04440765113856204cc37c871ca223294c29d8a58a21f0324075510d86ae43fa885c4f709f2070c2b4806505552f0e27b84fd17854426086861b0c421142883cb39220b2cd43378b169ebb16841848f5ca2072c8c20f8b34a20308742fd50ff89ee13ec18b50fd872e0d5c18a50fb8a762ce287cc61b0b0e1b02770c61b0c463b8287bc11301d93f9e27b84f914aa298429d8a5a9dbf13dc27d8ec786b20c5a750c0bd1d8d392e0cc828c97d7186c30a835f1dbd2f8e26484cb14212f0e0dd8188977f03b456c4b3195e62bbc1238ace95c32ca4598843515c1217627b84f91097019403185669023017c05f80b90f15203606184048dbb191435944698b8a193472e444b8c923f9a224c2ab0cda11a4078425f8072097c5d2427f8dba119a12fc03b178600f45ee827f04f22f2422486430c92112c5f1880d06aa0d3c5f5825f17b12036324864300762f0c01e8bdd101e2f6442e8beb04bf19bc408884b177e107c12f8b988897043c22283530905112601d8bc304f22f2413f803d17ba1ce45cc844b17c6043c2228353090637c4320867f17b209ac2248bea88971ce45cc803b178609e45e4827f007a2f74406841f17b20d3c225480d80762f0c4068247177e09ac287864117d619bc425444b8e722e6413f803d17ba37c417a880f0a1a112c5f5485d836e3a82408c66f0a022172407c2f5062d112e13f803b178609e45e4866f1096204420f824717b22efc28983168893) (ReplayFast.packedGroup 6 0xa4c80192b50c9224ea95ac62f04ca036c95a84269e774b644758665081e401479d8942a0070a4c184862f0e5a1cd48018e0f02d619bc13080db08593cee3178f590f3e1e743cb87a30e6a100c36982ef110a1da431781c7055e183c79d893aa5b3129c4a152d78cda088c95f8a6e970b15e447f46c988ba2e12117c4691d6e492a116c22f045a1b2437f8172a5ab0d5c2fa52d388ba375a968d29b127d1a566238dd7083e36ba2b9c6950ae54b3e3348cdc8af315e4496845d02aa4b3633682231a154b2e5368fa7115d3ff627b86451c191a5e2e285991f3115e62bc840f06e21a5c1718155092e047c7fe50df8a8e34d420d8670a12b42543cb50a9881e437a3c0c4ab0d3d1a5e34b82e30e4f0554308c2e919e115e634b894488330b843268695083115ce2b986110f021c7c3d590a888330a541158727083215ce2bc85728e4f0a54170872705dd4b2695789c2a58f173448740899b0235c420f8c2a80db01b40528088a5730d6424352ad88a2113c20883309f8b06cc10f4ec181ea4742599c5cd1f311a5e49e8371214e19b495c8ec10966394c1118f571f0e185c24a811f0d2e24b4475845d1f8a4a6c4c6c2211a891a5e33682230c5e1a5c49682df0816117432892ad16661c6c39b87810f3608ac2a3898ca58304940918e6ca54b01fc92b4ec18c5e3b044a18599226e1e7439b92a511ad3b062078e5321924b0424b849905ba250c08f869f1d824ab2962c0e118554b0e95d89b6a583432417388eaa57f11746c0493da572429c3368155127a088c95e493d82aa1994336840f1f5640142b18d150a8624f295ec92d2577117468552b9a14e24fa95bcd6121ee311a95ac45d12594ace0aa8d0aa563048422e8c9ca55f048465252ada03e235a240c48105dd4aae6c28bcb028e31ca046c3eb01194a2694482c8a5530aec2c952a78a9a17e2952c29525471c4449652a185be0aca916c5af07d648b294fc3eb06da0ea271fc0ef1c7d4a761ab831aa537084c4424e3f852638fa124c22b05be09227e2c23905ce0b3c7e2475d8eba1372923d1d106c2491a94cc5d50a614a5e1ac831a8ebb1d143ae5209806a00cc28e4517a412145a94ac35b213d4a4e29c90109eff446c7bf4c1f8816307a948c16104094286338841b0a05104e07b841301b13cee7078309214102361b685d30b5e0f1479d880f011a0ea2947c08302690236045808d01354a360908134a51716343135289839e0b6a11bc235046d4a1e2eb8530a50b46b431344f58c6a1a4c20584f4a0a711c432e9052830b19040c2528386124682940c0e1102549fe45f853b118949f632d8530a4f7040c213527982722f9293bc043008a14da93ac591040949ce070926ea4e319247e1526f823e04ca936c161033149ae2e185430c9e1492934c2e71c85499e2db8518a4cb00a4016842aa4c7150c3278672a4c316d428c525f91ca23a480888eea4bb048492e46578692041c23544f589ea195a92ec2df203d48ee09082df2475032e06580eaa4b70ddc249525987aa468292bc0d7024d49562d18502a0530a54814525386122a9a928c40f0c4d1e6e317879a8e2318bc3884fe988163fa2927c5c7248149361bb8592a05308ac814524b861234d2924c11f01991e6e328879aa48f018c2b6524584ee0962921c5970a8e1782920c3d50bc148fe2e385470b2e0c241ea8d350e921782752cea50ef948ee91d8754a47b1d54109923b8806398a32bc6570f0148e60c782930511307e22e8426883318bc20c4c1d86b20c4a60dcc1d1836307a104c5830b22082290fc36d243d48de019802f0401145e383922f0a2d48d600e8021024d48ce7e8844b200a0be491752319fa2112c917c35b062548b61b683aaa4270c249094e398b5e38e2915d11d1c6d48a604385a903c1489e1b2838e96bb3254600812916b9489622e8a8498ab3354648813d18a9354e0df821e98b32ed462c814719cd317e0978ce48f2b0ecc3ca4c1d983e10742108d52849318f4070824897772eec62f81471a19306e60d841b1839488e5f68c0d028e2e4a5a6cb651676051c5a65221839e08cc16582c69c870b2c721521f87d20f2a73bd0e51cee0b1a90eca9f0a7a2aaa90dc547155d4866887920aa42f33348fc46e58dca026290ad13f0121080e10180710411484e2cb85471a6a1d242f1521181760252907c57f0b120e92906c2f706311c963928cd2a41703845ff520982fa0092390c0490e420f82903c061240b01940a8472597f604ac64847118ca2117433a424984920bbc38887249abb357444652038a8e3552900c045065600920dac1b5033147fe83d8266a3fb043c07c51fb8aca47e605f81509abb084c4ae4d558a862a7260fcd5d183e107c6aa51f781c2266a4c5c45d13153a46164862701ae049474847738ee606628fac063036a039c13350f1a1ca39dc16441858a3a43c40c251f38c9a19545214e9385c6132474951f18b5e174c1b68f3b078a01bc40783a8a3df01c404951ed9e661e5c2018ded0c66167c7c982b30c1615dc72e5051841a17f273dc59f0c66141211bc625046e39ec24b47238c9a18ac39287230d9a37b48288e54a3d70df401251e9832e05a28f3c41506f6123a8f2c3711cc1478e2e983ca91ab17142cb84690a8e23528ebc7970aee475a8f0c1cf1c05477e1aa832e81cb16c41bb80e4a3bb)) (q (ReplayFast.packedGroup 6 0x40c400c805d01d21c92240c4811e65078e04385a903c54c268ee88b4a60f006402e80e8a60b39ec77b8fbaa16b0eac8dc90b4a5f716bc97d50f989ee43e2981c6350f01478e1f891e281e7013c07952a78b564a9a938c4f724e1408631c90208a4f194c29349b78c6a26da94fc5af253d383e31c8e0ea3d308ec8f44449820211228c9c045232500ee015803aa603017c2b652ff926e255418f8918a5333434606812f16c943062588ec90d563a5c30990c09d9315fc2c18ec90d8119863309298a1ab0fdc1d583a70fa20dbc8b990d4a5fb0dc42dc84b31d2d4bee1fb85fa92df12a4255896ea5f312ac25489e4a5ef191c7b452eb80ca4baa973d2e71f7548262d99208a5eb12cc85451a1861246822a6c54d0a314bce20d8c388f1314f47b987891c614b9e29e92e6a5e3103c977c3771c1242fc26f8fb2a3430f4c8d052ed8b2e151c85c8e7325d14bae02e840096ef47bc0438b76a5d3171c1eb85e0a5cf3e0471852438b8e0f5c92152db8cce4b6a972c2f506294b8e1e885f8a54f173c95350b58bf20e9429c90b4a37b05848de52e1823e381296fc58907594b7632386aea17318b485c4969893e13621ecc3d912d13a662588e98a5b70cb422b44d7897e0f5c26b4f658922124c30b8f64a5b3160c2c485f69f6b3ed438e41f3a46a0cc20f3c1e703e6164a96bc5cd1231472e2f185e1239619c2969c3f70bf94b2e1fb84eca593126470484a913a94b162eb83c4a587199c22852bf8f0204847a9489191223a5295ec4b7091d145e3248516a577417c7cc52b78a52115a95ac0db04c13fde27c8ff69d2f3a5c35550df8c5e437a958c5b10bed327e2e78c9ea15718bc18490aaa547173c38f4c1f8c5e307a943c5990d45426e11982690192426a931c32705fd3fde2078ff69e6b0dc42598e971e693e7e00f812687770d942f08f9f077547c60708b44a3d7103c24b80cd06e212da64fc5ab193d42ae2a390ab1a69090688780eb04820b127b9c62f1ee53a763268e9ca2670fac8f850f989f2158c59c506399ee0a32828c669250d40a6038916aa00b021c18485a30ed21cec3858e0f072248a429c83d120a13e963b9828c9c230b9470884c91f493e7620790389e7701fc0934d6999ee0a1a683d23924c5327e2a685f6811b382404684b6970b162c1034a6781c2299a599c5b1040929b6312893d06f6125a533c79d0e6a109a496c4c91259279e8f391eb091d1d9e29e8766934740447ce90be92d716c410345278b92149a38fc65108ba102c3a5873708763e7c3cd46c98f3a3eea2bcc1b32265092638f82490d920b3c0e78239058e15e488792c513452216442896a93bf199422a49cd84464aca124c24911d526de2538f58927b08ec8314249927a09244d1c57911ad24f62bc829511ad225e9068f0b092d15e63648b130d9215e41658eaa8af319b449e8579096e2e144d18223112e12a46eb845d14da29bc4db8a6705c247b408f8c9e912f19b411184b713be225c4f649a38af212dc7048b85127a18bc4d18579095212dc79d82e91b39268e4f789e713da268c4e6864d0b3e0b845994b858af212dc364918b24612c4e32385bb05a21ab24bace530b123a5245bc0b71f05226e8648e95056e22462c48df48d9319b4364822302aa4af2442c98f07aa25d2364c8850d920b4c16d8579081e19ac7fe8b131136224445b84a9052a038418492b70d4e40e427d831916452c4e44286c905b60b4c2078b130d4e3aec81c4b13881e15e45c2808709522e2c4e1c09323de01d424a498da39248442fd493b8cc6189a457d1ef16cd225e4ec92d28d931b2444282cd0e3f15e425b815511fe12a468746c98d92221416c866d02aa0b8c44b82231276263408f871f257622ba4c6d029127719b411181552585225e0aa8b0316251c7e2bc87550e3a1c7c37c87b1131a132480d46c99ad2225c08f85790d92270c45e89ef0eaa12a4043871d0df24a32364c88505b2191c11886650d92122c87c86268d93055444282d90af219b449d82230d92226c68388ae8d93221416c8647247a19b449d82230af247bc08f9005134626dc25480870d9148f62d686aaa00b48f449f498d93be12a4043928c92772c4c2c68e52912f05549648155110a0b643369005044624ec44b92b1115d24ee336888505b24014111893b08ba40a44db493b8cca3a6c49d898ca05305549574d0788ba12a46834c9f82aa277c2548121193d4016589858d1be9400e22e84c91bb13cee16f82e31385306e01a80311835145e90485169d4b093c3134b1986ae0f1249dc213127d2216442893b0af208e4747809311fe021c5b9493b927623aa589c40f0cd62c4a4c8c033006209a249dc93b0d6a0ba44c8893a9627191c837499185c20554670493b9ad224ec2bc8b13138622f4752899125ae103c3358b189d4b18bc3be871b0e2640a258cc9ef0c8e08c48028627151213ec184831916312c4e4758885162619b411192bf12592c4e332840f1d36088449f929b16263cec46b82951d493cee3238dea8d8f198c363493b927635a616f88ea92772e143178d691276250c2538f590f2e100c47588850efa235a6b4c2e91ad124ee118866d25b23cec111893b257e26da49dc66d044615e449d88af08ba12dc6be493b8cda088c317893b257e4b2a49dc1c70f3a1e5c39b8403055e183c95187350b52) (ReplayFast.packedGroup 6 0x1cae80280871c411bde0e786f6842b1af435d857720990846305864312820844170896084232abc305818f0c8625848f68643124e063c30b811f04ba241455784a7041e167c314860b12c23c6c4a985cf1e661e8c369879f0e76125c10a83630b06167c1848211071214e497146f78b62488416582028c174754107408d8c92191c04644c582aa12dc68744bb8e761bda107c643041e249a159c1211f32182c7c9420f898a083c32186170f4a0acc77384bb0986288a25dc20f098a13243f4820f097617140c78aaf098a185c1598371091e12647dd879f0e8a1dc43b48ee706fe1e942cf86430c5229ac7358a8b0a76399c28185e10ec202bc8b1872b22a11fa610784c3098912ee262861705663b9c107864309862a3a159c7a5098a083c32186470566133c25d87e914f63bfc51a47e9955e0acc3218647099e12743d287e91a02274a159c7a50c86191c30b894d0566288a4a6c7a50c86253448b45e587b60e4405585e4929b2abc30b8e070932253497889fb031e190c4a98fbb0f3e1da429d8e0f120927ee3d2818f155e167c10786430c5228d44fd92f1094e4384554494d8c8624d426284c9041d1e9610784cb098b191c5008643098a2a5455a820f129a28ec1eb849f0f4a40d24a6c6471402190c2628a95041e2ad44a68a810caa116c745c49f1f8d25363218647031e1924735894d1d13158c6f14a01831e3ebc1078ab50b8a1e5c6f68ebd0d7913161078ab5031e280455784c50fda3a2432189049d13063c3248643095e3a223f6c597094e0c243f689b69d1324d48ee8e53120a483425383091b591316500818f098a1ea43668fae955f190c323895e940317140c786490c86191c30b8613216e1eb43d487690d9a3a247038ee709323eec50083091c1e14e429d91cb155d3a260c786430c8e3ebc51d4ab5841e063c32486430c263a2455a879f0f2e1da46f68eb3155244cc4fd83091c1e14e47458a352397175c6d9c531101e36ca745cab50f2e37b474551338c2e3b9a55ac6430c8e2ad40c78faf89563eea745d035041d3a260c786430c8e2ad42cf820f151e422c3cb8ded1d1628d47448ebd85c6083a745c643151e083c3238ab5031e167c84587971bda3acc4a8849d1cd63ebc53d4e6b8bae0ddc32486430c2e184c1968fb3217e0d747c8494d8a7214ec8088aae8eb3175c32486430c2e184c85f832d08de3e421c6c5c50d79083e32186170eb20e344a6820f1dce288a107c20f1347184c6ee494d871a083c32186131bba05d451a49218982167c2529314871b0e343ac89018c86185c7738940871b190c49384c1031e24042cf849d071a0f5c745908a9203191c3218ab50eb2083c30b8ee702ea2a523acc6430c8e257c3ac8643124d1fbe06184008fdb39ac92c47e98c8e185c15947598956083c3098ddd071a063c321862908aa24142cf83090bdf496439d879f0d4511563218916871b190c4ac42b3896e381a108c4a71c1e3bdc351420f8c8625820c7c643031e19244a5418f8c92248422a894d031e1d64124418f88aa0b8c4a686490566221c2d384ab0fda1fa42f787971bda1e7439b879f0e161cec26784550c9a063c72e84690aee15d42e68949122244cc3f78901125e021c914879b0e220e34108820f05320d2c77c47ef8c52185c4d142b38bde1e5c2018ded08aa193432486170c2a0acc4768e4305ba397423485cd1292039448842b385c239742bb85cd05664b8448845ef929a18a43c0445588aa3eac0c7454586e2125a293c2bf1d7a080c0bc8e7888ab19244a742c38bde164a10ac20d05e1063e324818f128e253c324894d0c261fb43f486290956072422a88ec83931a7c3d186d30f421be43cb84030f3a1cdc3cf87450ee20b7c946812105de0acc1788755052e0a642b88577039202ac32791cb042a1514231867084bb12bc70a418f8c9249ac12489470c2e19244a693290fde1fac31486131dce24042d284a7136e1a6c3cf82dd0ee2476422c845d125e1144226831d0a4e1d840c7854312920974265891084bb18641f885d3050a37dc1938077019e049c01282c303a609740b451d98c2e4ca47738901136e1e7439b879f0ee2129c31485a50d360b7432686190c26433433a89490526132c48883f106ee174c1e2831d23b2149a994ceb30f521b344db8ee712011d662618758a4d719244a38461129a127426786490c8e18a4866894924d612f4260892f011a2442935c49d1f7e4152866c64f0b32150c86650c38b3249ac86186a2811b382425b808d226538fe1718fa0887b18a4309874b0e6e10f471f8674a39749ac2a181910dbe472a4a6c6470c92253286fc7ad0f561da439b90dea64f132c6c551118b8e246a528ca5122212a8e2a1853b15454c962ab85fc83b7076c1c7532389623e1a990c63f1e01437e32690de9f8f0b8c7e34759893a18d4230864d0eb14c7e2ec83c4a63b171426486550d6d4c6e1e2931986a60cca811c4bd20453f0625e8fc0a62f01dc0934f09852a3c2298ac6331d161a8a784c2e31e12406a3efc5c50fbd45861af91608c630a5431886729edf12a47b7531381c212a462353118c9a1ada987c3091b6937d61b88df4a61b103c7aa51c3816a468c8e1809ea61718fc3554fa39a8a306420f8d3a8e4b33e4685841f181d16a67bd853d1f450016088800481d3024c04a91ef2422)))) (q (q (ReplayFast.packedGroup 6 0x63c0468e0f061235c412a8d570cde36ac2708cf886cf184c3b38a7f230e29e21b1c3b11b5e203c906831b1b86125403083b51ece2f9a14cc009010a2422117cf81226d03767df81e0810b184c7d44009811a00240c7859f06d2037426184cb0992193432186290c2e02141b183670612129c4db86b70f3e1e743b4873b0e6e383c8108f73071e0e242a4854b005608bc0568ef908ca0a6433a4367810a0ddc04680dd0c2e0da426182491dce132c47c4085811a00240c7859f01ba185c1b484c304923b9c26584c90c8618a424784991f761e7404288fd11f222c4481840d0d350216046864d0012063c06e8617091e12647dd87971bda1e7439a879f0e761da41b484c30492125c2cf8ee709961324321862906121adc70790211ee615242a5802b03b608bc04283890aea42ea042cef90146021405486e91f062cf2117c7e50faa22c43fa41db88ca037c216400986d202340c7864706ce00240ed822f05ca23d20edc64712b612ec0048369031e0d9c18480dd0c2e023426182491dce132c35a86490c8e0b8c48c83771c0a0c948f1831b03b512ee0048369031e0d9c18480dd0c2e023426182491dce132435a86490c8e3d144de83771c0a0b9491a822f063229f48f181db85d23e0c0598cea82db042c228400981ba132c3238919011a193417180091cba15d430b86470c860374265818f06d20d9c0b684c90c52230445d85a10c2a381c70280e50932047c37988b11186076c25d8ea68de716844598ea7097637a2004c6170c8e190c06e84cb031e02341b4836705c605b42648629118222ec26182491dce1eb43d587a90ed21cec38587350de6383c810854b02d61bdc0048e071c0a126408f81db116237a445941db9bd2230a004c02b061216847a28837114e4b240438ea703b600221b3c0dd0c2e02341b484c304923b9c26584c90c86191c4ea89e5116227dc171836691830c2432685c50a8e34d490987630ed237b43c78e5d05d619ca45dca7d146e22c4555416d82da39fa458d2f120224b6c76090be86cf02340c7853d0c9a18a430b861306cd229622e8607861226dc7ca86068fd314f47c247a58b3e151c79985c50c9a1e7c3ce87970e8a1cdc6f685e30ce60bac23446b7a496182e77b89b68a0b185c309907b01ce11cc228442b8a8e49021b4c42b06d2247a21ec2b71bed10ae26180dc881b0b74305436986d2063c1c8859f01ba18a426482e3123a3c6c978892286d3242c26580dc86cf39bc73f831d0f56113439b8f9a84bb174c1e2420f8a96069c73d416d9d6e3dca09ac4610491037606e85050269037609a843d081a0234107842b049219340c786470c52185c3d687ab0ed21dc439a873701ba05b412e83670a7a1724291879b13ca12bc70392fe86cf27dc53b85af07ee12bc1b8845d08163b6c1d2425d86123dcc7f48a7682db03743d68769011a083c2158249081a063c32391dd02da3dcc4aa40dd811a083c2158249081a03743d687690b9e184c3d592a304ba063c324816d0612383c29c8db284bb185c0c786470c5218542d783f7095e47741b8825d23ca42d42d188b282db1034323890680130da41b3816d00111416323818f011a10ac1078249081a1eac39b87ad0ed2256c2a3924b0f36241c8ee8936887b1034046842b031e191c21e895b09321034046864d0a0a1adc32386171c0e4b5a282c7ab0c2e0234107842b0492126470384a90e96103432686470c2614143d28f8925464bfa3d2c647126d141632391dd120d037620680dd0c8e23d221ed0df1d3908b62e688e481bb0234326818f01ba1ad415682e90879072e9508755056215c40e5822d0a091d9e30b86130899182e39b876f011a063c30c86130ece48e47bd443d811a1934215860b087a0234323818f041e10ac12482e10c920484156893723ba241c6598309246a0c646c5460b85c21eac80d457b88b20f44278445586ee478a21ec08d08ba102c21e40dd9e661e5c6f680dc8857191c494840d826a1ea436683e59e66063a107c18f026a083c3d486cd094a3eea107c20f0723191c494420f811a19342308e8a826b435c04640dd85c21aea046c0dd026a130c3218aaf026a0374252818f1f761e5c6f68391099e083c49a808d206a11521c8c6551f79085626182e1042907862cf908a81bb190c305896080130e440f0834b015e0f9477c87430012103406e842a83b715ec0ed472b81761ba2108c32d25b63ecc81680f71d0504d655787a50422190c3148135136627043c087971bda0b8c81a8e931cfe26ac4dd92f111dd04d63f48aaf0f4a063c2cf86430c5212b479987971bda04d452582e3206a3a4c34d8a0d14864bc452c4135955e063c799879f0e761da43f484ad06fe167c10786430c520c24810816b0dee04d439588ba826b083c3f4837f155e063c3d28f330f3e1da4810816b0dee18a42cf83090f421be43cb8ded0e7612b43218617114a021c1c78363092e047c09a48a585c640d4749869b114a22c497888c08fd32abc3d2818f0b3e190c314890113d6276c25587810f2e37b417190351d261a6c4e989e325e227d23d2c2110c16063c557859f041e190c314861714c62a5c4e584ab0d461e8437c87a5140616bc1fb8371095e09741d5811f251d1e960c78aaf0b3e190c3058a63095618a4351879f0e761da4107837f061240840b586f71196) (q (ReplayFast.packedGroup 6 0x40c786430c2a174471c81c5139a0dc46fa8e53023e12647a98fba82bf0234181845f08b20674039800902be000430b86150c2624746fa845101ee049c03e83630ba238e21b1c1551416130468943078002184c36243058b3e12841e993148607002448f4073872202340c785470012167c03983030f3e1d14974891e86070f941c84073801206740398a08833b268c000407382ea0002004c613011a00041c8818f0b3e44dc0ce879f0e8a02341c88073031e167c30b80091dce23ea039c0010c2601cc6ee8e9b141501ce485808d031e0e442cf8255226e1e7c3b48d35005a151c3d186d30f2e100c00082430c52185c309913905ba1f7477388fb06060bbc14b807284ab057c473420f9f563a220edc651063e172c3f441cb857e43920afc00102be184c0cece9b124905ce293922082bf023432180010bba063c2a3864905ce49a411086c31d8a09542b18d651a960bac6d0400180021372039c2df0242072a004c5c70855000e1aa8330800302340018135049201cc323818f0012000455b859706c6127c01d8a8502be28fc97483d70eb9057e324864302e500ee24f879b0f22408a001d133031e191c039800900022adc2cb8363011a192432186290c2e28147078309071248fc3b1876b0e5a1da41248a3f0e661cf43a3877b0f1e381c3cd8499150a076c24d92f10ac62acc6d8864f0b8616a47388523099a17942f081a1067a000c3a94001831e3ebc0398363001202343ce87a10e6e11f43cd819d0076000453f8aad041e2a4c09a849d09b213047358a38800302340ce83630f3a1cdc3cd8073000244cc09a8307060a057a183c00922210c1632183630c9205ce73585631bb63f6c68a415f801224e2000c08d0f3e1d141b1818f0b3e000497482490ed20674314850306021e7439b879b031e167c1b185e107a20024297815f0b7a4c220afc3630b39000604685250c1200ec0ce83630f3a1cdc3cd87350f3e1d143b4879700e600240c782430c5205cc182800110ce215441c815f0eb204d2000c59f0bc617840578e7b034a140c183802b06d21b6c3a183e108c2000433b430588ca49ec33b41738012023430b8499093a09248ee8e071439057e00486490c86184c01e886710aa20e419690110bae36fc7c840018b3e178c2f080af1cf606942818305060e00ac1b4869309e61b6436b87030b3a05cc000815f06d615f2292c3630c5202343ce87370ce204d40ce879b0012477449c420f8012083a1b3cee305e100ee0ce818f06c602343ce87370f3601cc00484bb049200ec2e1820e807718a40c7808d0f3a1cdc1b1879f0ed2167c32790a10a0619c423284bb04920674183879b0e8a01cc004803b0bc2083e8ee8a7e8077023432783630f3e1dc4291831d0a4a1e7439b86290ce211640c787691ef6083c73d80090c2e184c01d80af1cce113453f419d831e167c1b186290f3e1da428183071cf61e7439b87450ee20da40398009011a27fc14c89f90c9e170c73886710bc617840ce8465015e00ea039c363031e0d9c1b480728977193c24e92e680e7002403989088937192440792970ecd0e2670787690f1e118424d8e310c123d72039c367011a152c1808549026a09240c783890b2216bc1b186290b3e15d424e908b0f4211f425d80728a970d8c046818f0c52152c12483670b3e413c845454b871216442c585af06c60024046818f0c8e18a41fb91dd095e0eac2a58a8525f61e6c0f4878f119a1da492a454b86c6063c314854a80e70e9403983a88b43193c8634575826a09242cf908b093a1e7c3ce87690e6a1cdc73d8e310cee05ac3048293256a109a2a5c59f0a061cb43ce8fae87130024323838912c515262d78548871316bc1b1818f0c52167c799879f0ed2140c18083890a930fdc297c371095e0e921c4c18f06c63ccc3d0847d0f3a1cdc30a91ab001202341248135093a38c43278e390b9e0e3c51940738b1616bc039808f23a50da63058e0e86c702340c7854700120da41b3838913fe14f45568a610a72229453f901106c628e21b4c389031e0d9c2cf808d0a7a0024323852f13f2296c2538369151a04d484586070f3e29e439d91a11dfe28ca1b4c367031e023429e8009071214bc4fc8a5b0c9218a430b85491466174c703837707e20f1440787810f3e1da41b4454986ce063c046853d00120e2429789f906c6296a297c4dd06ce0e2414c818f0a7200240468363114a246c80889388a4f149c72144dd801224aa25dc3d109b9103669d85011a2d0e26046818f0a8e002429e8389155a296c1b3859f0a7210345468135093a422c3d0847d09b213741e885af0c2a130451985d3234a17e2206c08d031e151c004853d07122ab42d78a5b06e20d9c31491dd07ee12bc53c83a508ba102c18084ab08461cd43644389831e0d9c2cf808d0a8e14e400486170c260e2429885d70b9e28e45308ee7152604d424e908b0f4211f41c7c4c109b10e261c48009011a063c2a3895c8713192440783710a72184c2d785cf19ba14bc1c485f9075243bc0f48fc487130d9c004818f07a20fdc1f58389149e24845074389831e167c0468249026a127484587a108fa13721b3c6470012258a1b1c4a7031e0c241bf859f0012023432486171f7648fc452879f0ed21cec7078f732506468429c824906c60da4407920d06320c6c79f836686d3) (ReplayFast.packedGroup 6 0x1e071800702ed00261e983e10012080c15f83e5099229f21f2c3e51e6a108424d84611eaa12c423284150dba0c6426484a914e20c246b643e5893612c416692fd1eca443c1f28461262611962648a4088c313244f043e58992261a15fc203156e29fc25e84c7152628e453084b11eaa185c25a89ff1d323e1c80b82cd1c4d080e1018ab710de21c420782bf0c7e08e485e92c107c90afe335886f10e2103c11c8ffd09762a84000899b14c2038415f8a9323ba12c44ff91e7019a12a41848319221e30da15fca6112b2103c2608a391c1222c42598aad13fe193c3c44203881e080c15f8df702460494261885710b22a445248e6d04922564192c63f21790afe10184c309962882101d1dd081e0b8c265846108ca21b451b8df7064a048c0928e6d09420adc15f84cd09e60c6c2db82030a263e72279cdf7056e04941bb8a5f23ba27f4436840f24c646a4279910f133203840bd8a9f0612308a0bdc5b702f643a2279c00102f2426a266c2e30996119451b8df7056e47744fe88c723de021c110888b16d112866fb84a123c21332250c3251c1237dc978837714be128419384cd1c86443c4cc80e11802138c87683c6899b47744fe88c723de021c5bc44a185720aec092812323ba27f4436840f23520c4c27988c723de133404385bf09420004938817d0cba05a428d91f50ad512862508a5e89e7297c4fe8e43221e26640708c2d1802138c8b58c2f07062d12266c1250246297c4fe886d118e47bc0438b7506122a7c28b84a1a21e47c44cc4465a3ba103c7aa84b1141627448f380cd1ca612a4091858308ca0adc1678b77114511964e88a0b0d661b740008505144e0c644bb830901c2308a230c86b1eaa20d2004c3e107a6257423284a105c6103c33584dd0472477426680011f863fdc14c84fb09fa16042c38123024a0094004884710c63f9423044dd8082011422b44cda3ba132c26e8239081e13349788ff7141627444bb80e1011a1e843d186f90da637ec0998959023e05048298641092e225c39c8a2706fa02841848b94899b132c26684dd893212ac7048a0a899b4774266896d13e63a047f144cd92fe16947ac869b0f42295c4ca8a2d0df203849378df689773e7496082988943257426184cb10ae21645108df70246049473684a1149209244ac84b912a2130c2658a211bee263c31b8859024a215c0918e6d1f3a19047938a8689733ec47ce44a180023e7224dc4c9098629a2232c3d312ba132449944218992132c50b43e5881e197414c43e187a627241f083e5138e0f4c4e48421095e132426589b913524bc447789a50b4a26c4230c6351e0510ae3d086f9026510861e989c908420f4c4e48e09085510ee2de871887cb0f4c4e483e5085713244dc43e587ca12c41e989c91c12108626589a887cb0f4c4e483e1898626fa1e9c9df11e10e46218843519190e3e04880950b6244fa1c4c0871f6a1d521b5c10d20290d8e6b68c27083e35f2183c5bb1d710c168f4850f0a650c0e32a84c90d7d0bee000858d06fa4a1214cd28b092d083e20586550ae5076e30e86c0839313e427b8568833b1a740ce86051bfd067672e86010d39063e29b853305f6477a0b9c23f03a60b2206ec37b05fd023625685a51fd900261658008810b183c304860305c2417c95d91d71ca901ce09a8a9708b62a0a01dc001006600c41334009800208cc4c881728003072400086131bba00240ce808500010026046800900e6000430b86131dce092401d85d5097a083a01dc08d0012185c773824900e611740c784bd01ba01cc04680090002185c77382490c8e063c3098ddd146214f401d419d811a0024039845d0ca200040c786470c52184c74d81db2156181c0ce41db8002184c74d808d001201cc22e86470c52273c4ea89d1095643320e4c08d001201cc22e840b0ca200040c786290c2e184c0e482990492076c30384c706061d2c39b843b0ce242e418e85390cc23a6c77389f28607063c00481c90c52167c3ce84ab0d450a6622e84b901b9095661284211ad5072600091d50c52063c046800900e611740ed83b10002191c30b861304aa092414c923f1dce072214cc45d1f52067212ac629031e0234004807308ba0ec432880010c8e184c25c92ed033a1754107c71f03c31d6c24f90228393191c14c89f6833b2aac0ed8a3680e70024000808d031e01cc124830705ce06740f086b7011a002431486171dce238c3e787cb0532240c25581c883c30674000830705ce184c74d808d0012000431487fb11e21fdc7d584ab039225420cec19d0002023400480730492191c30981e11f5229da0f0c001011a063c32390a51f562aac2a381e0833b023400480730492063c29e851f0002191c30b8613033a07847738e9b13ca48fc53e41e18002192432186470c2e42942b181e11dce241a0f0c009031e0dfc184849b1b69067600086131bba00240c786490c86191c30b8a1b214a3b9c24d8563261e275206ec49d01b901ce000861300e606746ee818f011a002425d80010c263a6c7d58175145906760c7808d00e600240f087a108fa1274230838e82bf174474f407380e6023400086490c86191c49b84c11d2a17442ea8175243a083a039c0010c8e184c6ee8e9b02ea28da004c19d121600241c88303031e130418288fa801301cc492815f060e0b7412a83910012))) (q (q (ReplayFast.packedGroup 6 0xbc0b785870b0217ec05e81bb900e363a0c8c1c30b0e188c27b858109fa1854885853704d240f42fd415d86ce13e40dd822f05aa0a740ae82570a5e45dc0c8452f86ce06ec11782d502ba0944291c06b163d064627b84f90ad214dc1b0819082bb0d9c0dd822f05aa0a740ae846da0962c820aec15d037608bc16a86230c2a3c52113c35b0ad106462c6858107522cbc5638b23034611b20aec367037608bc16a829d00d605bc2c6858f09ee160427c820502ba15a41ad85f3075206420d1d10315b106464b1894f12120da4495415d82de06ec11782d5044e0764121806b16162c3c0d1903f02ba1bfc36f819085ab0d9c035858f0b022f0c8858f1105aa2c7a117c1bb06ce01ac0b784f70b023c3415182a1054a148c29781d905aa2c7c583855f045e3b540b888148a7f0d9c0b78581100e08ba297c1bb06ce0a842c0858f1e1a05bc2918f1106ce0a84035816f0b021f1416a822f163d148e2c785810a5e0814291452f817e087416a8af48a470b54590446d87062772117c2a5210d06ee1b3806b02de13dc27c81bb03b208bc030846d228e0a8416d8af50b0e160429180c10bf511b62c385811602148c06085f8845f07646a9822f05b6094471b8abb15e20774577422f9c6e2bd20ddc3670b1e13dc2c084fd08da13d41178bc30376061c128820689eb045c8fc422f86ce163c3118581040a08bc70182c704ea43b456d8ac9028e2c72236c36700d6163c27b858109fa2c0457a81c3045e0b2c885846d03120812236c367054a01ac580816f0b0208740258807094108be1b3829300d613dc27c82db117e231446682a10b3e18cc465864f045e19ca1b3c3671605109e0db819887cf3cac567436786ce091408591f8879b01840a843679dc205bc30d85870c4616042fd80c106ce445c14643678b02161c2fb85fb06be186c27b84f90c2a0d9c0db81190d1615a21b3c58709ee160427c85fb0bee0d7c06081b7210e15a219ccb030213139484b406b8c36185429c83cd0d1201ac27b894e80d70f3419c861b0c4613e42cf8427041a01ac55891370f461b4c08481b306cd042627c806b156205bc29c83cd08da109c770824507ce161c2c085f50c0a4414061810923050f9e2f28b2080d70f34213824509f211b419c86330b3e3b840b785dd0c4613dc27e86150a7e13d426786470a5e41642f2903d037209940c380c7021207647368ee900d62af458d8f3307ce0e0c8c8452f8c8e2c1c1e68427048a05bc2e184f909ee14bc30682da8c8f0f34213853d048a05bc0b585c302d613e427b852f02e2232c306c21d0e72445c59845c3848a188c30a91fe89eb0f34213824509ea042c58144f59c8a2c0a213c42702dd11b6432853d10e5109e29c83db8b02161c2fb43cd8a7205bc2c385810bee0f340b785390b02161c2fa8b210bca2c34280910d16450f360b785390b02161c2fa81bf09ee13e427e8a9d079a2cac290819916210f3627b886110be030c0df861b0c4613e430a83511daa3b4488482fc867314e40b7861b0b0e13dc2c084f90c2a2a9c43b8875156614f455c85f50bee30fc3448beb01863bba122c4f909fa1cbc30642278b1e1604102821b0da905be2e184f709f219d411384cf048a158c42e8f7d0d0a19b41508f0d06720d7c1aa835b1612109c5868b35165e2cac591803d01da2b64082841f08da26143a7875102de1b8475183db0799109e122867509ee13e47be835b0ac60a84342885d09ee295459a8b23083e2efa122c675048a089c2e1861b0c2a109c34386bf1671109e151861b0c4613dc27c8615153a2ce47a4847908e20bf459585210daa2c42122c6610b85089e33a82270d261ada113c5c309ee13e41138a8921f62a32113c6750b862ce432382a31e9209143248213162a089c05f8b02848b170c27c84f70d7e2a7432382a11326218442f8f0d161a116488c8aa720ea18dc3ce87350d86363c23a8a731fce102c27a849d048a109a361c81116051afe3238f0d161a140476f8b228d6f38ac58146758cea21743498f2d09f213dc2b1861b0c2a1a2c34e86b389c22c0a34ec58d0c42123a349c4f709f219de030805f0acd19d62e1861b0c2a1a24330d0f90c8f13e4323464989ee13e493f46478c8e151c29d8ab08c8f13dc27c8d551549190e2ef8b148c1f02e48cb46058c46185413384f709f22ce45868b1715b2091c29745e589ee13f40f781b9030d170e2e18605133613dc55084f9155a0a842f246058486170c5e186051606204471b460b89c20552302c4f7154223240b88b0c8b8713dc30d84f90c2a170c2b1885d0c0a1a2a2e1c4f7154213e4556861b0c2a170a302c3610ace2c0c02f81508c03163427b858109f60d5c1d583188bcb256429e90f88bc7033c89645c38d12256429e8b388b530d842b3457da29e15d61ae84048a9747dc530453786be0722299c99d01c2298a297c99d132614f44cb4527933e03845324525994a04b45b345178a2e303a291c0bf1aa5147e1ae8ed28a37332c5b381dd19ad145e0978b668a1f356447042c5a5120b12282c023032e0cc2279c57f237d137610987f8899b04d433a44bb927a385a250c55f0ac201a224dcbdf08cb0ee46dc44618c5643321f2cdd11b8a0ed45f443e18cc6103c26e43d380a6013c23f42bf970632ec0948c408407173498841778c7e3da2071c55124f9) (ReplayFast.packedGroup 6 0xcc01a9260841316f42cc802f006600d41008209041a0eb41d4849907a23994943419d833a083c2b980850b8a00d43e487b3071a1fac3798fd10ffe1f1c3268674871b083c2b98085071a1f1c78787a50ffd0e363e4808520ea1e5c201822b041e06743d985bd0bba0154017803300b20b8c15781c50719067604285990b8a1f240e38f23033915ce31486350c661d4c42144b980aa00bc01980590b7a073c1c6c2250409083e10780850b321f343ed8635136e129c3cb8ded05c61a6c234838d1cbe1fcc3ff865509f21f8c26584b90fa5083e3e687db0f9226dc3cb8ded0ae61f1c791822b010a1f6c4db8797080637b425386350b321df434d8469041e1ecc3f987ff0fc61bcc3f587ed06d24a4c3e9467381c2307a2b9c0851e1e3c8c23487fe81c7173c0714085810a1f6a2a6c5ab0a9902163fc8673010a3c3c3ac879708061a6479187c90f8e1df43ae40858ffe193479186350e461f2420c80850ae61f1c1149027007519ce3b382390ef600ec14993030f2e37b43ff8673206a1f4a3bdc05900ae0aac3ff87c70c9a0a5433987d3206a1eac3d487370d9a37cc80784590932306a339c64d0c6a00bc01a929f0f9a16944db879d0e6e19cc38885390fc6404478187f28ecf1a6401780350a2a3c3c3ac87971bda1fac3e390350fa64a7c3e6863b0ebb1ecc3adc5b100951d664db86350d323e9c3ac804a8a9b00cc01a854c8eb316bc2d887b68eab0384405463b8612129c31d4215880637b410a4753806600d42da851c8ea30384624474f85c60e323a5c5ad2615146e0ad851a8b3b17142ce46f3806600d4379463b9ee23bdc31d47438b56146238fc5b9005e00d41b884b307591c2e01c8f6a897f2e3c6da83831ba5080e25f82028e0730245b1812919391bfe5de8c630272329237bcc95176e316a379c6411f9d1b7e2de82048db7207434688208db321cc426805700b2204c1559281052a015c02a803102a22ff236ac6391eb91b2619884568d8704d486646bf8cd6000411892508d6f166434d468d8c8a482233ac2e504564aea330c00104622642190c2f300921c3c83583208c9f06dc1aa852d0acd0d3e1a792e48c9306cc891460d85c60b7c47b4601a06e00048a945458a8a12da2fcc5f91b4e0ed46d245f987720edc6d1454183ea0b6a29bc0970602068a290c02f09fa13ec29b450389c62c0a1f3c4f909f646620d4c35f035109a60208520812f025c5818b23159a192483f4257818205420d4c4f709f217cc756416f8bba159a0a9c0b90bf1025e591858d0c42140c0a980970352125204bcae5006e025c30d85870b1a13dc27d86151576009c1f3812d014a3b7c57e8af515f6095c330816f19f62be41e48af7063245cc579868d076a0dfc58081070cde15020a9c503012e2c8c2c3858d0c1a180476f82570cc20f2435b815321fe41ec32784cf0c8e17dc134464f80c244a2321cb390c862cba0a9cb23012e180433081530d6e163412b8587079219d459182571dbe1afc0948ac31582193c56246bf9646095c76f8ad315ae2b54327c3b50c9d1ade3308edf0c3618842264675957e04a4568466189ee203a0a9cb230c02095c574809715ce0ed40a990fe8c9f10c426a826882a72b9c2c68b2304ae161c1e48edf15d6186c310806100ca054c2268aed086209a2306c60d1645192603290fe8c1b02e490290fe8bf304640a845038bf2140c591860d0d39140e59185030c03180487f4503812e2c8c2c3858d09f2095c1e58e490a0617de2fb8b2d076a2ca2281cb231dbe13e472486210c361134302864704d2133c27b8b2309f63a3418b42699646095c76f8499142209a4281464795c2191c218843315b9191e593843915bd181608590148a07161c27b858109f2284c50a8a1b0b3e18cc351879f0ed2140c29c853b0a7a17d47a489588bf317e404b8b230c36161c2c6862109f22bfc567860507962be472483b715ee3b7c57d911f089a10c42778a108c1b13dc27d807107423f748b7460589ee13ec1ab8257062a2bf41cc812f1575150627b84f9145e28a429d85411dad17e659180c921fe019407345f7876e0ee459245c38c36188429fc041008a114a29bc03f1fe114be10282da8a470e7425b4521818e39b225ac0b31c6d11b629e853b12b10f6e031815086cf02cc8cb42d582323c5a134c4f709f6185425a831884af13dc27d90fc8323064459c422f8b3e18cc8c88fba844f089c52784ab1531089e252849f14c906ee21a846a83232c442908b2a82df094c87b415d802638b2035c06b0b0218547808eba80d70d9c0b7806b02ba44bc0c881c308d906462c38581032206fc2fb4191a0962c7a0aec36702de06440ae81bb044e161c2c092d4844f43fc0c841bb89ee13e40e1822682bb06440ae836702de13dc27d82a3054a46c40dd826922e6148a0ddc5870b0217ea0c8c1910a4605741b3816f04d20f6a0c8c15d06ce05bc2c38581045e06442af86850376095c2fd41bb82de157c01780bb037508be1b3815d02de161c2c0822f0abe1a1412b85fb04d302ec0fa8d5284af0d9c0ae802f017a363c0d1884e845f08bc1b381c302de161c27b858109f2442c2b48537059601846a985fa845f0d9c0e1815d02de161c2c0822f04ae14dc76785fa84af08bc1b382a105ad08be1b3815d02de06442af822f017614fa117c36702ba)) (q (ReplayFast.packedGroup 6 0x3e39d800e8017002c134451f8016147a2f1c00b0bc5128600584a085f7002c17d44bb801612ea3e5c00b21e1072e00581ca8423002c10847c9801639da3e3c00b12791f1600589e68f87002c53647bf801648023dbc00b1d2108de00582368f67002c77447a580163b723c9c00b23591e4600591a88f1f002c768478b801645123c4c00b23251e1600590648f03002c872477d8016388a3bdc00b1e9d1d9e005878a8ebb002c6c7475b80163bc23aac00b0f091d4e0058d908e87002c6f3473f80163a0a397c00b1cf11c8e0058e7482af002c0ab471f801638a2012c00b004901a600580688677476c32f8f6d056e3a6c174432186760c82383c20703a2073c093470596e6077468e46dd856e0b5a36dc47109cd1b6620a840f066d1b2e2ea81988d372ef40a28c6289bb18d495f442d893e137203ec07d0859063e2c4818e8d1b18ac8614675816e45f2209c41124c508f611e84128cc300047e9464b80023f0a131c00104c5099600082648c7b0004325463b8b5e4352301c5d32349180632a8e108ae7002c1b081c11dc9153617c91728a37000438244ff99e2344c0a58bbc87d7383492b43c98ba60fac2d783710966382491683a50602025c840913f07921e9c40792a7011e1b7226ec63d2065114e0228041081e197422944b9808a010420791ae890331fc1da8c8088cb0fa47b183c721021f42216c00b03a6469a212c27d0c4d099e0008266881b002c8b043bb804e029436543ad8546415a1c6d1c9012207e489f42ed90d216ec3df42af80c2017c2b5420980161874343919d03863eda0e3c28720120a2a0adc62b0c6e26020acc029004e2cfa045c1150c010216150800104723db413382cb19ed016e2e387450e7e0f541dd40598182465a02bccf105d6337a02ac5bd03a2022c102404ba3ba1ba201dcd4724222e2a01ac42d0c061092019c00b00d23b440e086888063002c0618e231da21a22017c5ab0aae4712008c72f0519003600580411de9002e0ac800b046200ec1498f0f0ffe00bc00684810fd500360ac802f001a1f240058033006a1c1c7e885950b5613740e38011226d00be00682df0f91004600587970f46100c36982af05da08a4149803a801b02140068804801f1e7c350400d8016015402b8001006200cc70d8151001e19941658f07005e0032007c00b000200c40198e1b0596434c26e400d96b22fec5788723025e3f0c2458cd28017002c3e6800f0f66004429c838d00aa01640068225006600d420687ea801f015402c800d044a003c25c804a80230034005815b0f8e003c40187f90fa61f3431b85c7219e1ecc25c82d70411002e0ad87d3001a1fe41ea805500b6056c1bf8401075a00447d58331001611946e8400b801601540ad809d17bd056e0ad83ad810a20120adc15b0ffe196489c800f075a08340178033001a137410082e705ad056e3e3866d09fe0eb4106800d001e015c02c84dd052a0aac40190750f461b4c0ad87c905be0bba0adc05700aa016402d815b02a216dc2b68cc70fd513fe00687f8875b37e402c805705561f1c02a800d044a0eb43ff404b85ae48da006c00d010a204c332800d010a3a6c409400d810a012c00686d882b700bc0198f30801b012c02c8057055605643ff805900b60a5400684ff02b615a479987a30da63b1416e82ee82b7003414a8033006a336a006c033006a00343a187ea801b0a5402c805b214a19d40188c21006a355c02b800d0022016c2a684830666357c20f80f918d220f20acc00f1005012e0078803001e0214790884d02b220bc2d7804a82b3021402c805700aa016c01a85151daa003c31d875b0f85003e007869b00ae01540ac8ce8801f056c00782cd0f91137626e87b282b71a6c02b8055001e056c166800d0016049c957400f8a361a6c02b8055001a002c02d8661001e19943aa868d0e3e37741ff8159024e15ca346c05b0d1a01642b4805705561a6436d881f101223bc14a87528eb31aac2dd82d28eab3eac28d47538a7a3592007c05900ae1984155851b001e19946f2823905ce175485946618cc2146c1738ff30a351c8e018802f1e491986005800d024e015c02a869b02b2146c32c805b218a37741ff86610ae700c4017812116be2fc45a885731935198634c86db102e20641848b5e838f071c3d94573870615ca28dc0850d36015c02a80590cc221cc28d881305560a540ad8cde8a37021458987c30d36015c02a802f00663c1c28d4661810a2134042868d10be1c7c3308f0f0d36015c02a8031006a056c9408c028de716b499045f98bf22f545eb83b317a51ae60008dea8d37021486088048ceb3eac2b44661810a20bc184884c8b83174c1f890ae8ae71d54412440d89ba10321d6c2951a65083e2d6819d8c7e1ab2042c0851006067433082d10f660214401819d041e0764005800f059a075c1d68085100616b42e085cd0b921f4c3f984f924990eb60ce823100760a4c0428803059a1f240e38f230d720bba107c19d010a200c34687eb0ff2083c3d983ad059a1f2417084dd11aa3c3c3ff43ad8cc20672107c05500b20b441129236833b1f6c3e3808510061a343f58031006a038461c83090e3e1f32042c0850bba17141078573033a12e43ed83ad0f8e1ecc34c90cf0a720e343f581710f250eb62ee84b90f66000478787530ffe1fac2a390ce871b) (ReplayFast.packedGroup 6 0x81a43acc8f18ce177c64148738bbe3682438c57f25bd21be1368688806700cc02882248d5f18fc357486d994a318c09d8cf090d72dac5c785df170521a64348c18890b14ec24248699896177c6204867812207fc89f48658002094c34448639b9e351c2ef8de090c307d4908485f86ba101a2d4c5dd09f213dc2d4864290b7215483086fe90b317741fe885090af02d401948558a2e343a423c2a1108d214e62e8bb90272326a119c5dd05b60b64938864b046613e432185090acd214671a8cd6849f093c7cb484f8c4a0a32426c17d1c9521268f38c1c908f1554118906286e70e9c00e83731f991b3e7a3849684c309943678260908b0adc16c484384620992420cc611a2204f465148098072202241ec06100ba120a41dc3610ad6018c241483980ce333424146cb82c21b2a41bc575075120be087882e906b189c0fe80550f2520ce16b87671cc120c60e087bc83f301d404841e983d207e42c9482f81f21994841482d8b063f82415c57f170920a65ad8c5f17fd209e1a9833483fb07ac0fe482582522d82411c5bd0755062e118826682c7058c0c548218426222240fc21310f120762c19274848f091c5ff481b9546486c54d481583de0882016c029005a009c5a34809807a20221ecc81517da03fc5fe43d78bba22141eb83d880f702d404d809f003a01ec199931e902704f462e46f7878e0d4c37b450198f232242808c648feb204c5dc46f78bb20f2c373c3c706ea0cca1ddc6f70fea2e9c0a28c4c81330eec37380989033010c0d98068848f33641238cc88d371a6c678434b86962fc240bc103020a357a40ac10301fa315a3dec03f0f790d2e5f6813917250d061a58dd3068236e21a5c34b067a371a052cbb3014a2d6231cc65f0c71204e62e81471a0520460dc81bf04cd202e09e8d488f7f1efc17f47a78bba42643d388fe87330e6489e4809806e2e7a403c0a701562cea402c0c501e10a7614e800c900716dc400c6411c311ffe1a98445021e12123fec43510a11fee08c91648a27144c18d47f99a56067c69947f79e3a2ffa3fac6f7027e04ec5ce47f38d120a3433b81610a39109622084248fe315fc7b047eda18205523f5c7eb0fda2e2c1c08b7e8fdb0e0c1c28dae8fd736a45c183871b9d1fa61f283b707662f72382c7051a6d037606e80248fc7343c0958c0e8fbb150c2d047db84262202391c47109dd19be00084f90cd241ba018c65b0061103608b80c10819147e0008ea48a2300fc28f43a1869a06bc337846a800f040c123800686bf0e84374435b818617cc1af840083cf0584723804306b6144467b81e70e46452a3ecd08321a11f5608c847e8fa70dec1be87c689af135c70582028dab102c36a41d7803e00640eb47cd9a3e35441238c308dab12a436a47c189623d923dec0b500d11eee3dd8b89169204ac5aa47bb8f7632fc0978bf48f7704a40968c448f73128c0908388836f010c0db8068869f0d3c58c831a8f6b0fcc1f680688f4f24fc1ea890e8ec735bc614841f1afd1d266538cbb0bbe33123a3c4c1097a287239fc4c317c51cf61848c028e67021c44747098ba60a1237ac7a90d9a4c0a379d07319ee1552367c235030d1a86207893a8c73000415086888b67130c68945a386f60bea2cbd0952605155611882a104cd133631784cc8a9f30a41238d1a8a7701947eb4509837a070c1334507839a4652147d13f051d078e20781e2872b160c2c48395227e45aa232c4f70c82189a21bc2b71b3910a62db91c48813196c2a7838b8c821a2208dcd891a3e14046cd40318c7e154472690d924ee3b2c343835d023600c21b2c9371d864b5a176c34f1e164a5c2264269901e1192117c1b124d908462e785ad0b2506560ca8555259d078e8088e7d036e065c19686690bae49dc108844d25b603dc087873f0a3e0f3a015c027005600b40148c1516820e8460941df8cba11c47a141378cb21a2a038c0bd080100d60388126801f00d400784ab0fb1003e0ef80350d32078c09b8845045e20c40078823095e0dc41fb85af0a920eac3e687f1005600a4217831f0f4e349461d8d7503f6096c16d400f8b4a003c134422f805600b43e9822f108104de01380290b321a843d086f9026d078e0138029026e1bec3d1930283bf00d40ef84ab1091077e0ef882d004e00a409b86f50e6a3b9c20488490c6a49920efc0270052169425681370df61e8c3518635109100d63f888010ffa00d40ef919f005600b401493210b0616ec2d685b305da1ed43de8639204214ec3b1876b096243047298ded0e661d1c3e087bb1d6610dc3b041df806a1ee42dd9320806b078c3798035233e009c015802d06ca20ac10981df0e121cb4258838b1f0e20a21b2c63f214600ac1b286cf09623e1c0ec919f004e216c40d8213059a12a40748b8a86cb0764156900705a500d601a81e383c61bcc42241e38a0e4c8c420403588e211648cf802b005a00a40f186390b4614243b5873d0e8e10a401a840908161264413874b1c0e214c1b2883283c7467c991929708b200ac01680291052165c3a58499006a1cd40f14597805a216c1098d3b004e00ac0168d23239e2dfa283c5070e9242b2283c5970a0d0e2e31c909286cb009c01683650b360f541c547d38aae07923e7c65d07bd1f36729883a886f10c421b84288a0f00ac016853b0a0d09a6013802d244d))))) (q (q (q (ReplayFast.packedGroup 6 0xbec32e85dd02fe2144431882f073615d41e18077077a19d415d84570c2e4a92431c65d07fa12dc207863f0d52115c06b8fff077e3cea42dc865206d214e7b3882e900b41ec42a42fb85f6214c08788051fb6216a429c853100a055417d811510b74744428485385f642a442948598dda1b2a429c155229e214c374885490a7382442d48138d7e1b72402c2fb0bba38242be45258cc6109224dc49b0a4a177c409474789861d1a018c5ad00611f3e07e8fee8d9703f440246c38d0a455a108c4f90421178e23887ce8abb187404543418aba0d020d8c1b10d95104e01f85e286eb0dd420942b385ca0aca317c62f0d85213669c8ca70286352241dc8731b250bee32e82fb22aa3abc04542fb8cba20ec0a980cd23ce42a48f79121016207fc985840f091e0bec424c6dd09fd211e84088529077055442a483980d21e4c28446f385d21bca3bfd13f0efd20de67f830b19f120a60e786de901f06f40b444119d8e203c2088456904f0adc1e9405780ae335a2bac0b70ae920062c6858707951fee3448ecb00020b5a3f9cdb5114634ea3f4d25b1e8e124a3bfc88f1c590f766e883dd1a911d664318869025e21aa37bcc49025e2e321c0c3811b9a2e241c18dac887713ec27c858d0b0e4c6a1c3c0b1087601ba1c0c38716fa0e045c04387870a0e1c6d345259a2233542ef8d028937324465185df193510a6109888287b32ffc4528ce4871b3434650812b18190e2e0dc82f886f346e44144341830210a217cc2610319089609588888383006c0b3877e82ff3294631813d1a2503462928d0e80571b8c015408fa0ea3e046f9402b805603448aa9159011e304437f408f811e00ac08a91c70bba3eac41d885101a3023c015883d022a0542047cf610056161c32c808a80571b8c2ee802b107217747d580d102fe126c015883b0fe62142015c17f01a200ac087849b01f200642ee87f31ec2161c8428851011e33a20bfc02b0e8202a608780f900f7034c2484033918232ea015c5dd01a205fc03d80331f560e7484086f7104e0dfc24c80bb0936473c112802b033607040df83d91c3a133c4048d05068202a2019c17f0066177441c403382fe177406880331ec215fc068807b02fe21840ce84b680f7126c17c807b1002212203dc2f901a205fc05d849b0bba0de46ee85d900f6186c1c684ec80f7121403d43798bba1fec1c542f981a2126c6fc8846806711ec05d8225037e00ca0bfc49b01a217743f482f902fe1d6217cc7e9106e21248a088490bb220dc1ae80d10fd2126c17c8fab21020de2424c0d10936211e830882e906f1fa424d838a900345041c5417f873a05fa1bcc37901211fa66fc80d10cb23d842c38ff3093617743f487f31002214433f80d7006a0af424590448fe70e743f948019bf20344830849b0dfd1fa606888b31ec21624247841713be00d224dc15301a101ee7d5807a87cb1fa424d83e48067196423c803310321f4630c828c87a70b6416b81fb04cd02a63f4872101522ef21accbe71916051c6ef40af815202bc5e342f99fbe02f427640d18bba03441e982f9021e19943608ddd09060d6440042f98bba034441c82f90fa2034411184df0eb317747d587588fa30f4c17c87d109da0fa47a6882f98c6344c0a38bbc900f2f1c6a4814b1a7101ee37b806700f51fee1ae87ee87a7177406888390dc60f4a242c35d09090f4e2ee80d107a60d7441e84008fa303441114759907621421e9cfab01a2177441d82f910a10e2e276822285f303440c2c119107a05420c1c0ab015a350a0bfc35d09be12120b2c75905ad03460688f6d0cb23d842c380d11bf217740bf88010542155428f82f902c905fe06885dd02fe20542aa417f81a23d842c5857f0cb23eac2ee89df030a11e40bf90c105b105fe000820504a205fc0c185670d1106160688f610b0e15fc1c581852616122c35c41859c3e3d0470e89df01a23d842c5857f1f56177416c8185040a0d847bc438b9c3a0f4c06880011ec2161c32c8fab116612dc5898237105e0a84423884d04cd05967639067071503467b080d102ca17746fc87fb19d103462ee8df91ec2059440080d1100e3d343e848079bf2027c2578e1e900316242bf88710752137c41b40d181a217746fc8f6102ca1fec40086fe814b201c05248379c3e15d2068c659021e03e401080d301a222c2400cff3056e4bf416b47fb8b1215fc4008e1f0ff620da400c4e109ca1f420b2c8bb02ca17743a08067199a11fc7f991b71002316486086dc900304648fc47f389be0ff23d3cbbb169a04bc911416582ca37e43f990c10bba0ff43d38d048fe705947f988bb0e0f1b7467441859bf221620b2c80106c21f54270865911763d842c3867f01ae1fb47f987410afe3eac33f8685023217740a886dd0e0e479c33b8c1d030a14740b287f2900337e48a688bb0fda04647f98f610b1615fc0aa81510dba138402f8207109220040c688a691773d842c488bb0c2e125a460cbdf0282374245dc8bb1166138438b403388f611e401948bf9982311c0948b8a917737e470f8f610b0e22cc25b87ed105e027c37f48259936209460348b39ec2162424948b188ca3b1a453c7eb0e0a21f2452c12b1925228e2ef8da886df0e9c2dc8f8707560dbc18b488f8b7a07b42c9483390660b6a3f1c7e3194922260978b5290f304a45b948778b7a) (q (ReplayFast.packedGroup 6 0x28921f0c68f0d16190484843b993b227b42548a4c84ab095420d841d18450ebe309918882fb142c0be8fa4875302f4374436580c24c020e3c65f038d0d7e000906e868f203c1d7432d8c6a18cc31b897c864f169c1a3407380e6291c22f845b14c50ac61588d0e85530aa420841cd839a0092186c2e905ab183467042b18562344a127c55f049d0ac62688d0a844f4a646de838c843b330c5c681291891082e4f780871179030e6068b6502523282033cc8724f232fa02acd9f05d6358a009cebb08ee11d402a80670c7e004c0618f9d0849030e25c82148027004c024893e80cf004c02a847708ea0ea4061806708ea11dc02a801307520b64061c7e7042902960cb80248027004c06180a50026015423b865d08ea103c32584b903ef085416d415985c633ba061c63f1f39029600982ad00aa012400490e31a25019e32e840f0c960b6a009c0130cba11d40338efb0c7e0292033c01305ae103c35c401380aa11dc32e847500ce0c3431f874b03ee0b54061821b043a08541748013008205641dd40c380aa0c3432e863f01164944061820a842b086c10e806880cf01541068049042a015403390e30cba18fc02492510b6608a44e482df05620cb424f89ff096633b2033c055041a0124033821594c226c4171821480cf012402a820d00ce11641134067956e271c0338215842a398a113c49d06be415419382150f2d015602a889b044d015632e822700aa18fc77d8475014b103c4488fab014a48d43644055844e197420783e100aa13142d182d6844f089c32e863f081e38341b282e91c7e24aa113c36507721164186891f0cba103c32582db01ca089c26182e312521294243422794ca26145078227098210fc26c4365881e0d9431f90bd09a70ba43068fa0898b103c95e436589a63bfc1b284c51286144448744d386ca103c1dc865d1e6e1314186864b05b64b1c8f285cf05c6250c26985118dea40d2269ca1f0ca6165a262c365128901561b8840f092e0b5c16c80010a3e01540ac43658772116421784c50a223bfc26182e309a614943ab8ded206a3acc35e83651461149622c89688a2313141dc84591e6e130c17184d325ae1af43d7847d12d1134e17184c309a513162888227098914461dc830d0cba103c325845906e23cdc1138963201e1e8423e86f909b2130424b927312f114362c185890bf5134e24e848789b211f4809443f8f323f8a21ec58906fa207489285fa884b1afc1694411854e01a21dcc3a90c7e3e7432e83a90c7e49441148f57077201240aa85b3137e29244f482e1024212a41c4911311720384168898e877319741d4863f00922a4c2078f5724a227fc11482b11c1a2722158ca61093e0b7c3dc81210562232438e82d10df240621d4c04902aa0c341b0c2ad0012344a1afc04908b22a4c55b8a61044e4c0c3d0847d09b20024156830c86a712ac8238fbb110d0d1e2cf88868683006c7cf432ba0622e2a193c9b1137e41543d0847d09861362127c55723661282033c2e5138d0126024806721c62c0a061c1b9049d019e06180490bba438c0338327065607d4168903710a90c9e32e808b00ce0124871832710c22152193c1770185019e02485dd064e33340338486864f0124061865d064e11dc23a86a703ee438c207886f09fd0c9e32e847501861aa435380490bba0c9c92883411f56432444888151d5a0ad428e923506250d0632e80c30d4e4944024847708ea07dc87184ff065b0ad4174432781861a9c7ab41f7807e215a061c0c306be01248db8df681870d7c1b085dd0092030c1e38353088a10fc221832d064e0d1c0fb81f503de3bfc1b683a9199a104495c8df1230a0d0434281c686c30d7c4098df686bf103c8f5835f21921ae436e435f809247ac75890e3067213fa1a3c0490bba0b6c16c832b0cba192a19cc2b705d10cae2b2914f1d7e121a191c14117790c3635f82d685f7343c68284d31a25030e08485dd00920d7440680c3105e0f0c89d91a281870bec024835d021e010406188190efa1e3c24384471d6a1fea17dc5dd00920d744068efb087a0ba2119c6190511012602482330672190a119c0490bba21743498f2c833705240a58ba4809305540cd830d00920bec2ee823306c2453c8e892470dd20d7c7198dbd00c6043c2da851d03da15ac3098617256e41f2119c2fb03360c3402483610bba4744031810f0ad6199c11984b70d4e1aa4207815908ae14a403f423385f61774024830d06c24744031856b021e013c923914f225612cc2da86671c9e103c1b881e30a520cac7e583a9106608cc286883483370124191830d23a2043c0cd432380920d84186912b0e2d0c8629585da861b012433f86850cba0c340ac8077105e109402b430d809219fc32e817f0082110492882f3892e0df43e1420b8aaa0b4a0cdd0810dfd056606b812705724942052c5250d89012617d80a50bba0d74024914f090e043c2be820b105e3e0c6fb40ab82521d22052c049229e3d04428404982aa11dc32e847505f610bc4318441088a0bcc42d85dd10a23a841bf8397015602941a38159181e345466b8d1319fe33e45de81ad0772012406f883681572144288819b0bba15d41d8815916ce303c66b8cff19f220dc05580df06190bce25b863f04f63b2a024c03d0dae0124370870f05e50c3601e832085e70bcc186832290c7) (ReplayFast.packedGroup 6 0x48c418c42f785ee225a23ac00b08e9148600e802306f6055a1e5c3cb19c1142e00082528a07033c7c783df01f10a668f7829889fb0a04283429981620a6227dc2e90c1a33c21c3d0250f46342c27b86d3070e064416e8dfa87770ba430683bb22b22d72186c2d7061913e62e685c9122513de83d88bd0dfd126e83d80ed01d6443c02e8019082e381404e86fe889b256453f899b14c220b47ca867287970f2c673443b82b64a1a210c8410dfe448c24d8c54882721441f3cce910c21c5a1ecca0307aa28f21e6c00b0cf609621e5c14b17690e1e4c2898b133906a61bb8e05079613cc20a858b03510de655c922514c9064638b8cf10162064214cc093012a006402e80f90dfd0a4627981a884a7002c8ae424580163e7211bc00b21790826005848b1ffd072630c82908387002c2c1857f10c647bc2df82db0a1608dc13341a991721e620d1c00b217a1a0422d419185ba04fa0acc3e9070d01ce267807281cf130c0ac40d9914e2292035c6651c95010e30b8208801b0de41ec4007834e001a005c69d0016013c581804d22fe002c2e1800d03920114021804109f22cd457181910ffa2caa005cb0302aa140c35984b10c36188427c84fb160601ac073810b01b2002c2098605100211341e683308017002c085858d0b1e41fc04040e780d60364590800d048a039a06cc06b16061634310849703522c8431182d905ae036405f85e51c6e099a06cc58f0b0209440e1406b80d6025c581406b960601ac257902880d72c0c307806a812f042c717406b8c42186c22885870d8201ac31184f909f603642908801066e191c2fb80970602068c5034245848a06fc82540e78386094c07341c3801a161c27b858109f217ec2b18643220e2562009c4710025039e2c78581178614ba00ac6bb0caa3acc498400d9606055430d86210c461854006801522aa0a6200ac0e7001a186c27b84f90c2a1a1c3458beb0386044c7be80150f65039e07384ee801b1634310848f0d6600320d4c58d09fa13ec0928790801b003427180e78c2a186c34580e70d0d0036277842115ea186c27b858109f21854343868b17d606a40e18f7d1e0a0fec8cd83e7001a191c258861b0c2a1a1c34581c308760aa429b883e88771d9c16d425184a20812210c58d0c42123c3108ee7118a11c4349861b0b0e1b0403584df08761ba439591ef00be44042d48421166d17de2fb84cb1595231634e861b0c2a231405c8e370d15231634991b509dd1a4e30a861b0c46188414c40e7822e161c2c091f902a217ec3494015802a013c073485d826a239a28fc1350a3d07260298051039120665c38819188520b64ac9025156d0b0e2f482c28ff30d2442e45298a521fe2415d11d00ad08064158201105a396c0c441b5836a0a2a461d10f10a9147615785630122147400e922e9183384c35546c592b2297436248bd81424c1c04f4225844a2d0c0968bf2917717ec2fe85cf8b9e15a2185c41f061522e627c8377205522ce024802a8e1718948c641c18e16372a0ccc1c1033122c615b82d2914f1974238900a914b197431f819d00261a2a032c739221e40dc076806510c9228e6b08c21025e2db244dcd8316e604bc615488f87e2139a385c5df1bb503fe07f870a91130efc2ed48858b0a3c4a439c5d309e617ea0b3c167252121c6296842690df03b4075805d22e90a3e05e828e90cf19740794865881e113c22886670ed9135626a87028a571634295486383da07fc2c94821904225621c3c3a7241e0e1c90f483796de20dc656444388863c6242ec33f068a368a0e0c1610381216e2a18547128d09fe1a4827e81e703b4075903701e5207e40f88da90af0f5c442483b9afe10d463843d7899e0f5c80048378252309a41acc21195204a45b648338222452240cc129197900c62e78030902b445445f4813886210e4637480f885a298202ac0551a91203601183328ff711e43c747e79f5a1192052c66920a2450c19480a48fa70fdc2d783aa8fa302b439046c98c7e1b223e1c45d21551dce00087728f7341ec38b47af96f236740978c348f3345c41e3434fa41a0d3a3bfc6071ebe0da23b9c2a90d151d5e1b48a728e7f0da451542f7a4623f4400e802305ee055a38ec641154d1c3e6bb8d73086631b237ac65f200e022c7b646e79cbe1b863d486cd061d187e219843118f90a4630f868a8077084c01d41b5836a0a4236bcd8118e610cc6c2405b8b36016a364c1650d5d154e2e786690aa646ec1a891868d8b092452445ff8a8a12422f8c0750749153e31590cb204908fe00c809101a108d62a78d4c82f30b5c16c823502f2099a0f8c0e110d1057605d81f102b902660e9823f02d100de01b80988bd708e42ff45a78b0616242fa45a3800209942bec61f0d1115d624b87d30531156e30b861d0d11156641d8d3887470e8c433809487470e8c3bf40ab90d202ac435452b8b0616241b892148a5306840d58d288a4b0754040451f9366117c4d745118836342a268c55b0ab201a2262c5f10bd6468a1b1c4c506c64702262c5d3079647042a886e68973154421344a5905608042d892b10a3609ac0b08c9f0ee5121e7c183c688ef08ec2ff44758cbe0d7a22dc65f0fa21a2a21fc675003a4602212c6810cf6189a20dcd1309aa341209fcca5177a04fc678436386aa0f1a12ac25506c5104639f8a6f098e))) (q (q (ReplayFast.packedGroup 6 0x3743cb8ded002a06520e1c3610d3233a432f808b010a277c11c82db03fa073c3e5852108261c5c2df85c3038602c4244828d0b1e0a441904195832a29820fed01502fb1b742f540858472197c0008639010a1554346840902f9071e32f800b08f6022c2388699038e0a8416b81fd0d320c320e3c65f08f6022c2388699038e07fa0fecdf91ec216240fe87411eee31620fec7f7092e418430b81fc838f197c00082310c72071c359868d0a120ba40bc806b9f5601aa0ffc6990f19065653f89ff1336102c046c63514ce023206ec32d0d4616942cf89f08143002c23d80a10aa218e423880e301ba43642fe819508f21ef4279915b004216c434c82db01f2316206ec4df07f60fe406e41c78cbe0004346908e8143002c23d865f08f211c426f84af0142071c11c81ff04561f9c28a422b9822085432f85fb0d32021416d87c9202a3162042c2390cbe000415080850d1a0a320ffc5c103fe11520fec68d0dfd071e23d8479042a3c8434c82e905b20b52050c65f1e4217f428685610cfe1a1434681c705d207f411c828d05fa12e412e801b01421bfa0ffc333236e14820fec2bd091616fa0c8cd951b16107c61940f58cba1dec30a400b8962002a038c22b01c2444a032c2df0711016e265805a801713bc005806500e2429c44884af25d619943608f4d0b12125c30b868d105d01c6038800a817b1c3c409883a80e3122c1cf85cd0e0d0196371800b801613bc2578065081e01c437a84ff19d2191c36e4071817a0e8a032cdf719d219ac32383df0dba0f0427f400b80ca002c68984c9126d019600580710c8e01942938c0e80e301c4005837880e3002c2578a0514ca13bc03883fb07f20fc451f80f503be414c2bb929d154e41ec293873c81eb2a1426390070936149c6064071801612bc5028a6500e2103c2f1905322ce41ec323852717fe300c16b83090e3a16a2038c00b095e281453284ef150a401c24d8527181a30245ff84c708620b5c16d8a3f180a0fcc1bb91671c76300c72d92528017002c277807101ea068c0c0d2350a4103d600584ef00e20fdc1fc83fb081e0644323866b048a427c228863d01ea16ac3d984d10a32060416d8ce883f318d43198a528347103c1f883f90cd60f7c228833101ea15c2005c19109de01c41fb83f107f20fec0d185210626002c68984c90996281c0bf907b0e49002e4b0800b1eea07e405886ff04ea04fa0fcc71720f61884436400b8bce0e3c0058f4d0775002e24c87810f963d3400586ff070e122428541a380e213bc1f886f5091620bc27f828319d20d7c36e4191a00e01c427783f707f20fec3ae878d0d1e179c2f685f3233a197c34581910f92125c16d843d0a3602f40d14191891a1aec67440bda0f602f2038c4af00e103763ae868e80e30374277840f00e206443238065017a33a433583df06a210043f786dd1055064603880dd081e13bc1bb864719d219ac1ef83bf05ae0b6c2d48e5b0c7901c606e84ef0bc6414c1a8907b0322100403880b719d21c5c424865d00021a2c12686268323178c2778351081e0fcc70283c10aee212467440bd8e2e125c05e81f881bb12bc277844d0ea607f4277849901ba056c24d829d1a261c5c67481910992472482e81ff05ae0b7445c82e5055a1e5c0048ded0d6e11a453a429d99d21b7417b40dd89de0fcc1f6823101ba05fc83d829d0e550376000848b01ba094c17bc2e319e1037667483770d7e0adc42282f701b91d4e277875308991cae38b8ce904ce07ec8e4451d916e20ba0fec4ef03fa1136975872b02fe41ec3b343a3892e3d2c37f41fd89de0fcc1f684990ea60ddc0fe85211c0a05fc18986170c4a105c83d80f919d21c5c08691c9074607ec0ff83d30596175c28e8fcf089a34543928a5083fb0ddc2458799246a0c4c06e80cf19d2049c16b80770002094c27f40dda46a0d04417843f00ee0f0c06e87c7019233a435f82d705b200040fe826d04cd1e6667482b71f0613fa3bccf83105d1d4e27783f307da401c32f875d0936072434787790ea61e3616b8ce88ea74674702868f0cbe1a2c32081c9200e0ddc09180f91096175c45b83cf19d2193c36e87528ef30a3408e81b68d7f344c35f8c628ecf03e438b801920b51cae37a9015105d1bd605b8f668d7f0524678400b801621fa161c00b05850a3e005828e8d77002c95444438016110a35cc00b10650e8e00583a28d67002c37a442580161092262c00b098907a600581e88d43002c742435f80160d7a192c00b06491a760058f3a8d27002c7ff468d8016457a0fec00b03f919ce00587d88c97002c35041e78016079a1cac00b072909ee005827a87d7002c1f5455d80161572323c00b0d7d022e005808a871f002c1c746438016468a25dc00b0975189e00592508c47002c8e140cb8016032a03fc00b00fd188600592448c37002c3db40e58016039212cc00b04b1180e00586028c2b002c32543bd80160ef206bc00b01ad183e005915284db002c13645fb801638f22fbc00b210517960058e0c8b9b002c35c45c3801642222dfc00b208916a600590388b27002c3c6458f8016164a2c6c00b0c4d161e38b8581a0f605fa2bbc65d0ee515c60ca87b28a6f18ac29b42e5a04a1de44ac42b385ca137431a85710aee0aca2b1c5af21b114de683868c86f30de4685452f9cb23a4a17bc2f7246a) (ReplayFast.packedGroup 6 0xeea0e6c03f0399060601f8180834700fc0d141c7807e071a005c03f0015005601f801485e700fc17944f1807e1482206c03f08190aa601f82a8842b00fc10a41f7807e07da274c03f1071134601f87b4808700fc021407d807e01f225dc03f22f112e601f8572894300fc2504481807e12ea236c03f0f95072e01f81ca88a700fc3e4444d807e1f12225c03f0c35111e01f87b2887b00fc3c84431807e1e3a1f1c03f07c5109e01f878a884300fc3c24409807e1e02200c03f0ef90fb601f877a876b00fc3ae43b3807e1d521d6c03f0e850e9601f872e82af00fc0ab4391807e33f2012c03f004901a601f806883a314e422581d083ff1bdc6ef404f9bb20e446e2404d9d3a19340ff404197820ed4698403f809a013c0a8803f008220ba1d0c65920150e165e283b51a810de61108d5d00790d8629c84590a9d0d4e00087930b190cf6410824e866314e492f432785be3f520edc493092216240ed431d8b3618c4739924e862f11542e986431e0909fe1c187d084fb050c09e8c6a84e30b8c16f89a681cf0554073424f844200f210fc63f06c2192a100c6bb0d3907a637f907b1e3d077e31f865d081e15d20dfc59f226d0666445803c83070d2480e4115a29e004c70f403d807a335a063c11522b2031c39c8e4108820d7a0afc35510e214b4406403d807a0552057c0c720f100f601e80af1a8a04140af8c18815f02bc426803d037e319c13e819922b2060a0ccc03d037e319c22384410b1a000439c81839832040c13a8d32815f00f40c181bf18ce02bc66b91db183204140818d451a66110413a8e07231e201a057c1bf18ce181466b403d99ae07a46a284e51a8635240df8c6703be111469f83b3067a00f422081831a8e133c1008ca723b630640148e07231e02bc4038275050214a40cc87208437030471b41e988b2335c0c184e7018206fc88b8c6683330dfc1c281988307060c6a284e119ad060e0df8c67008211640058183085e077e0df8c670c0a329c6a490d10032034c0f4809d8166381404e4183837e319c02084590016138c6a1810b0436476c3028f8f03be2dac0c1907f1832041401483491a9211640df8c67099e097c5e383b7100e09d4140852908d609fc3908f511f460dfc94a421b837e319c02084590016329c100cd49037e319c085814120fe2f1a0f4c141178d077e81491dd0c09057e0af81bf99ae06fc4058ca6837f35248768147178d06668148b6a82bf41ec633412789022e8a083c2230a2103d608383a081771eb43d587450e6e17842bd8670805f47e42fe401d88e2197400e8efd0c2e14fc347802f017611c432e801d1dfa185c29f868f037e414c08687b309dd02ee238801d0d1e13d4238801d0d1e17f41fc83fb06f21d72017c5fd07f20fec3ae401d83be429432e8471002e14e42a885610abe00bc07a85e320a6103c05d831d0eda0cc40af80cf003a008c24c84b1001645ac093810b0c2a17948fc82390c521a0421390570dba080448383270d461e7c3b889030ec224220b2c2e3179d057e238888f0abe15842a886db09d61e9434840f5802e077c2af831b005e15842a88539214a11c42f19053081e1db408f80cf01760cc400e802323ce049c24c84b1001641ec07a87a5021640a40c4823723f208e434088850972415c36e896b02be059438288871c1e1dac39686f90f3a04cc1a980e11125059638288ad099622820afcb711f1a220205dd053005e0fc43918455021602cc250405385c6165a028c27108a100be2388452802f005c0178557095e18ea00bc05107ee005c25784f0802f014c00b802f0aae3b1c2a44053805e0fdc028856100a613bc33f80bb25f6197c2ab84af241e15341af85e502ca33a2029c75b09dd014632f802f0abe15841fb8563233e02e4028850d00a61d6c02180690eba1dcc35c810b03920a2c22d8199104e125a0aec5f9172e107c5f04053895e00bc027805125f602e41fb824f241d014601785e90172158410f837103d100be1fb85af25a6169c25787d3074a00bc0298017062e01443209184805f0fdc2d384af0fa6467c969802f0c72150432f80bb0b5e17d42c5815f02ba186410d821f1b923f1458283ac84374b4c1fb85a7095e1f4c05d802f04361d6c71b868e82bb1a1c3fd868880a3013c028805302b900be96983f70b4e12bc3e985af074a13c423d847907da014400b8ec702ba00ba1f6d2d307ee12bc278847b08f208542d387d30b5e0e9405d875b0372471418b801d21e90f1e7668490878317640ed8e06877f11c401543bb801613aa1d1c9410493092448f438f9e7a1a321c3c4c90f0e1c421bcc0411dd90d8631286191d2a43242bf826d01b10d467c58760865b132c784432181160992186c6391eda401c2af908c85fb004c80342f78cba189a16ac59b249d0296109887c808b414402280a4853b12c4364425d8c56193434b424d801613a2115c4c30ebd07fe8208e3083fb3e9c10986d083a3074423689510a8e254a0e8c94b10b625220e6c1d10399071e0058015095e20f405091590e8247f400c80910e2d070e41e80a0832b0a141e385d7263103762d3849681431de40bf40858542021200ac65f0142002c23d847908e2137c22c8699093212bc0e389df03861a1434182a1054608dc346848b1f5a10543e587c905ba09cc16d9071100614d421082ad0012)) (q (ReplayFast.packedGroup 6 0x61c7b788ab112a47cc2a3862d05c2397c3bb80bb07a240c43f54187a5ba0b3404486b50726061a044c0010d564b7416683931f0e0224764850a81130e4c7c38089110e024c00086ab0b063b2472988cb116a19443e188ac8113024c00086ab0b5a4b7497b83930077084c044803b007a47bc2b291f920d2145a049d2f700021aac2c180931ca623f2049c09325ee0e4c05292dd059a0bb44d3923b113d0bb62e2829b8caa1ca20c3cf870a15024e860801a811300f42b2886123f2034200dc29b0462000497b839325ba3e1c32f82a10c72401c04580890a1215540c38cf70036007c146809321a2215214dc15500021aac2d692f70c8e0e8c158848505f509f6000826d1085027e04f85d30b2509e620a82fe846718642be408d894e02320d4cdf7035108961d2843c8407496c1e341e78c4a0bca0d7c4df0405068625c840109cd060e264804e8277184c1194105844a20da07fc0ff18e232bc09d8d6681ff09f46558149189d02b684080ad01a103c627983bc818f1bb40c140ad86ce22fa044c65d00261a2a03dc05f07b5012e915865f0d71011e674804700964aaa023d081008e2dcc0568d7b00f6079c0aa404785da02bc02586d7008e33a402584b52555011e023804b18e601ec61580c50052353c07f80af1b02012c639807b185603f40d0808908ce21643a64047815e36040258c7300f630ac06280fd008e0d241a2834d05ea35ec6b88d8719d210346a780f10de21bbc38a86eb018e3cbc3e784630535031e89e8399072e226a057cce91d56012c03d84e12556420444d409d8aba124203dc04b18e601ec0d78cb080f7476c674404b99d202bc03d8d7b1b0a02745e583b700950276615908121da21e4658404b80963604615810500f635ec1a4810b02a247e405980b9007a2f2c5b980370356067c13c8d4e80f7148403d810b09c6027465891db06610276271924900f718146588d8500f605045e5407ba1a2034c00c86050139012e0aa84e10096181403d90d0809705542708d830216031c44d804b1962031c0958c2a84f71a0c13d43319136012e05c804b224d069e085907e8343353c0d381a11a39079e271889a835f04f46c241a19a9e06840d581af1a5a34dc6c3917b03cd09e613c8d2c85eb0cfc1a28d7905ea35c218ec35d09ca1f520ddc0fd005200e419f81ba80db1b940364257a5d6095a176c4cf1d55093e20b8024845b130c3a7420389c6002a0f2d037222a13ba0dfd2cb09da4a641d4838c81cf1774127405ba06e4454005404d9bb6323c2198de28077021c01d400380b623ac02688e90006117c959805b009a000c3368222811f1b8498e405b80b60004001804d11d2194404788f521822c4c258923d11ee21ec3ef88f0811f013400188e911ce117402d86510cda1a6498184ab0f3a1e5c2a787350e6e37b460f87111d26036c14988f7108619947d582d91d36074202dc05b11ee000c467804d11d2194486088f511ce117404790a711e1016e02688e90006233c14a838711cd01360df88f5009a23dc02d90c111d5016e02688f7214a23c4026817511ed013602688e5037e23d402d930d11d5016e26786b505d2039a026c8e70006013447582030f561cdc32684cd052a191c467404d809a1ad40df88f511ce12c491e8f870c2623b48ee88e305da18341748309264d013602d804d037e23d411687ad03c908b600188f111de150c3a280030c9a167443d8b13119e0c7497e88e280b70134478800300b623ac10187ad0e8a490c476822d0932217426b422d837e3e1c47a405b8cce07943d6804d11e206fc47a84b123ba394c471858900b5079681a804d809a23940df930d11e9013600188f111d607942a188e7098601320f2c8e503c623ba0dfc00303ca1ad40df88f10c1a09720f2c8f70cc637744728663000606fc478862b1f5623bc0f29287093225d20f2c003037e23c42a185c70c561e7c3ce87710e6e103c2d041bf885e000c1d888eb214a23dc0f288ed037e1e7c3cb87690ee237b4473833111ca08b41f885d311c63fd41b688ef0a7a0d42198d03511ed08b6198800283cb0efc47190a511ee079411685a500061934315860d1f3107962078003076223ac85288f70c9a0fc422a8e071c0a126487684ef06c207921dfc3b123ba23aa198cf7306620da21d8c3b111ee174420786c705ba0efc3d186d305de000c14a85cd119d0efe0018f5b11c6000c854849920490ec61d887a90d9a415447343b18006080c47281e3216223ba001c8f3000623dc30682e9076223942658d9e8763000c47b83b111d21324174860d1b3d0ec6473800305d223dc20781e311de1724329805311ea3d5407388ea80073c84478800302ea23aa001c00311d237e447284c71e4223c432c86c121823eac2c488f511de0c7c1d886d91b890ec647488e511de0c7c2638ee7091e238c00a83d50302138c19b8db68007000c77d88e480073c8447883b11fe614d447583bf0bc6414c7d582750d1e060400145359e4205d4478443d824a10f2296c66b06bd14860858eea849f1f6c127451ba5fa23ea28cc2e308d237bc6fd450b8cbe401c04586f280cb04840324193852a0b7c0c9925c89eb103c066849709be1432279c58b0b0a02dc2c943538cae2062134d1fd0e82105c702415984d2056201fc03f06a5093601f824c83bf00fc0ef43bb807e) (ReplayFast.packedGroup 6 0x63401e80b311a203846248c4118722d2c60b8b9903ba0edc0528342809f40c48b485b90be101060848694805f375c621812f02562e1c6e48cbc802f006c468400f810a003c71b80b308a9003e042811702a2017c04280bf0166025427180bb0bfa1a0400e867b071e19b42a8800f0fae14e499280a31e4200bc00b804f0082131c26584b1017a2a12020c8090a72133c5f08127172e040406280ff02260e140dd819f0081044e69e8db71a5e067c1a4846a81ff172c18f877517b61dbc0a287ab06050316848815d1255013e04280bf012a138c2fe8539264a3c8400b804f0962037451f404f810a025427180bf0bfa14e49928017003a013c26484b111fa284c50d8369140d013e04280bf012a138c2fe8681003a19ec1c785510fae013c486405f810a02fc059809509c602ec2fe8681003a19ec1c7866d0aa2003c3eb93250146017c7908117005e005c26780c51466060c50a40c592ae202433684cb17c2049c5cb80c5020203fc150826d1e1605743fc8ed9089210d469e819f1a5d03fe26581648177021404a84e3017e007405c80ba81bb283c39f89d6817b23f43ab8a46817717f413784250d0219ec1c79325110a0a84139826b1666122c16482d301fd025604a83fb09cd025671b8085812a0932017c02f049a0fec1fc82a921ed00be08990f7079a0a9c223802e801b12643a5800d010a24a204ac3fb07f20ed2042c01701d5003605e8095010a11e423d821523f2005c24c874b0176003408d867f0cf21584307826105f2037208dc01709321d2c23d91f9001a11e410a82330ab6046c1d981b90922098c83480dc8237156c8fc801709321d2c05d85a7092a41a42d1838b01bb091c4b7400d88f611e410a84990cfa09640064095812a33a404280bc812b005c24c874b1e42007405d80bd08f211ec22c84e500f6054404a85fd0a1a221425d80b30a7245b433c848f06c61894042832112d625bc84e84ab01ba3d1411a4109883a4bca05ed0070cbe12643a58017003a139c275888f07f60fe41da80430d1e1a2c2a885610fae1e9497c83af09221b7405e40bb802e145424c91e7013b3074189835709cd021605a847908f6005c04291f9042a484405d809d10a9021605a847b010a04241fd84a125b2124a084c0b50a1a124a042c085017611ec0a880b3016a479c27285fd0aa200748b88539002e307428a87411e421d2c22c85c106b203ac7a280dc81d712b425588fa817702d400e874122aa005c27683f10dea0ea43d34085816a021405d9155037e11ec00e874108f208542d88e4d016a005c27290290bfa14344428b3322da19e4247822f109d02ee23d8479010a085405a80bb01d602d423d8479010a08543f180bb8116157433c92d90929021605a874b08f211ec04281090175021605a874b08f6007404240bb816a11ec00e85fd25b202ec8348492810b19e42fd82d9010a0b6a084c63903ed03ae0a987ba81770fec18e8226816b12c427080151e42137c23c847b003a03ac10a80bb016a3d1454284c7147d02d63848377106202d48db84310ab6125a075c017003a138400a8f2109be11e422c93250bfa14e433f86790aa203746898015003a3d142e0833309e206041048ce881bb28145328a850daa2a9a05dc47b09be005c04a84e108f2007414c8ce70186122c05d85fd08ea07da05dc67f0cf21a4c16c4095811641a42ae867901b9024e1108198810f146c030c37f00c216ec0438093205202e404880751181024e03085bb2616024c04a82fb07450256276809380c216ec358808703da0dfc1d4828f0b122302043c37f00c216ec3558f870d620b3c00d8f65246a0c641a080870c32185c309930b10aa1fac0aa807b240e48ac08487a51eaa44c42478451103a162419791cd0a620042043c37f0036445488780ed01d6017411f406585620e8a01dcf870e9616b401d406180c20dfc03280870126025445787e2812b006c4378b668127006c88a80871eca0dfc8188f870036226c903831b00f622c43f587af0f4a1bdc0a48b4e80cb0184254837f00363d948f7806502aa001486088ad05c6011c45887ae80cb3d9400d910f06fe3d948f7851700c301940418d0f00c2006c40a40619a1e0194049809505720adc7c3801b01761d2c2d6923d00c248ac3099117051502ee0418087012a0ae415b837f1f0e006c903831b00f606340aa8887017618fc08d85670cb616343f580c10212010a08dcefd1a4e18142808149023502ee00d8087012a0adc1bf8f87240e0c6c03d818d02aa0014443922b1ede1ccc3e690c105c622b204ace9902a9024e687801b02aa0b4c74c40898e16123a032c37f0656343a030c06100be030405f88ba807747249088095131a17f4030805f0b9d006e00086ab0b5a4b74166801b00760e4c44c92f7134a021c7c389c523160c644d88309095233d48188b7a803700ec00d80010d5616b41c9808900ca43044644065811200ec00086ab0b5a4bdc76489ff14c212a403240898076000435585ad0b064bdc1c98089113a394c30088fc8113000435585831ca600ec00086ab0b5a4b7416692f707263e1c044888723160c647b788a8811300ec00086ab0b5a0b840908601071212a4520403b8126000435585ad25ee0e4c96e803b25ee4b74166801b23163e1c18c80010d56160c72980890b8a024c2ca8393110e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a432287311ca20e4409a89b48343005c0aa829519bd016e121805a82e3130c78440e9832603a209ac0e1026a3022074c29501d2005c0aa83a303021d7c66f92fd063243dc7bf8725098626d2024c01702aa0e8c3af804719be4bf4004911b223a101c024851081d3005c1d1815501d21d7c0ba800881d3005c852851f2599017e23792070015005e860801680b70b4c023403b800208c4221402f8cbe1a3200bc1b9002e12c40df92fd005e1f042d684b11d2e00ec1fd91e709ca38dc0d18ea9247a18643098605003622c4145403b89da139c28685a702320682017c03b00bd005e0dc932325fa06fc00b84b1003600bc02d84b1003633a416982ad010e038403080e9113a27c40048f0902e221544ac8bf90376270a074c4b100c2006c05280e910a900be99192fd037e12c400d9207222a0c6c00d8087004e046401741a5834a25b200bd2fd0962005a0dfd2fd096206fc00bc061002d06fe25892fd010e12c42dd86ab0d620b3c30b8e07037e4c2c0308904837f1064030832d134106e697e81b88377437484e855a837312c40308908835b04f45f740c5821603120d4c557016a02aa0c7c18f02c906962e280a5053623f20cfc65f04ea0e3c3b282528333007c00c80d702ad065e903807b0ad5063e312823b01aa11320c6c02507da1efa0c4c0cd09c221920c3c0b3231e1b3a0c1cc411b52107c6e5417da3ce382420792c3089e46642734169899e05542884167891611d20b2c66b0c4d05862c581b10af208120aec13d02822e8202dd03700b6445427541538b1615fc1288206825b110429640498092088a095d115093502de6b4818a80e30484038405999d2030471b80590cc1027e05b809e824f002c729411b83aa0092084c65f011503fe16c8046800b045c00240eda3ba0ddc25785b50e320fa41d58311210233ca055c00f0d1d028e132866104c203542d5869c80db042c5a7813d1719015681d91230b62188a013c00523f2481c0aa807b02a20f8c01680ed004e015425880c1240e0dbc7c3806106ca23ec3ac810912da0a544514055804e00b40a880c1240e01ec0aa91f90a1a17f44428211264615a2013c0ed005a0544903807b07c600148fc80c1016600f401388a31842011c6ad8bc916da182c40b82db1ac6357c0ec83b7069201b401b83830a5206b40d28d571aca46f468c40278156009c02386dd00a9009e059811b007a011c16b86dd0576009c1758bd0804f011c16d803d0182009c1758d92804f00f40d580b304be03040aa84cf076e0bac61a8103004e1ebc1a4860b1b2d009e01380a31df209fc2ee855901fe363208dc03d008e1b741758b78815702cc41a80ab020b04140a0821c822704b40958b4a820b2e640948b3c815700f40d580c1057e02cc12f80a302aa133c5fb8bb116ae00a4081812f008e22fc16b82db0c16073c10e8cbd076e0d2477c827f0bba02ac65b80ff86ca41b42db8204818b19ac821828a812b052c0a48ba0809f2ebc0a38c50805b0544903807b07c6001401687ed01da013c3058ff303b61b7444d404f826e1a3c3208f211f5619da016c155000a197c016863f114e1a2c339860b0d5e1b242f582b70f8100b6076865f02a2481c03d83e3000a00b402780950c160724347919d07c2123423280c50cee03fc281864f05121b7402340ff8d1e072432f845b0516193c0cb82e904f20892062c155003a18140628046812b0554002920700f60f8c016809508e21d0444d80c582fa046a04ac1510182139c0aa404f82aa03041b884af1046013a016c151240e01ec1f1800523f200b2025c7e7063500b632f802d012a033411c845305b613c424984910b060df430b84170ce600940b3828c805b197c33680c10166028c0aa84cf0c1612bc0f3868f233a0f840d4849708ca00b4286867701fe114c16d881d04d6063c217825f0a5220d41a982be800b47e4903807b02a20aac1f180b30182001402590f7007a05543e081e7022603fc156840908a611b416d827504e60afc10e80090156177c08281a9084a0edc244852502ae141c0b4816b018901463128050820b2e9409e8bb081ff0b5c023404b800a0544060920700f60f8c15591f90096055408992070f761f0404a82ad04720b14139840908a613c424984910406002416d858906fa105c0128507068e02aa04ac2d7020901066cc81471799001603d82ab02aa011c08d82b705720aec156800523f2054406081130cbe02cc90383e300820b6c04a844b0d06190434081890dbe0c6c07f4095808e47e403d82ab240e0f8c0a880b301820554089800502360ae415b82ad0046025430584af09160c4c21280ff807a054c43487f30382049c07f415380123e34492412790d615641ee87f30706052c5ef409582aa001408d8041240e008c16d811b056e0ae415681130cbe139c00986c30d0606543c1875922b6059c0b080090b7a02541c083e513a101060aa90db064a467c2588415013a010208dc29d05ad044e00786c30bf904264ac81f111b90406270801481ff107c47d40d1931213244cf40c5893224649828910817b123410040bb8b0a162c05d81cb05760f2a05dc1d70d39025683b881d10460c52042c8fd098e275a027c2db1135010603088fb003644540178119009d00be020802e80bf006c46180d0809f013c3f583a700363e1c03d91f902a2) (ReplayFast.packedGroup 6 0x3a1c00b80b11d2a162c2bf8fab1df6429433188910c8e1b74903921700a24ab404b8206816313844ba40ad802e0b6a04fc0ad1e71024e0898bf7025e2d5a034c2e3002e103c323866b00e601a43838cf080e7009c239816c80d3191c8ee80cd00be01a4013810b031101a66898587194a02c41914061856e011a028c01701fd01262fb91fc8063005c049402f81e23d3200dc4bd1a25005e018801702aa0184034801b005e012431f82f710ce04d426084c3043e25e4507849f241603840388c01056a26b2024c0170ebe00bc018801b0982130c0248a3d214a05d44ac40498062130c260802f002e0554030801b009225e497a90a507fa0f5c682402f8062018400d802f026a12f4260897300922862017c031002e055400d807319ce006c018807300d2005c0aa805100c200bc24d80c30c7e005c0aa9081033e1bfa017c01b00d2005c0aa8051056e00ba039c017014212f42608f2102ea285a028c0171fe60284677402f8c7e3d5c018801702aa006c02883fd0a2200bc08a885280a3005c0aa8069003602f2018c01702aa01a400d83a30c7e014410780311e4201cc06c82f70cba004c1ef82b90d0e0d540f94073802e0e8c028891f0e9612cc0308f21041e055400d81df093602840618c0d19420a640708121059e2592028c01702aa018400d80c907fa014404f80730142215c24d80bb1819027e06a8051002e006c06483fd074618fc0aa80610cb20e3c48f80cb013e215c070834b01d3420438b40d580a2005c1d1801b00d2018406480d501d2196431f838f07fa05547bb910f123e488c3fa80e110ad03a600b815501b3028419c8cee81ab014400b801b02aa047400b83a30fe20672028c017003603241fe83a30c7e0554030865d00a2032c48f8ce32416215a028c0170746197431f82f700260354354805101b1035600b83a30c7e103c06a849306fa0dec24040d58c7e0bdc32e840f01aa1a4c1a0844c8193005c86283a280e7028468140618c8e03a400086650b9a08c420b80611fe60a840648f61033e0a340d8855480c303a400b807302aa01841d140e98c8e005c00d80e9059a055408ec0a119cd03a6174801702aa01a400d8cef0c8e0282064c659226a09641d040738192005c0aa83a3214e005c2d9801b0c8e088c3a38072819301a400d8017041e403417e8155017b3c8405082e919dd02863a38410810f128c24f88fa80e701cc6844069802e0b741cf860d003611b47bb802182aa13fa00dc377010e006c0b186a90142008416682cf0d76174c110881f00790086371860d00361b8c0b186a7004202842458069002e3e82050c01b02c638140108df70d4e18741c7801700ff05540bf402f821e00ba034c23705d1008600b801b004237dc11183a302c61a9c35481550dc612cc1bb8e050a221874034858f0ba614ec346817e80d3102427d40218036005c0b186a70d520554259848b00d2045411180a100fe02f401084808143005c2e9885f090e1ffc05040698036005c1d181550dc612cc28880690a7603242eb88890786140c41740c98036058c1bb86a90b1e02f435d80c905a2075a064c01702aa1b8c0b440698036058c00b8155074614441bb84b301921aa437185d307de0fd403f80bd0d76008406a80e902d201a427488111e5103a600d81630d4e0ddc35480bd0332033c35d84b3002e0e8c06481550dc6047413b8cf1053e03a2064c6a9002e05548aa90690192144410085d30a75058e00b8eaa8237122c2e64061844605d43628d0a80370ddc1e0801b00c2124c2478417006a005c0aa82e90c1a33bc08d83930442334496884c31ab9046e8878c3c80c3006c1bb85ad0ba6124c24784170d39006e0308307003501861bb85ad0ba6163c1d691e700f9006e00b81551c12046c1e08e09010e006c0bb8061034a25c208dc01704460192043c377010e16b42e9858f002e055412183c9023603940e981cb0812089488786bb058210542c782431c4a1ab41a781630c260dd417f824706520dac0da411b86ee021c2d685d30b1e090c0c0811b0c7e083c32f82d30332073208dc11b002e0554121816981d2184208dd0a7010f021c02489591bf2021c02489590c7e005c0aa816902e20ab4004811b14fe005c5498a61085a1cd40f04171810e05a400b8a9313920b7c090901f0e361cd40b882df093201c453041719c12203c53f416982d20b8c00b872682d3021c1568009026b005c3af411b881e37dc32e869319cd021e09a801702aa13ec0b88169026a177400b82210c7e055412182450cbe032c04382dd01ce03840c78bfb09324a6c6ae8fc90851021e121863f0cbe032c11b8415082e08e42ee8017044205540b9811b0412021c0c7c5dd002e08840708bfb1816127c94d417384860904667920b0fb505c686d8169826a005c024894102aa090c2d9849b0a66303a09ac0171bf205d41d140e981d20b8c16f896681d30124074411b82e6046c16440e985c60b7c4e540bb81c2247a04fc8471049016e0c791fc809319b400b83a3002e0554336824300920a5466f911b223a3dfc33281691d36377420240498092127c24c80868093005c0aa8d0f002e090c3368155052a337c88e911b00b63dfc288801702aa0ab402484b30b5a0ffc04f837701ca174c2c780bb0811016e0c981a102e2016c2dd80170cda090c88e911b02aa)) (q (ReplayFast.packedGroup 6 0x174c00140f18b62000a076c5ab0005037e2af800281a317742ed40c58bba1592061c3f7000502be2ee856c811b0fc400140538006014c04680af098601a408940af815e030c2618248818702bc31585c5081e19ac187879f0f3a1e5c3d087710e6e37b437c87dd08d20b74236811f23ba03ac323840f0996030c6ac88d303c62362061c92325de242a057c0af098601a448f40af80d202bc87540bb8cd6191c2078073024d02be26189410cba103c7048df70c2a126408f88d703820c3a046c9df00a6023400180af13be03fc4b0862b000647743238245121203ac21d88e1125602f43cf879d01c21cec3a287130e6e011c05d891b018a0b5473483010a722234933816b052a092a05dc66b047203fc6fb81e3056e14dc4ab40af92c203fc4a284c1123638240f1849912ae18bc495408d8006277c07f859900a61974207861511c202344a284c1123638246fb8499023e3fb43d086f902660384495408d8cba103c30a847100e60eea029c9df00a624e425e8945098e246c07f892b0956023400185990d4a1e8437c80af05ba050c068850e815f277c0388909127224ac1bb800313be03fc2cc84ab0d4a1e8c369865f05de011c14981c90efe04047f5894e80a7277c00185c503ae130c26484cb025e1f943f0890d0b320ddc48e8071095618d435288fd0f3a1e8c39a86d31e060b8c1778053015e07f430482f10bae220c10b8e5b125e0da418480f50845023604680030b8a277c05d84c90c9a014c48e408d8006277c4b08939097a131c4a2891b125601c4255845d081624242308607011a02bc4a788e10cd248cc1bc40bb92c2132449a40af926213244ab4087810e066204bc23902ed023e27281a2805306bc0cf400986f609e2001c92501e2000c24e84cf0052023c01480af012e03c4001849d0c6a1a7c3d186d30f421be426780b100120b7c178928d09ba08340ae8083038a21da014c0af012e03c4001849d0c6a1a7c3cb84030052002415680bb064e0004114864b126502be0018097099e002415684d2812f000c267815501e2127431a869f0f4211f426d83d108361362014c0f11f82000e0018029015e0ab4004895d01e218d4499865509560b8c04b40af815e03c4255900f0006257401489b90a5e03c2057c00312ba0acc07840979ff215bc0294071895e03b40ac4003805224cc07889df073e1b8c25582dd005206047d58337000624544a88121098e0c7c0388dc11972046c46d408b8596011a01dc00105d2030a014c93f01e200a401d864723ba266c4ff89b70f2e100c045925d1391022e335840f0c8e0ab4004854b01e601cc606403b80d224fa014c0f1127e05d44ac8097077602bc1cf82dd0cc612ac172808b0f46303c6898d0f0da600a406f81af05de0bc4682829713be1e5405d803b19fd049e238812682a711c400540078dd61c0400340d18002030e32f908f200e04b41c7402d88e200b41dd402f82e24204058837f082e05a4017886d22b247f40618b5d0e06050c5f8815301a2130425e8397087e325c1858c9882a7187430b8160805f05c484080b1082e187430b8169005e054c8ac91fd01a205861c783a282a702c40b8908106e213c420b861d0c4a07740e6858f02c602ec1748fab1bba05846088153051907360e6816283bb02c42de8162805f0e6c01741d7898624b20eacd9f17d205146464097812e0e7a06cc0d9095204720dec1bd013102162648084830b06140aa84710c8e48aa0c2c185054200120a4c14907b902fe06080be83a725ec5238a07099608d205fc0bf016621ca03bc40f08aa0c5c6fb866b00ee16ac05e83ea8343191c0d040c58b3217ba016c005018a00b20e8c5890b2219ac22b845108de37f428283048083010463a41cb8002185c0b98496839310dc24941bf8f461ec4700415d93be0142033c0ad008d013e033815d009d006e0aa816900360e8c0ce861d000206fa00dc22b02d2055423682e7003624e20dfc38f02fd05d61cf8471037d023e0aa8ce4809b17740e48047011e000c05d81cb000208c44b0816502ea199449a802b12821b042ea83bb03a219cc0cb804c811f04542cc82cb11ba18dc83a87971bda277c4b0808f206a08b47818935122e250497889528397045417086e70caa191c49a408f92c2023c08a41c98bba0cf20e0c0e1085506fe04b83ba837714740bf41b189ce06c41fc833483733ee47bb82c8836b02ec02341b18362321430f8c86836306c46ea84391b7506c630f8fd882732f640a38c7a8173330c646813917d101d604987e30172024403a8492834b314c0a38bb08127024c45f41a38d16103434340d1904a1354061403f849e00fa00bc01701a1068600b8f44833f005c2914179802e05e20cec0170bfd066600b83b88327005c1e9418f802e206a0c4c017108905de00b82c482e7005c36e4171802e15120b6c0170a4d05a600b91ea82c7005c16c4135802e237a097c017126d047600b8a64822b005c4af4113802e250a084c017123103fe00b896281e3005c4ad40d9802e281206ac0171311032e00b8a448193005c4c140bd802e18f205dc01705ad02c600b84b680930a8405d8843059601240588f2105d102c632f80011e7a423a024d00701620a8405d884303de197c118800108fe154c024865f045e0a3205dc0b104b60c32058d007054208c40848266812f) (ReplayFast.packedGroup 6 0x381c70484210c2e187404780550d0d00de23884e123ce00da02ad0ed0521014e11c865f06ee1a3c8ce846502de078c2eb86050072077a027c01b0c8e181400d91db1bf2423c19c8f6c8097061427340178096006c0da80ef0cbe08e400b8053015a05cc072869b051646dc15182a5077613443618850802f03bc064804f002d014e6fc80ef20a6014c08e80cb0992339a029d2190035012e00d81b501de00142f58173008d005e6fc801b221e414c00b804b1819013e6fc80ef20a605b402784c91a26012e0da82390cbe01c400d910f0122001490385eb009605cc3b1404f8196038406a40398cbe057c1464037863a046483f8194806703c40cc4027804e01cc1ec920301b9009e31581f88037009c019813d003600dc84081a706ce02cc0a8806d02522fba01bc027006604f40a08ba50036042c903807b07c641ec08280268067006c019810b20f6481c03d83e3043900ce05c801b21020d9c10e40279986006c903807b004e042c1f191f90f4a069c83d8019176232ec5fb8b5702960edc65a8275050232a42948103006e0d2465e84e10125009e0d2801b0032009c27081af00f642040598367096a01540a880fb197a00f46298b57195232ec5fb843300721b2c0d580c6804f006c01380b30fd1009e013804f0032439c07581db24b6068406c4027836a009c01980070cbe006c35c8053028e314a029c66d003600645cd8b9100ba013c029800c80bb03f426781af09c22eac5d6834908663bca019c0ad019a2ea2013c1b50472006c05984b50136054403c8119058e02b4003919d004d00be04b81b4804f38140c3401b80320eec00c801b027e1bfc01781b5004e006c37f80a9003604fc37f802f036a114c00c84af035e07a406d80ad000e170c20980b4805f043c000812d05061a32013c471003f001c033401b8b0203a200cc019092e105c207807f01f2006c03f8019092e105c20780f9021a41ec0aa862509e206d4421818b005e058c0bc819303d60204012401b892e187430b8453003602b479e8006803305540bf801f20f60dc401381b50c8e03e4868805d0a560062013c4f106fa00941b8846d0502026400d815508a641ec05681fb0031007e069819c803302c442a400b839e05747bb4007808e022c003806900be05cc005802702160444048807b240e40bc01989df09e2439c432832f019e0c4c0d783e50032206410e813903c2107c0d68bf680330e540fd81f503963f3c04a400b89ee1f8c38b81af095e002c0fa817f003e006202fc069000e277c045815500be011a019c0470066022c0aa8069000e277c02fc1731a2605a4050403380d2001c045805f00ea018425781af03ca13c40198083077605fc2c383e70031020e8179207065e0f940844033835e12640ad81c7250e40bc90381cd0f3a00cc197803d0e6e0f94026890d0bbe1e6c48540758116020c873812b00e9017e034800713be08e4045866b01e6059420791dd017a017c8f38491044a0adc0bd405fa3ba103c11c816500be029c246837b06fa08f401284fd03a1029e2db840f0396125c72d8e8f02f61c7c09180d10a260632034c00700d201846fb4069839e05740348377000e08e404581012456073402381730396381492d861d035e19cc14680a702be4b140cb4101877609a40e140cf804e044402e80750dd20adc44d40a787ba1d2409e887480d301a40538155020e0e8a034c37702aa06ec034925b00b6123a034c0b102aa06ec1ce80690f71029e6fb808380c2001a034c00702aa3fea010c7410775001e0108007039e0b8c0ae80531b3d001e0108239039e0b2408f808b0202001c03482e3037e1bf4369814d02a60bba003c0210116040411c81cf0592033c27c800700d3132426590eb00d22432003c2e3023e076435e81bf0f521bec37e86d30d9a053c0a682ef05e24c0c79980a701de0a4c0d5820d050e0864117870d0382020c09880071a41040609a8109065a0452067c0cf026a146408a40cf82b601ce72b87971bda16641718f03206a097451740218472073c04589df019e05740dc802113be073c0458239019e057448d81b90202131c49c866b081e01cc27f410193be022c4708239039e0b2488787511255033e4b088e1052a014c6b180051a25025607881c880b30adc02c406582ee0a142eb81008083010404a8be5028a321a02dc0cf0c2e122c02d80648287042c01340cd8282051c62740918232009a017d08110aa00bc3fb401f89be439c066840f088a068c24b828108261c5c2c4852b2092050a00cd1fd003e00640ab809102c220f42e1841281b303ac06c41e1940e132450741df879e22dc1e24153852603bc87940cd82a60332029c5dd00a501de2ee8256800701dc00140bf817e000a0d8c1b1000500c62ee803083bb429c00140498092000a0ebc5dd0c9107362ee9216832f17740cb41c99176000a0d4c1a9000500360068002801f003c00140a38146000a055c0ab000502d605a8002838b17748fd41c19666000a0d1c4f50005067e2ee837883330c5c001401d803a000a0c0c2c3000505de439800282eb25ac0014171894a000a0b5c4c500050586286800282bb1a8400141598b82000a0a1c5dd055d04ce19d800281c7038c001412f88aa000a072c0e50005048630180028237177489141138a2a000a080c5dd0ad503fe2a8800281eb))) (q (q (ReplayFast.packedGroup 5 0x7a004c011002e001400684e10156037c00e800301fe0cd4007801b0c0a12bc814848d0352424400481dd036a089403e818108ee116c19c817100cd00460088005002e077400d800d0916476c001918f0c8e181400f833904f900368f3801703ba0014001801b00f6481c8c791db0042030427280c307521e9471b809d02fa0cbc0118113001a02ac0718043036201041ad848f026616440b9817505f209540e940238036077400f82e9000e016403340218042001404884e68043000c002801b231e481c00b86470c0a139c08c8483001a04cc02040178042008c00b803b0369008601181b50002005c010839f0056009c09b4023800a008400d86050006463c030801f83aa066c5e8814718ed005e01080050036181400f81b50002005c03d8023004f006c0028e3704da0304245804a804706d4118801b068201ac17440178042001400d8605003e008c0da9235000601ec903807700a2000c002918f065e0f94814839f23b60c4c91880af00621384245866f002e12fc528818f004e060a00bc01711f609c40c840318fd6005c0ff4023836a08c400d8341000a48d477384af0c3a105c01f828b006a481c10d8372803f0014010801b0006463c4ef8007003e12bc00d86050062039c01984ab0081007e010800513be006c3028003231e004403b8033000e071401e801b0046122c3378197003d008e0208031095a0292010c0050c8e0044323814320a50016002802108e20eea010c015000b00140018f7700350016002882e802f021447e40058042006a001c6e3002e0014001801b0202008c019c1cd007a476c02682e9000e0adc033819f08521f6c42181852005008e0028003002e04040e6801b0c0a43b41bb807b240e008c0d783f31c6e0222011c065003f21d40a48558802f001400ac6470023007c0da4003811a004412680bf02a200cc033801b01ea0014019808d002209348ed8063022e00540018605033203b405182b7016d00560da816301450046097801b000a000c41e8f82800b006c00280370c71001601c8053016a122c0028015009e11ec1bb8127036a40540918125006e197c11c8237008a1a0c146801710ea06cc08d801100460652029c04f000a13b2027c037007206bc2138e070546156a01bc03908f211ec02781b500a606bc01b91e70449014e1bb8005024e00e433f867908f6013c0da868d09da122c2df82bd0d7d013e01c9155000a013c0b384ec809f00e40d784271c0e18942844039800a0eea01bc3f309a206dc0de4005800a013c0da400586ee02ec00d8055091600dc03d92070472181423a80050d1e014c01c815880ab006c01b812323ce) (ReplayFast.packedGroup 3 0xb2002c2fd036a05540098009056e00446fb80b1000a13dc68280290e2d00260da840f001a04940aa865f09fe1afc1ef90810cea005400480b08017002c27f401582aa2012008c40f02aa06d415b8e15092a0df41bd8011010e027a008c1b50e7203dc1408855004a07ec04c400f825a1d02006c475005d00160aa83d1000a0e8c28880150445001600c815507a200140da80610013197c00c848b036a08e42328237221e002409d826b036a13fc0339081236e20a2004c6bf0cbe0064091812504f60dac28883df123e1e24392400582ce0062001c0050006005c00684e100220074007919d0036061c30280090266)) (q (ReplayFast.packedGroup 2 0x3c03786471a2633c480a836b01422d9c02b82e3018a05ac0908511041500060238003000a001c0aa80010cca13ea000c01b036a000406b835f262e016c4174005800a000c00482390036197c15b878302aa002c00d815509fe1afc0eb836b00ad00260da9007009222cc01d400585fa06d4002801b056e) (ReplayFast.packedGroup 0 0x23800302aa00040568163003606244ef86bf09fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25529 : (runProg 6 (evenMask 217) (s25529,get4 s25529 0) p25529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h23 h30 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s25529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4245 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1123,Z5705,Z1123,Z1123⟩,⟨Z2079,(R Z7073 u16 16),Z2079,Z2079⟩,(R u57 Z2914 57)⟩,⟨⟨Z225,(R (R (R Z5063 u23 23) u87 87) u106 106),Z225,Z225⟩,⟨(R u91 Z1384 91),Z5814,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2291 u106 106),(R Z7280 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3093⟩,⟨⟨(R u4 Z555 4),(R (R Z5252 u23 23) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1712,(R Z6342 u16 16),Z1712,Z1712⟩,⟨Z2576,(R Z7475 u16 16),Z2576,Z2576⟩,Z3489⟩,⟨⟨Z903,(R Z5379 u106 106),Z903,Z903⟩,⟨Z1935,(R Z6871 u111 111),Z1935,Z1935⟩,⟨(R u117 Z2738 117),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5734,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2154,(R (R Z7127 u64 64) u128 128),Z2154,Z2154⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z5138 u106 106),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u91 Z1424 91),Z5859,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2362,(R (R Z7304 u16 16) u111 111),Z2362,Z2362⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1787,(R (R (R Z6566 u30 30) u64 64) u128 128),Z1787,Z1787⟩,⟨Z2623,(R (R Z7538 u64 64) u128 128),Z2623,Z2623⟩,Z3613⟩,⟨⟨(R u4 Z978 4),Z5521,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,Z6913,Z1968,Z1968⟩,⟨(R u53 Z2759 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4565 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1280 121),(R Z5757 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R (R Z7162 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z378 68),Z5184,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1490,Z6006,Z1490,Z1490⟩,⟨(R u15 Z2410 15),(R (R Z7394 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u15 Z720 15),(R (R Z5295 u23 23) u87 87),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1828 4),Z6734,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,(R Z7675 u111 111),Z2670,Z2670⟩,Z3690⟩,⟨⟨(R u68 Z1015 68),Z5569,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2010,(R Z6968 u111 111),Z2010,Z2010⟩,⟨Z2806,(R Z7827 u111 111),Z2806,Z2806⟩,Z4185⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4692,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1335,(R Z5785 u106 106),Z1335,Z1335⟩,⟨Z2254,(R Z7200 u16 16),Z2254,Z2254⟩,(R u121 Z3036 121)⟩,⟨⟨(R u14 Z459 14),(R (R Z5207 u23 23) u87 87),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u32 Z1557 32),(R Z6222 u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2493,(R (R Z7444 u16 16) u30 30),Z2493,Z2493⟩,Z3359⟩,⟨⟨(R u65 Z840 65),(R (R Z5311 u23 23) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),(R Z6787 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2710,(R (R Z7729 u64 64) u128 128),Z2710,Z2710⟩,Z3763⟩,⟨⟨(R Z1100 u30 30),Z5676,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2052,(R Z7028 u111 111),Z2052,Z2052⟩,⟨(R Z2880 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4217 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4258,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(R Z5710 u106 106),Z1127,Z1127⟩,⟨Z2083,(R Z7077 u16 16),Z2083,Z2083⟩,(R u57 Z2921 57)⟩,⟨⟨Z251,(R (R Z5070 u23 23) u87 87),Z251,Z251⟩,⟨(R u91 Z1389 91),Z5842,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2326 109),Z7288,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z574 68),(R (R Z5257 u23 23) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,Z6370,Z1729,Z1729⟩,⟨Z2585,(R (R Z7480 u16 16) u111 111),Z2585,Z2585⟩,Z3530⟩,⟨⟨Z914,Z5388,Z914,Z914⟩,⟨Z1945,(R Z6878 u111 111),Z1945,Z1945⟩,⟨(R u117 Z2744 117),Z7772,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4489,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1235,Z5740,Z1235,Z1235⟩,⟨Z2160,(R (R Z7134 u30 30) u111 111),Z2160,Z2160⟩,Z2946⟩,⟨⟨(R u4 Z341 4),(R Z5153 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1436,Z5863,Z1436,Z1436⟩,⟨(R u14 Z2366 14),(R (R Z7352 u64 64) u128 128),(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3204⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1803,(R Z6642 u111 111),Z1803,Z1803⟩,⟨Z2645,(R (R Z7577 u64 64) u128 128),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u4 Z986 4),Z5538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,(R Z6922 u30 30),Z1973,Z1973⟩,⟨(R u53 Z2763 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4577 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1311 u30 30),(R Z5770 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2230,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2230,Z2230⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z418 65),Z5189,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),(R Z6062 u30 30),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u15 Z2420 15),(R (R Z7401 u16 16) u30 30),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3317⟩,⟨⟨(R u15 Z724 15),(R (R Z5299 u23 23) u87 87),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1836 4),(R Z6745 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2680,Z2680⟩,Z3713⟩,⟨⟨(R u53 Z1041 53),Z5583,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2026,(R (R Z6991 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u53 Z2817 53),(R Z7834 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4713,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1339,Z5798,Z1339,Z1339⟩,⟨Z2266,(R (R Z7247 u64 64) u128 128),Z2266,Z2266⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z5226 u23 23) u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6270,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2502 u111 111),(R (R (R (R Z7452 u16 16) u30 30) u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3384⟩,⟨⟨Z859,Z5352,Z859,Z859⟩,⟨(R u53 Z1881 53),(R Z6819 u30 30),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2716,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2716,Z2716⟩,Z3780⟩,⟨⟨Z1105,Z5689,Z1105,Z1105⟩,⟨Z2058,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2058,Z2058⟩,Z2892,(R (R Z4229 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1196 32),Z5718,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2123 121),(R Z7085 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z276 u78 78),Z5081,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1393 91),Z5848,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z7295 u16 16),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z583 68),(R (R Z5262 u23 23) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1750,(R (R Z6446 u64 64) u128 128),Z1750,Z1750⟩,⟨Z2602,(R (R Z7486 u16 16) u111 111),Z2602,Z2602⟩,Z3564⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5402,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1950,Z6885,Z1950,Z1950⟩,⟨(R u117 Z2751 117),(R Z7784 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4513 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5745,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2194,Z7141,Z2194,Z2194⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z361 68),Z5162,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1470 u30 30),Z5867,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2377 109),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5280 u23 23) u87 87),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1814,(R Z6678 u111 111),Z1814,Z1814⟩,⟨Z2660,(R Z7620 u111 111),Z2660,Z2660⟩,Z3645⟩,⟨⟨(R u68 Z999 68),(R Z5547 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,(R (R Z6931 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u117 Z2783 117),(R Z7815 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4604,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1325,(R Z5774 u106 106),Z1325,Z1325⟩,⟨(R Z2238 u111 111),Z7184,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5196 u23 23) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1544,Z6142,Z1544,Z1544⟩,⟨Z2455,(R Z7425 u16 16),Z2455,Z2455⟩,Z3337⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5303 u23 23) u87 87),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1851 68),(R Z6764 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,Z7701,Z2697,Z2697⟩,Z3729⟩,⟨⟨(R u117 Z1059 117),Z5659,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2030,(R (R Z7008 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u117 Z2834 117),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R (R Z4209 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4720,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1370 91),Z5803,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2274,(R (R Z7254 u30 30) u111 111),Z2274,Z2274⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z517 u27 27),(R (R Z5231 u23 23) u87 87),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z6302 u16 16),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2506 u128 128),(R (R (R Z7460 u16 16) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3428⟩,⟨⟨Z882,Z5362,Z882,Z882⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6845 u30 30) u111 111),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2725 53),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩,⟨⟨Z1114,Z5694,Z1114,Z1114⟩,⟨Z2064,(R Z7053 u16 16),Z2064,Z2064⟩,Z2901,(R (R Z4233 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4382 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1205 u23 23),Z5722,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2140,(R (R Z7117 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z304 u23 23),Z5111,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u32 Z1413 32),Z5852,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2348,(R Z7300 u16 16),Z2348,Z2348⟩,Z3158⟩,⟨⟨(R u68 Z590 68),(R (R Z5266 u23 23) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1763 u106 106),(R Z6538 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2609,(R (R Z7521 u64 64) u128 128),Z2609,Z2609⟩,Z3591⟩,⟨⟨(R Z966 u87 87),Z5413,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1963,(R (R Z6900 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u53 Z2755 53),(R Z7791 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4551,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5749,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,(R (R Z7151 u64 64) u128 128),Z2207,Z2207⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z371 68),Z5174,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1479,Z5872,Z1479,Z1479⟩,⟨Z2406,(R Z7380 u111 111),Z2406,Z2406⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z716 15),(R (R Z5284 u23 23) u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1818,(R (R Z6710 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2666,(R (R Z7659 u64 64) u128 128),Z2666,Z2666⟩,Z3674⟩,⟨⟨(R u68 Z1008 68),Z5555,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,(R Z6940 u16 16),Z1995,Z1995⟩,⟨(R u117 Z2787 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4149 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4660,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1330,(R Z5780 u106 106),Z1330,Z1330⟩,⟨Z2242,(R (R Z7192 u16 16) u30 30),Z2242,Z2242⟩,(R u121 Z3026 121)⟩,⟨⟨Z436,(R (R Z5203 u23 23) u87 87),Z436,Z436⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6166 u64 64) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7434 u16 16) u30 30),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5307 u23 23) u87 87),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1859 68),(R Z6781 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,(R (R Z7717 u64 64) u128 128),Z2704,Z2704⟩,Z3759⟩,⟨⟨Z1076,(R Z5665 u106 106),Z1076,Z1076⟩,⟨Z2044,(R (R Z7015 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u117 Z2846 117),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R (R Z4213 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5057 u23 23) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1375 91),Z5810,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2285,Z7268,Z2285,Z2285⟩,Z3086⟩,⟨⟨(R Z541 u79 79),(R (R Z5247 u23 23) u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1694 65),(R Z6326 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3456⟩,⟨⟨Z895,Z5372,Z895,Z895⟩,⟨(R u117 Z1913 117),(R (R Z6855 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3827⟩,⟨⟨Z1118,Z5701,Z1118,Z1118⟩,⟨Z2073,(R Z7068 u16 16),Z2073,Z2073⟩,Z2908,(R (R Z4238 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4246 u23 23) u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1124,Z5706,Z1124,Z1124⟩,⟨Z2080,(R Z7074 u16 16),Z2080,Z2080⟩,(R u57 Z2917 57)⟩,⟨⟨Z228,(R (R Z5064 u23 23) u87 87),Z228,Z228⟩,⟨(R u91 Z1386 91),Z5815,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2292 u106 106),(R (R Z7282 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3094⟩,⟨⟨(R u4 Z560 4),(R (R Z5253 u23 23) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1718,(R (R (R Z6346 u16 16) u64 64) u128 128),Z1718,Z1718⟩,⟨Z2581,(R (R Z7476 u16 16) u111 111),Z2581,Z2581⟩,Z3495⟩,⟨⟨Z908,(R Z5380 u106 106),Z908,Z908⟩,⟨Z1937,(R (R Z6873 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4473 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5735,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2157,(R Z7129 u30 30),Z2157,Z2157⟩,(R u121 Z2943 121)⟩,⟨⟨Z334,Z5144,Z334,Z334⟩,⟨(R u91 Z1429 91),Z5860,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u14 Z2363 14),(R Z7305 u16 16),(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u109 Z644 109),(R (R (R Z5272 u23 23) u87 87) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1789,(R (R Z6626 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2634,(R (R Z7545 u64 64) u128 128),Z2634,Z2634⟩,Z3614⟩,⟨⟨(R u4 Z980 4),Z5525,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,(R Z6914 u111 111),Z1970,Z1970⟩,⟨(R u53 Z2760 53),Z7797,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4566 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1288,(R Z5758 u106 106),Z1288,Z1288⟩,⟨Z2223,(R (R Z7166 u64 64) u128 128),Z2223,Z2223⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z379 68),Z5185,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1495 u125 125),Z6010,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u15 Z2411 15),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u15 Z721 15),(R (R Z5296 u23 23) u87 87),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1831 4),(R Z6738 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R (R Z7677 u64 64) u128 128),Z2671,Z2671⟩,Z3691⟩,⟨⟨(R u68 Z1016 68),Z5571,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,(R (R Z6970 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u53 Z2807 53),(R (R Z7829 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4694,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1336,(R Z5787 u106 106),Z1336,Z1336⟩,⟨Z2256,(R (R (R Z7201 u16 16) u64 64) u128 128),Z2256,Z2256⟩,(R u121 Z3037 121)⟩,⟨⟨Z464,(R (R Z5223 u23 23) u87 87),Z464,Z464⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z6230 u64 64) u128 128),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2495,(R (R Z7447 u16 16) u30 30),Z2495,Z2495⟩,Z3372⟩,⟨⟨(R u65 Z843 65),(R (R Z5312 u23 23) u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6788 u16 16),Z1871,Z1871⟩,⟨Z2713,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2713,Z2713⟩,Z3775⟩,⟨⟨(R Z1101 u30 30),Z5677,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2053,(R (R Z7030 u64 64) u128 128),Z2053,Z2053⟩,⟨(R Z2881 u64 64),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4218 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4266,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R Z5713 u106 106),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z7078 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2922 57)⟩,⟨⟨Z264,(R (R Z5071 u23 23) u87 87),Z264,Z264⟩,⟨(R u91 Z1390 91),Z5844,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2328 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5258 u23 23) u87 87) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1734,Z6394,Z1734,Z1734⟩,⟨Z2599,(R (R (R Z7482 u16 16) u64 64) u128 128),Z2599,Z2599⟩,Z3531⟩,⟨⟨Z915,Z5389,Z915,Z915⟩,⟨Z1947,(R (R Z6880 u64 64) u128 128),Z1947,Z1947⟩,⟨(R u117 Z2745 117),(R Z7773 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4497,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1242 57),Z5742,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,(R (R (R Z7136 u30 30) u64 64) u128 128),Z2161,Z2161⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z346 4),(R Z5154 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1446 u96 96),Z5864,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u14 Z2367 14),(R Z7353 u30 30),(R u14 Z2367 14),(R u14 Z2367 14)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u14 Z659 14),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1805,(R (R Z6650 u64 64) u128 128),Z1805,Z1805⟩,⟨Z2646,(R (R Z7587 u64 64) u128 128),Z2646,Z2646⟩,Z3620⟩,⟨⟨(R u4 Z987 4),Z5539,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z6926,Z1974,Z1974⟩,⟨(R u117 Z2780 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4579 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1314 u30 30),(R Z5771 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2235,(R (R Z7172 u64 64) u128 128),Z2235,Z2235⟩,(R Z2998 u106 106)⟩,⟨⟨(R u65 Z421 65),Z5191,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1531,(R Z6090 u111 111),Z1531,Z1531⟩,⟨(R u15 Z2421 15),(R (R (R Z7410 u16 16) u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3321⟩,⟨⟨(R u15 Z725 15),(R (R Z5300 u23 23) u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1837 4),(R (R Z6747 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,(R (R Z7687 u64 64) u128 128),Z2681,Z2681⟩,Z3719⟩,⟨⟨(R u53 Z1043 53),Z5585,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2027 u111 111),(R (R (R Z7000 u30 30) u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z7836 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4205 u23 23) u87 87)⟩⟩,⟨⟨⟨Z175,Z4714,Z175,Z175⟩,⟨Z1340,Z5799,Z1340,Z1340⟩,⟨Z2267,(R Z7248 u30 30),Z2267,Z2267⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5228 u23 23) u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1611 32),Z6274,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7453 u16 16),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3413⟩,⟨⟨Z864,Z5356,Z864,Z864⟩,⟨(R Z1893 u45 45),(R (R Z6828 u64 64) u128 128),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2717,(R Z7743 u30 30),Z2717,Z2717⟩,Z3782⟩,⟨⟨Z1107,Z5690,Z1107,Z1107⟩,⟨Z2059,(R (R Z7036 u64 64) u128 128),Z2059,Z2059⟩,Z2895,(R (R Z4230 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1197 32),Z5719,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2125 121),Z7087,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z279 u78 78),Z5086,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1394,Z5849,Z1394,Z1394⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7297 u16 16) u30 30),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z5263 u23 23) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1760 u106 106),(R Z6454 u30 30),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2606,(R (R (R (R Z7487 u16 16) u64 64) u111 111) u128 128),Z2606,Z2606⟩,Z3566⟩,⟨⟨(R Z941 u27 27),Z5407,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1954,(R Z6886 u16 16),Z1954,Z1954⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7786 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4517,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1268 121),Z5746,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z7142 u111 111),Z2196,Z2196⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z365 68),Z5163,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1471 u30 30),Z5868,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2382 109),(R Z7367 u111 111),(R u109 Z2382 109),(R u109 Z2382 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5281 u23 23) u87 87),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1815,(R (R Z6685 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2661,(R (R Z7642 u64 64) u128 128),Z2661,Z2661⟩,Z3647⟩,⟨⟨(R u68 Z1002 68),(R Z5548 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1982,(R Z6934 u16 16),Z1982,Z1982⟩,⟨(R u117 Z2784 117),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4122 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4605,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1326,(R Z5776 u106 106),Z1326,Z1326⟩,⟨Z2239,(R (R Z7187 u64 64) u128 128),Z2239,Z2239⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5197 u23 23) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6146,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2456,(R Z7430 u16 16),Z2456,Z2456⟩,Z3339⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5304 u23 23) u87 87),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1853 68),(R Z6769 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,Z7707,Z2698,Z2698⟩,Z3754⟩,⟨⟨(R u117 Z1067 117),Z5660,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,Z7009,Z2032,Z2032⟩,⟨(R u117 Z2835 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R (R Z4210 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4726,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1372 91),Z5806,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2275,(R (R (R Z7256 u30 30) u64 64) u128 128),Z2275,Z2275⟩,(R Z3074 u64 64)⟩,⟨⟨Z523,(R (R Z5232 u23 23) u87 87),Z523,Z523⟩,⟨(R u1 Z1663 1),(R Z6306 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7461 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3452⟩,⟨⟨Z885,Z5364,Z885,Z885⟩,⟨(R u117 Z1907 117),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),(R Z7749 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3801⟩,⟨⟨Z1115,Z5698,Z1115,Z1115⟩,⟨Z2065,(R Z7058 u30 30),Z2065,Z2065⟩,Z2904,(R (R Z4234 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1221,Z5723,Z1221,Z1221⟩,⟨Z2147,Z7120,Z2147,Z2147⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5131,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1418 u27 27),Z5855,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2359,(R Z7301 u16 16),Z2359,Z2359⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z592 68),(R (R Z5267 u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1764 u106 106),(R Z6546 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,(R (R Z7528 u30 30) u111 111),Z2610,Z2610⟩,Z3593⟩,⟨⟨Z970,Z5414,Z970,Z970⟩,⟨Z1964,Z6901,Z1964,Z1964⟩,⟨(R u53 Z2756 53),Z7792,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4553 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5750,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,Z7154,Z2210,Z2210⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z372 68),Z5175,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1481,(R Z5970 u16 16),Z1481,Z1481⟩,⟨Z2407,(R (R Z7387 u64 64) u128 128),Z2407,Z2407⟩,(R Z3234 u64 64)⟩,⟨⟨(R u15 Z717 15),(R (R Z5292 u23 23) u87 87),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1822 4),(R Z6716 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,(R (R Z7666 u64 64) u128 128),Z2667,Z2667⟩,Z3675⟩,⟨⟨(R u68 Z1010 68),Z5556,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,(R Z6942 u16 16),Z1998,Z1998⟩,⟨(R u117 Z2788 117),Z7823,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4153⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4677,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1331,(R Z5782 u106 106),Z1331,Z1331⟩,⟨Z2243,(R Z7193 u16 16),Z2243,Z2243⟩,(R u121 Z3027 121)⟩,⟨⟨Z440,(R (R Z5204 u23 23) u87 87),Z440,Z440⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6194 u30 30),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7436 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3353⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5308 u23 23) u87 87),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1860 68),(R (R Z6783 u16 16) u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,(R (R Z7722 u64 64) u128 128),Z2705,Z2705⟩,Z3760⟩,⟨⟨Z1082,(R Z5669 u106 106),Z1082,Z1082⟩,⟨Z2046,(R Z7019 u111 111),Z2046,Z2046⟩,⟨(R Z2857 u87 87),(R (R Z7848 u64 64) u128 128),(R Z2857 u87 87),(R Z2857 u87 87)⟩,(R (R (R Z4214 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5059 u23 23) u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1377 91),Z5811,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2287,(R (R Z7271 u64 64) u128 128),Z2287,Z2287⟩,Z3087⟩,⟨⟨Z546,(R (R (R Z5248 u23 23) u87 87) u106 106),Z546,Z546⟩,⟨(R u65 Z1698 65),(R Z6330 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7468 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3458⟩,⟨⟨Z897,(R Z5373 u106 106),Z897,Z897⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6859,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3828⟩,⟨⟨Z1119,Z5702,Z1119,Z1119⟩,⟨Z2076,(R Z7070 u16 16),Z2076,Z2076⟩,(R Z2909 u128 128),(R (R Z4239 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4250 u23 23) u87 87),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1125,Z5707,Z1125,Z1125⟩,⟨Z2081,(R Z7075 u16 16),Z2081,Z2081⟩,(R u57 Z2918 57)⟩,⟨⟨(R u14 Z243 14),(R (R Z5066 u23 23) u87 87),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u91 Z1387 91),Z5816,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2293,Z7283,Z2293,Z2293⟩,Z3098⟩,⟨⟨(R u4 Z561 4),(R (R Z5255 u23 23) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1720,Z6350,Z1720,Z1720⟩,⟨Z2582,(R (R (R Z7478 u16 16) u64 64) u128 128),Z2582,Z2582⟩,Z3498⟩,⟨⟨Z911,(R Z5381 u106 106),Z911,Z911⟩,⟨Z1939,Z6874,Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4474 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5737,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2158,(R Z7132 u30 30),Z2158,Z2158⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z335 4),Z5145,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1430 91),Z5861,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u14 Z2364 14),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z645 109),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1796,Z6630,Z1796,Z1796⟩,⟨Z2635,Z7548,Z2635,Z2635⟩,Z3615⟩,⟨⟨(R u4 Z982 4),Z5528,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,(R (R Z6916 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u53 Z2761 53),(R Z7800 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4573 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1296,(R Z5759 u106 106),Z1296,Z1296⟩,⟨Z2224,(R Z7167 u111 111),Z2224,Z2224⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z389 1),Z5186,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u125 125),(R Z6018 u111 111),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2418,(R (R Z7397 u64 64) u128 128),Z2418,Z2418⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u15 Z722 15),(R (R Z5297 u23 23) u87 87),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1833 4),Z6739,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2674,(R (R Z7681 u64 64) u128 128),Z2674,Z2674⟩,Z3696⟩,⟨⟨Z1023,Z5573,Z1023,Z1023⟩,⟨(R Z2024 u111 111),(R Z6979 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2808 53),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4188⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4706,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1337,(R Z5788 u106 106),Z1337,Z1337⟩,⟨Z2258,Z7211,Z2258,Z2258⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z487 u78 78),(R (R Z5224 u23 23) u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u15 Z1569 15),(R Z6234 u16 16),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2498,(R (R Z7449 u16 16) u30 30),Z2498,Z2498⟩,Z3373⟩,⟨⟨(R u65 Z845 65),Z5333,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R (R Z6790 u16 16) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2714,(R (R Z7732 u64 64) u128 128),Z2714,Z2714⟩,Z3776⟩,⟨⟨(R Z1102 u30 30),Z5678,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2055,(R Z7031 u111 111),Z2055,Z2055⟩,(R Z2883 u64 64),(R (R Z4219 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4275 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R Z5714 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R (R Z7079 u16 16) u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2927 57)⟩,⟨⟨Z270,(R (R Z5072 u23 23) u87 87),Z270,Z270⟩,⟨(R u91 Z1391 91),Z5846,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2330 109),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3102⟩,⟨⟨(R u68 Z580 68),(R (R Z5259 u23 23) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1735,(R (R Z6398 u64 64) u128 128),Z1735,Z1735⟩,⟨Z2600,(R (R Z7483 u16 16) u111 111),Z2600,Z2600⟩,Z3546⟩,⟨⟨Z916,Z5397,Z916,Z916⟩,⟨Z1948,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R (R Z7775 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4501,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1253 57),Z5743,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2162,Z7137,Z2162,Z2162⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z347 4),(R Z5156 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5865,Z1447,Z1447⟩,⟨(R u14 Z2368 14),(R Z7358 u30 30),(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u14 Z661 14),(R (R Z5278 u23 23) u87 87),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1808,(R Z6662 u111 111),Z1808,Z1808⟩,⟨Z2649,(R (R (R Z7596 u30 30) u64 64) u128 128),Z2649,Z2649⟩,Z3633⟩,⟨⟨(R u4 Z989 4),Z5541,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6927,Z1975,Z1975⟩,⟨(R u117 Z2781 117),(R Z7812 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4586 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1315,(R Z5772 u106 106),Z1315,Z1315⟩,⟨(R Z2236 u111 111),(R Z7173 u16 16),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z422 65),Z5192,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1533,(R (R Z6098 u64 64) u128 128),Z1533,Z1533⟩,⟨(R Z2422 u45 45),(R (R (R Z7422 u16 16) u64 64) u128 128),(R Z2422 u45 45),(R Z2422 u45 45)⟩,Z3331⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z5301 u23 23) u87 87),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u4 Z1838 4),(R Z6749 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R (R Z7694 u30 30) u111 111),Z2693,Z2693⟩,Z3725⟩,⟨⟨(R u117 Z1056 117),Z5656,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2028 u111 111),Z7005,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2820 53),(R Z7837 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4206 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4716,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1368 91),Z5800,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2268,(R Z7250 u30 30),Z2268,Z2268⟩,Z3052⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5229 u23 23) u87 87),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6282 u111 111),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7457 u16 16),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3422⟩,⟨⟨Z871,Z5359,Z871,Z871⟩,⟨(R u117 Z1900 117),(R (R Z6838 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2718,(R Z7744 u30 30),Z2718,Z2718⟩,Z3784⟩,⟨⟨Z1110,Z5691,Z1110,Z1110⟩,⟨Z2061,(R Z7038 u16 16),Z2061,Z2061⟩,Z2897,(R (R Z4231 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1200 32),Z5720,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7091,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z280 u78 78),(R Z5105 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1407 32),Z5850,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7298 u16 16),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z5264 u23 23) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,(R (R Z6490 u64 64) u128 128),Z1761,Z1761⟩,⟨Z2607,(R (R (R Z7488 u16 16) u64 64) u128 128),Z2607,Z2607⟩,Z3586⟩,⟨⟨(R u91 Z952 91),Z5408,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1959,Z6893,Z1959,Z1959⟩,⟨Z2753,(R Z7788 u111 111),Z2753,Z2753⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4538,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),Z5747,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R (R Z7144 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z366 68),Z5164,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1474,Z5869,Z1474,Z1474⟩,⟨Z2388,(R (R Z7369 u64 64) u128 128),Z2388,Z2388⟩,Z3211⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5282 u23 23) u87 87),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1816,(R (R Z6686 u64 64) u128 128),Z1816,Z1816⟩,⟨Z2663,(R (R Z7649 u30 30) u111 111),Z2663,Z2663⟩,Z3651⟩,⟨⟨(R u68 Z1004 68),(R Z5550 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,(R (R Z6936 u16 16) u30 30),Z1984,Z1984⟩,⟨(R u117 Z2785 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4141⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4619,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1327,(R Z5778 u106 106),Z1327,Z1327⟩,⟨(R Z2240 u111 111),(R Z7190 u16 16),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1548 u96 96),Z6150,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2459,(R (R Z7431 u16 16) u111 111),Z2459,Z2459⟩,Z3341⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5305 u23 23) u87 87),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1854 68),(R Z6776 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,Z7708,Z2699,Z2699⟩,Z3756⟩,⟨⟨(R u117 Z1069 117),Z5661,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,Z7010,Z2033,Z2033⟩,⟨(R u117 Z2843 117),(R Z7843 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4211 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4730,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1373 91),Z5808,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2276,Z7261,Z2276,Z2276⟩,(R Z3075 u64 64)⟩,⟨⟨(R u91 Z529 91),(R (R Z5233 u23 23) u87 87),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u65 Z1689 65),(R (R Z6310 u16 16) u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7464 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3454⟩,⟨⟨Z887,Z5366,Z887,Z887⟩,⟨(R u117 Z1909 117),Z6848,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),(R Z7750 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3823⟩,⟨⟨Z1116,Z5699,Z1116,Z1116⟩,⟨Z2066,(R Z7065 u111 111),Z2066,Z2066⟩,(R Z2906 u128 128),(R (R Z4235 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4398,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1224,Z5724,Z1224,Z1224⟩,⟨Z2149,Z7123,Z2149,Z2149⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z329 u79 79),Z5134,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1422 91),Z5856,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2360,(R Z7302 u16 16),Z2360,Z2360⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z595,(R (R (R Z5268 u23 23) u87 87) u106 106),Z595,Z595⟩,⟨Z1765,(R (R Z6558 u30 30) u111 111),Z1765,Z1765⟩,⟨Z2611,(R (R (R Z7530 u30 30) u64 64) u128 128),Z2611,Z2611⟩,Z3595⟩,⟨⟨(R u4 Z973 4),Z5416,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,(R Z6902 u16 16),Z1965,Z1965⟩,⟨(R u53 Z2757 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4554 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5751,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,(R Z7155 u111 111),Z2212,Z2212⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z373 68),Z5177,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1485,(R Z5990 u30 30),Z1485,Z1485⟩,⟨(R u15 Z2408 15),(R (R Z7391 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u15 Z718 15),(R (R Z5293 u23 23) u87 87),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1825 4),(R (R Z6730 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R Z7670 u111 111),Z2668,Z2668⟩,Z3677⟩,⟨⟨(R u68 Z1012 68),Z5557,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2007,(R (R (R Z6945 u16 16) u64 64) u128 128),Z2007,Z2007⟩,⟨(R u117 Z2789 117),(R Z7824 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4165⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4683,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1332,(R Z5783 u106 106),Z1332,Z1332⟩,⟨Z2245,(R Z7196 u16 16),Z2245,Z2245⟩,(R u121 Z3028 121)⟩,⟨⟨Z444,(R (R Z5205 u23 23) u87 87),Z444,Z444⟩,⟨Z1553,Z6206,Z1553,Z1553⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7442 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3355⟩,⟨⟨(R u1 Z814 1),(R (R Z5309 u23 23) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z6784 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2707,Z7723,Z2707,Z2707⟩,Z3761⟩,⟨⟨Z1088,(R Z5671 u106 106),Z1088,Z1088⟩,⟨Z2047,(R (R Z7021 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2859,(R Z7849 u111 111),Z2859,Z2859⟩,(R (R (R Z4215 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5061 u23 23) u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1379 91),Z5812,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2289 u106 106),Z7274,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3088⟩,⟨⟨(R u4 Z548 4),(R (R Z5249 u23 23) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1700 65),(R Z6334 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7472 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3467⟩,⟨⟨Z899,(R Z5376 u106 106),Z899,Z899⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6860 u111 111),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2736 53),(R Z7759 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3829⟩,⟨⟨Z1120,Z5703,Z1120,Z1120⟩,⟨Z2077,(R Z7071 u16 16),Z2077,Z2077⟩,(R Z2910 u128 128),(R (R Z4241 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4252 u23 23) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,(R Z5708 u106 106),Z1126,Z1126⟩,⟨Z2082,(R Z7076 u16 16),Z2082,Z2082⟩,(R u57 Z2920 57)⟩,⟨⟨(R u14 Z248 14),(R (R Z5067 u23 23) u87 87),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u91 Z1388 91),Z5839,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2294 u106 106),(R Z7287 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R Z5256 u23 23) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1726,(R Z6362 u30 30),Z1726,Z1726⟩,⟨Z2583,(R Z7479 u16 16),Z2583,Z2583⟩,Z3505⟩,⟨⟨Z913,Z5386,Z913,Z913⟩,⟨Z1942,(R (R Z6877 u64 64) u128 128),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4477,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1234 u96 96),Z5739,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2159,(R Z7133 u30 30),Z2159,Z2159⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u4 Z340 4),Z5146,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1435,Z5862,Z1435,Z1435⟩,⟨Z2365,(R (R Z7342 u64 64) u128 128),Z2365,Z2365⟩,Z3203⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5274 u23 23) u87 87) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1802,Z6634,Z1802,Z1802⟩,⟨Z2639,(R Z7561 u111 111),Z2639,Z2639⟩,Z3616⟩,⟨⟨(R u4 Z984 4),Z5531,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R Z6917 u16 16),Z1972,Z1972⟩,⟨(R u53 Z2762 53),(R Z7805 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4574 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1302,(R Z5760 u106 106),Z1302,Z1302⟩,⟨Z2225,(R (R Z7169 u64 64) u128 128),Z2225,Z2225⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z415 65),Z5188,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),(R (R Z6026 u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u15 Z2419 15),(R Z7400 u16 16),(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u15 Z723 15),(R (R Z5298 u23 23) u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1834 4),Z6740,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,(R (R Z7684 u64 64) u128 128),Z2677,Z2677⟩,Z3710⟩,⟨⟨(R u53 Z1032 53),Z5582,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2025 u111 111),(R (R Z6981 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2809 53),(R (R Z7832 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4190 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4707,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1338,Z5796,Z1338,Z1338⟩,⟨Z2264,(R (R Z7237 u64 64) u128 128),Z2264,Z2264⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5225 u23 23) u87 87) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1592 91),Z6266,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R (R Z7450 u16 16) u30 30) u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3382⟩,⟨⟨(R u65 Z849 65),Z5339,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1877 53),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2715,(R (R Z7738 u30 30) u111 111),Z2715,Z2715⟩,Z3778⟩,⟨⟨Z1103,Z5687,Z1103,Z1103⟩,⟨Z2056,(R (R Z7033 u64 64) u128 128),Z2056,Z2056⟩,Z2891,(R (R Z4228 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1193 32),(R Z5716 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z275 u78 78),(R Z5078 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u91 Z1392 91),Z5847,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z7292 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z581 68),(R (R Z5261 u23 23) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1744,Z6442,Z1744,Z1744⟩,⟨Z2601,(R (R (R Z7485 u16 16) u64 64) u128 128),Z2601,Z2601⟩,Z3550⟩,⟨⟨Z917,Z5399,Z917,Z917⟩,⟨Z1949,(R (R Z6883 u64 64) u128 128),Z1949,Z1949⟩,⟨(R u117 Z2748 117),(R Z7779 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4510,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1254 57),Z5744,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z7139,Z2189,Z2189⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z353 4),Z5158,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1469 u30 30),Z5866,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2376 109),(R (R Z7359 u30 30) u111 111),(R u109 Z2376 109),(R u109 Z2376 109)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u14 Z670 14),(R (R Z5279 u23 23) u87 87),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1813,(R (R Z6670 u64 64) u128 128),Z1813,Z1813⟩,⟨Z2658,(R Z7615 u111 111),Z2658,Z2658⟩,Z3644⟩,⟨⟨(R u4 Z990 4),(R Z5542 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z6928,Z1976,Z1976⟩,⟨(R u117 Z2782 117),(R (R Z7814 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4588 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1319,(R Z5773 u106 106),Z1319,Z1319⟩,⟨(R Z2237 u111 111),(R Z7178 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5194 u23 23) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1535,(R Z6110 u16 16),Z1535,Z1535⟩,⟨Z2454,(R (R Z7424 u16 16) u30 30),Z2454,Z2454⟩,Z3333⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R (R Z5302 u23 23) u87 87),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u68 Z1848 68),(R (R Z6763 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,(R (R (R Z7696 u30 30) u64 64) u128 128),Z2694,Z2694⟩,Z3726⟩,⟨⟨(R u117 Z1058 117),Z5658,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2029 u111 111),(R Z7006 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2833 117),(R (R Z7839 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4207 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4718,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1369 91),Z5801,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2273,(R Z7252 u30 30),Z2273,Z2273⟩,Z3072⟩,⟨⟨Z493,(R (R Z5230 u23 23) u87 87),Z493,Z493⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z6294 u16 16),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7458 u16 16) u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3424⟩,⟨⟨Z879,Z5361,Z879,Z879⟩,⟨(R u117 Z1903 117),(R Z6844 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R (R Z7745 u30 30) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3787⟩,⟨⟨Z1113,Z5692,Z1113,Z1113⟩,⟨Z2062,(R (R Z7052 u64 64) u128 128),Z2062,Z2062⟩,Z2898,(R (R Z4232 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4374,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1202 32),Z5721,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7094 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z281,Z5108,Z281,Z281⟩,⟨(R u32 Z1412 32),Z5851,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z7299 u16 16),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z5265 u23 23) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1762 u106 106),(R (R Z6530 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2608,(R (R Z7511 u64 64) u128 128),Z2608,Z2608⟩,Z3589⟩,⟨⟨(R u91 Z958 91),Z5411,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1961,(R Z6898 u111 111),Z1961,Z1961⟩,⟨(R u53 Z2754 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4547,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),Z5748,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z7148,Z2200,Z2200⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z367 68),Z5172,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,Z5871,Z1476,Z1476⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7376 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5283 u23 23) u87 87),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1817,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1817,Z1817⟩,⟨Z2665,(R (R (R Z7651 u30 30) u64 64) u128 128),Z2665,Z2665⟩,Z3663⟩,⟨⟨(R u68 Z1006 68),Z5552,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1986,(R Z6937 u16 16),Z1986,Z1986⟩,⟨(R u117 Z2786 117),(R Z7820 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4658,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1328,(R Z5779 u106 106),Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z7191 u16 16),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5201 u23 23) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6158 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2475 u64 64),(R (R (R Z7433 u16 16) u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3351⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z5306 u23 23) u87 87),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1857 68),(R (R Z6778 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,(R (R Z7711 u64 64) u128 128),Z2703,Z2703⟩,Z3758⟩,⟨⟨(R Z1070 u87 87),Z5662,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2038,(R Z7013 u111 111),Z2038,Z2038⟩,⟨(R u117 Z2844 117),(R (R Z7845 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4212 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4732,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1374 91),Z5809,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2278,(R (R Z7264 u64 64) u128 128),Z2278,Z2278⟩,(R Z3078 u64 64)⟩,⟨⟨(R u91 Z535 91),(R (R Z5234 u23 23) u87 87),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u65 Z1692 65),(R Z6322 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7466 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3455⟩,⟨⟨Z888,Z5369,Z888,Z888⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6852,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2729 53),(R (R Z7751 u30 30) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3826⟩,⟨⟨Z1117,Z5700,Z1117,Z1117⟩,⟨Z2070,(R (R Z7067 u64 64) u128 128),Z2070,Z2070⟩,(R Z2907 u128 128),(R (R Z4237 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4410,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5733,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2151,Z7124,Z2151,Z2151⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z5137,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u91 Z1423 91),Z5858,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u14 Z2361 14),(R Z7303 u16 16),(R u14 Z2361 14),(R u14 Z2361 14)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z599,(R (R (R Z5270 u23 23) u87 87) u106 106),Z599,Z599⟩,⟨Z1782,(R Z6562 u30 30),Z1782,Z1782⟩,⟨Z2613,Z7535,Z2613,Z2613⟩,Z3596⟩,⟨⟨(R u4 Z976 4),Z5417,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z6910,Z1966,Z1966⟩,⟨(R u53 Z2758 53),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4556 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1279 121),Z5752,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R Z7160 u111 111),Z2217,Z2217⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z377 68),Z5182,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1487,Z6002,Z1487,Z1487⟩,⟨Z2409,(R Z7392 u111 111),Z2409,Z2409⟩,Z3237⟩,⟨⟨(R u15 Z719 15),(R (R Z5294 u23 23) u87 87),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1827 4),(R Z6733 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,(R (R Z7672 u64 64) u128 128),Z2669,Z2669⟩,Z3684⟩,⟨⟨(R u68 Z1013 68),Z5568,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2009,(R (R Z6958 u64 64) u128 128),Z2009,Z2009⟩,⟨Z2805,(R (R Z7826 u64 64) u128 128),Z2805,Z2805⟩,Z4173⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4690,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1334,(R Z5784 u106 106),Z1334,Z1334⟩,⟨Z2248,(R Z7198 u16 16),Z2248,Z2248⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u14 Z453 14),(R (R Z5206 u23 23) u87 87),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6214,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2491,(R (R (R Z7443 u16 16) u64 64) u128 128),Z2491,Z2491⟩,Z3357⟩,⟨⟨(R u1 Z817 1),(R (R Z5310 u23 23) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1863 68),(R Z6785 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2709,(R (R Z7726 u64 64) u128 128),Z2709,Z2709⟩,Z3762⟩,⟨⟨(R Z1097 u30 30),Z5673,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2050,(R (R Z7026 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2878,(R (R (R Z7850 u64 64) u111 111) u128 128),Z2878,Z2878⟩,(R (R (R Z4216 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5062 u23 23) u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1381 91),Z5813,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2290 u106 106),(R Z7275 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3092⟩,⟨⟨(R u4 Z554 4),(R (R Z5251 u23 23) u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1706,(R (R Z6338 u16 16) u111 111),Z1706,Z1706⟩,⟨Z2560,(R (R (R Z7473 u16 16) u64 64) u128 128),Z2560,Z2560⟩,Z3488⟩,⟨⟨Z901,(R Z5378 u106 106),Z901,Z901⟩,⟨Z1924,(R (R Z6862 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u117 Z2737 117),(R (R Z7760 u30 30) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩,⟨⟨Z1122,Z5704,Z1122,Z1122⟩,⟨Z2078,(R (R Z7072 u16 16) u30 30),Z2078,Z2078⟩,(R Z2911 u128 128),(R (R Z4242 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25529 ok25529)
